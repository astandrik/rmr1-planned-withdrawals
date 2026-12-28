"""Construct and verify a common history per integer total across all submaximal s.
Restricted to the primary dated female panels. Uses the exact ledgers and the
reported prefix envelopes, independently checking all concrete trajectories.
"""
import sys, json
from collections import Counter,defaultdict
from fractions import Fraction
from pathlib import Path
from inputs import rows, dump
from check_witnesses import direct

A,H,N=580,1000,50
def build(t,arm):
    case=arm+'.dated.A.base.0.free.oct.hit'
    joint=[x for x in rows(t/'joint.csv') if x['case']==case]
    scenario=next(x for x in rows(t/'cases.csv')if x['case']==case)
    ledger={x['tag']:x for x in rows(t/'database.csv') if x['sex']+x['arm']==arm}
    boxes=[(x['label'],x['kind'],int(x['a']),int(x['b']),Fraction(x['lower']),Fraction(x['upper']))
          for x in rows(t/'rectangles.csv') if x['arm']==arm and x['category']=='A' and x['tolerance']=='base']
    low,top=int(joint[0]['s']),int(joint[-1]['s'])
    k=N-top
    # The suffix is shared by all prefixes ending at k.
    with (t/'witnesses.jsonl').open() as f:
        suffix=next(x for x in map(json.loads,f)if x['case']==case and x['s']==top)
    dates={tag:int(row['exit'] or suffix['flex'][tag])for tag,row in ledger.items()}
    late={str(x)for x in suffix['withdrawals']if dates[str(x)]>H}
    occupied=sorted(set(v for v in dates.values()if v<=H))
    tags={day:sorted(tag for tag,v in dates.items()if v==day) for day in occupied}
    records={int(x['day']):x for x in rows(t/'profiles.csv')if x['case']==case}
    assert all(not any(l<day<=r for day in occupied)for _,_,l,r,p,q in boxes)
    r=[int(records[day]['P'])for day in occupied]
    c=[int(records[day]['C'])for day in occupied]
    assert r[-1]==c[-1]==k
    unique={}
    def add(done):
        dropped=set(late)
        prev=0
        for x,day in zip(r,occupied):
            kept=x-prev
            assert 0<=kept<=len(tags[day])
            dropped.update(tags[day][kept:])
            prev=x
        assert len(dropped)==12
        pending=sorted((i for i in dropped if dates[i]<=H),key=lambda t:(dates[t],t))
        assert len(pending)==top-low and len(done)<=len(pending)
        assert all(dates[i]<=u<=H for i,u in zip(pending,done))
        full=sorted([x for i,x in dates.items()if i not in dropped and x<=H]+done)
        score=N*(H-A)-sum(H-u for u in full)
        before=tuple(t for t in full if t<H)
        if score in unique:
            assert unique[score][0]==before
            return
        if unique:assert score+1 in unique
        unique[score]=(before,tuple(r),tuple(pending),tuple(done))
    moves=0
    moving=H
    add([moving])
    while r!=c:
        idx=max(i for i in range(len(r)-1) if r[i]<c[i]and r[i]<r[i+1]and
            r[i]-(r[i-1]if i else 0)<len(tags[occupied[i]]))
        x,y=occupied[idx:idx+2]
        assert x<=moving
        for v in range(moving-1,x-1,-1):add([v])
        r[idx]+=1
        moves+=1;moving=y;add([y])
    pool=[]
    for i,(x,day) in enumerate(zip(c,occupied)):
        pool.extend([day]*(len(tags[day])-x+(c[i-1]if i else 0)))
    for e,day in enumerate(pool,1):
        start=moving if e==1 else H
        assert start>=day
        for v in range(start-1,day-1,-1):add(pool[:e-1]+[v])
    assert len(unique)==int(scenario['W_max'])-int(scenario['W_min'])+1
    # Recover each labelled completion. The chart and rank tests never change
    # when more completions at H are requested. Verify each mask explicitly.
    result=[];all_pairs=0;z0=None;r0=None;masks=set()
    for w,(before,r,pending,done)in unique.items():
        maxs=top-len(done)
        histogram=Counter(before);loss=0
        z=[]
        for t0 in range(A,H):
            loss+=histogram[t0]
            z.append(N-loss)
        assert sum(z)==w
        changed=None
        if z0 is not None:
            changes=[(j+A,a-b)for j,(a,b) in enumerate(zip(z0,z))if a!=b]
            assert len(changes)==1 and changes[0][1]==1
            changed=changes[0][0]
            assert all(a<=b for a,b in zip(r0,r))
        z0=z;r0=r
        labels=sorted(set(pending)|late)
        masks.add(tuple(labels))
        # Check every s in the proposed section against the independently
        # computed support, not just against the abstract no-hole theorem.
        attainable=[int(a['s'])for a in joint[:-1] if any(
            int(lo)<=w<=int(hi) for lo,hi in (v.split(':')for v in a['runs'].split('|')))]
        assert attainable==list(range(low,maxs+1))
        for s in attainable:
            v=list(done)+[H]*(maxs-s)+[H+1]*(s-low)
            assert len(v)==len(pending)
            completion=dict(zip(pending,v))
            assert all(dates[i]<=x for i,x in completion.items())
            final={**dates,**completion}
            assert sum(t>H for t in final.values())==s
            assert sum(min(t,H)-A for t in final.values())==w
            assert tuple(sorted(t for t in final.values() if t<H))==before
            all_pairs+=1
            if s==maxs:
                rec=dict(flex=suffix['flex'],withdrawals=list(map(int,labels)),m=38,
                         completed=completion,W=w,s=s)
                direct(scenario,rec,ledger,boxes)
        result.append(dict(arm=arm,W=w,smin=low,smax=maxs,day_changed=changed,
                    exits_before_H='|'.join(map(str,before)),dropped='|'.join(labels),
                    early_omissions='|'.join(pending),first_finishes='|'.join(map(str,done))))
    assert all_pairs==sum(int(x['support'])for x in joint[:-1])
    print('PASS',arm,len(unique),'totals,',all_pairs,'pairs,',len(masks),'selected masks,',moves,'rank moves')
    return result

if __name__=='__main__':
    directory=Path(sys.argv[1])
    dump(directory/'common.csv',build(directory,'F1')+build(directory,'F2'))
