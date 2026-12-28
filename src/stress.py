"""Extra sensitivity and analytic upper bound certificates. Integer arithmetic."""
from inputs import inputs,calendars,readouts,select,rows,dump,H,START,LOCK,HOME
from dag import fit,bellman
from fractions import Fraction
from itertools import combinations,chain,product
from collections import defaultdict,Counter
from pathlib import Path
import json,sys,math

ANCHORS=(('FK05',687,84),('FK12',813,52),('FK14',867,28),('FK16',931,13))
def cap_control(exits,restrictions,limit):
    # Greatest omissions as function of rank d.
    q=[(sum(t<=a for t in exits),math.ceil((50-limit)*f))for a,f in restrictions]
    if any(j<k for j,k in q):return None
    def upper(d):return min([d,limit]+[j-k+max(d-j,0)for j,k in q])
    chosen=[date for j,date in enumerate(sorted(exits),1)if upper(j)>upper(j-1)]
    assert len(chosen)==limit
    return sum(min(t,H)-START for t in exits)+sum(max(0,H-t)for t in chosen),chosen
def chartfree(a):
    for case in ['dated','loss']:
        for p in ('F1','F2','M1','M2'):
            f,u=calendars(a,p,case)
            for rule in ('free','first10','delayed','strict','ranks'):
                g,_=fit(f,u,12,[],rule,deadline=LOCK,compact=False)
                if not g:raise ValueError(p)
                best=bellman(g)
                yield dict(group=p,policy=case,rule=rule,slo=min(best),shi=max(best),
                   low=min(v[0][0]for v in best.values()),high=max(v[1][0]for v in best.values()))
def shifts(a):
    # Uncertainty on all DODs by a common shift. Keep releases on their actual age scale.
    for shift in (-1,0,1):
        for panel in ('F1','F2'):
            f,x=calendars(a,panel,'loss')
            f={k:v+shift for k,v in f.items()}
            assert min(f.values())>=START
            z=list(select(readouts(),panel))
            hits=[]
            for r in range(13):
                g,_=fit(f,x,r,z,compact=False)
                if g:
                    b=bellman(g)
                    hits.extend((s,v[0][0],v[1][0])for s,v in b.items())
            yield dict(shift=shift,group=panel,s_low=min((s for s,_,_ in hits),default=''),
                       s_high=max((s for s,_,_ in hits),default=''),
                       low=min((lo for _,lo,_ in hits),default=''),high=max((hi for _,_,hi in hits),default=''))
def variable(a):
    # This changes the ambiguous date lower bounds, independently of any chart shifts.
    for policy in ('loss','after','noGrip'):
        for label in ('F1','F2'):
            f,x=calendars(a,label,'loss')
            if policy=='noGrip':
                x=dict.fromkeys(x,START)
            if policy=='after':
                x={i:max(START,v['latest_clean']+1)for v in a if (i:=v['tag'])in x}
            boxes=list(select(readouts(),label))
            g,bad=fit(f,x,12,boxes,compact=False)
            if not g:raise AssertionError(bad)
            b=bellman(g)
            low=sorted(v[0][0]for v in b.values())[0]
            yield dict(policy=policy,panel=label,low=low,high=max(v[1][0]for v in b.values()),
                       s_low=min(b),s_high=max(b))
def run(raw,t):
    a=inputs(raw)
    ctrl=sorted(calendars(a,'F1')[0].values())
    reg=sum(min(x,H)-START for x in ctrl)
    tfix,tu=calendars(a,'F2','loss')
    base=sum(min(x,H)-START for x in tfix.values())
    lower=base+sum(min(x,H)-START for x in tu.values())
    assert (base,lower)==(13901,15423)
    px=readouts(5,5)
    broad={i:(a,b,p,q)for i,_,a,b,p,q in select(px,'F1','A','custom',1)}
    anch=[]
    for lab,d,pct in ANCHORS:
        a0,b,l,q=broad[lab]
        assert b<=d and q<=Fraction(pct,100)
        q0=math.ceil(Fraction(100-pct,100)*38)
        count=sum(x<=d for x in ctrl)
        anch.append(dict(label=lab,latest=d,upper_pct=pct,latest_wide_shift=b,
                         upper_wide=str(q),D=count,retained_floor=q0,omitted_cap=count-q0))
    dump(t/'four.csv',anch)
    out=[]
    for j in range(5):
        for sample in combinations(ANCHORS,j):
            x=[(b,Fraction(100-pct,100))for _,b,pct in sample]
            w,chosen=cap_control(ctrl,x,12)
            out.append(dict(selected='|'.join(lab for lab,*_ in sample),upper_control=w,
                            chosen='|'.join(map(str,chosen)),gain=w-reg,Lminus=lower-w,weak=base-w))
    assert out[-1]['upper_control']==13101
    dump(t/'subset.csv',out)
    soft=cap_control(ctrl,[(d,Fraction(2*(100-y)-1,200)) for _,d,y in ANCHORS],12)
    assert soft[0]==13255
    print('A further half a percentage point',soft[0],(lower-soft[0])/50,(base-soft[0])/50)
    def generate():
        for r in range(0,51):
            rawcap=cap_control(ctrl,[],r)[0]
            q=cap_control(ctrl,[(b,Fraction(100-y,100)) for _,b,y in ANCHORS],r)if r<50 else None
            yield dict(budget=r,control=rawcap,Lminus=lower-rawcap,
                       weak=base-rawcap,controlFour=q[0] if q else '',
                       LminusFour=lower-q[0] if q else '',weakFour=base-q[0] if q else '')
    dump(t/'budgets.csv',generate())
    print('Four rounded constraints',anch)
    print('All',out[-1])
    print('First failure budget under raw no-plot and under recomputed floor with four readings',
          [next(v['budget']for v in generate()if v[k]!='' and v[k]<=0)for k in ['Lminus','LminusFour','weak','weakFour']])
    for label,f in [('design',chartfree),('shifts',shifts),('supplement',variable)]:
        records=list(f(a))
        dump(t/(label+'.csv'),records)
        print(label,len(records))
    male={i:(a,b,p,q)for i,_,a,b,p,q in select(px,'M2','A','custom',1)}
    day=male['MR12'][1];level=male['MR12'][3]
    m2,mu=calendars(a,'M2','loss')
    maximum=sum(x<=day for x in chain(m2.values(),mu.values()))
    assert maximum==8 and level<Fraction(30,38)
    print('Male, wide and shifted',day,level,'required',math.ceil(38*(1-level)),'available',maximum)
    # All calendar shifts in the four-constraint stress.
    one=next(r for r in rows(t/'supplement.csv')if r['panel']=='F2'and r['policy']=='noGrip')
    print('No grip plus chart',one)
if __name__=='__main__':run(sys.argv[1],Path(sys.argv[2]))
