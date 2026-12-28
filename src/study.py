"""Joint conditional support, sharp illustrative profiles and perturbations."""
from pathlib import Path
import itertools,sys,collections,csv,math,json
from fractions import Fraction as Q
from inputs import H,START,LOCK,PANELS,calendars,select,inputs,readouts,dump,rows
from dag import fit,bellman,fixed_profiles,spectrum,ranges
from compare import join

# Use a real age for post-horizon alternatives, record only if it differs from exit.
def witness(g,chain,s,upper):
    x,removed=g.records(chain)
    extend=sorted((i for i in removed if x[i]<=H),key=lambda i:(x[i],i),reverse=True)
    add=s-sum(t>H for t in x.values())
    assert 0<=add<=len(extend)
    changes={i:H+1 for i in extend[:add]}
    if upper:changes.update((i,H)for i in extend[add:]if x[i]<H)
    return dict(flex={i:x[i]for i in sorted(g.flex)},withdrawals=sorted(removed),completed=changes)

def projected(g,prof):
    # Distinct retained prefixes on occupied dates in the minimum-end family.
    # At each retained index, propagate counts of distinct prefix sequences
    # through the projected Boolean relation, never summing hidden path counts.
    h=g.mid;D=prof['D'];P=prof['P'];C=prof['C']
    dates=[i for i in range(1,h+1)if D[i]>D[i-1]]
    spans={i:g.days[j]-g.days[i] for i,j in zip(dates,dates[1:])if C[i]>P[i]}
    def number(threshold):
        points=[0]+[i for i in spans if spans[i]>threshold]+[h]
        counts={(0,0):1}
        for a,b in zip(points,points[1:]):
            partial={x:{x}for x in counts}
            for time in range(a+1,b+1):
                partial={y:set.union(*(partial[x] for x in pred if x in partial))
                    for y,pred in g.nodes[time].items()
                    if P[time]<=y[1]<=C[time] and any(x in partial for x in pred)}
            counts={y:sum(counts[x]for x in prev)for y,prev in partial.items()}
        return counts[D[-1],P[-1]]
    # Independent direct count of full k-prefix paths.
    u={(0,0):1}
    for i in range(1,h+1):
        u={p:sum(u[x]for x in pred)for p,pred in g.nodes[i].items()}
    hist={a:number(a)for a in sorted({0,1,*spans.values()})}
    assert hist[0]==u[D[-1],P[-1]] and hist[max(hist)]==1
    return hist,max(spans.values(),default=0)

def tags(p,policy,reader,tol,shift,mode,cut,layer):
    return '.'.join(map(str,(p,policy,reader,tol,shift,mode,cut,layer)))
def specs():
    for panel in PANELS:
        for policy in ['dated','loss']:
            for reader,tol,shift,mode,cut,layer in (
                [('A','base',0,k,'oct','hit')for k in ['free','first10','delayed','strict','ranks']]+
                [(v,'base',0,k,'oct','hit')for v in ['AB','A_H4','AB_H4']for k in ['free','delayed']]+
                [('H4','own',0,'free','oct','hit'),('A','base',0,'free','open','hit'),
                 ('A','base',0,'free','oct','outer')]+
                [('A',w,b,'free','oct','hit')for w in ('base','wide')for b in (-1,0,1) if (w,b)!=('base',0)]):
                if panel=='M2+'and mode!='free':continue
                yield panel,policy,reader,tol,shift,mode,cut,layer

def make(raw,t):
    animals=inputs(raw);px=readouts()
    summary=[];curves=[];witnesses=[];total=[];split=[];compare={};profiles=[]
    for spec in specs():
        label=tags(*spec)
        panel,policy,reader,tol,shift,mode,cut,layer=spec
        f,flex=calendars(animals,panel,policy)
        n=len(f)+len(flex)
        boxes=list(select(px,panel,reader,tol,shift))
        header=dict(case=label,panel=panel,policy=policy,reading=reader,tol=tol,shift=shift,
                   rule=mode,deadline=cut,test=layer,n=n,boxes=len(boxes))
        den=[];possible=collections.defaultdict(int)
        reasons=[]
        for r in (range(13)if mode=='free'else (12,)):
            g,bad=fit(f,flex,r,boxes,mode,LOCK if cut=='oct'else None,layer=='hit',compact=False)
            if not g:
                reasons.append(str(n-r)+'/'+str(bad[0])+'/'+str(bad[1]))
                continue
            den.append(g.m)
            opt=bellman(g);bits=spectrum(g)
            plain={s:(v[0][0],v[1][0])for s,v in opt.items()}
            assert plain=={s:(ranges(a)[0][0],ranges(a)[-1][1])for s,a in bits.items()}
            if g.ready[g.mid]==0 and mode!='strict':
                trace=fixed_profiles(g)
                assert trace['bounds']==plain
                for s,a in bits.items():
                    if s<max(opt):assert len(ranges(a))==1
                history,bottleneck=projected(g,trace)
                for delta,ng in history.items():
                    split.append(dict(case=label,m=g.m,s=max(opt),delta=delta,components=ng,bottleneck=bottleneck))
                for i,day in enumerate(trace['dates']):
                    profiles.append(dict(case=label,m=g.m,day=day,**{x:trace[x][i]for x in ['D','P','Q','C']}))
            for s,v in bits.items():
                possible[s]|=v
                for side,(w,path) in zip(('lower','upper'),opt[s]):
                    wit=witness(g,path,s,side=='upper')
                    witnesses.append(dict(case=label,m=g.m,s=s,side=side,W=w,**wit))
                for index,(lo,hi)in enumerate(ranges(v),1):
                    curves.append(dict(case=label,m=g.m,s=s,run=index,low=lo,high=hi,count=hi-lo+1))
        line=dict(**header,m=join(den),s_min='',s_max='',W_min='',W_max='',gridpoints=0,
                  missing=0,top_blocks='',top_points='',top_gap='',failures='|'.join(reasons))
        if den:
            top=max(possible)
            runs=ranges(possible[top])
            zlo=min(ranges(a)[0][0]for a in possible.values())
            zhi=max(ranges(a)[-1][1]for a in possible.values())
            line.update(s_min=min(possible),s_max=top,W_min=zlo,W_max=zhi,
                        gridpoints=sum(v.bit_count()for v in possible.values()),
                        missing=sum((v.bit_length()-(v&-v).bit_length()+1)-v.bit_count()for v in possible.values()),
                        top_blocks=len(runs),top_points=possible[top].bit_count(),
                        top_gap=max([1]+[v[0]-u[1]for u,v in zip(runs,runs[1:])]))
            for s,b in sorted(possible.items()):
                intervals=ranges(b)
                total.append(dict(case=label,s=s,lo=intervals[0][0],hi=intervals[-1][-1],
                                  blocks=len(intervals),support=b.bit_count(),runs='|'.join(f'{x}:{y}'for x,y in intervals)))
        summary.append(line)
        compare[spec]=line
    both=[]
    for spec,row in compare.items():
        panel=spec[0]
        if panel not in ['F2','M2','M2+']:continue
        base=compare[(panel[0]+'1',*spec[1:])]
        ok=bool(row['m'] and base['m'])
        def difference(a,b):
            if not ok:return ''
            return str(Q(row[a],row['n'])-Q(base[b],base['n']))
        both.append(dict(case=row['case'],control=base['case'],treated_m=row['m'],control_m=base['m'],
                    mean_min=difference('W_min','W_max'), mean_max=difference('W_max','W_min'),
                    rate_min=difference('s_min','s_max'),rate_max=difference('s_max','s_min')))
    for name,v in [('cases',summary),('components',split),('runs',curves),('joint',total),
                   ('profiles',profiles),('differences',both)]:
        dump(t/(name+'.csv'),v)
        print(name,len(v))
    with (t/'witnesses.jsonl').open('w')as out:
        for v in witnesses:out.write(json.dumps(v,separators=(',',':'),sort_keys=True)+'\n')
    print('Verified conditional endpoints against all integer supports;',len(witnesses),'extremizers written')
    print('Cases, feasible',len(compare),sum(bool(u['m'])for u in summary))
if __name__=='__main__':make(sys.argv[1],Path(sys.argv[2]))
