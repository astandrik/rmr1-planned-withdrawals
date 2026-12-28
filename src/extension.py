"""Compare rank-poset criteria with direct monotone histories, including the top."""
from rank_check import enumerate_masks,status,cum
from itertools import combinations,combinations_with_replacement,product
from collections import Counter,defaultdict
from inputs import rows,dump
import random,sys
from pathlib import Path

def earlier(x,y):return all(v<=u for u,v in zip(x,y))
def literal(masks,H,strong):
    # At each total, enumerate the compulsory top row if it occurs.
    # Otherwise enumerate every row of the first positive-e slice.
    # No use of exchange moves or of the relay criterion.
    pool=defaultdict(set);top=defaultdict(set)
    for path,drop in masks.items():
        x=status(path,H)
        top[sum(x)].add((x,x))
        assert drop
        for p in range(min(drop),H+1):
            y=status(path+(p,),H)
            pool[sum(y)].add((y,x))
    for i in top:pool[i]=top[i]
    current=None
    for key in range(min(pool),max(pool)+1):
        if current is None:current=pool[key];continue
        current={r for r in pool[key] if any(earlier(r[0],q[0]) and
                      (not strong or earlier(r[1],q[1]))for q in current)}
        if not current:return False
    return bool(current)

def criterion(masks,H,k,low,B,counts):
    ranks=[sorted({a[i]for a in masks}) for i in range(k)]
    ev=[(i,x,y)for i,t in enumerate(ranks)for x,y in zip(t,t[1:])]
    ideals={p:frozenset(e for e in ev if p[e[0]]<=e[1])for p in masks}
    assert len(set(ideals.values()))==len(masks)
    order={b:set.intersection(*(set(v)for v in ideals.values()if b in v))-{b}for b in ev}
    equal_cost=all(a in order[b]or b in order[a]or a[2]-a[1]==b[2]-b[1]for a,b in combinations(ev,2))
    assert equal_cost==(len({sum(x)for x in masks})==1+len(ev))
    blocked=[e for e in ev if e[2]-e[1]>1 and e[2]<H]
    strong=equal_cost and not blocked
    pred=literal(masks,H,True)
    assert bool(strong)==pred,(masks,'strong',H)
    counts['strong_possible']+=int(strong)
    counts['ungraded']+=int(not equal_cost)
    counts['blocked_rank']+=int(equal_cost and bool(blocked))
    general=literal(masks,H,False)
    can={tuple(max(r)for r in ranks)}
    for p in sorted(masks,key=sum,reverse=True):
        if p not in can:continue
        for step in ev:
            i,a,b=step
            if p[i]!=b:continue
            y=p[:i]+(a,)+p[i+1:]
            if y not in masks:continue
            if step in blocked and tuple(sorted(p[:i]+p[i+1:]+(H,))) not in masks:continue
            can.add(y)
    assert general==(equal_cost and tuple(min(r)for r in ranks)in can)
    counts['completed_possible']+=int(general)
    counts['different_answers']+=int(general!=pred)
    if any(y>x+1 for cap in B for x,y in zip(cap,cap[1:])):return
    counts['lipschitz']+=1
    lam=next(i for i,y in enumerate(B[-1])if y>=k)
    possible=equal_cost
    for e in blocked:
        i,a,b=e
        terms=[(t,low[t-1]+1)for t in range(b,H)]+[(H-1,lam+1)]
        for t,want in terms:
            if want>k or min(ranks[want-1])>t:possible=False;break
            if max(ranks[want-1])<=t:continue
            order[e].add(next(tup for tup in ev if tup[0]==want-1 and tup[1]<=t<tup[2]))
    done=set()
    while possible and len(done)<len(ev):
        candidates={tup for tup in ev if tup not in done and order[tup]<=done}
        if not candidates:possible=False;break
        done|=candidates
    assert possible==general,(masks,H,order)
    counts['precedence_checks']+=int(equal_cost and bool(blocked))

def trials():
    tally=Counter()
    def case(d,H,k,lo,hi,B):
        family=enumerate_masks(d,H,k,lo,hi,B)
        if not family:
            tally['empty']+=1;return
        tally['tested']+=1
        criterion(family,H,k,lo,B,tally)
    H=4
    for n in (2,3,4):
        for dates in combinations_with_replacement(range(1,H+1),n):
            for k in range(1,n):
                options=[]
                for t in range(1,H+1):
                    c=dates.count(t)
                    options.append([r for r in combinations_with_replacement(range(k+1),k+1)
                                    if all(j<=y<=j+c for j,y in enumerate(r))])
                for gate in product(*options):case(dates,H,k,[0]*H,[k]*H,gate)
    print('EXHAUSTIVE',dict(tally))
    tally.clear()
    rng=random.Random(166371)
    for _ in range(4500):
        H=rng.randint(3,11);n=rng.randint(2,7)
        k=rng.randint(1,n-1)
        d=tuple(sorted(rng.choices(range(1,H+1),k=n)))
        path=cum(rng.sample(d,k),H)
        l=[rng.choice([0,rng.randint(0,v)])for v in path]
        h=[rng.choice([k,rng.randint(v,k)])for v in path]
        caps=[tuple(min(k,x+d.count(t))for x in range(k+1))for t in range(1,H+1)]
        case(d,H,k,l,h,caps)
    print('SEEDED',dict(tally))
    print('PASS top extension, unordered versus ordered retained masks, and the precedence test')

def numbers(path):
    sums=rows(path/'joint.csv')
    raw=rows(path/'profiles.csv')
    out=[]
    for case in sorted({v['case'] for v in raw}):
        for m in sorted({v['m'] for v in raw if v['case']==case}):
            r=[v for v in raw if v['case']==case and v['m']==m]
            top=max((v for v in sums if v['case']==case),key=lambda z:int(z['s']))
            if len({v['m']for v in raw if v['case']==case})!=1:continue
            # Positive room on every occupied day, thus one event per variable threshold.
            days=[v for j,v in enumerate(r)if j and r[j-1]['D']!=v['D']]
            events=sum(int(v['C'])-int(v['P'])for v in days)
            v=dict(case=case,rank_steps=events,chain_length=events+1,distinct_top=int(top['support']))
            v['excess']=v['distinct_top']-v['chain_length']
            assert v['excess']>=0
            # An upper endpoint isolated by a one-unit scalar hole, together
            # with fixed pre-H count, gives a direct obstruction to returning.
            pre=r[-2]
            v['fixed_penultimate']=int(pre['P']==pre['C'])
            intervals=[tuple(map(int,s.split(':'))) for s in top['runs'].split('|')]
            v['max_minus_one_missing']=int(not any(lo<=int(top['hi'])-1<=hi for lo,hi in intervals))
            v['one_shared']=int(v['fixed_penultimate'] and v['max_minus_one_missing'])
            if case in ('F1.dated.A.base.0.free.oct.hit','F2.dated.A.base.0.free.oct.hit'):
                assert int(pre['day'])<1000 and v['one_shared']==1
            out.append(v)
    dump(path/'extension.csv',out)
if __name__=='__main__':
    trials()
    if len(sys.argv)>1:numbers(Path(sys.argv[1]))
