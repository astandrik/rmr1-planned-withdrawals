"""Small-instance falsifier using only labelled subsets and explicit completions."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter,defaultdict
import random,json,sys

def test(exits,m,H,boxes=(),lower=None,upper=None,audit=None):
    n=len(exits);D=[sum(v<=t for v in exits)for t in range(H+1)]
    L=lower or [0]*(H+1)
    U=upper or [n]*(H+1)
    edges=[]
    feasible={}
    projections=defaultdict(set)
    for selected in combinations(range(n),m):
        R=tuple(sum(exits[j]<=t for j in selected)for t in range(H+1))
        if any(y<l or y>u for y,l,u in zip(R,L,U)):continue
        if any(not any(l<=R[t]<=u for t in range(a,b+1))for a,b,l,u in boxes):continue
        if R in feasible:continue
        allfin=defaultdict(set)
        fixed=[exits[i]for i in selected]
        removed=[exits[i]for i in range(n)if i not in selected]
        for others in product(*(range(t,H+2)for t in removed)):
            full=fixed+list(others)
            surv=tuple(sum(z>t for z in full)for t in range(H+1))
            allfin[surv[-1]].add(surv)
            projections[surv[-1]].add(sum(surv[:-1]))
        feasible[R]=allfin
    if not feasible:return Counter(rejected=1)
    pmin=tuple(min(v)for v in zip(*feasible))
    pmax=tuple(max(v)for v in zip(*feasible))
    k=pmin[-1]
    prefix=tuple(min(x,k)for x in pmax)
    assert pmin in feasible and pmax in feasible and prefix in feasible
    assert sorted(projections)==list(range(n-D[-1],n-k+1))
    dates=sorted({d for d in exits if d<=H})
    maxgap=max([1]+[b-a for a,b in zip(dates,dates[1:])])
    total=Counter(feasible=1,profiles=len(feasible))
    # At k, moves along a single coordinate in compressed event time.
    reduced={tuple(v[t]for t in dates)for v in feasible if v[-1]==k}
    for v in reduced:
        if v==tuple(prefix[t]for t in dates):continue
        ok=False
        for i,t in enumerate(dates[:-1]):
            w=v[:i]+(v[i]+1,)+v[i+1:]
            if w in reduced:ok=True;break
        assert ok,(exits,m,H,boxes,L,U,v,reduced)
    for s,area in projections.items():
        total['slices']+=1
        lo=tuple(max(n-D[t],s+max(0,k-pmax[t])) for t in range(H))+(s,)
        hi=tuple(n-pmin[t]for t in range(H))+(s,)
        assert lo in feasible[prefix][s] and hi in feasible[pmin][s]
        assert min(area)==sum(lo[:-1]) and max(area)==sum(hi[:-1])
        for yy in feasible.values():
            for y in yy.get(s,()):
                assert all(a<=v<=b for a,v,b in zip(lo,y,hi))
        ordered=sorted(area)
        gap=max([1]+[b-a for a,b in zip(ordered,ordered[1:])])
        assert gap<=maxgap,(exits,m,H,boxes,L,U,s,area,maxgap)
        if s<n-k:
            assert gap==1,(exits,m,H,boxes,L,U,s,area)
            total['nontop']+=1
        total['noninterval']+=int(gap>1)
        total['tight_nonunit']+=int(gap>1 and gap==maxgap)
    if audit:audit(feasible,D,k,total)
    return total

def solve(case):
    # All registries through the horizon plus the next day, one observation.
    n,H=case['n'],case['H']
    out=Counter()
    for ends in combinations_with_replacement(range(1,H+2),n):
        for m in range(1,n+1):
            if n-m>3:continue
            for a,b in combinations_with_replacement(range(1,H+1),2):
                for l,u in combinations_with_replacement(range(m+1),2):
                    out.update(test(ends,m,H,[(a,b,l,u)]))
    return dict(out)



