"""Falsification by constructing the actual sets of completed profiles, not envelopes."""
from collections import defaultdict,Counter
from itertools import combinations,combinations_with_replacement,product
import random
from toy import test

def signature(a,b):
    return tuple(e-i for e,i in zip(a,b))

def connected(a):
    q=list(a)[:1]
    seen=set(q)
    while q:
        v=list(q.pop())
        for i in range(len(v)):
            for k in [-1,1]:
                v[i]+=k
                x=tuple(v)
                if x in a and x not in seen:
                    seen.add(x)
                    q.append(x)
                v[i]-=k
    return len(seen)==len(a)

def verify(family,D,k,out):
    n=max(v[0] for slices in family.values()for vals in slices.values()for v in vals)
    H=len(D)-1
    xs=[i for i in range(1,H+1) if D[i]>D[i-1]]
    a=defaultdict(set)
    b=defaultdict(set)
    for path,sol in family.items():
        right=tuple(min(k,r)for r in path)
        assert right in family
        for s,obs in sol.items():
            assert obs<=family[right][s]
            a[s].update(o[:-1]for o in obs)
            if path[-1]==k:b[s].update(o[:-1]for o in obs)
    assert a==b
    for s,pts in a.items():
        if s<n-k:
            assert connected(pts)
            out['connected']+=1
        else:
            assert s==n-k
            assert all(len(v)==H for v in pts)
            for weights in [(1,)*H,tuple((i*3+1)%5 for i in range(H))]:
                gaps={x:sum(weights[x:y])for x,y in zip(xs,xs[1:])}
                for delta in sorted({0,*gaps.values()}):
                    pair={x:{x}for x in pts}
                    for x,y in combinations(pts,2):
                        if sum(w*abs(u-v)for w,u,v in zip(weights,x,y))<=delta:
                            pair[x].add(y);pair[y].add(x)
                    def part(v):return tuple(v[i]for i,w in gaps.items()if w>delta)
                    unseen=set(pts)
                    while unseen:
                        x=unseen.pop()
                        todo=[x];cc={x}
                        while todo:
                            new=pair[todo.pop()]-cc
                            todo.extend(new);cc.update(new)
                        assert cc=={y for y in pts if part(x)==part(y)}
                        unseen-=cc
                    out['hierarchies']+=1
            if not connected(pts):out['disconnected_at_top']+=1
    # Finer structural assertion for every pair, not just a path to the top.
    fam={tuple(p[t] for t in xs)for p in family if p[-1]==k}
    for v,w in combinations(sorted(fam),2):
        lo=tuple(map(min,v,w))
        assert lo in fam
        for y in (v,w):
            if lo==y:continue
            assert any(lo[:i]+(lo[i]+1,)+lo[i+1:] in fam for i,x in enumerate(lo)if x<y[i])
        out['pairs']+=1

def run():
    out=Counter()
    for n in (1,2,3,4):
        H=4
        for x in combinations_with_replacement(range(1,H+2),n):
            for m in range(1,n+1):
                for l,u in combinations_with_replacement(range(m+1),2):
                    for a,b in combinations_with_replacement(range(1,H+1),2):
                        out.update(test(x,m,H,[(a,b,l,u)],audit=verify))
    print('EXHAUSTIVE',dict(out))
    rng=random.Random(11467)
    out=Counter()
    for _ in range(2750):
        n=rng.randint(2,7);H=rng.randint(2,9)
        x=sorted(rng.choices(range(1,H+2),k=n))
        m=rng.randint(max(n-3,1),n)
        path=rng.sample(x,m)
        y=[sum(z<=t for z in path)for t in range(H+1)]
        lower=[rng.randint(0,q)for q in y];upper=[rng.randint(q,m)for q in y]
        boxes=[]
        for _ in range(rng.randint(0,6)):
            a,b=sorted([rng.randint(0,H)for i in range(2)])
            z=y[rng.randint(a,b)]
            boxes.append((a,b,rng.randint(0,z),rng.randint(z,m)))
        out.update(test(x,m,H,boxes,lower,upper,verify))
    assert out['disconnected_at_top']>0
    print('SEEDED',dict(out))
    print('PASS minimum-end reduction, single-day connectivity and two weighted component hierarchies')
if __name__=='__main__':run()
