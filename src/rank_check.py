"""Direct test of the rank lemmas and the simultaneous monotone section.
The test includes flat ceilings that the one-coordinate lemma cannot handle."""
from itertools import product,combinations,combinations_with_replacement
from collections import defaultdict,Counter
import random

def cum(x,h):return tuple(sum(a<=t for a in x) for t in range(1,h+1))
def enumerate_masks(days,H,k,low,high,gate):
    choices={}
    for sel in combinations(range(len(days)),k):
        x=tuple(days[i]for i in sel)
        if x in choices:continue
        p=cum(x,H)
        if all(l<=y<=u and y<=f[a] for l,y,u,f,a in zip(low,p,high,gate,(0,)+p)):
            choices[x]=tuple(days[i]for i in range(len(days))if i not in sel)
    return choices
def status(key,h):
    return tuple(sum(t<=i for t in key)for i in range(1,h))

def components(points,w):
    dist=[]
    for a,b in combinations(points,2):
        value=sum(c*abs(x-y) for c,x,y in zip(w,a,b))
        dist.append((value,a,b))
    return dist

def run_case(days,H,k,low,high,B,z):
    masks=enumerate_masks(days,H,k,low,high,B)
    if not masks:
        z['empty']+=1;return
    z['feasible']+=1
    b=len(days)-k
    ranks=[sorted({a[i]for a in masks})for i in range(k)]
    P=tuple(max(r)for r in ranks);C=tuple(min(r)for r in ranks)
    assert P in masks and C in masks
    profiles={x:status(x,H)for x in masks}
    # Check the exchange for every pair, not just a maximal chain.
    for p,q in product(masks,repeat=2):
        if p==q or any(i<j for i,j in zip(p,q)):continue
        i=next(h for h in range(k)if p[h]!=q[h])
        for a in ranks[i]:
            if q[i]<=a<p[i]:assert p[:i]+(a,)+p[i+1:] in masks
        z['comparable']+=1
    for weights in [(1,)*(H-1),tuple((3*j+2)%5 for j in range(H-1))]:
        def value(x):return sum(weights[:x-1])
        steps=[value(y)-value(x)for t in ranks for x,y in zip(t,t[1:])]
        vals=sorted({sum(map(value,path))for path in masks})
        true=[y-x for x,y in zip(vals,vals[1:])]
        # Each intervening scalar spacing on a maximal chain is split, not merged.
        for lam in {0,*steps,*true}:
            assert sum(max(0,x-lam)for x in true)<=sum(max(0,y-lam)for y in steps)
        proj={profile:seq for seq,profile in profiles.items()}
        pairs=components(proj,weights)
        for delta in {0,1,*steps,*[r[0]for r in pairs]}:
            def bucket(p):
                return tuple(sum(j<=a and value(j)-value(i)>delta for i,j in zip(ts,ts[1:]))
                             for a,ts in zip(proj[p],ranks))
            graph={v:{v}for v in proj}
            for length,u,v in pairs:
                if length<=delta:
                    graph[u].add(v);graph[v].add(u)
            left=set(graph)
            while left:
                v=left.pop();part={v};q=[v]
                while q:
                    adj=graph[q.pop()]-part
                    q.extend(adj);part.update(adj)
                assert part=={u for u in graph if bucket(u)==bucket(v)}
                left-=part
            z['component_tests']+=1
    if not b:return
    # Entire completion sets, independently labelled omitted days.
    support=defaultdict(set);witness=defaultdict(set)
    for retained,omitted in masks.items():
        for y in product(*(range(a,H+2)for a in omitted)):
            e=sum(x<=H for x in y)
            p=status(retained+y,H)
            support[e].add(p)
            witness[retained,e].add(p)
    for e in range(1,b+1):
        assert support[e-1]<=support[e]
        z['nested']+=1
        # Actual components, computed by unit edits.
        from test_connect import connected
        assert connected(support[e])
    chain=[];ends={}
    def add(path,extra):
        p=status(path+tuple(extra),H)
        if chain and p==chain[-1][0]:
            chain[-1]=(p,path);return
        if chain:
            prior=chain[-1][0]
            dif=[x-u for x,u in zip(p,prior)]
            assert sum(dif)==1 and min(dif)>=0
        chain.append((p,path))
    path=P;moving=H;add(path,[moving])
    while path!=C:
        candidates=[]
        for i,y in enumerate(path):
            pos=ranks[i].index(y)
            if pos==0:continue
            a=ranks[i][pos-1]
            new=path[:i]+(a,)+path[i+1:]
            if new in masks:candidates.append((a,y,i,new))
        assert candidates
        a,y,i,new=max(candidates)
        assert a<=moving and a in masks[path]
        for day in range(moving-1,a-1,-1):add(path,[day])
        path=new;moving=y;add(path,[moving])
    early=masks[C]
    for e in range(1,b+1):
        start=moving if e==1 else H
        assert start>=early[e-1]
        for day in range(start-1,early[e-1]-1,-1):
            add(C,early[:e-1]+(day,))
        ends[e]=len(chain)
    for e in range(1,b+1):
        subset=chain[:ends[e]]
        for p,r in subset:
            assert p in witness[r,e],(days,H,k,e,p,r)
        assert subset[0][0]==tuple(map(min,zip(*support[e])))
        assert subset[-1][0]==tuple(map(max,zip(*support[e])))
        assert set(map(sum,support[e]))=={sum(p)for p,_ in subset}
        z['section_nodes']+=len(subset)
        z['sections']+=1

def run():
    # First find the failure of single-coordinate moves in the abstract case.
    d=(1,2,3)
    A=enumerate_masks(d,3,1,[0]*3,[1]*3,[(1,1),(0,1),(1,1)])
    assert sorted(sum(p)+6 for p in A)==[7,9]
    assert set(A)=={(1,),(3,)}
    print('Counterexample 1,2,3 verified')
    z=Counter()
    H=4
    for n in range(1,5):
        for days in combinations_with_replacement(range(1,H+1),n):
            cap=[days.count(j) for j in range(1,H+1)]
            for k in range(1,n+1):
                options=[]
                for c in cap:
                    options.append([seq for seq in combinations_with_replacement(range(k+1),k+1)
                                    if all(j<=v<=j+c for j,v in enumerate(seq))])
                for gate in product(*options):run_case(days,H,k,[0]*H,[k]*H,gate,z)
    print('EXHAUSTIVE',dict(z),flush=True)
    rng=random.Random(258170);z=Counter()
    for _ in range(3000):
        H=rng.randint(2,7);n=rng.randint(2,6)
        days=tuple(sorted(rng.choices(range(1,H+1),k=n)))
        k=rng.randint(max(1,n-3),n-1)
        path=cum(rng.sample(days,k),H)
        lower=[rng.randint(0,u)for u in path];upper=[rng.randint(u,k)for u in path]
        gate=[]
        for t in range(1,H+1):
            c=days.count(t);f=[]
            for j in range(k+1):
                lo=max([j]+f[-1:])
                if j>=(0 if t==1 else path[t-2]):lo=max(lo,path[t-1])
                f.append(rng.randint(lo,min(k,j+c)))
            gate.append(f)
        run_case(days,H,k,lower,upper,gate,z)
    print('SEEDED',dict(z))
    print('PASS rank steps, partitions, scalar spacing bounds and a common nested chain')
if __name__=='__main__':run()
