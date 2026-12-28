"""Decide whether the monotone selection can also include the top slice.

No enumeration of total areas or of the masks. Inputs are a compressed count
calendar (including H), the fixed minimum endpoint k, unary intervals, and the
nondecreasing incoming ceilings specified in the paper. The returned moves use
one-based ranks and actual dates. A full top order can be replayed directly.
"""
from collections import Counter
from itertools import combinations
from bisect import bisect_right
from pathlib import Path
import sys
from inputs import rows, dump

def decide(times, k, low, high, ceilings):
    count=len(times)
    assert count==len(low)==len(high)==len(ceilings)
    assert times and all(b>a for a,b in zip(times,times[1:]))
    for gate in ceilings:
        assert len(gate)==k+1 and all(gate[i]>=i for i in range(k+1))
        assert all(y>=x for x,y in zip(gate,gate[1:]))
    def run(force=None):
        states=[{0:()}]
        for i,(l,r,f) in enumerate(zip(low,high,ceilings)):
            if force is not None and force[1]==i:
                l=max(l,force[0])
            layer={}
            for x in states[-1]:
                for y in range(max(x,l),min(r,f[x],k)+1):
                    layer.setdefault(y,[]).append(x)
            if not layer:return None
            states.append(layer)
        if k not in states[-1]:return None
        states[-1]={k:states[-1][k]}
        for i in range(count-1,-1,-1):
            prev={x for preds in states[i+1].values()for x in preds}
            states[i]={x:states[i][x]for x in prev}
        return states[1:]
    reachable=run()
    if not reachable:return {'reason':'empty'}
    P=[min(v)for v in reachable]
    C=[max(v)for v in reachable]
    lists=[[] for _ in range(k+1)]
    for i,layer in enumerate(reachable):
        for y,predecessors in layer.items():
            for j in range(min(predecessors)+1,y+1):
                if not lists[j]or lists[j][-1]!=i:lists[j].append(i)
    events=[(h,l,r) for h in range(1,k+1)for l,r in zip(lists[h],lists[h][1:])]
    def unpack(E):
        h,u,v=E
        return h,times[u],times[v]
    def guarded(E):
        h,u,v=unpack(E)
        return v<times[-1] and v-u>1
    def weight(E):
        _,u,v=unpack(E)
        return v-u
    def legal(V):
        return (V[-1]==k and all(low[i]<=y<=high[i] and x<=y<=ceilings[i][x]
                for i,(x,y)in enumerate(zip([0]+list(V),V))))
    assert legal(P) and legal(C)
    m=len(events)
    pred={}
    for E in events:
        pushed=run(E)
        y=[min(v)for v in pushed]
        assert legal(y)
        pred[E]={F for F in events if F!=E and y[F[1]]>=F[0]}
        assert all(F[0]<=E[0]for F in pred[E])
    for i,j in combinations(events,2):
        if weight(i)!=weight(j)and i not in pred[j] and j not in pred[i]:
            return dict(reason='unequal',events=m,pair=[unpack(i),unpack(j)],ordered=False)
    for E in events:
        if not guarded(E):continue
        for i in range(E[2],count-1):
            q=P[i]+1
            if C[i]<q:
                return dict(reason='impossible',events=m,event=unpack(E),date=times[i],ordered=False)
            dates=lists[q]
            idx=bisect_right(dates,i)
            assert 0<idx<len(dates)
            pred[E].add((q,dates[idx-1],dates[idx]))
    # Kahn's topological algorithm, breaking ties by the least current rank.
    used=set()
    trace=[]
    x=P[:]
    while len(used)<m:
        ready=[event for event in events if event not in used and pred[event]<=used]
        if not ready:
            # Produce one directed cycle. The predecessor list is traversed backward.
            v=min(set(events)-used)
            walk=[]
            while v not in walk:
                walk.append(v)
                v=min(pred[v]-used)
            cycle=[v]+list(reversed(walk[walk.index(v):]))
            assert all(a in pred[b] for a,b in zip(cycle,cycle[1:]))
            return dict(reason='cycle',events=m,cycle=[unpack(f)for f in cycle],ordered=False)
        E=min(ready)
        h,u,v=E
        assert x[u:v]==[h-1]*(v-u)
        if guarded(E):
            # Verify the full decrement, including nonlinear transitions.
            test=[val-int(v<=i<count-1)for i,val in enumerate(x)]
            assert legal(test),(times,k,low,high,ceilings,x,E,trace,test)
        x[u:v]=[h]*(v-u)
        assert legal(x)
        used.add(E)
        trace.append(unpack(E))
    assert x==C
    return dict(reason='yes',events=m,order=trace,ordered=not any(guarded(E)for E in events))

def family_test(days,H,k,lo,hi,B,counts):
    # A full daily representation also works. The last column is always H.
    from rank_check import enumerate_masks
    from extension import literal
    sample=enumerate_masks(days,H,k,lo,hi,B)
    calc=decide(list(range(1,H+1)),k,lo,hi,B)
    counts[calc['reason']]+=1
    assert bool(sample)==(calc['reason']!='empty')
    if not sample:return
    assert literal(sample,H,False)==(calc['reason']=='yes')
    assert literal(sample,H,True)==calc['ordered']
    if any(y>x+1 for g in B for x,y in zip(g,g[1:])):
        counts['nonlinear_nonempty']+=1
        counts['nonlinear_weak_only']+=int(calc['reason']=='yes'and not calc['ordered'])

def examples():
    from itertools import permutations
    from rank_check import enumerate_masks
    def histories(days,H,k,initial,cap):
        lo=[0]*H;hi=[k]*H;hi[2]=cap
        B=[list(min(k,i+days.count(t))for i in range(k+1))for t in range(1,H+1)]
        B[4][0]=initial
        paths=enumerate_masks(days,H,k,lo,hi,B)
        return decide(list(range(1,H+1)),k,lo,hi,B),paths
    # Three remaining moves after the prefix 112. Not every permitted order works.
    calc,paths=histories((1,3,3,5,5,7,7,7),7,3,1,2)
    assert calc['reason']=='yes' and not calc['ordered']
    def succeeds(order):
        x=[3,5,7]
        for h in order:
            i=h-1
            if x[i]!=7 and tuple(sorted(x[:i]+x[i+1:]+[7])) not in paths:return False
            x[i]-=2
            assert tuple(x) in paths
        return True
    assert [q for q in permutations([1,2,3]) if not succeeds(q)]==[(3,1,2)]
    print('PASS five successful orders out of six. Only 312 fails after 112.')

def verify():
    import random
    from itertools import combinations_with_replacement,product
    counts=Counter()
    H=4
    for n in range(2,5):
        for d in combinations_with_replacement(range(1,H+1),n):
            for k in range(1,n):
                opts=[]
                for t in range(1,H+1):
                    count=d.count(t)
                    opts.append([row for row in combinations_with_replacement(range(k+1),k+1)
                        if all(i<=x<=i+count for i,x in enumerate(row))])
                for gate in product(*opts):
                    family_test(d,H,k,[0]*H,[k]*H,gate,counts)
    print('EXHAUSTIVE PRIORITY',dict(counts),flush=True)
    counts.clear()
    rng=random.Random(813508)
    for i in range(10000):
        H=rng.randint(3,10)
        n=rng.randint(3,8)
        k=rng.randint(1,n-1)
        pool=range(1,H+1,2)if i%3==0 else range(1,H+1)
        days=tuple(sorted(rng.choices(pool,k=n)))
        sample=rng.sample(days,k)
        lo=[];hi=[];B=[]
        for t in range(1,H+1):
            pre=sum(d<t for d in sample)
            count=sum(d<=t for d in sample)
            lo.append(rng.choice([0,0,rng.randint(0,count)]))
            hi.append(rng.choice([k,k,rng.randint(count,k)]))
            gate=[0]
            c=days.count(t)
            for h in range(k+1):
                a=max(h,gate[-1],count if h>=pre else h)
                b=min(k,h+c)
                gate.append(rng.choice([b,rng.randint(a,b)]))
            B.append(gate[1:])
        family_test(days,H,k,lo,hi,B,counts)
    print('SEEDED PRIORITY',dict(counts),flush=True)
    examples()

def study(tab):
    # Use the public ledger and A hit boxes, fixing the independently
    # verified minimum endpoint on day 1000 for each arm.
    from inputs import calendars,inputs,select,readouts,constraints
    import json
    traces={}
    for group,k in [('F1',36),('F2',24)]:
        f,u=calendars(inputs('--derived'),group)
        assert all(t>1000 for t in u.values())
        times=sorted({t for t in f.values()if t<=1000}|{1000})
        box,_=constraints(list(select(readouts(),group)),38)
        L=[0]*len(times);U=[k]*len(times)
        gates=[[min(k,j+list(f.values()).count(t))for j in range(k+1)] for t in times]
        for lab,l,r,p,q,hit in box:
            if l>1000:continue
            assert r<=1000
            for i,t in enumerate(times):
                if t<=l:U[i]=min(U[i],q)
                if t>=r or (t<=r and (i==len(times)-1 or times[i+1]>r)):L[i]=max(L[i],p)
                if l<t<=r and hit:
                    gates[i]=[min(v,q) if j<p else v for j,v in enumerate(gates[i])]
        result=decide(times,k,L,U,gates)
        assert result['events']==(17 if group=='F1' else 46) and result['reason']=='unequal'
        traces[group]=result
    (tab/'priority.json').write_text(json.dumps(traces,indent=2,sort_keys=True)+'\n')
    print('PASS primary calendars',traces)
if __name__=='__main__':
    verify()
    if len(sys.argv)>1:study(Path(sys.argv[1]))
