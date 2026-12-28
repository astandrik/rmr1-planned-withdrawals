"""Whole-curve feasibility and exact projections. No LP solver."""
from collections import Counter,defaultdict
from itertools import accumulate
from inputs import START,H,LOCK,FINAL,constraints

# j-th exclusion can happen only after at least req[j-1] included exits.
RANKS=(10,)*4+(18,)*4+(26,)*2+(32,)*2

def rule(mode,r):
    if mode=='free': return (0,)*r
    if mode=='first10': return (10,)*r
    if mode in ('ranks','delayed','strict'):
        assert r==12
        return RANKS
    raise ValueError(mode)

def calendar(fixed,flex,observed,deadline=LOCK,horizon=H,compact=True):
    # Independent uncertain dates share a common last day.
    all_d={START-1,START,horizon,FINAL,*fixed.values(),*flex.values()}
    if deadline:all_d.add(deadline)
    for _,a,b,_,_,_ in observed:
        all_d.update((a,b))
    days=sorted(all_d)
    assert days[0]==START-1 and days[-1]==FINAL
    if not flex:return days
    f=len(flex);first=min(flex.values())
    # In any entirely empty open cell at most f distinct dates can be
    # occupied. Preserve distinct positions and ties by packing to the left.
    # For the full integer area support use all pre-horizon days.
    for x,y in zip(days,days[1:]):
        if x>=first:
            all_d.update(range(x+1,y if x<horizon and not compact else min(y,x+f+1)))
    return sorted(all_d)

def chart_rules(days,obs,m):
    index={d:i for i,d in enumerate(days)}
    lo=[0]*len(days);hi=[m]*len(days)
    gates=[{}for _ in days]
    for lab,a,b,l,u,exact in obs:
        ia=index[a];ib=index[b]
        hi[ia]=min(hi[ia],u);lo[ib]=max(lo[ib],l)
        if exact:
            for i in range(ia+1,ib+1):
                gates[i][l]=min(u,gates[i].get(l,m))
    return lo,hi,gates

class Graph:
    """Vertex coordinates (number of original exits, retained exits)."""
    def __init__(self,fixed,flex,r,obs,mode='free',deadline=LOCK,compact=True,horizon=H):
        assert not set(fixed)&set(flex)
        self.fixed=fixed;self.flex=flex;self.r=r;self.obs=obs;self.mode=mode
        self.n=n=len(fixed)+len(flex);self.m=m=n-r
        self.deadline=deadline;self.horizon=horizon
        self.days=days=calendar(fixed,flex,obs,deadline,horizon,compact)
        self.mid=days.index(horizon)
        lo,hi,gates=chart_rules(days,obs,m)
        self.bands=(lo,hi,gates)
        forced=Counter(fixed.values());release=Counter(flex.values())
        self.fixes=list(accumulate(forced[d]for d in days))
        self.ready=list(accumulate(release[d]for d in days))
        self.nodes=[{(0,0):()}]
        self.why=None
        req=rule(mode,r)
        assert list(req)==sorted(req)
        aq=[sum(D>=p+j for j,p in enumerate(req,1))for D in range(n+1)]
        self.quota=aq
        for h,t in enumerate(days[1:],1):
            end_forced=self.fixes[h]
            growth=forced[t]
            end_low=min(self.fixes[h]+self.ready[h],n) if t==FINAL else end_forced
            end_high=end_forced+self.ready[h]
            node=defaultdict(list)
            cut=r if deadline is not None and t>=deadline else 0
            fence=gates[h]
            for (x,z) in self.nodes[-1]:
                limit=min([hi[h]]+[v for u,v in fence.items()if z<u])
                for d in range(max(x+growth,end_low),end_high+1):
                    cap=aq[d]
                    left=max(z,lo[h],d-cap)
                    right=min(z+d-x,limit,d-(max(cut,cap)if mode=='ranks'else cut))
                    for y in range(left,right+1):
                        # With a full-day lag the last new withdrawal must
                        # already be eligible before any exit in this bucket.
                        if mode=='strict'and d-y>x-z and req[d-y-1]>z:continue
                        node[d,y].append((x,z))
            if not node:
                self.why=t;self.nodes=[];break
            self.nodes.append(dict(node))
        if self.nodes:
            assert (n,m)in self.nodes[-1] and len(self.nodes[-1])==1
            for j in range(len(days)-2,-1,-1):
                active={i for vals in self.nodes[j+1].values()for i in vals}
                self.nodes[j]={key:p for key,p in self.nodes[j].items() if key in active}
            assert self.nodes[0]=={(0,0):()}
    def endpoints(self):
        return sorted(self.nodes[self.mid])if self.nodes else []
    def chain(self,prefix):
        """Extend a stored feasible prefix by one common suffix."""
        chain=list(prefix)
        while len(chain)<len(self.days):
            chain.append(next(d for d,p in self.nodes[len(chain)].items() if chain[-1] in p))
        assert len(chain)==len(self.days)
        return chain
    def records(self,chain):
        """Lift the path to labelled whole rows, resolving ties within a day."""
        grouped=defaultdict(list)
        for k,t in self.fixed.items():grouped[t].append(k)
        queue=iter(sorted(self.flex,key=lambda i:(self.flex[i],i)))
        dates={}
        removed=set()
        for h in range(1,len(chain)):
            t=self.days[h]
            d,v=chain[h];x,z=chain[h-1]
            candidates=sorted(grouped[t])
            while len(candidates)<d-x:
                i=next(queue)
                assert self.flex[i]<=t
                candidates.append(i)
            assert len(candidates)==d-x
            for i in candidates:dates[i]=t
            removed.update(candidates[v-z:])
        assert len(dates)==self.n and len(removed)==self.r
        return dates,removed

def fit(fixed,flex,r,boxes,mode='free',deadline=LOCK,hit=True,compact=True,horizon=H):
    obs,why=constraints(boxes,len(fixed)+len(flex)-r,hit)
    if obs is None:return None,('grid',why)
    g=Graph(fixed,flex,r,obs,mode,deadline,compact,horizon)
    return (g,None) if g.nodes else (None,('calendar',g.why))

def span(days,i,h):
    return max(0,min(days[i+1],h)-max(START,days[i]))

def fixed_profiles(g):
    """Evaluate the two-path formula. Requires a fixed prefix, any suffix."""
    n=g.n;h=g.mid
    assert g.ready[h]==0
    tx=g.days[:h+1];D=g.fixes[:h+1]
    vecs=[[v for _,v in d]for d in g.nodes[:h+1]]
    P=[min(v)for v in vecs];Q=[max(v)for v in vecs]
    k=P[-1];C=[min(k,v)for v in Q]
    for raw in [P,Q,C]:
        path=list(zip(D,raw))
        for i in range(1,len(tx)): assert path[i-1]in g.nodes[i][path[i]]
    bounds={}
    for s in range(n-D[-1],n-k+1):
        low=sum(span(tx,i,g.horizon)*max(n-D[i],s+max(0,k-Q[i])) for i in range(h))
        high=sum(span(tx,i,g.horizon)*(n-P[i])for i in range(h))
        bounds[s]=(low,high)
    return dict(dates=tx,D=D,P=P,Q=Q,C=C,bounds=bounds)

def bellman(g):
    """Sharp bounds with a free prefix calendar. Return values and attaining calendars."""
    if g.flex and min(g.flex.values())<g.horizon:
        assert set(range(min(g.flex.values()),g.horizon+1))<=set(g.days)
    h=g.mid;H0=g.horizon;n=g.n
    cache={}
    def choose(extra):
        # For a fixed terminal state (d,k) extra is the total number of
        # withdrawals still off the plot but not crossing the horizon n-s-k.
        if extra in cache:return cache[extra]
        layer={(0,0):0}
        back=[]
        for i in range(1,h+1):
            s=span(g.days,i-1,H0)
            costs={p:v+s*(n-(p[1]if extra is None else min(p[0],p[1]+extra))) for p,v in layer.items()}
            rule=max if extra is None else min
            best={p:rule(pr,key=costs.__getitem__)for p,pr in g.nodes[i].items()}
            layer={p:costs[k]for p,k in best.items()}
            back.append(best)
        cache[extra]=(layer,back)
        return cache[extra]
    def recover(x):
        score,p,e=x
        path=[p]
        for b in reversed(choose(e)[1]):path.append(b[path[-1]])
        return score,g.chain(path[::-1])
    best={}
    for end in g.endpoints():
        d,k=end
        for s in range(n-d,n-k+1):
            e=n-s-k
            a,b=choose(e)[0][end],choose(None)[0][end]
            cur=best.setdefault(s,[None,None])
            if not cur[0] or a<cur[0][0]:cur[0]=(a,end,e)
            if not cur[1] or b>cur[1][0]:cur[1]=(b,end,None)
    return {s:tuple(map(recover,y))for s,y in sorted(best.items())}

def spectrum(g):
    """Independent exact support, as a bit set. Graph must cover every
    possible pre-horizon date if its flexible exits may occur before H."""
    H0=g.horizon
    if g.flex and min(g.flex.values())<H0:
        assert set(range(min(g.flex.values()),H0+1))<=set(g.days)
    layer={(0,0):{0:1}}
    def interval(bits,length):
        # OR of every shift by 0 to length, inclusive, in logarithmically many steps.
        done=0
        while done<length:
            q=min(done+1,length-done)
            bits|=bits<<q
            done+=q
        return bits
    for i,t in enumerate(g.days[1:g.mid+1],1):
        nxt={}
        for (d,k),prev in g.nodes[i].items():
            union=defaultdict(int)
            for x,z in prev:
                out=d-x-(k-z)
                for marked,bits in layer[x,z].items():
                    if d==x:
                        union[marked]|=bits
                        continue
                    for a in range(out+1):
                        dist=max(0,t-START)
                        value=(d-x)*dist+a*(H0-t)
                        union[marked+a]|=interval(bits,(out-a)*(H0-t))<<value
            nxt[d,k]=dict(union)
        layer=nxt
    ret=defaultdict(int)
    for (d,k),vals in layer.items():
        for marked,bits in vals.items():ret[g.n-d+marked]|=bits<<((g.n-d)*(H0-START))
    return dict(sorted(ret.items()))

def ranges(bits):
    local=[];j=0
    while bits:
        s=(bits&-bits).bit_length()-1
        bits>>=s;j+=s
        r=(bits^(bits+1)).bit_length()-1
        local.append((j,j+r-1))
        bits>>=r;j+=r
    return local
