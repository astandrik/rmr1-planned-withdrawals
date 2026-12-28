"""Independent finite oracle for prefix reachability and successful orders.

No use of the manuscript implementation. Calendar positions are columns,
represented from zero; interval lengths are real day differences. Each
occupied date has capacity k. Any smaller directional upper increment can
already be imposed in its ceiling. The output is stratified by distinct
feasible path families rather than repeated syntactic inputs.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from bisect import bisect_right


def families(d, k):
    """Compile all bounded daily languages using independent truth tables.
    Mark a family strict if it has at least one positive-room presentation.
    It may simultaneously have a different presentation with flat steps.
    """
    paths = tuple(combinations_with_replacement(range(d), k))
    universe = (1 << len(paths)) - 1
    gates = [u for u in combinations_with_replacement(range(k+1), k+1)
             if all(v >= j for j,v in enumerate(u))]
    strict = {g for g in gates if all(g[x] > x for x in range(k))}
    select = {universe}
    positive = select.copy()
    for i in range(d):
        counts = [bisect_right(p,i) for p in paths]
        old = [bisect_right(p,i-1) for p in paths]
        bands = {sum(1<<j for j,q in enumerate(counts) if lo <= q <= hi)
                 for lo,hi in combinations_with_replacement(range(k+1),2)}
        def transitions(allowed):
            step = {sum(1<<j for j,(x,y) in enumerate(zip(old,counts)) if y<=b[x])
                    for b in allowed}
            return {s&t for s in step for t in bands if s&t}
        general = transitions(gates)
        special = transitions(strict)
        select = {a&b for a in select for b in general if a&b}
        positive = {a&b for a in positive for b in special if a&b}
    assert positive <= select
    for bits in sorted(select):
        yield tuple(p for j,p in enumerate(paths) if (bits>>j)&1), bits in positive

def size():
    for d,k in [(2,1),(3,2),(4,2),(4,3),(5,2),(5,3)]:
        vals=Counter(flag for _,flag in families(d,k))
        print(d,k,sum(vals.values()),vals[True],flush=True)

def poset(paths, k, d):
    """Covers by deleting intermediate comparable states. No rank-list solver."""
    paths = tuple(sorted(paths, reverse=True))
    n = len(paths)
    up = [sum(1 << j for j in range(i+1, n)
              if all(y <= x for x,y in zip(p, paths[j])))
          for i,p in enumerate(paths)]
    assert up[0] == (1 << n)-2
    steps = []
    for i,p in enumerate(paths):
        maximal = up[i]
        remaining = up[i]
        while maximal:
            bit = maximal & -maximal
            maximal -= bit
            j = bit.bit_length()-1
            remaining &= ~up[j]
        adjacent = []
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            j = bit.bit_length()-1
            q = paths[j]
            rank, = [z for z in range(k) if p[z]!=q[z]]
            adjacent.append((rank, j, q[rank], p[rank]))
        steps.append(tuple(sorted(adjacent)))
    assert all(steps[i] for i in range(n-1))
    steps = tuple(steps)
    columns = tuple(tuple(bisect_right(x,i) for i in range(d)) for x in paths)
    return paths, tuple(up), steps, columns

def reach(edges):
    n = len(edges)
    out = [0]*n
    for i in reversed(range(n)):
        r = 1 << i
        for _,j in edges[i]:
            r |= out[j]
        out[i] = r
    return out

def oracle(form, times, strict, stats, full_words=False):
    paths, up, steps, col = form
    k = len(paths[0])
    H = times[-1]
    n = len(paths)
    finish = n-1
    # All completions with one extra finish by H. Use sorted actual finish
    # dates (include an H for each early omission that finishes at H).
    # There are k original records at EVERY date, so a first spare is
    # available at column 0 unless all k retained records are at column 0.
    actual = [tuple(times[v] for v in p) for p in paths]
    completed = {tuple(sorted(x+(a,))) for x in actual
                 for a in range(times[int(x[-1]==times[0])], H+1)}
    assert len(times)>=2
    exact, relaxed = [],[]
    grade = True
    separated = True
    for i,covers in enumerate(steps):
        good, loose = [],[]
        lengths = set()
        guards = []
        for r,j,a,b in covers:
            span = times[b]-times[a]
            lengths.add(span)
            if span>1 and times[b]<H:
                guards.append(r)
            valid = all(actual[i][:r]+(t,)+actual[i][r+1:]+(H,) in completed
                        for t in range(times[a]+1, times[b]))
            weak = (span==1 or times[b]==H or
                    all(col[i][l] > col[0][l] for l in range(b,len(times)-1)))
            if valid:
                assert weak
                good.append((r,j))
            if weak:
                loose.append((r,j))
        if len(lengths)>1:
            grade=False
        if guards and 1 in lengths:
            separated=False
        exact.append(tuple(good))
        relaxed.append(tuple(loose))
    # Independent check of grading from all scalar images versus longest chain.
    depth=[0]*n
    for j in range(n-2,-1,-1):
        values={1+depth[b] for _,b,_,_ in steps[j]}
        assert len(values)==1
        depth[j]=values.pop()
    assert grade==(len(set(map(sum,actual)))==depth[0]+1)
    stats['cases']+=1
    stats['grade']+=int(grade)
    stats['strict']+=int(strict)
    if not separated:return
    stats['tested']+=1
    stats['weaker']+=int(not grade)
    stats['guard_failure']+=int(any(len(u)>len(v) for u,v in zip(relaxed,exact)))
    exact_reach=reach(exact)
    weak_reach=reach(relaxed)
    assert exact_reach[0]==weak_reach[0]
    assert grade<=separated
    stats['valid_targets']+=exact_reach[0].bit_count()
    stats['ordinary_targets']+=n
    stats['complete']+=int(bool(exact_reach[0]>>finish))
    stats['dead_start']+=int(not(exact_reach[0]>>finish))
    for t in range(n):
        bit=1<<t
        legal=1<<t
        coarse=1<<t
        for i in range(t-1,-1,-1):
            if not up[i]&bit:continue
            stats['intervals']+=1
            # Least rank with a step still within the order interval.
            for _,j in exact[i]:
                if bit & (up[j] | (1<<j)):
                    if legal & (1<<j):legal |= 1<<i
                    break
            for _,j in relaxed[i]:
                if bit & (up[j] | (1<<j)):
                    if j in [u for r,u in exact[i]] and coarse & (1<<j):
                        coarse |= 1<<i
                    break
            assert bool(legal & (1<<i))==bool(exact_reach[i]&bit)
            stats['feasible_intervals']+=int(bool(legal & (1<<i)))
        assert bool(coarse&1)==bool(exact_reach[0]&bit)
    if exact_reach[0]>>finish:
        bad=any((exact_reach[0]>>j)&1 and not(exact_reach[j]>>finish)for j in range(1,n-1))
        stats['dead_prefix']+=bad
        stats['dead_prefix_strict']+=int(strict and bad)
        if grade:stats['dead_prefix_graded']+=bad
    if not full_words:return
    # Check all successful orders in all intervals, including interior starts.
    # Success here has a precise meaning: every jumped integer subtotal has
    # a common witness in the first positive slice between those two endpoints.
    def check_words(start,t):
        if start==t:return
        paths_to={}
        def visit(i,path,states):
            if i==t:
                paths_to[path]=states
                return
            for rank,j in exact[i]:
                if exact_reach[j]&(1<<t):
                    visit(j,path+(rank,),states+(j,))
        visit(start,(),(start,))
        if len(paths_to)<2:return
        stats['nontrivial_word_graphs']+=1
        canonical=min(paths_to)
        for w,states in paths_to.items():
            stats['words']+=1
            drops=[]
            for i,x in enumerate(w):
                first,y=next((a,b)for a,b in exact[states[i]]if b==t or up[b]&(1<<t))
                if x!=first:
                    drops.append(i)
                    target=w.index(first,i+1)
                    assert min(w[i:target])>first
                    ins=w[:i]+(first,)+w[i:target]+w[target+1:]
                    assert ins in paths_to
                    stats['insertions']+=1
            assert (not drops)==(w==canonical)
            if not strict or not drops:continue
            i=drops[-1]
            assert w[i]>w[i+1]
            swapped=w[:i]+(w[i+1],w[i])+w[i+2:]
            assert swapped in paths_to
            stats['adjacent']+=1
            prior=next(a for a,b in exact[states[i]] if b==t or up[b]&(1<<t))
            stats['newly_blocked']+=int(w[i+1]!=prior)
    for u in range(n):
        for v in range(u+1,n):
            if exact_reach[u]&(1<<v):check_words(u,v)

def grid(d,k,lengths,word_limit):
    counts=Counter()
    for paths,positive in families(d,k):
        form=poset(paths,k,d)
        counts['families']+=1
        for gaps in product(lengths, repeat=d-1):
            times=[1]
            for gap in gaps:
                times.append(times[-1]+gap)
            oracle(form,times,positive,counts,full_words=d*k<=word_limit)
    return dict(counts)

def solve(case):
    return grid(case['d'],case['k'],case['lengths'],case['words'])

def main():
    stats=Counter()
    for d,k,tiers in [(2,1,3),(3,1,3),(3,2,3),(3,3,3),(4,1,3),
                      (4,2,3),(4,3,3),(5,1,3),(5,2,3)]:
        part=grid(d,k,range(1,tiers+1),12)
        stats.update(part)
        print('D,k',d,k,'families',part['families'],'instances',part['cases'],flush=True)
    print('ORACLE',dict(sorted(stats.items())),flush=True)
    assert stats['dead_prefix_strict']>0 and stats['weaker']>0
    print('PASS actual interpolation, down-sets, greedy checks and swap/insertion orders')

if __name__=='__main__':
    main()
