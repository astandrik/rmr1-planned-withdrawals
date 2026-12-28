"""Compute exact precedence constraints for fixed-date singleton hits.

Events are (rank, destination, source), with one-based ranks and day numbers.
The result is an acyclic predecessor graph if a successful word exists and
a diagnostic otherwise. An ungraded instance may admit orders passing every
shift even though they cannot represent every scalar total at the top.
"""
from collections import Counter
from bisect import bisect_right
from itertools import combinations


def build(dates, horizon, k, hits=(), bands=()):
    """Use fixed endpoints through H, no mandatory nonzero increments.

    hits = (first, last, exact_count), using integer inclusive time windows.
    bands = (day, lower_count, upper_count). Dates are positive. A hit spanning
    H may be truncated to H if its target is at most k. This interface treats
    ONLY the pre-horizon problem, after projecting any separate suffix tests.
    """
    dates = tuple(dates)
    if not all(type(x) is int for x in (*dates, horizon, k)):
        raise ValueError("Dates, horizon and rank count must be integers")
    capacity = Counter(dates)
    if not capacity or min(capacity) < 1 or max(capacity) > horizon:
        raise ValueError("Supply positive dates through the horizon")
    if not 0 <= k < sum(capacity.values()):
        raise ValueError("A non-top slice requires at least one omitted record")
    ts = [0, *sorted(set(capacity) | {horizon})]
    cap = [capacity[t] for t in ts]
    d = len(ts) - 1
    lo, hi = [0] * (d+1), [k] * (d+1)
    rules = [[] for _ in ts]
    hits = tuple(hits)

    def slot(t):
        return bisect_right(ts, t) - 1

    for u, v, level in hits:
        if not all(type(x) is int for x in (u, v, level)):
            raise ValueError("Use integer windows and counts")
        if not (0 <= u <= min(v, horizon) and 0 <= level <= k):
            raise ValueError("A projected hit needs a nonempty window and level in 0..k")
        left, right = slot(u), slot(min(v, horizon))
        hi[left] = min(hi[left], level)
        lo[right] = max(lo[right], level)
        for i in range(left + 1, right + 1):
            rules[i].append(level)
    for day, lower, upper in bands:
        if not all(type(x) is int for x in (day, lower, upper)):
            raise ValueError("Use integer bands")
        if not 0 <= day <= horizon:
            raise ValueError(day)
        i = slot(day)
        lo[i] = max(lo[i], lower)
        hi[i] = min(hi[i], upper)
    if lo[0] > 0 or hi[0] < 0:
        return dict(status="no mask")

    def active(force=None):
        # Co-reachability at the fixed endpoint. No enumeration of labels.
        layers = [{0: ()}]
        for i in range(1, d+1):
            next_layer = {}
            lower = lo[i]
            if force is not None and force[1] == ts[i]:
                lower = max(lower, force[0])
            for x in layers[-1]:
                fence = min([hi[i], x + cap[i]] + [l for l in rules[i] if x < l])
                for y in range(max(lower, x), fence+1):
                    next_layer.setdefault(y, []).append(x)
            layers.append(next_layer)
        if k not in layers[d]:
            return None
        for i in range(d, 0, -1):
            keep = {k} if i == d else {x for a in layers[i+1].values() for x in a}
            layers[i] = {y: layers[i][y] for y in keep}
        return layers

    layers = active()
    if layers is None:
        return dict(status="no mask")
    p = list(map(min, layers))
    c = list(map(max, layers))
    times = [[] for _ in range(k+1)]
    for i in range(1, d+1):
        crossed = {h for y, prev in layers[i].items() for h in range(min(prev)+1, y+1)}
        for h in crossed:
            times[h].append(ts[i])
    events = [(h, x, y) for h in range(1, k+1)
              for x, y in zip(times[h], times[h][1:])]
    pred = {}
    for e in events:
        low = list(map(min, active(e)))
        pred[e] = {f for f in events if f != e and low[slot(f[1])] >= f[0]}
    guarded = {e for e in events if e[2] < horizon and e[2]-e[1] > 1}
    graded = separated = True
    for e, f in combinations(events, 2):
        if e in pred[f] or f in pred[e]:
            continue
        if e[2]-e[1] != f[2]-f[1]:
            graded = False
            if (e in guarded and f[2]-f[1] == 1) or (f in guarded and e[2]-e[1] == 1):
                separated = False
    base = dict(times=times, ordinary=pred, guarded=guarded, graded=graded,
                separated=separated, days=ts, P=p, C=c)
    if not separated:
        return dict(**base, status="outside comparability condition")

    def turn(h, i):
        before = bisect_right(times[h], ts[i])
        assert 0 < before < len(times[h])
        return (h, times[h][before-1], times[h][before])

    relaxed = {e: set(deps) for e, deps in pred.items()}
    for e in sorted(guarded):
        for i in range(slot(e[2]), d):
            if c[i] == p[i]:
                return dict(**base, status="impossible slack", witness=(e,ts[i]))
            relaxed[e].add(turn(p[i]+1, i))

    # Only the smallest guarded rank can contribute an extra arrow.
    # Even when no slack order exists, intersection with the slack graph
    # gives the empty language, so no prior success assumption is used.
    arrows = set()
    minimum = min((e[0] for e in guarded), default=None)
    if minimum is not None and minimum+2 <= k:
        h = minimum
        first = times[h][-1]
        i = slot(first)
        relevant = any(level == h and u < first <= v for u, v, level in hits)
        earlier = [e for e in guarded if e[0] == h and e[2] < first]
        if first < horizon and c[i] >= h+2 and relevant and earlier:
            last = min(earlier, key=lambda e: e[2])
            assert p[i] == h
            arrows.add((last, turn(h+2, i)))
    exact = {e: set(deps) for e,deps in relaxed.items()}
    for e,f in arrows:
        exact[f].add(e)
    successors = {e: [] for e in events}
    remaining = {e: len(prior) for e, prior in exact.items()}
    for e, prior in exact.items():
        for f in prior:
            successors[f].append(e)
    ready = {e for e in events if not remaining[e]}
    order = []
    while ready:
        e = min(ready)
        ready.remove(e)
        order.append(e)
        for f in successors[e]:
            remaining[f] -= 1
            if not remaining[f]:
                ready.add(f)
    ok = len(order) == len(events)
    return dict(**base, status="success" if ok else "cycle",
                covers_all_totals=ok and graded, relaxed=relaxed, arrows=arrows,
                exact=exact, order=order if ok else None)

