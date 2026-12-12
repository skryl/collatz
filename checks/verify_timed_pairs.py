"""Cross-check first-entry and two-deadline meeting identities on finite paths."""

from collections import Counter, defaultdict

from verify_intersections import prefix
from verify_phases import ordinary, step


def distinct_path(f, n):
    """Store the minimum index for every vertex, stopping at the first repeat."""
    times = {}
    while n not in times:
        assert len(times) < 5000
        times[n] = len(times)
        n = f(n)
    assert 1 in times
    return times


def verify_first(N):
    """Check both implications at every deadline via the minimal visit times."""
    paths = {
        f: [distinct_path(f, n) for n in range(1, N + 1)] for f in (step, ordinary)
    }
    for B in (2, 4, 8, 16, 32, 64, 128):
        # All these particular low starts reach 1. Reserve three additional
        # steps to handle later returns from the ordinary cycle through 1.
        M = 3 + max(p[1] for runs in paths.values() for p in runs[:B])
        entries = {}
        for f, runs in paths.items():
            entries[f] = []
            for p in runs:
                z = next(v for v in p if v <= B)
                entries[f].append(z)
                assert p[1] <= p[z] + M
        assert entries[step] == entries[ordinary]
        for f, left in paths.items():
            for g, right in paths.items():
                for p, z in zip(left, entries[f], strict=True):
                    for q, w in zip(right, entries[g], strict=True):
                        # For the lower implication use the common vertex 1.
                        assert p[1] <= p[z] + M and q[1] <= q[w] + M
                        if z == w:
                            continue
                        for y in p.keys() & q.keys():
                            assert p[z] <= p[y] + M and q[w] <= q[y] + M


def joined(left, right):
    """Bit-set unions count each intersecting ordered pair only once."""
    index = defaultdict(int)
    for j, path in enumerate(right):
        for z in path:
            index[z] |= 1 << j
    total = 0
    for x in left:
        hits = 0
        for z in x:
            hits |= index[z]
        if len(left) <= 128:
            assert hits == sum(
                1 << j for j, y in enumerate(right) if not x.isdisjoint(y)
            )
        total += hits.bit_count()
    return total


def sample(r, k, l):
    N = 2**r - 1
    t, c = [], []
    terminal = Counter()
    offset = 0
    for n in range(1, N + 1):
        a, b = prefix(step, n, k), prefix(ordinary, n, l)
        t.append(set(a))
        c.append(set(b))
        terminal[a[-1], b[-1]] += 1
        if l > 1:
            assert len({b[-1], b[-2], b[-3]}) == 3
            offset += a[-1] in {b[-1], b[-2], b[-3]}
    tt, tc, cc = joined(t, t), joined(t, c), joined(c, c)
    both = sum(v * v for v in terminal.values())
    assert N <= both <= min(tt, cc) <= N**2
    assert N <= tc <= N**2
    if N <= 128:
        assert tc == joined(c, t)
        a = [prefix(step, i, k)[-1] for i in range(1, N + 1)]
        b = [prefix(ordinary, i, l)[-1] for i in range(1, N + 1)]
        assert both == sum(
            a[i] == a[j] and b[i] == b[j] for i in range(N) for j in range(N)
        )
    print(N, k, l, tt, tc, cc, both, offset)
    return tt, tc, cc


if __name__ == "__main__":
    verify_first(128)
    print("N k l meet_TT meet_TC meet_CC paired last_three")
    for r in (4, 6, 8, 10, 12, 14):
        earlier = sample(r, 3 * r, 4 * r)
        scan = sample(r, 482 * r // 100, 723 * r // 100)
        later = sample(r, 8 * r + 3, 8 * r + 2)
        assert all(p <= q <= s for p, q, s in zip(earlier, scan, later, strict=True))
