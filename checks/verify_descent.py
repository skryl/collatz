"""Exact finite cross-checks for plan 005 and the Descent family of Lean files.

Run with python3 checks/verify_descent.py. The small periods and schedules
are exhaustive. The larger ranks use exact arithmetic or selected starts,
as identified below. These finite checks do not establish convergence.
"""

from collections import Counter
from math import comb


def shortcut(v):
    return (3 * v + 1) // 2 if v % 2 else v // 2


def lower(q):
    return 127 * q // 128


def period(q):
    """Positive representatives 1 through 2^q, endpoints and odd counts."""
    for v in range(1, (1 << q) + 1):
        y, s = v, 0
        for _ in range(q):
            s += y & 1
            y = shortcut(y)
        yield y, s


def small_periods():
    bad = {}
    for q in range(16):
        size = 1 << q
        words = set()
        counts = Counter()
        bad[q] = set()
        for v in range(1, size + 1):
            y, mask, odd, b = v, 0, 0, 0
            for i in range(q):
                if y & 1:
                    mask += 1 << i
                    odd += 1
                    b = 3 * b + (1 << i)
                y = shortcut(y)
            words.add(mask)
            counts[odd] += 1
            assert size * y == 3**odd * v + b
            assert b <= size * 3**odd
            # Recover the positive representative by the affine congruence.
            assert v == 1 + (-b * pow(3**odd, -1, size) - 1) % size
            if y > 1 << lower(q):
                assert 1 << lower(q) < 2 * 3**odd
                assert 141**q * 56**odd <= 2 * 100**q * 97**odd
                bad[q].add(v)
        assert len(words) == size
        assert [counts[s] for s in range(q + 1)] == [comb(q, s) for s in range(q + 1)]
        assert len(bad[q]) * 1000**q <= 2 * size * 969**q
    print("Complete parity and affine decoding at ranks 0 through 15.")
    print("Bad starts by rank:", [len(row) for row in bad.values()])
    return bad


def first_nontrivial_period():
    # Rank 23 is the first where the stage estimate excludes any starts.
    assert 2 * 969**22 >= 1000**22 and 2 * 969**23 < 1000**23
    # Evaluate the complete period via 11 and 12 steps. If y-1 has
    # residue u and quotient h modulo 2^12, then T^12(y)=end+3^s*h.
    limit = 1 << lower(23)
    cut = [((limit - end) // 3**s << 12) + u for u, (end, s) in enumerate(period(12))]
    count = 0
    for y, odd in period(11):
        step = 3**odd
        count += sum(z > cut[z & 4095] for z in range(y - 1, y - 1 + (step << 12), step))
    bound = 2 * (1 << 23) * 969**23 // 1000**23
    assert 0 < count <= bound < 1 << 23
    print(f"Complete rank 23, {count} bad starts, bound {bound} of {1 << 23}.")


def near(q, n, t, v, s):
    x, y = 3**s * n, v << t
    return x <= y and ((y - x) << q) <= 4 * (q + 1) * y


def fiber(r, q, t, v, s):
    """All octave starts satisfying Near for this s, even unrealized paths."""
    assert 8 <= q <= r
    size, y, d = 1 << q, v << t, 3**s
    a = ((size - 4 * (q + 1)) * y + size * d - 1) // (size * d)
    b = y // d
    lo = max(a, (1 << (r - 1)) + 1)
    hi = min(b, 1 << r)
    if lo <= hi:
        assert near(q, lo, t, v, s) and near(q, hi, t, v, s)
        # The nearest other counts already miss the entire octave.
        assert 3 * d * (1 << (r - 1)) >= y
        assert s == 0 or 3 * (size - 4 * (q + 1)) * y > size * d * (1 << r)
        assert hi - lo <= 8 * (q + 1) * (1 << (r - q))
        assert hi - lo + 1 <= 16 * (q + 1) * (1 << (r - q))
    return lo, hi


def check_fibers():
    # Include all counts permitted by Near, including s > t.
    nonempty = widest = 0
    for q in range(8, 11):
        for r in (q, q + 1, q + 3):
            for t in range(15):
                for v in range(1, (1 << q) + 1):
                    s, found = 0, False
                    while 3**s * ((1 << (r - 1)) + 1) <= v << t:
                        lo, hi = fiber(r, q, t, v, s)
                        if lo <= hi:
                            assert not found
                            found = True
                            nonempty += 1
                            widest = max(widest, hi - lo + 1)
                        s += 1
    assert nonempty and widest > 1
    # A negative control outside the rank hypothesis, same t and v.
    assert near(6, 57, 2, 25, 0) and near(6, 33, 2, 25, 1)
    print(f"Ranks 8 to 10, t=0..14, r-q in {{0,1,3}}, {nonempty} nonempty fibers, widest {widest}.")
    print("Rank 6 control has two slopes in one octave.")


def schedule(n, target, bad, groups):
    """Return first timeout entry or successful first landing on the target."""
    r = (n - 1).bit_length()
    q, t, s, v = r, 0, 0, n
    if r <= target:
        return target, t, s, v
    while True:
        assert v <= 1 << q and t <= 128 * r
        assert near(q, n, t, v, s)
        lo, hi = fiber(r, q, t, v, s)
        assert lo <= n <= hi
        key = r, q, t, v
        prev, count, first, last = groups.get(key, (s, 0, n, n))
        assert prev == s
        first, last = min(first, n), max(last, n)
        assert last - first <= 8 * (q + 1) * (1 << (r - q))
        groups[key] = s, count + 1, first, last
        if q == target:
            return q, t, s, v
        assert t + 128 * q <= 128 * r
        p = max(target, lower(q))
        y, j, h = v, 0, 0
        while y > 1 << p and j < q:
            h += y & 1
            y = shortcut(y)
            j += 1
            # Transport at every intermediate step with the rescaled error.
            b = y << (t + j)
            gap = b - 3**(s + h) * n
            assert 0 <= (gap << p) <= (2 * (q + 1) + j) * b
        if y > 1 << p:
            assert j == q and y > 1 << lower(q)
            if q in bad:
                assert v in bad[q]
            return q, t, s, v
        assert 2 * (q + 1) + j <= 4 * (p + 1)
        q, t, s, v = p, t + j, s + h, y


def direct_first(n, target, cap, ordinary):
    v, s = n, 0
    for t in range(cap + 1):
        if v <= 1 << target:
            return t, s, v
        s += v & 1
        if ordinary:
            v = 3 * v + 1 if v % 2 else v // 2
        else:
            v = shortcut(v)
    return None


def small_schedules(bad):
    x = 15
    for target in (8, 10, 14, 16):
        groups = {}
        failures = missed = rejected = early = covered = 0
        # A small set with both time-zero and later first landings.
        sites = {1, (1 << target) - 1, 1 << target}
        for n in range(1, (1 << x) + 1):
            q, t, s, v = schedule(n, target, bad, groups)
            hit = direct_first(n, target, 128 * x, False)
            plain = direct_first(n, target, 256 * x, True)
            if hit is None:
                missed += 1
                assert q != target
            else:
                i, odd, site = hit
                assert plain == (i + odd, odd, site)
                assert (i == 0) == (n <= 1 << target)
            if q == target:
                assert hit == (t, s, v)
            else:
                failures += 1
                # A failed stage need not be a missed final deadline.
                assert hit is None or i > t + q
            if hit is None or site in sites:
                rejected += 1
                if n <= 1 << target:
                    assert n in sites
                    early += 1
                elif q != target:
                    assert v in bad[q]
                    covered += 1
                else:
                    assert v in sites
                    covered += 1
        assert early == sum(v <= 1 << x for v in sites)
        assert rejected == early + covered
        biggest = max((row[1] for row in groups.values()), default=0)
        if target == 8:
            assert failures and covered and biggest > 1
        print(f"x={x}, R={target}, stage timeouts {failures}, misses {missed}, rejected {rejected}, "
              f"time-zero rejections {early}, largest observed fiber {biggest}.")


def large_schedules():
    # A forced run of odd steps followed by halvings. The last rank
    # drop can stop strictly above lower(q), with j > 128 at that drop.
    groups = {}
    for r, ones, expected in ((128, 80, 128), (129, 81, 129), (257, 90, 144)):
        modulus = 1 << min(60, r - ones)
        m = (1 << (r - ones)) - pow(-3**ones, -1, modulus)
        n = (m << ones) - 1
        assert 1 << (r - 1) < n <= 1 << r
        q, t, s, v = schedule(n, r - 1, {}, groups)
        assert q == r - 1 and t == expected and s == ones
        assert direct_first(n, q, r, False) == (t, s, v)
        if r > 128:
            assert q > lower(r) and t + 128 * q > 128 * r
    for r in (127, 128, 129, 255, 256, 257, 383, 384, 385, 1024, 4096):
        top = 1 << r
        assert schedule(top, 8, {}, groups) == (8, r - 8, 0, 256)
        assert schedule(top - 1, 8, {}, groups) == (r, 0, 0, top - 1)
    print("Boundary first hits at 128, 129 and 144 steps. Rank schedules sampled to 4096.")


def check_weights():
    # Cleared-denominator comparisons from the parity and rank sums.
    assert 97**2 >= 3 * 56**2
    assert 141**256 <= (1 << 127) * 100**256
    assert (56 + 97) * 100 * 1000 <= 2 * 969 * 56 * 141
    for q in range(4097):
        p = lower(q)
        assert p == q - (q + 127) // 128
        assert q + 128 * p <= 128 * q
        if q >= 8:
            assert 2 * (q + 1) + q <= 4 * (p + 1)
            assert 16 * (q + 1) <= 1 << q
        # Geometric sum from q through infinity, divided by (969/1000)^q.
        assert 1000 * (31 * (q + 1) + 969) <= 31**2 * 33 * (q + 33)
    # Without enumerating the starts, count every available parity word
    # that could be bad under the affine endpoint envelope.
    for q in (23, 63, 127, 128, 129, 255, 256, 257, 511, 512, 1024, 4096):
        s, power = 0, 1
        while 2 * power <= 1 << lower(q):
            s += 1
            power *= 3
        assert 141**(2*q) <= (1 << (lower(q) + 1)) * 100**(2*q)
        assert 141**q * 56**s <= 2 * 100**q * 97**s
        term = comb(q, s)
        tail = term
        for i in range(s, q):
            term = term * (q - i) // (i + 1)
            tail += term
        assert term == 1
        assert tail * 1000**q <= (2 << q) * 969**q < (1 << q) * 1000**q
        if q in (128, 1024, 4096):
            bits = q - (tail - 1).bit_length()
            assert tail << bits <= 1 << q
            print(f"Rank {q}, at least {s} odd inputs for a bad start, "
                  f"binomial upper fraction at most 2^-{bits}.")


def check_deadlines():
    assert 2 * 32 * 33 == 2112
    for x in (1024, 2048, 4096):
        # The missed upper fraction strictly decreases with R.
        def miss(r):
            return 2112 * (128*x + 1) * (r + 33) * 969**r

        r = 0
        while miss(r) >= 1000**r:
            r += 1
        assert 8 <= r <= x and miss(r - 1) >= 1000**(r - 1)
        # Rejection also includes any 2^(R-64) prescribed landing sites.
        target = x // 2 + 384
        assert r < target <= x
        den = 1000**target
        extra = 32 * (128*x + 1) * (target + 1)
        num = (miss(target) << 64) + extra * den
        bits = 0
        while num << (bits + 1) <= den << 64:
            bits += 1
        assert bits > 0 and num << bits <= den << 64
        print(f"x={x}, first missed bound below one at R={r}. "
              f"Rejected fraction at most 2^-{bits} for R={target}, |A|=2^(R-64).")
    # The ordinary-clock corollary uses two nested floor logarithms.
    assert 2 * 969**22 > 1000**22
    assert 2 * 969**23 * 100 <= 97 * 1000**23
    assert 2112 * 257 * 33 * 2 * 50 <= 2_000_000_000
    for j in (0, 1, 10, 127, 128, 1024, 2130, 2131):
        assert (j + 1) * 97**j <= 50 * 99**j
        assert (2_000_000_000 * 99**j < 100**j) == (j >= 2131)
    print("Ordinary exponent 23 passes. The stated upper bound on the fraction first drops below one "
          "at floor(log2(floor(log2 X))) = 2131.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are active.")
    small = small_periods()
    first_nontrivial_period()
    check_fibers()
    small_schedules(small)
    large_schedules()
    check_weights()
    check_deadlines()
