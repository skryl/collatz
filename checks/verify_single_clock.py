"""Compare two clocks on one input and exact list prediction on finite samples."""

from collections import Counter, defaultdict

from verify_intersections import prefix
from verify_phases import ordinary, step


def sample(r):
    """Count actual matches and repeat events, with time zero included."""
    N = 2**r - 1
    k, l, u = 8 * r + 3, 8 * r, 5 * r
    accept = visible = no_repeat = small = 0
    counts = defaultdict(Counter)
    for n in range(1, N + 1):
        t = prefix(step, n, 2 * k)
        c = prefix(ordinary, n, 2 * k)
        q = sum(v % 2 for v in t[:k])
        assert t[k] == c[k + q]
        assert len(set(c[l : l + 3])) == 3
        matched = t[k] in c[l : l + 3]
        repeated = len(set(t)) < len(t)
        assert not matched or repeated
        accept += matched
        visible += repeated and not matched
        no_repeat += not repeated
        a = sum(v % 2 for v in t[:u])
        y = t[u]
        counts[y][a] += 1
        scaled = (1 << u) * y
        assert 3**a * n <= scaled
        correct = scaled < 3 ** (a + 139) * n
        small += correct
        if not correct:
            assert t[: u + 1].count(y) > 1
        for p in (1, 4):
            if N < 3**p * n and scaled < 3 ** (a + 139) * N:
                d = 0
                w = scaled // N
                while w >= 3:
                    w //= 3
                    d += 1
                assert max(0, d + 1 - 139) <= a <= d + p
    assert N == accept + visible + no_repeat
    best_one = sum(max(c.values()) for c in counts.values())
    best_two = sum(sum(v for _, v in c.most_common(2)) for c in counts.values())
    assert 0 < best_one <= best_two <= min(2 * best_one, N)
    print(r, N, accept, visible, no_repeat, best_one, best_two, small)


if __name__ == "__main__":
    print("bits N accepted repeated_miss no_repeat best_one best_two small_correction")
    for bits in (3, 5, 7, 9, 11, 13, 15):
        sample(bits)
