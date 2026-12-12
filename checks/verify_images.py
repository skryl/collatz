"""Independent arithmetic checks for compressed and translated shortcut images."""

from collections import Counter
from math import comb, isqrt


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def walk(x, t):
    count = 0
    for _ in range(t):
        count += x & 1
        x = step(x)
    return x, count


def suffix(labels, t):
    for _ in range(t):
        labels = {(step(x), q + (x & 1)) for x, q in labels}
    return labels


def joint(k, s, b):
    # Construct by lifting low bits and compare with direct forward iteration.
    size = 1 << k
    splits = Counter()
    lifted = set()
    bins = {}
    for u in range(size):
        base, q = walk(u, k)
        splits[q] += 1
        z = (s - u + size - 1) // size
        x = u + z * size
        assert s <= x < s + size
        y = base + z * (3**q)
        assert (y, q) == walk(x, k)
        width = 2 * (3**q)
        i = (width - 1).bit_length()
        assert bins.setdefault(i, q) == q
        left = (s * 3**q + size - 1) // size
        assert left <= y < left + (1 << i)
        lifted.add((y, q))
    assert all(splits[q] == comb(k, q) for q in range(k + 1))
    end = suffix(lifted, (b - 1) * k)
    if k <= 10:
        assert end == {walk(x, b * k) for x in range(s, s + size)}
    # The proved lower estimate 2^H >= 8/(3 sqrt 2) suffices on these examples.
    assert len(end) ** 2 * 18**k <= 64**2 * 64**k
    return len(lifted), len(end), len({x for x, _ in end})


def budget(k):
    t = (k + 2) * (k + 2).bit_length()
    image = {walk(x, t)[0] for x in range(1, 2 ** (k + 2) + 1)}
    resource = len(image) + t * isqrt(2 ** (k + 1))
    assert resource**2 * 18**k <= 192**2 * 64**k
    return t, len(image), resource


def check_rounds():
    # Exact comparison with a weaker rational base over a finite range.
    for k in range(60):
        for R in range(k + 1):
            heavy = sum(comb(k, q) for q in range(k + 1) if 2 * 3**q > 2**R)
            assert heavy**2 * 18**k <= 4 * 64**k * 2 ** (k - R)
    total = 0
    for k in range(4097):
        b = (k + 7).bit_length() - 3
        assert k + 8 <= 8 * 2**b and (b == 0 or k + 8 > 8 * 2 ** (b - 1))
        r, g = k, 0
        for j in range(b):
            if r < g + 8:
                break
            r, g = r - (g + 8), 2 * g + 8
            assert r + g == k and r + g + 8 <= 2 ** (b - j - 1) * (g + 8)
            # Slack covers all light labels using only H >= 9/10.
            assert 9 * (g // 2 + 4) - 5 * (g // 2 + 4) >= 30
            total += 1
        else:
            assert not r
    print("heavy binomial sums", 60 * 61 // 2, "round transitions", total)


def survives(u):
    """Keep a seed if its first bit_length(u) iterates all stay at least u."""
    x = u
    for _ in range(u.bit_length()):
        x = step(x)
        if x < u:
            return False
    return True


def sparse_seeds(X):
    # A surviving start has 2^i <= 3^(Q_i+1) at each precision i <= bits(u).
    residues = [0]
    seeds = []
    for i in range(1, X.bit_length() + 1):
        high = 1 << (i - 1)
        residues = [
            u
            for r in residues
            for u in (r, r + high)
            if 3 ** (walk(u, i)[1] + 1) >= 2 * high
        ]
        seeds.extend(
            sorted(u for u in residues if high <= u <= X and u > 1 and survives(u))
        )
    return seeds


def explore(seeds, ceiling):
    known = set()
    high = 1
    for u in seeds:
        x = u
        chain = set()
        while x >= u and x not in known:
            if x > ceiling:
                return ("exit", u, x, len(known) + len(chain))
            if x in chain:
                return ("repeat", u, x, len(known) + len(chain))
            high = max(high, x)
            chain.add(x)
            x = step(x)
        known.update(chain)
    return ("cleared", len(seeds), high, len(known))


def explore_check():
    for X in (1000, 2**14, 2**18):
        seeds = sparse_seeds(X)
        assert seeds == [x for x in range(2, X + 1) if survives(x)]
        unresolved = explore(seeds, X)
        assert unresolved[0] == "exit"
        cleared = explore(seeds, 2**40)
        assert cleared[0] == "cleared"
        print("exploration", X, "ceiling X", *unresolved, "ceiling 2^40", *cleared)


def main():
    check_rounds()
    explore_check()
    print("k b start first_joint last_joint last_endpoints")
    trials = 0
    for k in range(15):
        b = max(1, (k + 7).bit_length() - 3)
        for s in (0, 1, 3**k + 11, 2**83 + 5281, 2**137 - 889):
            data = joint(k, s, b)
            trials += 2**k
            if k in [10, 14]:
                print(k, b, s, *data)
    print("translated starts checked", trials)
    print("k L(k) distinct_endpoints octave_budget")
    for k in range(15):
        t, n, m = budget(k)
        if k in [0, 4, 8, 10, 12, 14]:
            print(k, t, n, m)


if __name__ == "__main__":
    main()
