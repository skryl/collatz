"""Independent finite checks for the branch, landing and modification arguments.

Use the paper convention j >= 2. The Lean subscript is j-2.
No asymptotic density is estimated from the finite counts.
"""

from collections import Counter


def root(j):
    return (4**j - 1) // 3


def power(n):
    return n > 0 and (n & (n-1)) == 0


def ordinary(n):
    return 3*n + 1 if n % 2 else n//2


def shortcut(n):
    return ordinary(n)//2 if n % 2 else n//2


def path(n, step):
    for _ in range(10_000):
        yield n
        if n == 1:
            return
        n = step(n)
    raise AssertionError("Finite path exceeds the check budget")


def label(n):
    """Read the last odd from the full ordinary path."""
    last = 1
    for v in path(n, ordinary):
        if v > 1 and v % 2:
            last = v
    if last == 1:
        assert power(n)
        return 0
    assert not power(n)
    p = 3*last+1
    k = p.bit_length()-1
    assert k % 2 == 0 and p == 2**k and k >= 4
    j = k//2
    assert last == root(j)
    return j


def verify():
    for j in range(2, 514):
        b = root(j)
        assert b % 2 == 1 and b % 3 == j % 3
        assert 3*b+1 == 4**j and 4*b+1 == root(j+1)
        assert shortcut(b) == 2**(2*j-1)
    x = 1 << 16
    labels = [0] + [label(n) for n in range(1, x+1)]
    counts = Counter(labels[1:])
    assert counts[0] == x.bit_length()
    print("512 consecutive terminal roots verified.")
    print("Labels through 65536 (0 denotes powers of two):", sorted(counts.items()))
    for j in counts:
        if j > 0 and j % 3 == 0:
            ray = []
            b = root(j)
            while b <= x:
                ray.append(b)
                b *= 2
            assert ray == [n for n in range(1, x+1) if labels[n] == j]
    barriers = [1 << r for r in range(8, 17)]
    tags = {b: {2} | (set(labels[1:b+1]) - {0}) for b in barriers}
    roots = {root(j): j for j in range(2, 65)}
    missed, exceptional = Counter(), Counter()
    for n in range(1, x+1):
        steps = list(path(n, shortcut))
        assert max(steps) < root(65)
        assert [roots[v] for v in steps if v in roots] == ([labels[n]] if labels[n] else [])
        for b in barriers:
            v = next(y for y in steps if y <= b)
            if labels[n] not in tags[b]:
                assert power(v)
                missed[b] += 1
            if power(v):
                exceptional[b] += 1
    for b in barriers:
        assert len(tags[b]) <= b
        print(f"B={b}, {len(tags[b])} tags, {missed[b]} omitted starts,"
              f" {exceptional[b]} landings on powers.")
    n0 = 4096
    j = next(j for j in range(2, 65)
             if j % 3 and root(j) > n0 and j not in tags[n0])
    b = root(j)

    def changed(n):
        return 2*b if n == b else ordinary(n)

    assert changed(b) == 2*b and changed(2*b) == b
    for n in range(1, n0+1):
        assert list(path(n, changed)) == list(path(n, ordinary))
    print(f"Single change at {b}, j={j}, unchanged orbits through {n0}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
