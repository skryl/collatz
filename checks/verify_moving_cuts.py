"""Exact one-count tests, padding and explicit labels shared across many cuts."""

from verify_cuts import label


def enumerate_counts(k, previous):
    size = 1 << k
    labels = [label(k, n) for n in range(size)]
    base = set(labels)
    target = 3 * k // 5
    base_at = sum(q == target for _, q in base)
    shared = {}
    high, exact = [], []
    for a in range(1, 1 + 3 * k // 5):
        r = (size + 3**a - 1) // 3**a
        pairs = set(labels[:r]) & set(labels[r:])
        assert previous.get(a, set()) <= pairs
        shared[a] = pairs
        hits = sum(q == target for _, q in pairs)
        # Recompute the translated block directly.
        extra = {label(k, n) for n in range(size, size + r)}
        after = set(labels[r:]) | extra
        assert sum(q == target for _, q in after) == base_at + hits
        if hits:
            exact.append(a)
        if any(20 * q >= 11 * k for _, q in pairs):
            high.append(a)
    print(k, target, ",".join(map(str, exact)) or "-", ",".join(map(str, high)) or "-")
    return shared


def cheap_example(v, q):
    """Use gaps at least two to keep the normalized offset below one."""
    z, t = v, 0
    for _ in range(q):
        e = next(e for e in range(2, 8) if (2**e * z - 1) % 9 in (3, 6))
        z = (2**e * z - 1) // 3
        t += e
    assert label(t, z) == (v, q)
    assert 0 <= 2**t * v - 3**q * z < 2**t
    return z, t


def witness(a, j):
    u = 2 + 9 * j
    b = 5 + 18 * j
    y = (2**b + 1) // 3
    assert y % 9 == 2 and 3 * y == 2**b + 1
    ends = []
    for e in (1, 7):
        v = (2**e * y - 1) // 3
        assert 3 * v + 1 == 2**e * y and v % 3
        z, t = cheap_example(v, a - 2)
        ends.append((z, t + e + b))
    k = max(t for _, t in ends)
    x, w = (z << (k - t) for z, t in ends)
    r = (2**k + 3**a - 1) // 3**a
    assert 0 < x < r <= w < 2**k
    for i in (0, 1, 10):
        assert label(k + i, x << i) == label(k + i, w << i) == (3**u + 1, a + u)
    return k


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    print("bits target exact_depths high_depths")
    previous = {}
    for k in range(1, 18):
        previous = enumerate_counts(k, previous)
    print("odd_count_minus_depth largest_witness_length_for_depths_2_through_128")
    for j in range(10):
        print(2 + 9 * j, max(witness(a, j) for a in range(2, 129)))
