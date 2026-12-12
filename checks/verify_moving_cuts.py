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
        # Recover a valid smaller orbit for every count at or above the depth.
        for y, q in pairs:
            if q >= a:
                u = q - a
                z = y - 3**u
                assert z > 0
                assert any(
                    label(j, x) == (z, u)
                    for x in range(1, (3**a - 1) // 2**a)
                    for j in range(u, k + 1)
                )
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


def witness(a, j, residual):
    if residual == 1:
        d, m, x, t = 1, 1, 1, 4 + 18 * j
    else:
        d, m, x, t = 5, 13, 7, 246 + 1458 * j
    z, u = label(t, x)
    assert z == residual
    assert u == (2 + 9 * j if residual == 1 else 123 + 729 * j)
    assert m + 3**d == 2**d * (x + 1)
    b = t + d
    y = (2**b + m) // 3**d
    assert y % 9 == 2 and 3**d * y == 2**b + m
    ends = []
    for e in (1, 7):
        v = (2**e * y - 1) // 3
        assert 3 * v + 1 == 2**e * y and v % 3
        z, t = cheap_example(v, a - d - 1)
        ends.append((z, t + e + b))
    k = max(t for _, t in ends)
    x, w = (z << (k - t) for z, t in ends)
    r = (2**k + 3**a - 1) // 3**a
    assert 0 < x < r <= w < 2**k
    for i in (0, 1, 10):
        assert label(k + i, x << i) == label(k + i, w << i) == (3**u + residual, a + u)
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
        print(2 + 9 * j, max(witness(a, j, 1) for a in range(2, 129)))
    print("residual_two_relative_count largest_witness_length_for_depths_6_through_32")
    for j in range(3):
        print(123 + 729 * j, max(witness(a, j, 2) for a in range(6, 33)))
