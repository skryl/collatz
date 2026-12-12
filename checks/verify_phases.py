"""Check first arrivals, phase residues and collision counts with integer arithmetic."""

from collections import Counter

from verify_bias import run, step
from verify_short_bias import center


def ordinary(n):
    return 3 * n + 1 if n % 2 else n // 2


def iterate(f, n, k):
    for _ in range(k):
        n = f(n)
    return n


def times(N):
    """Both first visits to 1. Append a verified suffix on the first descent."""
    u, v = [0] * (N + 1), [0] * (N + 1)
    for n in range(2, N + 1):
        x = n
        while x >= n:
            u[n] += 1
            v[n] += 1 + (x % 2)
            assert u[n] <= 5000
            x = step(x)
        u[n] += u[x]
        v[n] += v[x]
    return u, v


def dot(A, B):
    return sum(count * B[y] for y, count in A.items())


def push(A):
    out = Counter()
    for y, count in A.items():
        z = step(y)
        assert y != z
        out[z] += count
    return out


def sample(r, u, v):
    N = 2**r - 1
    s = center(r)
    t = max(j for j in range(8 * r + 1) if 4**j <= 8**r * 3**j)
    assert 4 ** (t + 1) > 8**r * 3 ** (t + 1)
    k = 5 * r
    inputs = range(1, N + 1)
    phases = Counter()
    arrived_t = arrived_c = 0
    for n in inputs:
        arrived_t += u[n] <= s
        arrived_c += v[n] <= t
        if u[n] <= s and v[n] <= t:
            phases[(s - u[n]) % 2, (t - v[n]) % 3] += 1
        if r <= 11:
            assert run(n, u[n])[1] == v[n] - u[n]
            assert iterate(step, n, u[n]) == iterate(ordinary, n, v[n]) == 1
            if n > 1:
                assert iterate(step, n, u[n] - 1) == 2
                assert iterate(ordinary, n, v[n] - 1) == 2
            if u[n] <= s:
                assert iterate(step, n, s) == (1, 2)[(s - u[n]) % 2]
            if v[n] <= t:
                assert iterate(ordinary, n, t) == (1, 4, 2)[(t - v[n]) % 3]

    # Advance the integer histogram, without referring to first-visit times.
    H = Counter(inputs)
    last = -1
    stop = max(max(u[: N + 1]), k + 1)
    for j in range(stop + 1):
        val = dot(H, H)
        assert last <= val <= N**2 and sum(H.values()) == N
        if j == s:
            S = H
        if j == k:
            K = H
        if j == k + 1:
            L = H
        last = val
        H = push(H)
    assert set(H) <= {1, 2}
    a = sum(u[n] % 2 == 0 for n in inputs)
    assert last == a**2 + (N - a) ** 2
    eq, shift = dot(K, K), dot(K, L)
    assert eq + shift <= N**2
    assert dot(S, S) <= eq <= last
    if r <= 8:
        left = [iterate(step, n, k) for n in inputs]
        right = [step(y) for y in left]
        assert eq == sum(x == y for x in left for y in left)
        assert shift == sum(x == y for x in left for y in right)
        assert eq + shift == sum(
            x == y or x == z for x in left for y, z in zip(left, right)
        )
        assert dot(S, K) == sum(
            x == y for n in inputs for x in [iterate(step, n, s)] for y in left
        )
    print(
        N,
        s,
        t,
        k,
        arrived_t,
        arrived_c,
        sum(phases.values()),
        *(phases[i, j] for i in range(2) for j in range(3)),
        dot(S, S),
        dot(S, K),
        eq,
        shift,
        N**2 - eq - shift,
        last,
    )


if __name__ == "__main__":
    print(
        "N s t k by_s by_t both f00 f01 f02 f10 f11 f12 "
        "same_s cross_s_k same_k cross_k_next outside_adjacent ever_same"
    )
    levels = (4, 8, 11, 14, 16, 18, 20)
    u, v = times(2 ** max(levels) - 1)
    for r in levels:
        sample(r, u, v)
