"""Integer checks for the normalized powers of three coverage criterion.

The finite outcomes do not establish the limiting estimate.
"""
from math import isqrt
from pathlib import Path


def require(ok):
    if not ok:
        raise ArithmeticError("power probe check failed")


def probe(j, b):
    p = 3 ** j
    q = (4 * p * b) >> (p.bit_length() - 1)
    return q + (3 if q % 3 == 1 else 2)


def geometry():
    # Use the separately computed bit cutoffs, checking all lifted
    # starts independently by actual iteration on eight aligned blocks.
    rows = (Path(__file__).parent / "results/inverse_error.txt").read_text().splitlines()
    bits = [0]
    for line in rows[1:]:
        j, cost, m, error = map(int, line.split())
        require(j == len(bits) and cost <= m and m == error.bit_length())
        bits.append(m)
    ranks = [(3**j).bit_length() - 1 for j in range(len(bits))]
    w = max(m - p for m, p in zip(bits, ranks))
    width = 4 << w
    times = {p + w: j for j, p in enumerate(ranks)}
    require(len(times) == len(bits))
    print("aligned width", width, "w", w, "last time", max(times))
    total = 0
    for b in range(1, 9):
        target = [probe(j, b) for j in range(len(bits))]
        for j, y in enumerate(target):
            p = 3**j
            r = 1 << ranks[j]
            require(4 * p * b + r <= r * y <= 4 * p * (b + 1))
            require(4 * b + 2 <= y <= 8 * b + 3 and y % 3 != 0)
            require(y < probe(j, b + 1))
        seen = set()
        for x in range(b * width + 1, (b + 1) * width + 1):
            if x % 3 == 0:
                continue
            z, odd = x, 0
            for t in range(1, max(times) + 1):
                odd += z % 2
                z = (3*z+1 if z % 2 else z) // 2
                if times.get(t) == odd and z == target[odd]:
                    e = (z << t) - 3**odd * x
                    if 0 <= e < 1 << bits[odd]:
                        seen.add(odd)
        require(len(seen) == len(bits))
        total += len(seen)
    print("unit preimages at prescribed times and counts", total)


def ordinary(y):
    return y // 2 if y % 2 == 0 else 3 * y + 1


def sample(L):
    size = 1 << L
    steps = 723 * (L+5) // 100
    big = 8 * size + 3
    # Every lookup is bounded by the stated deadline. Only completed
    # paths are cached and their exact first visit times are stored.
    cache = [-1] * (big + 1)
    cache[1] = 0

    def first(y):
        path = []
        while y > big or cache[y] < 0:
            if len(path) == steps:
                return steps + 1
            path.append(y)
            y = ordinary(y)
        t = cache[y]
        for n in reversed(path):
            t += 1
            if n <= big:
                cache[n] = t
        return min(steps + 1, t)

    cols = [0, isqrt(L), 2 * isqrt(L), 4 * isqrt(L)]
    miss = [0] * len(cols)
    for b in range(1, size + 1):
        begin = 0
        for i, end in enumerate(cols):
            if any(first(probe(j, b)) <= steps for j in range(begin, end + 1)):
                break
            miss[i] += 1
            begin = end + 1
    require(all(x >= y for x, y in zip(miss, miss[1:])))
    if L <= 8:
        for cap, expected in zip(cols, miss):
            def check(b):
                for j in range(cap + 1):
                    y = probe(j, b)
                    for _ in range(steps + 1):
                        if y == 1:
                            return False
                        y = ordinary(y)
                return True
            require(sum(map(check, range(1, size + 1))) == expected)
    print(L, size, steps, *miss)


if __name__ == "__main__":
    geometry()
    print("L anchors deadline missed_A0 missed_A1 missed_A2 missed_A4")
    for rank in (1, 2, 4, 6, 8, 10, 12, 14, 16, 18):
        sample(rank)
