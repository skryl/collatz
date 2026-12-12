"""Exact cross-checks of the inverse laws, finite comparisons and peak examples."""

from fractions import Fraction


def valid(x):
    return x > 0 and x % 2 and x % 3


def odd_step(x):
    t = 3 * x + 1
    return t // (t & -t)


def apply_shortcut(x, n):
    for _ in range(n):
        x = x // 2 if not x % 2 else (3 * x + 1) // 2
    return x


def push(row, cap):
    # A child z at depth t gives one residue y modulo 3^(t+1) per exponent.
    modulus = 3 * len(row)
    out = [0] * modulus
    for b in range(1, cap + 1):
        inv = pow(2, -b, modulus)
        for z, value in enumerate(row):
            out[((3 * z + 1) * inv) % modulus] += (3 * value) << (cap - b)
    return out


def pull(row, cap):
    # Independently evaluate the inverse recurrence starting at each target.
    out = []
    for y in range(3 * len(row)):
        total = 0
        for b in range(1, cap + 1):
            z, r = divmod((y << b) - 1, 3)
            if not r:
                total += (3 * row[z % len(row)]) << (cap - b)
        out.append(total)
    return out


def check_periods():
    row = [1]
    den = 1
    for t in range(5):
        period = 2 * 3**t
        block = push(row, period)
        assert block == pull(row, period)
        # The formal version uses a three-times-longer period.
        long_block = pull(row, 3 * period)
        assert long_block == [v * (1 + 2**period + 2**(2 * period)) for v in block]
        den *= 2**period - 1
        assert sum(block) == den * len(block)
        assert all((v > 0) == (y % 3 != 0) for y, v in enumerate(block))
        row = block
    print("Periodic laws agree through depth 5 over every residue, mean 1.")


def check_cap(m):
    cap = (3 * m + 1).bit_length() + 3
    units = [z for z in range(1, 16 * m + 6) if valid(z)]
    edges = [(x, odd_step(x)) for x in units if x <= m and odd_step(x) <= m]
    rows = [{x: Fraction(1) for x in units}]
    v = [1]
    for t in range(1, m + 1):
        v = push(v, cap)
        den = 2 ** (cap * t)
        assert sum(v) == (3 * (2**cap - 1)) ** t
        rows.append({x: Fraction(v[x % len(v)], den) for x in units})
    floor = min(min(row.values()) for row in rows)
    assert floor > 0
    for prev, cur in zip(rows, rows[1:]):
        for x, y in edges:
            assert y * (3 * prev[x] + Fraction(3, 16) * floor) <= (3 * x + 1) * cur[y]
    ratio = rows[-1][m] / (m * floor)
    assert ratio >= least_ratio(m)
    print(f"M={m}, cap={cap}, {len(edges)*m} edge inequalities, positive floor.")


def least_ratio(m):
    states = [x for x in range(1, m + 1) if valid(x)]
    edges = [(x, odd_step(x)) for x in states if odd_step(x) <= m]
    floor = {x: Fraction(1, x) for x in states}
    q = floor
    for _ in range(m):
        nxt = floor.copy()
        for x, y in edges:
            nxt[y] = max(nxt[y], (3 * x * q[x] + Fraction(3, 16)) / (3 * x + 1))
        if q == nxt:
            break
        q = nxt
    # Enumerate forward paths from each floor, independently of the recursion.
    best = floor[m]
    for x in states:
        j, v = 0, floor[x]
        while x <= m and j <= m:
            if x == m:
                best = max(best, v)
            if x == 1:
                break
            v = (3 * x * v + Fraction(3, 16)) / (3 * x + 1)
            x, j = odd_step(x), j + 1
    assert q[m] == best
    return best


def check_excursion(u, j, m, k):
    x = u
    for i in range(j + k + 1):
        assert valid(x) and x <= m
        if i == j:
            assert x == m and m > u**2 and j <= m
        if i == j + k:
            assert x == 1
        x = odd_step(x)
    print(f"{u} -> {m} -> 1 in {j}+{k} odd steps, peak exceeds start squared.")


def main():
    check_periods()
    for m in [1, 5, 7, 11, 13]:
        check_cap(m)
    counts = []
    for n in range(9):
        candidates = set()
        for x in range(1, 2 ** (n + 2)):
            m = apply_shortcut(x, n)
            if 2**n <= m < 2 ** (n + 1) and x <= 2 * m:
                candidates.add(m)
        assert len(candidates) * 250**n <= 12 * 483**n
        counts.append(len(candidates))
    assert counts == [1, 2, 3, 3, 8, 7, 10, 32, 37]
    print("Candidate counts through octave 8 before the unit filter:", counts)
    check_excursion(31, 30, 3077, 9)
    check_excursion(1980976057694848447, 291, 21341555774064377843388625764754912673, 256)
    q = least_ratio(3077)
    assert q >= Fraction(1, 31) and q**2 * 3077 > 1
    print("Optimal recurrence and forward maximum agree at 3077.")
    print(f"q_3077(3077) = {q}")


if __name__ == "__main__":
    main()
