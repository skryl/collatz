"""Exact checks for the return criterion and its narrow-window application."""
from math import gcd, comb
from itertools import product
from collections import Counter

from check import check, step


def rank(a):
    """Rank over Q using integer row operations and primitive rows."""
    pivots = {}
    for row in a:
        while True:
            j = next((i for i, v in enumerate(row) if v), None)
            if j is None:
                break
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            row = [p[j]*x-row[j]*y for x, y in zip(row, p)]
            g = gcd(*row)
            if g:
                row = [x//g for x in row]
    return len(pivots)


def matrix(y, order):
    return [y[j:j+order+1] for j in range(len(y)-order)]


def step_data(n, size):
    x, y = [n], [1]
    for _ in range(size):
        x.append(step(x[-1]))
        y.append(y[-1]*(1 if x[-2] % 2 else 3))
        check(4*x[-1]*y[-1] == 6*x[-2]*y[-2]+3*y[-2]-y[-1], "weighted step")
    return x, y


def trajectory_test():
    hits = Counter()
    for order in range(1, 10):
        for n in range(1, 513):
            size = max(order*(order+1)//2, (n*10**order).bit_length())
            x, y = step_data(n, size)
            a = matrix(y, order)
            d = rank(a)
            # A relation nonzero at both ends exists iff removing either
            # end column preserves the rank (union of two proper subspaces).
            if d <= order and rank([z[:-1] for z in a]) == rank([z[1:] for z in a]) == d:
                hits[order] += 1
                v = n
                for _ in range(1 << (order-1)):
                    v = step(v)
                    if v == n:
                        break
                check(v == n, ("false prediction", n, order, size))
                check(n in (1, 2), ("unexpected cycle", n))
    check(hits == Counter({r: 2 for r in range(2, 10)}), hits)
    print("4,608 start/order pairs checked, all 16 predictions returned")


def symbolic_test():
    # Exhaust every short word, independently of whether it starts low.
    counts = []
    for order in range(1, 5):
        size = order*(order+1)//2
        count = 0
        for bits in product((0, 1), repeat=size):
            y = [1]
            for b in bits:
                y.append(y[-1]*(1 if b else 3))
            a = matrix(y, order)
            d = rank(a)
            if d <= order and rank([z[:-1] for z in a]) == rank([z[1:] for z in a]) == d:
                # Some period up to the projective state count must work.
                check(any(all(bits[i] == bits[i % p] for i in range(p, size))
                          for p in range(1, 1+(1 << (order-1)))), (bits, order))
                count += 1
        counts.append(count)
    print("Binary words satisfying an end-to-end recurrence by order", counts)


def numerical():
    # At the indicated walls, no gap less than G between variable dates.
    for top, bottom, G, g_num, rate in (
        (10, 3, 8, 960, 37), (13, 4, 8, 729, 28),
        (7, 2, 3, 1404, 906), (15, 4, 3, 2032, 1310),
    ):
        h = 2**G-1
        # Conservative log bounds without floating point.
        check(top**10000 < (3*bottom)**10000*3**g_num, "wall")
        for j in range(1, G):
            k = 0
            while 3**(k+1) < 2**j:
                k += 1
            check(3**(10000*k+g_num) < 2**(10000*j)
                  and 2**(10000*j) < 3**(10000*(k+1)-g_num), ("spacing", j))
        beta = 4824 if h == 255 else 2256
        check(4**(1000*h) < 2**beta * comb(2*h, h)**1000, "binary energy")
        # 2*beta*g/h is strictly below rate/10000.
        check(2*beta*g_num < 1000*rate*h, (g_num, rate))
        print(f"wall {top}/{bottom}, gap at least {G}, {h} summands")


if __name__ == "__main__":
    trajectory_test()
    symbolic_test()
    numerical()
