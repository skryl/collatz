#!/usr/bin/env python3
"""Check the six-trit kernel table, using standard Python integers.

--generate OUT uses NumPy to produce a replacement of the two packed
arrays in the supplied Lean template. The verification itself uses
neither floating-point arithmetic nor NumPy.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re

R, N = 243, 729
P, B = 1_709_000_051, 1_000_000_000
D = P+B
LIMIT = 1 << 20
COLUMNS = dict(A=R, W=N)
DEFAULT = Path(__file__).resolve().parents[1] / "formal/Collatz/TritTable.lean"


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def packed_line(r):
    return "0x" + "".join(f"{x:05x}" for x in reversed(r))


def packed_tree(rows, indent="  ", index=0):
    if len(rows) == 1:
        return packed_line(rows[0])
    mid = len(rows) // 2
    child = indent + "  "
    left = packed_tree(rows[:mid], child, index)
    right = packed_tree(rows[mid:], child, index + mid)
    return f"if h < {index + mid} then\n{child}{left}\n{indent}else\n{child}{right}"


def layout(width):
    """Address and column permutation for (c,x) ~ (1/c,-x/c)."""
    index = [c for c in range(width) if c % 3 and c <= pow(c, -1, width)]
    code = []
    for c in range(width):
        if c % 3 == 0:
            code.append(1)
        elif c in index:
            code.append(1024 * index.index(c) + 1)
        else:
            d = pow(c, -1, width)
            code.append(1024 * index.index(d) + width-d)
    check(max(code) < LIMIT)
    return index, code


def table(source, replacement=None):
    rows = {}
    for key, width in COLUMNS.items():
        reps, code = layout(width)
        start = source.index(f"private def {key}Code : ℕ :=\n")
        start = source.index("\n", start) + 1
        stop = source.index(f"\n\ndef {key} (", start)
        if replacement is None:
            values = re.findall(r"0x([0-9a-f]+)", source[start:stop])[1:]
            selected = [[1 + int(s[i-5:i], 16) for i in range(len(s), 0, -5)]
                        for s in values]
        else:
            selected = [replacement[key][(2*c-1)//3] for c in reps]
        check(len(selected) == len(reps), key)
        check(all(len(r) == width and 1 <= min(r) <= max(r) <= LIMIT
                  for r in selected), key)
        tree = packed_tree([[v-1 for v in r] for r in selected])
        contents = f"  {packed_line(code)}\n\nprivate def {key}Row (h : ℕ) : ℕ :=\n  {tree}"
        if replacement is not None:
            source = source[:start] + contents + source[stop:]
        else:
            check(contents == source[start:stop], "index tree", key)
            rows[key] = [[selected[d//1024][x*(d%1024)%width] for x in range(width)]
                         for c, d in enumerate(code) if c % 3]
    return rows if replacement is None else source


def verify(rows):
    def get(key, c, x):
        width = COLUMNS[key]
        return rows[key][(2*(c%width)-1)//3][x%width]

    def aux(c, x):
        return (D * get("W", 365*c, 365*x) - B * get("W", c, x)) // P

    peak = Fraction(0)
    steps = lifts = 0
    for c in range(N):
        if c % 3 == 0:
            continue
        prev = 365*c % N
        for x in range(N):
            current = aux(c,x)
            check(1 <= current <= 10**10)
            extra = 0
            if (x+prev)%3 == 1:
                extra = 3*P*get("A", prev, (x+prev)//3)
            check(B*aux(prev,x) + extra <= D*current, "U", c, x)
            check(P*aux(2*c,2*x) + B*get("W",2*c,2*x) <= D*get("W",c,x), "W", c, x)
            steps += 1
            if x < R:
                sq = sum(get("W",c,x+j*R)**2 for j in range(3))
                base = 3*get("A",c,x)**2
                check(100000*sq <= 101865*base, "lift", c, x)
                peak = max(peak, Fraction(sq,base))
                lifts += 1
    print(f"{steps} U inequalities, {steps} W inequalities, {lifts} quadratic bounds")
    print(f"maximum ratio {peak} <= 101865/100000")


def search():
    """Approximate eigenvector and monotone rounding of violated entries."""
    import numpy as np

    c = np.array([i for i in range(N) if i%3], dtype=np.int64)[:,None]
    x = np.arange(N, dtype=np.int64)[None,:]
    prev = 365*c % N
    prev_idx = ((2*prev-1)//3).ravel()
    next_idx = (2*((2*c)%N)-1)//3
    next_x = 2*x%N
    prev_a = (2*(prev%R)-1)//3
    cond = (x+prev)%3 == 1
    col = ((x+prev)//3)%R

    def apply(a, count):
        q = np.where(cond, 3*P*a[prev_a,col], 0)/D
        u = q
        for _ in range(count):
            u = q + (B/D)*u[prev_idx]
        g = (P/D)*u[next_idx,next_x]
        w = g
        for _ in range(count):
            w = g + (B/D)*w[next_idx,next_x]
        return w

    def score(w):
        return (w**2).reshape(3, 162, 3, R).mean(axis=2).max(axis=0)

    a = np.ones((162,R))
    for _ in range(400):
        s = score(apply(a,23))
        a = np.sqrt(s/s.max())

    a = np.rint(a * 715000).astype(np.int64)
    for _ in range(250):
        w = np.rint(apply(a,26) + 4).astype(np.int64)
        s = score(w)
        if np.max(s/(a*a)) <= 1.01865:
            return dict(A=a.tolist(), W=w.tolist())
        a = np.maximum(a, np.ceil(np.sqrt(s/(1.01865-1e-12))).astype(np.int64))
    raise ArithmeticError("search failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=DEFAULT)
    parser.add_argument("--generate", type=Path, metavar="OUT")
    args = parser.parse_args()
    text = args.table.read_text(encoding="utf-8")
    if args.generate is not None:
        rows = search()
        text = table(text, rows)
        check(table(text) == rows, "pack/unpack")
    verify(table(text))
    if args.generate is not None:
        args.generate.write_text(text, encoding="utf-8")
