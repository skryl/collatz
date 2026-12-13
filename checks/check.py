"""Independent small checks of the network, the word tests and the record scan."""
from argparse import ArgumentParser
from csv import DictReader
from itertools import product
from pathlib import Path
from random import Random


def check(test, detail):
    if not test:
        raise AssertionError(detail)


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def cell(bit, trit):
    # (emitted bit, outgoing trit). This table does not call step.
    table = (((0, 0), (1, 0), (0, 1)),
             ((1, 1), (0, 2), (1, 2)))
    return table[bit][trit]


def cells(n, k):
    """Read bits of n and keep the actual list of ternary wires."""
    carry = []
    for j in range(k):
        p = n >> j & 1
        for i, a in enumerate(carry):
            p, carry[i] = cell(p, a)
        if p:
            carry.append(2)
        height = n >> (j + 1)
        for trit in carry:
            height = 3*height + trit
        yield p, height


def word_data(word):
    scale, offset, safe = 1, 0, True
    for i, p in enumerate(word):
        if p:
            scale *= 3
            offset = 3*offset + (1 << i)
        safe &= scale >= 2 << i
    modulus = 1 << len(word)
    least = -offset*pow(scale, -1, modulus) % modulus
    return scale, offset, safe, least


def verify_path(n, k):
    x = n
    word = []
    for p, height in cells(n, k):
        word.append(x % 2)
        x = step(x)
        check((p, height) == (word[-1], x), ("cells", n, len(word)))
    return tuple(word), x


def all_words(k):
    # Enumerate the words, and independently reconstruct and run each input.
    modulus = 1 << k
    seen, diagonal, endpoints = set(), set(), set()
    safe_count = 0
    for word in product((0, 1), repeat=k):
        a, b, safe, r = word_data(word)
        seen.add(r)
        safe_count += safe
        for q in (0, 1, 3):
            n = r + q*modulus
            observed, y = verify_path(n, k)
            check(observed == word and a*n+b == modulus*y, ("word", word, n))
            x, alive = n, True
            for _ in range(k):
                x = step(x)
                alive &= x >= n
            check((not safe or alive) and (not q or safe == alive), ("cut", n, k))
            if q == 0 and alive:
                endpoints.add(y)
        d = modulus - a
        if d > 0 and b % d == 0:
            n = b//d
            check(verify_path(n, k) == (word, n), ("loop", word))
            diagonal.add(n)
    check(len(seen) == modulus, ("permutation", k))
    check(diagonal == ({0} if k % 2 else {0, 1, 2}), ("diagonal", k, diagonal))
    return safe_count, len(endpoints)


def stopping(n, cap=4096):
    """Direct integer iteration while the coefficient is at least one."""
    x, a = n, 1
    for time in range(1, cap+1):
        if x % 2:
            a *= 3
        x = step(x)
        check((x < n) == (a < 1 << time), ("descent", n, time))
        if x < n:
            return time
    raise AssertionError(("timeout", n, cap))


def direct_row(d):
    small = 1 << (d-1)
    times = [stopping(x) for x in range(small, small*2)]
    last = max(times)
    return dict(last_deficit=last, least_witness=small+times.index(last),
                **{f"live_{m}x" if m > 1 else "live_at_width":
                   sum(t > m*d for t in times) for m in (1, 2, 4, 8, 16)})


def safe_totals(count):
    """Count constrained paths by a Pascal recurrence, entirely on words."""
    row = [1]
    for k in range(1, count+1):
        row = [a+b if 3**s >= 1 << k else 0
               for s, (a, b) in enumerate(zip([0]+row, row+[0]))]
        yield sum(row)


def run(csv_path, words, direct):
    pairs = list(product(range(2), range(3)))
    check(sorted(cell(*pair) for pair in pairs) == pairs, "local inverse")
    for a, b in pairs:
        p, h = cell(a, b)
        check(3*a+b == 2*h+p, ("cell", a, b))
    counts = list(safe_totals(words))
    for k in range(1, words+1):
        safe, rank = all_words(k)
        check(safe == counts[k-1], ("prefix count", k))
        print(f"k={k:2}  safe words={safe:5}  open rank={rank:5}")
    rng = Random(20261213)
    for bits in (7, 40, 128, 512):
        for _ in range(8):
            n = rng.getrandbits(bits)
            w, y = verify_path(n, 112)
            a, b, _, r = word_data(w)
            check((a*n+b, r) == (y << 112, n % (1 << 112)), ("large", n))
    with csv_path.open() as f:
        rows = [{key: int(value) for key, value in raw.items()} for raw in DictReader(f)]
    check(len(rows) > 0, "no rows")
    counts = list(safe_totals(len(rows) + 1))
    for d, row in enumerate(rows, start=2):
        check(row["bits"] == d and row["safe_words"] == counts[d-1], ("count", d))
        x = row["least_witness"]
        check(x.bit_length() == d and stopping(x) == row["last_deficit"], ("witness", d))
        if d <= direct:
            for name, value in direct_row(d).items():
                check(row[name] == value, ("row", d, name, value, row[name]))
    print(f"Checked the cells, all words through {words} bits, "
          f"direct starts below 2^{min(direct, len(rows)+1)}, "
          f"and every published row's word count and witness.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--words", type=int, default=12)
    parser.add_argument("--direct", type=int, default=18)
    parser.add_argument("--csv", type=Path,
                        default=Path(__file__).parent / "data" / "frontier.csv")
    args = parser.parse_args()
    run(args.csv, args.words, args.direct)
