"""Check forced identifications and explicit split witnesses for consecutive starts.

A mask records the labels at offsets 1,...,d-1, least significant bit first,
with offset zero assigned label zero. A word and its complement share a mask.
"""
from pathlib import Path

WIDTH = 16
LEVELS = 9


def evolve(q, x):
    return (q, x // 2) if x % 2 == 0 else (q + 1, (3*x+1)//2)


def rows(n, depth, d=WIDTH):
    row = [(0, n+i) for i in range(d)]
    for _ in range(depth):
        row = [evolve(*p) for p in row]
        yield row


def allowed(d, depth):
    """Upper bound from equal classes and the alternating pair rule."""
    masks = set()
    for n in range(1 << depth):
        constraints = set()
        for row in rows(n, depth, d):
            columns = {}
            for i, (q, x) in enumerate(row):
                other = (q+1, 3*x+2)
                if other in row:
                    key = (x+1)*3**(depth-q)
                    pair = (i, row.index(other))
                    columns.setdefault(key, [[], []])[q % 2].append(pair)
            for even, odd in columns.values():
                for i, j in even:
                    for k, l in odd:
                        constraints.add((i, j, k, l))

        # A mixed word must respect state equality at the last level.
        blocks = {}
        for i, p in enumerate(row):
            blocks[p] = blocks.get(p, 0) + (1 << i)
        del blocks[row[0]]
        candidates = [0]
        for block in blocks.values():
            candidates += [m+block for m in candidates]
        for m in candidates[1:]:
            if not any(((m >> i) ^ (m >> j)) & ((m >> k) ^ (m >> l)) & 1
                       for i, j, k, l in constraints):
                masks.add(m >> 1)
    return masks

def witnessed():
    result = set()
    largest = 0
    source = Path(__file__).parent / "certificates" / "splits16.txt"
    for line in source.read_text().splitlines():
        mask, n, depth = map(int, line.split())
        assert 0 < mask < 1 << (WIDTH-1) and mask not in result
        assert depth > 0 and 0 <= n < 1 << depth
        # Only exact integer simulation is needed to certify a prefix.
        values = []
        for x in range(n, n+WIDTH):
            q = 0
            for _ in range(depth):
                if x % 2:
                    q += 1
                    x = 3*x + 1
                x //= 2
            values.append((q, x))
        assert len(set(values)) == len({q for q, x in values}) == 2
        code = sum((v != values[0]) << j for j, v in enumerate(values))
        assert code == 2*mask
        result.add(mask)
        largest = max(largest, depth)
    return result, largest


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    certs, largest = witnessed()
    print("width-16 witnesses", len(certs), "largest depth", largest)
    for d in range(2, WIDTH+1):
        valid = allowed(d, LEVELS)
        prefixes = {m & ((1 << (d-1))-1) for m in certs} - {0}
        assert prefixes == valid
        missing = (1 << (d-1))-1-len(valid)
        print(f"D={d} mixed splits={len(valid)} forbidden={missing}")
        if d == 6:
            assert set(range(1, 32)) - valid == {9}
        if d == 16:
            assert len(valid) == 10307 and largest == 78
