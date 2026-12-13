"""Exact checks for trit steering, including recovery of planted edit vectors."""
from itertools import combinations, product
from random import Random

from check import check, step, word_data


def coordinate(word, horizon):
    a, b, _, _ = word_data(word)
    return b * pow(2, -horizon, a) % a


def check_slots(length):
    # Check every split with at least two ones in the prefix. The suffix may be empty.
    runs = 0
    for n in range(1, length + 1):
        for w in product((0, 1), repeat=n):
            for a in range(1, n + 1):
                u, v = w[:a], w[a:]
                if sum(u) < 2:
                    continue
                g = sum(v)
                values = [coordinate((0,)*(2*e) + u + (0,)*(4-2*e) + v, n+11)
                          for e in range(3)]
                check(len({c % 3**(g+1) for c in values}) == 1, ("low", w, a))
                check({c // 3**(g+1) % 3 for c in values} == {0, 1, 2},
                      ("choice", w, a))
                runs += 1
    return runs


def budget(extra, h, T):
    L = len(extra)-1
    B = T
    d = [0]*(L+1)
    for ell in range(L, 1, -1):
        required = max(0, B-(ell-h)//4) if ell >= h else 0
        d[ell] = required + extra[ell]
        if ell >= h:
            B -= d[ell]
    check(B == 0 and sum(d[h:]) == T, ("budget", h, T, extra, d))
    spent = 0
    for j, cost in enumerate(d[h:], 1):
        spent += cost
        check(4*spent <= j, ("local budget", h, T, j, extra, d))
    return d


def check_budgets():
    runs = 0
    for length in (16, 32, 48, 64):
        for T in range(1, min(8, length//4)+1):
            for count in range(T//2+1):
                for events in combinations(range(16, length+1), count):
                    if any(j < 16*i for i, j in enumerate(events, 1)):
                        continue
                    for costs in product((1, 2), repeat=count):
                        extra = [0]*(length+2)
                        for j, cost in zip(events, costs):
                            extra[j+1] = cost
                        budget(extra, 2, T)
                        runs += 1
    return runs


def edit(word, d):
    out = [0]*len(word)
    positions = [i for i, v in enumerate(word) if v]
    for j, i in enumerate(positions, 1):
        pos = i-2*sum(d[j:])
        check(0 <= pos <= i and not out[pos], ("position", d, i, pos))
        out[pos] = 1
    return tuple(out)


def sweep(U, N, x, y, z, h, T):
    # All positions may be formal during the trial edits. Use modular inverses.
    indices = [i for i, v in enumerate(U) if v]
    L = len(indices)
    P = 3**L
    partial = [0]
    for j, i in enumerate(indices, 1):
        term = 3**(L-j)*pow(2, i-N, P)
        partial.append((partial[-1]+term) % P)
    locked, power, B = 0, 1, T
    d = [0]*(L+1)
    for ell in range(L, 1, -1):
        g = L-ell
        nominal = max(0, B-(ell-h)//4) if ell >= h else 0
        choices = []
        for e in range(3):
            trial = power * pow(4, -nominal-e, P) % P
            C = (locked + trial * partial[ell]) % P
            if (x + y + C//3 - z) % 3**(g+1) == 0:
                choices.append((nominal+e, trial))
        check(len(choices) == 1, ("target", ell, choices))
        d[ell], power = choices[0]
        locked += power * (partial[ell]-partial[ell-1])
        locked %= P
        if ell >= h:
            B -= d[ell]
    check(B == 0, ("cost", B))
    return d


def balanced(length, ones, rng):
    # The entire path is within one of its chord.
    u = rng.randrange(length)
    return tuple(((i+1)*ones+u)//length - (i*ones+u)//length for i in range(length))


def label(word, start, prior, N, M):
    a, b, _, _ = word_data(word)
    phase = -(b << start)*pow(a*3**prior, -1, 1 << N) % (1 << N)
    return M*phase >> N


def example(T, h, seed):
    rng = Random(seed)
    k, r, Z, J = 144*T, 64*T, 8*T, 32*T
    N, W = k+r+Z+J, 1 << (k-2)
    R = (1 << N)//W
    M, L = 1, 1
    while M < 100*R:
        M *= 3
        L += 1
    # Round chord lengths by integer power comparisons.
    size = (3**(L-J)).bit_length()
    U = (0,)*Z + (1,)*J + balanced(size, L-J, rng)
    a = (N-len(U))//2
    b = N-len(U)-a
    def ceil_count(n):
        s = 0
        while 3**s < 1 << n:
            s += 1
        return s
    A, B = balanced(a, ceil_count(a), rng), balanced(b, ceil_count(b), rng)
    x = label(A, len(U), L, N, M)
    y = label(B, len(U)+a, L+sum(A), N, M)

    # Plant a valid sparse path. Then recover it from the target alone.
    extra = [0]*(L+1)
    for ell in range(2, h):
        extra[ell] = rng.randrange(3)
    for j in range(1, T//2+1):
        extra[h-1+16*j+rng.randrange(16)] = rng.randint(1, 2)
    d = budget(extra, h, T)
    new = edit(U, d)
    z = (x+y+coordinate(new, N)//3) % M
    found = sweep(U, N, x, y, z, h, T)
    check(d == found, ("recovery", T, h, seed, d, found))

    # Choose a translate whose preimage centre has exactly the planted label.
    i, slope = 6*T+h-1, 3**(h-1)
    left = ((z << N)+M-1)//M + (seed << N) - W//2
    base = ((left+(1 << i)-1) >> i) << i
    low = ((base >> i)-1)*slope
    check((M*(base+W//2) >> N) % M == z, ("centre", z, base))
    word = new+A+B
    start = base + (word_data(word)[3]-base) % (1 << N)
    check(base <= start < base+W, ("window", start, base))
    current, count = start, 0
    for j, bit in enumerate(word):
        check(current % 2 == bit, ("parity", j))
        if j == i:
            shifted = current
            check(count == h-1 and low <= shifted < low+(1 << k), ("shift", h))
        count += bit
        current = step(current)
        if j >= i:
            check(3**(count-h+1) >= 1 << (j+1-i) and current >= shifted, ("safe", j))
    check(N-i >= k+r, ("horizon", T, h))


def main():
    print("Checked", check_slots(10), "three-position edits")
    print("Checked", check_budgets(), "sparse budgets")
    runs = 0
    for T in range(1, 7):
        for h in range(2, T+2):
            for seed in (1, 2, 3, 10**50):
                example(T, h, seed)
                runs += 1
    print("Recovered and replayed", runs, "planted paths")


if __name__ == "__main__":
    main()
