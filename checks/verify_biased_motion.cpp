// Explicit 2-adic residue comparisons for biased balanced mergers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Checks require assertions."
#endif

namespace {
using Integer = std::int64_t;

constexpr int count = 16 * 64; // (level,offset) modulo (16,64)
constexpr int cells = 4 * count;
constexpr Integer scale = 100000000;
constexpr Integer denom = 1000 * scale;

constexpr int cell(int level, int offset) {
    return (level % 16) * 64 + (offset + 128) % 64;
}

void check(int move, int hold, int rounds) {
    // Four children of each precision-six state, at precision seven.
    int one[cells], zero[cells];
    for(int level = 0, power = 1; level < 32;
        ++level, power = 3 * power % 128) {
        const int previous = power * 43 % 128;
        for(int c = 0; c < 128; ++c) {
            const int i = cell(level, c) * 4 + 2 * (level / 16) + c / 64;
            if(c % 2 == 0) {
                zero[i] = cell(level, c / 2);
                one[i] = cell(level, (3*c + 1 - power)/2);
            } else {
                zero[i] = cell(level + 1, (3*c+1)/2);
                one[i] = cell(level + 15, (c - previous)/2);
            }
        }
    }

    std::vector<Integer> prior(count * count, 0), next(prior);
    Integer prices = 0;
    for(int r = 0; r <= rounds; ++r) {
        prices = 0;
        for(int i = 0; i < cells; ++i) {
            const bool mixed = (i/4) % 2 != 0;
            const int prob = mixed ? 500 + move : 500 - hold;
            const int score = mixed ? -move : hold;
            const auto* row0 = &prior[count * zero[i]];
            const auto* row1 = &prior[count * one[i]];
            const auto* old = &prior[count * (i/4)];
            auto* target = &next[count * (i/4)];
            Integer maxval = -1000 * denom;
            Integer cost = maxval;
            Integer vals[count];
            for(int j = 0; j < count; ++j) {
                Integer val = -1000 * denom;
                for(int l = 4*j; l < 4*j+4; ++l)
                    val = std::max(val, (1000-prob)*row0[zero[l]] + prob*row1[one[l]]);
                if(j % 2 != 0) val += score * scale;
                vals[j] = val;
                maxval = std::max(maxval, val);
                cost = std::max(cost, val - 1000*old[j]);
            }
            prices += cost;
            if(r == rounds) continue;
            for(int j = 0; j < count; ++j) {
                const Integer adjusted = -((maxval - vals[j] + 999)/1000);
                if(i % 4 == 0 || target[j] < adjusted)
                    target[j] = adjusted;
            }
        }
        prior.swap(next);
    }
    const Integer numerator = (move - hold) * scale * (cells/2) + 2*prices;
    std::cout << move << ' ' << hold << ' ' << rounds << ' ' << numerator
              << " / " << denom * cells << '\n';
    assert(numerator < 1308 * (denom/10000) * cells);
}
}

int main() {
    check(320, 80, 32);
    check(375, 120, 64);
    check(344, 250, 60);
    check(338, 270, 68);
}
