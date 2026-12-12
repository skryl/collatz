// Exact worst inverse time, numerator bit length and numerator by odd count.
// The target coordinate a is 2^t y modulo 3^(j+1). Only units occur.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Digit = std::uint16_t;
constexpr Digit missing = std::numeric_limits<Digit>::max();

struct Level {
    U p;  // 3^j
    std::vector<Digit> f;
    U unknown;
    unsigned worst = 0;
    bool done = false;

    explicit Level(U power) : p(power), f(2 * p, missing), unknown(2 * p) {}

    // f[(a%3-1)*p+a/3] stores floor(minimum numerator / p).
    // The remainder is a%p. An even final step keeps every entry.
    void update(const Level& previous, U u) {
        // An odd final step gives a = 3*b + u (mod 3*p), e = 3*d + u.
        // Here b is the old target coordinate and d its minimal numerator.
        Digit* dest = f.data() + (u % 3 - 1) * p;
        for (U v = 1; v <= 2; ++v) {
            const Digit* src = previous.f.data() + (v - 1) * previous.p;
            U i = (v + u / 3) % p;
            U r = v % previous.p;
            for (U k = 0; k < previous.p; ++k) {
                if (src[k] != missing) {
                    U q = src[k] + (3 * r + u) / p;
                    if (q >= missing) throw std::runtime_error("quotient overflow");
                    if (q < dest[i]) {
                        unknown -= (dest[i] == missing);
                        dest[i] = static_cast<Digit>(q);
                    }
                }
                i += 3;
                if (i >= p) i -= p;
                r += 3;
                if (r >= previous.p) r %= previous.p;
            }
        }
    }

// Independent check on the short rows, using actual forward orbits.
    void direct(unsigned j, unsigned t) const {
        const U q = U(1) << t;
        std::vector<Digit> out(2 * p, missing);
        for (U x = 1; x < 3 * q; ++x) {
            if (x % 3 == 0) continue;
            unsigned count = 0;
            U y = x;
            for (unsigned i = 0; i < t; ++i) {
                count += y % 2;
                y = (y % 2 ? 3 * y + 1 : y) / 2;
            }
            if (count != j) continue;
            U e = q * y - p * x;
            U a = (q * y) % (3 * p);
            if (a % 3 == 0 || e % p != a % p || e / p >= missing)
                throw std::runtime_error("invalid forward orbit");
            auto& value = out[(a % 3 - 1) * p + a / 3];
            value = std::min(value, static_cast<Digit>(e / p));
        }
        if (out != f) throw std::runtime_error("forward comparison failed");
    }

    U maximum() const {
        U ans = 0;
        for (U v = 1; v <= 2; ++v) {
            const Digit* src = f.data() + (v - 1) * p;
            for (U k = 0; k < p; ++k)
                ans = std::max(ans, p * src[k] + (3 * k + v) % p);
        }
        return ans;
    }
};

int main(int argc, char** argv) {
    const int rank = argc > 1 ? std::stoi(argv[1]) : 12;
    if (rank < 1 || rank > 18) throw std::invalid_argument("rank must be 1..18");
    std::vector<Level> a;
    U p = 1;
    for (int j = 0; j <= rank; ++j, p *= 3) a.emplace_back(p);
    a[0].f = {0, 0};
    a[0].unknown = 0;
    a[0].done = true;
    int left = rank;
    std::cout << "j worst_time numerator_bits maximum_minimum_numerator\n";
    for (unsigned t = 1; t < 60 && left; ++t) {
        U u = U(1) << (t - 1);
        for (int j = std::min<int>(rank, t); j > 0; --j) {
            auto& row = a[j];
            if (row.done) continue;
            row.update(a[j - 1], u);
            if (j <= 6 && t <= 17) row.direct(j, t);
            if (row.unknown) continue;
            if (!row.worst) row.worst = t;
            U maximum = row.maximum();
            // A new word ending in an odd input costs at least 2^t next time.
            // Below this cutoff the entire row is final.
            if (maximum < 2 * u) {
                if (maximum < u) throw std::runtime_error("late stabilization");
                std::cout << j << ' ' << row.worst << ' ' << t << ' ' << maximum << std::endl;
                row.done = true;
                --left;
            }
        }
    }
    if (left) throw std::runtime_error("horizon exhausted");
}
