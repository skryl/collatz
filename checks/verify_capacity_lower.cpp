// Build: c++ -std=c++17 -O2 verify_capacity_lower.cpp -o /tmp/verify-capacity
// Run: /tmp/verify-capacity
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Counts = std::vector<std::uint8_t>;

Counts odd_counts(unsigned h) {
    Counts counts(1, 0);
    for (unsigned t = 0; t < h; ++t) {
        const unsigned period = counts.size();
        Counts next(2 * period);
        for (unsigned j = 0; j < period; ++j) {
            next[2*j] = counts[j];
            next[2*j+1] = 1 + counts[(3*j+2) % period];
        }
        counts.swap(next);
    }
    return counts;
}

// All cyclic length-32 windows. After s doublings the entries give
// length-2^s extrema by combining neighboring half-windows.
std::uint64_t window_sum(const Counts& counts, unsigned stride, bool maximum,
                         Counts& current, Counts& next) {
    const unsigned period = counts.size();
    for (unsigned j = 0; j < period; ++j)
        current[j] = counts[(std::uint64_t(stride)*j) % period];
    for (unsigned width = 1; width < 32; width *= 2) {
        for (unsigned j = 0; j < period; ++j) {
            auto other = current[(j+width) % period];
            next[j] = maximum ? std::max(current[j], other) : std::min(current[j], other);
        }
        current.swap(next);
    }
    return std::accumulate(current.begin(), current.end(), std::uint64_t(0));
}

int main() {
    std::uint64_t lower_sum;
    {
        auto counts = odd_counts(24);
        Counts current(counts.size()), next(counts.size());
        lower_sum = window_sum(counts, 1, false, current, next);
    }
    auto counts = odd_counts(14);
    const unsigned period = counts.size();
    Counts current(period), next(period);
    std::uint64_t upper_sum = UINT64_MAX;
    unsigned minimizing_stride = 0, stride = 1, powers_checked = 0;
    do {
        auto sum = window_sum(counts, stride, true, current, next);
        if (sum < upper_sum) {
            upper_sum = sum;
            minimizing_stride = stride;
        }
        stride = (3 * stride) % period;
        ++powers_checked;
    } while (stride != 1);

    if (lower_sum != 137770404 || upper_sum != 167584 || powers_checked != 4096)
        throw std::runtime_error("census differs from the stated certificate");
    const std::uint64_t numerator = upper_sum * 1024 - lower_sum;
    const std::uint64_t denominator = 1 << 24;
    const auto divisor = std::gcd(numerator, denominator);
    std::cout << "24-step sum of minima: " << lower_sum
              << "\n14-step minimum of max sums: " << upper_sum
              << "\nPowers of 3 checked: " << powers_checked
              << "\nFirst minimizing stride: " << minimizing_stride
              << "\nAdditive improvement: " << numerator/divisor << "/" << denominator/divisor << "\n";
}
