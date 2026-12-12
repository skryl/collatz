// A trit pair-difference norm certificate. Compile with g++ -O3 -std=c++17.
// The floating search is only a source of candidates. The test below
// uses exact integers and fails if even one row cannot be certified.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
vector<float> solve(int d, int rounds, float p, bool lift, vector<float> V) {
    float b = 1 - p;
    int R = 1;
    for (int j = 0; j < d; ++j)
        R *= 3;
    int N = 3 * R, K = 2 * R / 3, Q = 49;
    if (V.empty())
        V.assign(K * R, 1.);
    vector<float> lifted(lift ? 9 * K * R : 0), H((K + Q + 2) * R), E(N), O(N), E0(N), O0(N);
    vector<int> B(K + Q + 2);
    B[0] = 1;
    while (4 * B[0] % N != 1)
        ++B[0];
    for (int i = 1; i < (int)B.size(); ++i)
        B[i] = 2 * B[i - 1] % N;
    for (int round = 0; round < rounds; ++round) {
        fill(H.begin(), H.begin() + 2 * R, 0.);
        auto update = [&](float *h, float *h2, int k, int a) {
            int j = (a + 1) / 3, kk = ((k + K) % K) * R;
            for (int i = 0; i < R; ++i)
                h[i] = 3 * p * V[kk + (j + i >= R ? j + i - R : j + i)] + b * b * h2[i];
        };
        for (int k = -42; k < -2; ++k) {
            int a = 1;
            while (2 * a % N != 1)
                ++a;
            int aa = 1;
            for (int i = 0; i < -k; ++i)
                aa = (int)(1LL * aa * a % N);
            float *h = H.data() + (k & 1) * R;
            update(h, h, k, aa);
        }
        for (int k = -2; k < K + Q; ++k) {
            float *h = H.data() + (k + 2) * R;
            update(h, k < 0 ? h : h - 2 * R, k, B[k + 2]);
        }
        fill(E.begin(), E.end(), 0.);
        fill(O.begin(), O.end(), 0.);

        for (int k = K + Q - 1; k >= 0; --k) {
            const float *h = H.data() + (k + 2) * R;
            const float *h1 = h - R;
            for (int x = 0; x < N; ++x) {
                int l = 2 * x;
                l -= N * (l >= N);
                float u =
                    l % 3 == 1 ? 0. : ((l % 3 == 2) == (k % 2 == 1) ? h[l / 3] : b * h1[l / 3]);
                E0[x] = b * O[l];
                O0[x] = p * u + b * E[l];
            }
            E0.swap(E);
            O0.swap(O);
            if (k >= K)
                continue;
            auto cube = [](float x) { return x * x * x; };
            for (int i = 0; i < R; ++i) {
                float x = E[i], y = E[i + R], z = E[i + 2 * R], a = O[i], h = O[i + R],
                      c = O[i + 2 * R];
                float t0 = cube(x + a) + cube(y + h) + cube(z + c);
                float t1 = cube(x + h) + cube(y + c) + cube(z + a);
                float t2 = cube(x + c) + cube(y + a) + cube(z + h);
                float vv = cbrtf(max(t0, max(t1, t2)) / 3.f);
                if (lift && round + 1 == rounds) {
                    for (int j = 0; j < 3; ++j)
                        for (int l = 0; l < 3; ++l)
                            lifted[(k + K * j) * N + i + l * R] =
                                E[i + (9 + l + (1 - i % 3) * j) % 3 * R] +
                                O[i + (9 + l - (1 + i % 3) * j) % 3 * R];
                }
                float &v = V[k * R + i];
                v = vv;
            }
        }
    }
    return lift ? std::move(lifted) : std::move(V);
}

using U = uint64_t;
using W = __uint128_t;

static void check(bool test) {
    if (!test)
        throw runtime_error("trit certificate failed");
}
constexpr U a = 63, b = 100, c = b - a, cap = 10000000000ULL;
constexpr U top = 3 * cap;
constexpr U multiplier = 1017220; // checked by the Python verifier
static W cube(U x) { return W(x) * x * x; }

int main() {
    const int R = 6561, N = 3 * R, K = 2 * R / 3, Q = 3 * K;
    vector<float> v;
    const int rounds[] = {150, 70, 60, 170};
    for (int i = 0; i < 4; ++i)
        v = solve(i + 5, rounds[i], float(a) / float(b), i < 3, std::move(v));
    check(v.size() == size_t(K * R));
    double mx = *max_element(v.begin(), v.end());
    vector<U> A;
    A.reserve(K * R);
    for (float z : v) {
        check(z > 0 && z <= mx && isfinite(z));
        U value = U(double(z) / mx * double(cap));
        check(value >= 1 && value <= cap);
        A.push_back(value);
    }
    v.clear();
    v.shrink_to_fit();

    // Verification. powers[k mod Q] is 2^k modulo N, for all integers k.
    vector<int> powers(Q);
    int power = 1;
    for (int &u : powers) {
        u = power;
        power = 2 * power % N;
    }
    check(power == 1);
    constexpr int chunk = 256, pad = 60;
    vector<U> H((chunk + pad + 2) * R), Wnext(N, top), Wnow(N);
    U rows = 0;
    for (int end = Q + pad; end > 0;) {
        int start = max(0, end - chunk), first = start - pad;
        fill(H.begin(), H.begin() + 2 * R, top);
        for (int k = first; k < end; ++k) {
            int shift = (powers[(k + Q) % Q] + 1) / 3;
            const U *src = A.data() + R * ((k + K) % K);
            U *row = H.data() + (k - first + 2) * R;
            for (int t = 0; t < R; ++t) {
                U x = src[(t + shift) % R];
                row[t] = (3 * a * b * x + c * c * row[t - 2 * R] + b * b - 1) / (b * b);
                check(row[t] <= top);
            }
        }
        for (int k = end - 1; k >= start; --k) {
            const U *row = H.data() + (k - first + 2) * R;
            for (int x = 0; x < N; ++x) {
                int l = (2 * x) % N, t = l / 3;
                U u = 0;
                if (l % 3 != 1)
                    u = ((l % 3 == 2) == (k % 2 == 1)) ? row[t] : (c * row[t - R] + b - 1) / b;
                Wnow[x] = (a * u + c * Wnext[l] + b - 1) / b;
                check(Wnow[x] <= top);
            }
            if (k < Q)
                for (int x = 0; x < R; ++x) {
                    W s = cube(Wnow[x]) + cube(Wnow[x + R]) + cube(Wnow[x + 2 * R]);
                    W t = cube(A[(k % K) * R + x]);
                    check(1000000 * s <= 3 * multiplier * t);
                    ++rows;
                }
            Wnow.swap(Wnext);
        }
        end = start;
    }
    check(rows == U(Q) * R);
    printf("p %llu/%llu order 3 depth 8 entries %d rows %llu multiplier %llu/1000000\n",
           (unsigned long long)a, (unsigned long long)b, K * R, (unsigned long long)rows,
           (unsigned long long)multiplier);
}
