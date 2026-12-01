#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// For p = 3 mod 4 and integral t, a rational reflected pair has
// integral entries. Reductions may coincide or vanish.
using Mask = std::uint64_t;
using Board = std::array<int, 7>;
using Orbit = std::array<int, 2>;
using Entry = std::array<int, 2>; // homogeneous numerator and denominator

static bool is_prime(int p) {
    for (int j = 3; j * j <= p; j += 2)
        if (p % j == 0) return false;
    return true;
}

static bool regular(const Board &board, int labels, int p) {
    int e[6]{1, 0, 0, 0, 0, 0};
    int size = 0;
    for (int j = 0; j < 7; ++j) {
        if (!(labels & (1 << j))) continue;
        for (int k = ++size; k > 0; --k)
            e[k] = (e[k] + board[j] * e[k-1]) % p;
    }
    int h = e[1] - e[5];
    return (h * h - 4 * (1 + e[2] + e[4])) % p == 0;
}

static bool normalized_regular(const std::array<Entry, 7> &board, int labels,
                               int D, int p) {
    long e[6]{1, 0, 0, 0, 0, 0};
    int size = 0;
    for (int j = 0; j < 7; ++j) {
        if (!(labels & (1 << j))) continue;
        auto [n, d] = board[j];
        for (int k = ++size; k > 0; --k) e[k] = (d*e[k] + n*e[k-1]) % p;
        e[0] = d*e[0] % p;
    }
    long D2 = long(D) * D % p;
    long dpart = 4*e[0]*(D2*e[0] + D*e[2] + e[4]) % p;
    long h = (D2*e[1] - e[5]) % p;
    long val = size == 4 ? D*e[1]*e[1] - dpart : h*h - D2*D*dpart;
    return val % p == 0;
}

static int index(int a, int b, int c, int marks) {
    return (a * marks + b) * marks + c;
}

template <typename Test>
static Mask row_mask(Test test, int marks, const std::vector<Mask> &rows) {
    std::array<int, 56> present;
    int n = 0;
    for (int j = 0; j < marks; ++j)
        if (test(j)) present[n++] = j;
    Mask hit = 0;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            for (int c = b + 1; c < n; ++c)
                hit |= rows[index(present[a], present[b], present[c], marks)];
    return hit;
}

static std::vector<Mask> sieve_normalized_prime(int p, const std::vector<int> &blocks,
                                               const std::vector<Mask> &rows, Mask full,
                                               const std::vector<int> &square,
                                               const std::vector<int> &inverse) {
    std::vector<Mask> allowed(p + 1);
    allowed[0] = allowed[p] = full;
    for (int t = 1; t <= p / 2; ++t) {
        int h2 = (1 + t * t) % p;
        if (!h2) {
            allowed[t] = allowed[p-t] = full;
            continue;
        }
        if (!square[h2]) continue;
        int L = inverse[h2], D = L * (1+p-L) % p;
        std::vector<std::array<Entry, 2>> pairs;
        auto edge = [&](Entry a, Entry b) {
            return square[(long(D)*a[1]*b[1] + a[0]*b[0]) % p];
        };
        Entry axis{1+p-L, 1};
        for (int u = 0; u < p; ++u) {
            if (!square[u] || (u && L * inverse[u] % p < u)) continue;
            Entry a{(u+p-L)%p, 1}, b{L*(1+p-u)%p, u};
            if (edge(a,b) && edge(a,axis) && edge(b,axis)) pairs.push_back({a,b});
        }
        std::vector<int> compatible(pairs.size() * pairs.size(), 1);
        for (unsigned i = 0; i < pairs.size(); ++i)
            for (unsigned j = i; j < pairs.size(); ++j)
                for (Entry a : pairs[i])
                    for (Entry b : pairs[j])
                        compatible[i * pairs.size() + j] &= edge(a,b);
        Mask hit = 0;
        for (unsigned i = 0; i < pairs.size() && hit != full; ++i)
            for (unsigned j = i; j < pairs.size() && hit != full; ++j) {
                if (!compatible[i * pairs.size() + j]) continue;
                for (unsigned k = j; k < pairs.size() && hit != full; ++k) {
                    if (!compatible[i * pairs.size() + k] || !compatible[j * pairs.size() + k])
                        continue;
                    std::array<Entry, 7> board{axis,pairs[i][0],pairs[i][1],
                                              pairs[j][0],pairs[j][1],pairs[k][0],pairs[k][1]};
                    hit |= row_mask([&](int j) {
                        return normalized_regular(board, blocks[j], D, p);
                    }, blocks.size(), rows);
                }
            }
        allowed[t] = allowed[p-t] = hit;
    }
    return allowed;
}

static std::vector<Mask> sieve_prime(int p, const std::vector<int> &blocks,
                                    const std::vector<Mask> &rows, Mask full) {
    std::vector<int> square(p), inverse(p);
    for (int i = 0; i < p; ++i) square[i * i % p] = 1;
    inverse[1] = 1;
    for (int i = 2; i < p; ++i) inverse[i] = p - (p / i) * inverse[p % i] % p;
    if (p % 4 == 1) return sieve_normalized_prime(p, blocks, rows, full, square, inverse);
    const int marks = blocks.size();
    std::vector<Mask> allowed(p + 1);
    allowed[p] = full; // Projective infinity: keep conservatively.
    for (int t = 0; t <= p / 2; ++t) {
        if (!square[(1 + t * t) % p]) continue;
        std::vector<Orbit> pairs;
        for (int a = 0; a < p; ++a) {
            int spoke = (1 + t * a) % p;
            if (!spoke || !square[spoke]) continue;
            int b = (t - a + p) * inverse[spoke] % p;
            if (b < a || !square[(1 + t * b) % p] || !square[(1 + a * b) % p])
                continue;
            pairs.push_back({a, b});
        }
        std::vector<int> compatible(pairs.size() * pairs.size(), 1);
        for (unsigned i = 0; i < pairs.size(); ++i)
            for (unsigned j = i; j < pairs.size(); ++j)
                for (int a : pairs[i])
                    for (int b : pairs[j])
                        compatible[i * pairs.size() + j] &= square[(1 + a * b) % p];
        Mask hit = 0;
        for (unsigned i = 0; i < pairs.size() && hit != full; ++i)
            for (unsigned j = i; j < pairs.size() && hit != full; ++j) {
                if (!compatible[i * pairs.size() + j]) continue;
                for (unsigned k = j; k < pairs.size() && hit != full; ++k) {
                    if (!compatible[i * pairs.size() + k] || !compatible[j * pairs.size() + k])
                        continue;
                    Board board{t, pairs[i][0], pairs[i][1], pairs[j][0],
                                pairs[j][1], pairs[k][0], pairs[k][1]};
                    hit |= row_mask([&](int j) {
                        return regular(board, blocks[j], p);
                    }, marks, rows);
                }
            }
        allowed[t] = allowed[(p - t) % p] = hit;
    }
    return allowed;
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    const int height = std::stoi(argv[1]);
    const int max_prime = std::stoi(argv[2]);
    int marks, count;
    if (!(std::cin >> marks >> count) || count < 1 || count > 63) return 1;
    std::vector<int> blocks(marks);
    for (int &block : blocks) std::cin >> block;
    std::vector<Mask> rows(marks * marks * marks);
    for (int row = 0; row < count; ++row) {
        int size;
        std::cin >> size;
        for (int i = 0; i < size; ++i) {
            int a, b, c;
            std::cin >> a >> b >> c;
            rows[index(a, b, c, marks)] |= Mask{1} << row;
        }
    }
    const Mask full = (Mask{1} << count) - 1;
    std::vector<int> primes;
    std::vector<std::vector<Mask>> allowed, inverse;
    for (int p = 3; p <= max_prime; p += 2) {
        if (!is_prime(p)) continue;
        primes.push_back(p);
        allowed.push_back(sieve_prime(p, blocks, rows, full));
        std::vector<Mask> inv(p);
        inv[1] = 1;
        for (int i = 2; i < p; ++i) inv[i] = p - (p / i) * inv[p % i] % p;
        inverse.push_back(inv);
        std::cerr << "prime " << p << " remaining finite residues";
        for (int row = 0; row < count; ++row) {
            int total = 0;
            for (int i = 0; i < p; ++i) total += (allowed.back()[i] >> row) & 1;
            std::cerr << ' ' << total;
        }
        std::cerr << '\n';
    }
    std::uint64_t axes = 0;
    for (long m = 2; 2 * m - 1 <= height; ++m)
        for (long n = 1 + (m % 2); n < m && 2 * m * n <= height; n += 2) {
            long a = m * m - n * n, b = 2 * m * n;
            if (a > height || std::gcd(m, n) != 1) continue;
            for (int flip = 0; flip < 2; ++flip, std::swap(a, b)) {
                ++axes;
                Mask valid = full;
                for (unsigned j = 0; j < primes.size() && valid; ++j) {
                    int p = primes[j], denominator = b % p;
                    int r = denominator ? (a % p) * inverse[j][denominator] % p : p;
                    valid &= allowed[j][r];
                }
                if (valid) std::cout << a << ' ' << b << ' ' << valid << '\n';
            }
        }
    std::cerr << "axes " << axes << '\n';
}
