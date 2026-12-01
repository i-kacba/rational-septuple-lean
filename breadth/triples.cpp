#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

struct Rational { int n, d; };
int isqrt(long long n) {
    int r = static_cast<int>(std::sqrt(static_cast<double>(n)));
    while (1LL * (r + 1) * (r + 1) <= n) ++r;
    while (1LL * r * r > n) --r;
    return r;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const int H = std::atoi(argv[1]);
    if (H < 1 || H > 2000) return 2;
    const int stride = 2 * H + 1;
    const auto index = [&](int n, int d) { return d * stride + n + H; };
    std::vector<int> id((H + 1) * stride, -1), neg;
    std::vector<Rational> values;
    const auto add = [&](int n, int d) {
        if (std::gcd(n, d) != 1) return;
        const int i = static_cast<int>(values.size());
        id[index(n, d)] = i;
        id[index(-n, d)] = i + 1;
        values.push_back({n, d});
        values.push_back({-n, d});
        neg.push_back(i + 1);
        neg.push_back(i);
    };
    for (int h = 1; h <= H; ++h) {
        for (int d = 1; d < h; ++d) add(h, d);
        for (int n = 1; n <= h; ++n) add(n, h);
    }

    // Orient edges toward smaller IDs. Paper 9, Lemma 4 gives all u,v bounds.
    std::vector<std::vector<int>> adj(values.size());
    long long edges = 0;
    for (int i = 0; i < static_cast<int>(values.size()); i += 2) {
        const auto [p, q] = values[i];
        for (int v = 1; v * v <= H * q; ++v) {
            const int v2 = v * v, g = std::gcd(q, v2);
            if (v2 / g > H) continue;
            const int m = static_cast<int>(1LL * H * p * g / q);
            const int low = v2 > m ? isqrt(v2 - m - 1) + 1 : 0;
            const int high = isqrt(v2 + m);
            for (int u = low; u <= high; ++u) {
                if (u == v || std::gcd(u, v) != 1) continue;
                const int A = u * u - v2;
                const int d0 = std::gcd(A, p);
                const long long n = 1LL * (A / d0) * (q / g);
                const long long d = 1LL * (v2 / g) * (p / d0);
                if (std::abs(n) > H || d > H) continue;
                const int j = id[index(static_cast<int>(n), static_cast<int>(d))];
                if (j < 0) return 3;
                if (j < i) adj[i].push_back(j);
                if (neg[j] < neg[i]) adj[neg[i]].push_back(neg[j]);
            }
        }
        for (int k : {i, i + 1}) {
            std::sort(adj[k].begin(), adj[k].end());
            edges += adj[k].size();
        }
    }

    std::ofstream out(argv[2]);
    long long all = 0, classes = 0;
    for (int i = 0; i < static_cast<int>(values.size()); ++i) {
        for (int j : adj[i]) {
            auto a = adj[i].begin(), b = adj[j].begin();
            while (a != adj[i].end() && b != adj[j].end()) {
                if (*a < *b) { ++a; continue; }
                if (*b < *a) { ++b; continue; }
                const int k = *a;
                ++all;
                // Up to negation, choose the positive sign of the last height-ordered value.
                // If both signs of that value occur, the third entry breaks the tie.
                if (i < neg[i] || (j == neg[i] && k < neg[k])) {
                    for (int l : {k, j, i}) out << values[l].n << '/' << values[l].d << ' ';
                    out << '\n';
                    ++classes;
                }
                ++a;
                ++b;
            }
        }
    }
    if (!out || all != classes * 2) return 4;
    std::cout << "H=" << H << " vertices=" << values.size() << " pairs=" << edges
              << " all_triples=" << all << " sign_classes=" << classes << '\n';
}
