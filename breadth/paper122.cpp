#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>

constexpr int N = 10, D = 6, Pairs = 15, Marks = 6;
struct Field {
    int p;
    uint64_t reciprocal;
    std::vector<int> inverse;
    explicit Field(int prime) : p(prime), reciprocal((1ULL << 32) / p), inverse(p) {
        inverse[1] = 1;
        for (int a = 2; a < p; ++a) inverse[a] = p - mul(p / a, inverse[p % a]);
    }
    int add(int a, int b) const { int s = a + b; return s >= p ? s - p : s; }
    int sub(int a, int b) const { int s = a - b; return s < 0 ? s + p : s; }
    int mul(int a, int b) const {
        const uint64_t v = uint64_t(a)*b;
        const int r = static_cast<int>(v - ((v*reciprocal) >> 32)*p);
        return r >= p ? r - p : r;
    }
};

struct Interpolation {
    const Field& f;
    std::array<int, Marks> x;
    int left[Pairs][Pairs]{};
    int steps[Pairs][Pairs][D]{};
    int rhs[Pairs][D]{};
    int sum = 0;
    int mask = 0;
    int xn[Marks][4]{};

    Interpolation(const Field& f, std::istream& in) : f(f) {
        for (int i = 0; i < Marks; ++i) {
            in >> x[i];
            sum = f.add(sum, x[i]);
            xn[i][0] = 1;
            for (int k = 1; k < 4; ++k) xn[i][k] = f.mul(xn[i][k-1], x[i]);
        }
        int a[Pairs][N], d[Pairs][D];
        int row = 0;
        for (int i = 0; i < Marks; ++i) for (int j = i+1; j < Marks; ++j) {
            int root;
            in >> root;
            auto sym = [&](int u, int v) {
                int value = f.mul(xn[i][u], xn[j][v]);
                if (u != v) value = f.add(value, f.mul(xn[i][v], xn[j][u]));
                return value;
            };
            for (int u = 0, k = 0; u < 4; ++u) for (int v = u; v < 4; ++v)
                a[row][k++] = sym(u, v);
            for (int u = 0, k = 0; u < 3; ++u) for (int v = u; v < 3; ++v)
                d[row][k++] = f.mul(root, sym(u, v));
            left[row][row] = 1;
            ++row;
        }
        for (int k = 0; k < N; ++k) {
            int j = k;
            while (j < Pairs && a[j][k] == 0) ++j;
            if (j == Pairs) std::abort();
            std::swap(a[k], a[j]);
            std::swap(left[k], left[j]);
            const int inv = f.inverse[a[k][k]];
            for (int& v : a[k]) v = f.mul(v, inv);
            for (int& v : left[k]) v = f.mul(v, inv);
            for (j = 0; j < Pairs; ++j) {
                if (j == k) continue;
                const int t = a[j][k];
                for (int i = k; i < N; ++i) a[j][i] = f.sub(a[j][i], f.mul(t, a[k][i]));
                for (int i = 0; i < Pairs; ++i) left[j][i] = f.sub(left[j][i], f.mul(t, left[k][i]));
            }
        }
        for (int e = 0; e < Pairs; ++e) for (int r = 0; r < Pairs; ++r)
            for (int c = 0; c < D; ++c) {
                const int v = f.mul(left[r][e], d[e][c]);
                rhs[r][c] = f.add(rhs[r][c], v);
                steps[e][r][c] = f.add(v, v);
            }
    }
    void apply(int target) {
        int changed = mask ^ target;
        while (changed) {
            const int e = __builtin_ctz(unsigned(changed));
            changed &= changed - 1;
            const bool negative = target & (1 << e);
            for (int r = 0; r < Pairs; ++r) for (int c = 0; c < D; ++c)
                rhs[r][c] = negative ? f.sub(rhs[r][c], steps[e][r][c]) : f.add(rhs[r][c], steps[e][r][c]);
        }
        mask = target;
    }

    // 0 rejects over Q, 1 needs exact replay, 2 has deficient rank modulo p.
    int test() const {
        int a[Pairs-N][D], pivot[Pairs-N], rank = 0;
        for (int r = N; r < Pairs; ++r) std::copy(rhs[r], rhs[r]+D, a[r-N]);
        for (int c = 0; c < D && rank < Pairs-N; ++c) {
            int r = rank;
            while (r < Pairs-N && a[r][c] == 0) ++r;
            if (r == Pairs-N) continue;
            std::swap(a[r], a[rank]);
            pivot[rank] = c;
            const int inv = f.inverse[a[rank][c]];
            for (int k = c+1; k < D; ++k) a[rank][k] = f.mul(a[rank][k], inv);
            for (r = rank+1; r < Pairs-N; ++r) {
                int t = a[r][c];
                for (int k = c+1; k < D; ++k) a[r][k] = f.sub(a[r][k], f.mul(t, a[rank][k]));
            }
            ++rank;
        }
        if (rank != Pairs-N) return 2;
        int d[D]{}, c0 = 0;
        while (c0 < Pairs-N && pivot[c0] == c0) ++c0;
        d[c0] = 1;
        for (int r = rank-1; r >= 0; --r) {
            int s = 0;
            for (int c = pivot[r]+1; c < D; ++c) s = f.add(s, f.mul(a[r][c], d[c]));
            d[pivot[r]] = f.sub(0, s);
        }
        int n[N]{};
        for (int r = 0; r < N; ++r) for (int c = 0; c < D; ++c)
            n[r] = f.add(n[r], f.mul(rhs[r][c], d[c]));

        int ref_u = 0, ref_v = 0;
        bool have_ref = false;
        for (int i = 0; i < Marks; ++i) {
            const auto v = xn[i];
            auto dot = [&](const int* a, const int* indices, int len) {
                int s = 0;
                for (int k = 0; k < len; ++k) s = f.add(s, f.mul(a[indices[k]], v[k]));
                return s;
            };
            const int pi[] = {3, 6, 8, 9}, ni[] = {2, 5, 7, 8}, di[] = {2, 4, 5};
            const int p = dot(n, pi, 4), w = dot(n, ni, 4), b = dot(d, di, 3);
            const int V = f.mul(p, p);
            const int U = f.sub(f.add(f.mul(f.add(p, p), w), f.mul(f.sub(sum, x[i]), V)),
                                f.mul(x[i], f.mul(b, b)));
            if (!have_ref && (U || V)) {
                ref_u = U;
                ref_v = V;
                have_ref = true;
            } else if (have_ref && f.mul(U, ref_v) != f.mul(V, ref_u)) {
                return 0;
            }
        }
        return 1;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    int id, signs, p, modulo = std::atoi(argv[3]), rem = std::atoi(argv[4]);
    std::map<int, Field> fields;
    long long total = 0, jumps1 = 0, jumps2 = 0, survived = 0;
    while (in >> id >> signs >> p) {
        const Field& f = fields.try_emplace(p, p).first->second;
        Interpolation first(f, in);
        in >> p;
        const Field& g = fields.try_emplace(p, p).first->second;
        Interpolation second(g, in);
        if (id % modulo != rem) continue;
        // Hold the first nonzero root positive, enumerate the other signs in Gray order.
        signs &= signs-1;
        std::vector<int> bits;
        while (signs) {
            bits.push_back(__builtin_ctz(unsigned(signs)));
            signs &= signs-1;
        }
        const unsigned limit = 1U << bits.size();
        int mask = 0;
        for (unsigned i = 0; i < limit; ++i) {
            if (i) mask ^= 1 << bits[__builtin_ctz(i)];
            first.apply(mask);
            ++total;
            int result = first.test();
            if (result == 2) {
                ++jumps1;
                second.apply(mask);
                result = second.test();
                if (result == 2) ++jumps2;
            }
            if (result) {
                ++survived;
                out << id << ' ' << mask << ' ' << result << '\n';
            }
        }
    }
    std::cout << "signed_kernels=" << total << " rank_drop_p1=" << jumps1
              << " rank_drop_both=" << jumps2 << " replay=" << survived << '\n';
}
