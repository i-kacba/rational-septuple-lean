// regsieve: enumerate all "edges" (u,v), 0<u<v<1, u=p/q, v=r/s with q,s <= H (Farey order H),
// such that 1+ab and 1-ab are both rational squares, where a=(1-u^2)/(1+u^2), b=(1-v^2)/(1+v^2).
// Homogeneous forms (gcd(p,q)=gcd(r,s)=1):
//   F1 = 2(p^2+q^2)(r^2+s^2)(p^2 r^2+q^2 s^2)   ~ 1+ab
//   F2 = 2(p^2+q^2)(r^2+s^2)(p^2 s^2+q^2 r^2)   ~ 1-ab
// Both are bihomogeneous of even degree, so squareness mod l depends only on u,v in P^1(F_l).
// Edges are invariant under u->1/u, v->1/v (a->-a: F1<->F2) and u<->v, so (0,1)^2 with u<v is complete.
// Method: Farey list sorted by value; v processed in blocks of BS; for each block and each sieve prime l
// and each residue class rho of u, a bitset over the block; AND over K primes, then extra primes by
// table lookup, then exact __int128 check.  Usage: regsieve H nproc tid out.txt
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;

static const int BITP[] = {23, 31, 47, 59, 71, 79, 103, 107};
static const int KB = sizeof(BITP) / sizeof(int);
static const int EXTRAP[] = {7, 19, 29, 37, 41, 43, 53, 61, 67, 73, 83, 89, 97, 101, 109, 113, 127, 131,
                             137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199};
static const int KE = sizeof(EXTRAP) / sizeof(int);
static const int BS = 1 << 15;   // v block size (bits)
static const int BW = BS / 64;   // words per block bitset

struct Fr { uint32_t p, q; };

static vector<Fr> farey(int H) {
    vector<Fr> v;
    long a = 0, b = 1, c = 1, d = H;
    while (!(c == 1 && d == 1)) {
        v.push_back({(uint32_t)c, (uint32_t)d});
        long k = (H + b) / d;
        long e = k * c - a, f = k * d - b;
        a = c; b = d; c = e; d = f;
    }
    return v;
}

struct PrimeTab {
    int l;
    vector<int> inv;
    vector<uint8_t> ok;  // (l+1)*(l+1): ok[ru*(l+1)+rv]
    int res(uint32_t p, uint32_t q) const {
        int qm = q % l;
        if (qm == 0) return l;
        return (int)((u64)(p % l) * inv[qm] % l);
    }
};

static PrimeTab make_tab(int l) {
    PrimeTab t; t.l = l; t.inv.assign(l, 0);
    for (int x = 1; x < l; x++) for (int y = 1; y < l; y++) if (x * y % l == 1) { t.inv[x] = y; break; }
    vector<char> sq(l, 0);
    for (int x = 0; x < l; x++) sq[(long)x * x % l] = 1;  // includes 0
    t.ok.assign((l + 1) * (l + 1), 0);
    for (int ru = 0; ru <= l; ru++) for (int rv = 0; rv <= l; rv++) {
        long p = ru < l ? ru : 1, q = ru < l ? 1 : 0, r = rv < l ? rv : 1, s = rv < l ? 1 : 0;
        long A = (p * p + q * q) % l, B = (r * r + s * s) % l;
        long X = (p * p % l * (r * r % l) + q * q % l * (s * s % l)) % l;
        long Y = (p * p % l * (s * s % l) + q * q % l * (r * r % l)) % l;
        long base = 2 * A % l * B % l;
        long F1 = base * X % l, F2 = base * Y % l;
        t.ok[ru * (l + 1) + rv] = sq[F1] && sq[F2];
    }
    return t;
}

static inline bool issq128(u128 x, u64 *root = nullptr) {
    if (x == 0) { if (root) *root = 0; return true; }
    long double s = sqrtl((long double)x);
    u128 r = (u128)s;
    while (r * r > x) r--;
    while ((r + 1) * (r + 1) <= x) r++;
    if (root) *root = (u64)r;
    return r * r == x;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: regsieve H nproc tid out\n"); return 1; }
    int H = atoi(argv[1]), NP = atoi(argv[2]), TID = atoi(argv[3]);
    FILE *out = fopen(argv[4], "w");
    auto t0 = chrono::steady_clock::now();
    vector<Fr> L = farey(H);
    long N = L.size();
    fprintf(stderr, "H=%d N=%ld fractions in (0,1)\n", H, N);
    vector<PrimeTab> TB, TE;
    for (int k = 0; k < KB; k++) TB.push_back(make_tab(BITP[k]));
    for (int k = 0; k < KE; k++) TE.push_back(make_tab(EXTRAP[k]));
    // residues of all fractions mod bitset primes
    vector<uint8_t> R((size_t)N * KB);
    for (long i = 0; i < N; i++) for (int k = 0; k < KB; k++) R[(size_t)i * KB + k] = TB[k].res(L[i].p, L[i].q);
    // block bitsets: for prime k, residue class ru: BW words
    vector<int> off(KB + 1, 0);
    for (int k = 0; k < KB; k++) off[k + 1] = off[k] + (BITP[k] + 1);
    vector<u64> BSET((size_t)off[KB] * BW);
    long nblocks = (N + BS - 1) / BS;
    u64 survivors = 0, extra_pass = 0, edges = 0;
    vector<uint8_t> ue(KE);
    for (long blk = TID; blk < nblocks; blk += NP) {
        long B0 = blk * BS, B1 = min(N, B0 + (long)BS);
        fill(BSET.begin(), BSET.end(), 0);
        for (int k = 0; k < KB; k++) {
            int l = BITP[k];
            const uint8_t *ok = TB[k].ok.data();
            for (long j = B0; j < B1; j++) {
                int rv = R[(size_t)j * KB + k];
                long w = (j - B0) >> 6; u64 bit = 1ULL << ((j - B0) & 63);
                for (int ru = 0; ru <= l; ru++)
                    if (ok[ru * (l + 1) + rv]) BSET[((size_t)off[k] + ru) * BW + w] |= bit;
            }
        }
        for (long i = 0; i < B1 - 1; i++) {
            long start = max(B0, i + 1);
            if (start >= B1) break;
            const u64 *P[KB];
            for (int k = 0; k < KB; k++) P[k] = &BSET[((size_t)off[k] + R[(size_t)i * KB + k]) * BW];
            long w0 = (start - B0) >> 6, w1 = ((B1 - B0) + 63) >> 6;
            bool ue_done = false;
            // chunked AND: 4 words at a time so the compiler can use 256-bit vectors
            long wq = w0 & ~3L;
            for (long wc = wq; wc < w1; wc += 4) {
                u64 xs[4]; u64 any = 0;
                for (int t = 0; t < 4; t++) {
                    long w = wc + t;
                    u64 x = (w < w1) ? (P[0][w] & P[1][w] & P[2][w] & P[3][w] & P[4][w] & P[5][w] & P[6][w] & P[7][w]) : 0;
                    if (w < w0) x = 0;
                    xs[t] = x; any |= x;
                }
                if (!any) continue;
              for (int t = 0; t < 4; t++) {
                long w = wc + t;
                u64 x = xs[t];
                if (!x) continue;
                if (w == w0) x &= ~0ULL << ((start - B0) & 63);
                long jmax = B1 - B0;
                while (x) {
                    int b = __builtin_ctzll(x); x &= x - 1;
                    long j = B0 + w * 64 + b;
                    if (j - B0 >= jmax) break;
                    survivors++;
                    if (!ue_done) { for (int k = 0; k < KE; k++) ue[k] = TE[k].res(L[i].p, L[i].q); ue_done = true; }
                    bool pass = true;
                    for (int k = 0; k < KE && pass; k++) {
                        int rv = TE[k].res(L[j].p, L[j].q);
                        pass = TE[k].ok[ue[k] * (TE[k].l + 1) + rv];
                    }
                    if (!pass) continue;
                    extra_pass++;
                    u128 p = L[i].p, q = L[i].q, r = L[j].p, s = L[j].q;
                    u128 A = p * p + q * q, B = r * r + s * s;
                    u128 X = p * p * r * r + q * q * s * s, Y = p * p * s * s + q * q * r * r;
                    u128 base = 2 * A * B;
                    if (issq128(base * X) && issq128(base * Y)) {
                        edges++;
                        fprintf(out, "%u %u %u %u\n", L[i].p, L[i].q, L[j].p, L[j].q);
                        fflush(out);
                    }
                }
              }
            }
        }
        if (blk % (NP * 20) == TID) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "blk %ld/%ld t=%.0fs surv=%llu extra=%llu edges=%llu\n", blk, nblocks, el,
                    (unsigned long long)survivors, (unsigned long long)extra_pass, (unsigned long long)edges);
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "DONE H=%d tid=%d t=%.0fs surv=%llu extra=%llu edges=%llu\n", H, TID, el,
            (unsigned long long)survivors, (unsigned long long)extra_pass, (unsigned long long)edges);
    fclose(out);
    return 0;
}
