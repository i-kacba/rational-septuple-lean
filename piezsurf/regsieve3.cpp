// regsieve3: same edge sieve as regsieve.cpp (1+ab and 1-ab squares, 0<u<v<1, Farey order H),
// but for every u the bitset primes are chosen adaptively: from a pool of KP primes take the KS with the
// smallest pass density for u's residue class.  Words are ANDed over the first 4, and only nonzero words
// get the remaining KS-4.  Survivors: all pool primes + extra primes by lookup, then exact __int128 check.
// Usage: regsieve3 H nproc tid out.txt
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef unsigned __int128 u128;

static const int POOL[] = {23, 31, 47, 59, 71, 79, 103, 107, 127, 151, 163, 167, 191, 199};
static const int KP = sizeof(POOL) / sizeof(int);
static const int KS = 6;
static const int EXTRAP[] = {7, 19, 29, 37, 41, 43, 53, 61, 67, 73, 83, 89, 97, 101, 109, 113, 131, 137, 139,
                             149, 157, 173, 179, 181, 193, 197, 211, 223, 227, 229};
static const int KE = sizeof(EXTRAP) / sizeof(int);
static const int BS = 1 << 15;
static const int BW = BS / 64;

struct Fr { uint32_t p, q; };

static vector<Fr> farey(int H) {
    vector<Fr> v; long a = 0, b = 1, c = 1, d = H;
    while (!(c == 1 && d == 1)) {
        v.push_back({(uint32_t)c, (uint32_t)d});
        long k = (H + b) / d; long e = k * c - a, f = k * d - b; a = c; b = d; c = e; d = f;
    }
    return v;
}

struct PrimeTab {
    int l; vector<int> inv; vector<uint8_t> ok; vector<float> dens;
    int res(uint32_t p, uint32_t q) const { int qm = q % l; if (qm == 0) return l; return (int)((u64)(p % l) * inv[qm] % l); }
};

static PrimeTab make_tab(int l) {
    PrimeTab t; t.l = l; t.inv.assign(l, 0);
    for (int x = 1; x < l; x++) for (int y = 1; y < l; y++) if (x * y % l == 1) { t.inv[x] = y; break; }
    vector<char> sq(l, 0);
    for (long x = 0; x < l; x++) sq[x * x % l] = 1;
    t.ok.assign((l + 1) * (l + 1), 0); t.dens.assign(l + 1, 0);
    for (int ru = 0; ru <= l; ru++) {
        int c = 0;
        for (int rv = 0; rv <= l; rv++) {
            long p = ru < l ? ru : 1, q = ru < l ? 1 : 0, r = rv < l ? rv : 1, s = rv < l ? 1 : 0;
            long A = (p * p + q * q) % l, B = (r * r + s * s) % l;
            long X = (p * p % l * (r * r % l) + q * q % l * (s * s % l)) % l;
            long Y = (p * p % l * (s * s % l) + q * q % l * (r * r % l)) % l;
            long base = 2 * A % l * B % l;
            bool o = sq[base * X % l] && sq[base * Y % l];
            t.ok[ru * (l + 1) + rv] = o; c += o;
        }
        t.dens[ru] = (float)c / (l + 1);
    }
    return t;
}

static inline bool issq128(u128 x) {
    if (x == 0) return true;
    long double s = sqrtl((long double)x); u128 r = (u128)s;
    while (r * r > x) r--; while ((r + 1) * (r + 1) <= x) r++;
    return r * r == x;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: regsieve3 H nproc tid out\n"); return 1; }
    int H = atoi(argv[1]), NP = atoi(argv[2]), TID = atoi(argv[3]);
    FILE *out = fopen(argv[4], "w");
    auto t0 = chrono::steady_clock::now();
    vector<Fr> L = farey(H); long N = L.size();
    fprintf(stderr, "H=%d N=%ld\n", H, N);
    vector<PrimeTab> TB, TE;
    for (int k = 0; k < KP; k++) TB.push_back(make_tab(POOL[k]));
    for (int k = 0; k < KE; k++) TE.push_back(make_tab(EXTRAP[k]));
    vector<uint8_t> R((size_t)N * KP);
    for (long i = 0; i < N; i++) for (int k = 0; k < KP; k++) R[(size_t)i * KP + k] = TB[k].res(L[i].p, L[i].q);
    vector<int> off(KP + 1, 0);
    for (int k = 0; k < KP; k++) off[k + 1] = off[k] + POOL[k] + 1;
    vector<u64> BSET((size_t)off[KP] * BW);
    long nblocks = (N + BS - 1) / BS;
    u64 survivors = 0, extra_pass = 0, edges = 0, words2 = 0;
    for (long blk = TID; blk < nblocks; blk += NP) {
        long B0 = blk * BS, B1 = min(N, B0 + (long)BS);
        fill(BSET.begin(), BSET.end(), 0);
        for (int k = 0; k < KP; k++) {
            int l = POOL[k]; const uint8_t *ok = TB[k].ok.data();
            u64 *base = &BSET[(size_t)off[k] * BW];
            for (long j = B0; j < B1; j++) {
                int rv = R[(size_t)j * KP + k];
                long w = (j - B0) >> 6; u64 bit = 1ULL << ((j - B0) & 63);
                for (int ru = 0; ru <= l; ru++) if (ok[ru * (l + 1) + rv]) base[(size_t)ru * BW + w] |= bit;
            }
        }
        for (long i = 0; i < B1 - 1; i++) {
            long start = max(B0, i + 1);
            if (start >= B1) break;
            // choose KS primes with smallest density for this u
            int ord[KP]; float dv[KP];
            for (int k = 0; k < KP; k++) { ord[k] = k; dv[k] = TB[k].dens[R[(size_t)i * KP + k]]; }
            partial_sort(ord, ord + KS, ord + KP, [&](int x, int y) { return dv[x] < dv[y]; });
            const u64 *P[KS];
            for (int t = 0; t < KS; t++) { int k = ord[t]; P[t] = &BSET[((size_t)off[k] + R[(size_t)i * KP + k]) * BW]; }
            long w0 = (start - B0) >> 6, w1 = ((B1 - B0) + 63) >> 6;
            int ue[KE]; bool ue_done = false;
            for (long w = w0; w < w1; w++) {
                u64 x = P[0][w] & P[1][w] & P[2][w] & P[3][w];
                if (!x) continue;
                words2++;
                x &= P[4][w] & P[5][w];
                if (w == w0) x &= ~0ULL << ((start - B0) & 63);
                while (x) {
                    int b = __builtin_ctzll(x); x &= x - 1;
                    long j = B0 + w * 64 + b;
                    survivors++;
                    bool pass = true;
                    for (int t = KS; t < KP && pass; t++) {
                        int k = ord[t];
                        pass = TB[k].ok[R[(size_t)i * KP + k] * (POOL[k] + 1) + R[(size_t)j * KP + k]];
                    }
                    if (!pass) continue;
                    if (!ue_done) { for (int k = 0; k < KE; k++) ue[k] = TE[k].res(L[i].p, L[i].q); ue_done = true; }
                    for (int k = 0; k < KE && pass; k++)
                        pass = TE[k].ok[ue[k] * (TE[k].l + 1) + TE[k].res(L[j].p, L[j].q)];
                    if (!pass) continue;
                    extra_pass++;
                    u128 p = L[i].p, q = L[i].q, r = L[j].p, s = L[j].q;
                    u128 A = p * p + q * q, B = r * r + s * s;
                    u128 X = p * p * r * r + q * q * s * s, Y = p * p * s * s + q * q * r * r;
                    u128 base = 2 * A * B;
                    if (issq128(base * X) && issq128(base * Y)) {
                        edges++;
                        fprintf(out, "%u %u %u %u\n", L[i].p, L[i].q, L[j].p, L[j].q); fflush(out);
                    }
                }
            }
        }
        if (blk % (NP * 20) == TID) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "blk %ld/%ld t=%.0fs words2=%llu surv=%llu extra=%llu edges=%llu\n", blk, nblocks, el,
                    (unsigned long long)words2, (unsigned long long)survivors, (unsigned long long)extra_pass,
                    (unsigned long long)edges);
        }
    }
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "DONE H=%d tid=%d t=%.0fs words2=%llu surv=%llu extra=%llu edges=%llu\n", H, TID, el,
            (unsigned long long)words2, (unsigned long long)survivors, (unsigned long long)extra_pass,
            (unsigned long long)edges);
    fclose(out);
    return 0;
}
