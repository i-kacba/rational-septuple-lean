// nearmiss: modular sieve for "3 of 4" RegularSeven near misses over 0<u<v<1, Farey order H.
// Conditions (homogeneous forms in p,q,r,s; u=p/q, v=r/s):
//   C1 = 2AB X (1+ab), C2 = 2AB Y (1-ab), C3 = (XY)^2-(WAB)^2 (1-d^2),
//   V1,V2 = Y (X^2 Y -+ W (q^2s^2-p^2r^2) AB)   (1 -+ c1 d),  c1=(a+b)/(1+ab)
//   V3,V4 = X (Y^2 X -+ W (q^2r^2-p^2s^2) AB)   (1 -+ c2 d),  c2=(a-b)/(1-ab)
// with A=p^2+q^2, B=r^2+s^2, X=p^2r^2+q^2s^2, Y=p^2s^2+q^2r^2, W=2pqrs.
// Alive: (C1&C2&C3) or (>=2 of C1,C2,C3 and some Vi).  Candidates surviving all primes are printed
// with their mod-p pass mask; exact verification is done in Python.  Usage: nearmiss H nproc tid
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

static const int PR[] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
                         101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199};
static const int KP = sizeof(PR) / sizeof(int);
static const int KR = 12;  // residues stored for the first KR primes

struct Tab { int l; vector<int> inv; vector<uint8_t> m; };

static Tab mk(int l) {
    Tab t; t.l = l; t.inv.assign(l, 0);
    for (int x = 1; x < l; x++) for (int y = 1; y < l; y++) if (x * y % l == 1) { t.inv[x] = y; break; }
    vector<char> sq(l, 0);
    for (long x = 0; x < l; x++) sq[x * x % l] = 1;
    t.m.assign((l + 1) * (l + 1), 0);
    for (int ru = 0; ru <= l; ru++) for (int rv = 0; rv <= l; rv++) {
        long p = ru < l ? ru : 1, q = ru < l ? 1 : 0, r = rv < l ? rv : 1, s = rv < l ? 1 : 0;
        auto M = [&](long x) { return ((x % l) + l) % l; };
        long A = M(p * p + q * q), B = M(r * r + s * s);
        long X = M(p * p * r * r + q * q * s * s), Y = M(p * p * s * s + q * q * r * r), W = M(2 * p * q * r * s);
        long AB = M(A * B);
        long C1 = M(2 * AB * X), C2 = M(2 * AB * Y);
        long XY = M(X * Y), WAB = M(W * AB);
        long C3 = M(XY * XY - WAB * WAB);
        long e1 = M(q * q * s * s - p * p * r * r), e2 = M(q * q * r * r - p * p * s * s);
        long X2Y = M(M(X * X) * Y), Y2X = M(M(Y * Y) * X);
        long V1 = M(Y * M(X2Y - M(WAB * e1))), V2 = M(Y * M(X2Y + M(WAB * e1)));
        long V3 = M(X * M(Y2X - M(WAB * e2))), V4 = M(X * M(Y2X + M(WAB * e2)));
        long vals[7] = {C1, C2, C3, V1, V2, V3, V4};
        uint8_t mask = 0;
        for (int k = 0; k < 7; k++) if (sq[vals[k]]) mask |= 1 << k;
        t.m[ru * (l + 1) + rv] = mask;
    }
    return t;
}

int main(int argc, char **argv) {
    int H = atoi(argv[1]), NP = atoi(argv[2]), TID = atoi(argv[3]);
    vector<pair<uint32_t, uint32_t>> L;
    { long a = 0, b = 1, c = 1, d = H; while (!(c == 1 && d == 1)) { L.push_back({(uint32_t)c, (uint32_t)d}); long k = (H + b) / d; long e = k * c - a, f = k * d - b; a = c; b = d; c = e; d = f; } }
    long N = L.size();
    vector<Tab> T; for (int k = 0; k < KP; k++) T.push_back(mk(PR[k]));
    int THR = argc > 4 ? atoi(argv[4]) : 3;
    bool alive[128];
    for (int m = 0; m < 128; m++) {
        int c = (m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1);
        alive[m] = (c + ((m >> 3) ? 1 : 0)) >= THR;
    }
    auto res = [&](int k, uint32_t p, uint32_t q) { int l = PR[k]; int qm = q % l; return qm == 0 ? l : (int)((u64)(p % l) * T[k].inv[qm] % l); };
    vector<uint8_t> R((size_t)N * KR);
    for (long i = 0; i < N; i++) for (int k = 0; k < KR; k++) R[(size_t)i * KR + k] = res(k, L[i].first, L[i].second);
    u64 cand = 0;
    for (long i = TID; i < N; i += NP) {
        const uint8_t *ru = &R[(size_t)i * KR];
        int ruE[KP];
        for (int k = 0; k < KP; k++) ruE[k] = k < KR ? ru[k] : res(k, L[i].first, L[i].second);
        for (long j = i + 1; j < N; j++) {
            const uint8_t *rv = &R[(size_t)j * KR];
            uint8_t m = 127;
            int k = 0;
            for (; k < KR; k++) { m &= T[k].m[ruE[k] * (PR[k] + 1) + rv[k]]; if (!alive[m]) break; }
            if (k < KR) continue;
            for (; k < KP; k++) { m &= T[k].m[ruE[k] * (PR[k] + 1) + res(k, L[j].first, L[j].second)]; if (!alive[m]) break; }
            if (k < KP) continue;
            cand++;
            printf("%u %u %u %u %d\n", L[i].first, L[i].second, L[j].first, L[j].second, m);
        }
    }
    fprintf(stderr, "DONE H=%d tid=%d N=%ld candidates=%llu\n", H, TID, N, (unsigned long long)cand);
}
