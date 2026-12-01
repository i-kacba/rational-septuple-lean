// Count projective fibres of the tri-cubic over a prime or extension field.
// The extension input is the ascending coefficient list of a monic primitive polynomial.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

class Field {
public:
    int p, q, degree;
    uint64_t reciprocal;
    std::vector<int> inverse, logarithm, power;

    Field(int prime, int d, const std::vector<int>& polynomial) : p(prime), q(1), degree(d),
            reciprocal(UINT64_MAX / prime) {
        for (int i = 0; i < d; ++i) q *= p;
        inverse.resize(q);
        inverse[1] = 1;
        if (d == 1) {
            for (int i = 2; i < p; ++i)
                inverse[i] = p - static_cast<int64_t>(p / i) * inverse[p % i] % p;
        } else {
            logarithm.assign(q, -1);
            power.resize(2 * (q - 1));
            int a = 1;
            for (int j = 0; j < q - 1; ++j) {
                assert(logarithm[a] < 0 && a);
                logarithm[a] = j;
                power[j] = power[j + q - 1] = a;
                const int top = a / (q / p);
                a = (a % (q / p)) * p;
                int correction = 0;
                for (int i = d - 1; i >= 0; --i)
                    correction = correction * p + (p - top * polynomial[i] % p) % p;
                a = add(a, correction);
            }
            assert(a == 1);
            for (int i = 1; i < q; ++i) inverse[i] = power[q - 1 - logarithm[i]];
        }
    }

    int add(int a, int b) const {
        if (degree == 1) return a + b < p ? a + b : a + b - p;
        int value = 0, place = 1;
        while (a || b) {
            value += place * ((a % p + b % p) % p);
            a /= p; b /= p; place *= p;
        }
        return value;
    }
    int mul(int a, int b) const {
        if (degree == 1) {
            const uint64_t product = static_cast<uint64_t>(a) * b;
            const uint64_t quotient = (static_cast<__uint128_t>(product) * reciprocal) >> 64;
            const int remainder = static_cast<int>(product - quotient * p);
            return remainder < p ? remainder : remainder - p;
        }
        return a && b ? power[logarithm[a] + logarithm[b]] : 0;
    }
    int neg(int a) const { return mul(p - 1, a); }
    int integer(int a) const { return (a % p + p) % p; }
};

int count(const Field& f) {
    std::vector<int> depressed(f.q), square(f.q), cube(f.q);
    for (int z = 0; z < f.q; ++z) {
        const int z2 = f.mul(z,z), z3 = f.mul(z,z2), denominator = f.add(z,1);
        ++square[z2]; ++cube[z3];
        if (denominator) ++depressed[f.mul(f.neg(z3),f.inverse[denominator])];
    }
    auto coefficient = [&](int x, int a, int b, int c, int d) {
        return f.add(f.mul(f.add(f.mul(f.add(f.mul(f.integer(a),x),f.integer(b)),x),
                                  f.integer(c)),x),f.integer(d));
    };
    // At x=infinity the fibre is 3*y*w*(y+w)=0.
    int total = 3;
    for (int x = 0; x < f.q; ++x) {
        const int a = coefficient(x,0,1,1,0), b = coefficient(x,3,1,-3,-1);
        const int c = coefficient(x,3,-6,-2,3), d = coefficient(x,0,-4,6,-2);
        if (!a) {
            ++total;
            if (b) total += square[f.add(f.mul(c,c),f.neg(f.mul(4,f.mul(b,d))))];
            else total += c ? 1 : (d ? 0 : f.q);
            continue;
        }
        // After translating the monic cubic write it as z^3 + P*z + Q.
        const int h = f.mul(b,f.inverse[f.mul(3,a)]);
        const int c1 = f.mul(c,f.inverse[a]), h2 = f.mul(h,h);
        const int P = f.add(c1,f.neg(f.mul(3,h2)));
        const int Q = f.add(f.mul(d,f.inverse[a]),f.mul(h,f.add(f.mul(2,h2),f.neg(c1))));
        if (!P) total += cube[f.neg(Q)];
        else if (!Q) total += 1 + square[f.neg(P)];
        else total += depressed[f.mul(P,f.mul(f.mul(P,P),f.inverse[f.mul(Q,Q)]))];
    }
    return total;
}

int main() {
    int p, d;
    while (std::cin >> p >> d) {
        assert(p >= 5);
        std::vector<int> polynomial(d);
        if (d > 1) for (int& c : polynomial) std::cin >> c;
        std::cout << p << ' ' << d << ' ' << count(Field(p,d,polynomial)) << '\n';
    }
}
