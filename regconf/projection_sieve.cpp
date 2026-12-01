// Enumerate reduced fractions in a box using projective residue conditions.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using Word = std::uint64_t;

struct Prime {
    int p;
    std::string allowed; // finite residues 0..p-1, then infinity
    bool simple_pole = true; // v_p of a denominator can be exactly one
    std::vector<std::uint8_t> pairs;
    std::vector<Word> words;
    double density;
    std::uint32_t reciprocal;

    std::uint32_t block_index(std::uint32_t b) const {
        std::uint32_t approximate = (std::uint64_t(b) * reciprocal) >> 32;
        std::uint32_t rest = b - approximate * p;
        return rest >= unsigned(p) ? rest - p : rest;
    }
};

struct Wheel {
    int period = 1;
    double density = 1;
    std::vector<const Prime*> primes;
    std::vector<Word> words;
    std::vector<std::vector<int>> nonzero;
};

int residue(int n, int p) {
    int r = n % p;
    return r < 0 ? r + p : r;
}

void prepare(Prime& prime, int first) {
    int p = prime.p;
    prime.reciprocal = (Word(1) << 32) / p;
    prime.pairs.resize(p * p);
    prime.words.resize(p * p);
    for (int q = 0; q < p; ++q) {
        auto row = prime.pairs.begin() + q * p;
        if (q == 0) {
            std::fill(row + 1, row + p, prime.allowed[p] == '1');
        } else {
            for (int a = 0; a < p; ++a) {
                row[(a * q) % p] = prime.allowed[a] == '1';
            }
        }
        int n = residue(first, p);
        for (int b = 0; b < p; ++b) {
            Word mask = 0;
            for (int i = 0; i < 64; ++i) {
                mask |= Word(row[n]) << i;
                if (++n == p) n = 0;
            }
            prime.words[q * p + b] = mask;
        }
    }
    // A forbidden pole is already handled by the denominator prefilter.
    auto start = prime.pairs.begin() + (prime.allowed.back() == '0' ? p : 0);
    prime.density = std::accumulate(start, prime.pairs.end(), 0.0) / (prime.pairs.end() - start);
}

void prepare(Wheel& wheel) {
    int m = wheel.period;
    wheel.words.assign(m * m, ~Word(0));
    for (const Prime* prime : wheel.primes) {
        int p = prime->p;
        for (int q = 0; q < m; ++q) {
            const Word* masks = &prime->words[(q % p) * p];
            for (int b = 0; b < m; ++b) wheel.words[q * m + b] &= masks[b % p];
        }
    }
    wheel.nonzero.resize(m);
    for (int q = 0; q < m; ++q) {
        for (int b = 0; b < m; ++b) {
            if (wheel.words[q * m + b]) wheel.nonzero[q].push_back(b);
        }
    }
}

std::pair<Wheel, Wheel> choose_wheels(const std::vector<Prime>& primes) {
    std::vector<Wheel> choices(1);
    for (const Prime& prime : primes) {
        std::size_t end = choices.size();
        for (std::size_t j = 0; j < end; ++j) {
            int period = choices[j].period * prime.p;
            if (period > 2048) continue;
            auto next = choices[j];
            next.period = period;
            next.density *= prime.density;
            next.primes.push_back(&prime);
            choices.push_back(std::move(next));
        }
    }
    std::stable_sort(choices.begin(), choices.end(), [](const Wheel& a, const Wheel& b) {
        return a.density < b.density;
    });
    double best = 2;
    std::pair<Wheel, Wheel> selected;
    for (std::size_t i = 0; i < choices.size() && choices[i].density * choices[0].density < best; ++i) {
        for (std::size_t j = i; j < choices.size() && choices[i].density * choices[j].density < best; ++j) {
            const auto& a = choices[i];
            const auto& b = choices[j];
            bool disjoint = std::none_of(a.primes.begin(), a.primes.end(), [&](const Prime* p) {
                return std::find(b.primes.begin(), b.primes.end(), p) != b.primes.end();
            });
            if (disjoint) {
                best = a.density * b.density;
                selected = {a, b};
                break;
            }
        }
    }
    return selected;
}

struct RationalResidues {
    int period = 1;
    std::vector<int> values;
};

struct RationalWheel {
    std::vector<const Prime*> primes;
    std::vector<const Prime*> rest;
    std::vector<RationalResidues> subsets;
};

RationalWheel prepare_rational_wheel(const std::vector<Prime>& primes, int limit) {
    RationalWheel wheel;
    std::vector<const Prime*> ordered;
    for (const Prime& p : primes) ordered.push_back(&p);
    auto score = [](const Prime* p) {
        int finite = std::count(p->allowed.begin(), p->allowed.end() - 1, '1');
        return std::log(std::max(1e-12, double(finite) / p->p)) / std::log(p->p);
    };
    std::stable_sort(ordered.begin(), ordered.end(), [&](const Prime* a,const Prime* b) {
        return score(a) < score(b);
    });
    int product = 1;
    for (const Prime* p : ordered) {
        if (product <= limit / p->p && std::gcd(product, p->p) == 1) {
            product *= p->p;
            wheel.primes.push_back(p);
        }
    }
    for (const Prime& p : primes) {
        if (std::find(wheel.primes.begin(), wheel.primes.end(), &p) == wheel.primes.end())
            wheel.rest.push_back(&p);
    }
    wheel.subsets.resize(std::size_t(1) << wheel.primes.size());
    wheel.subsets[0].values = {0};
    for (std::size_t i = 0; i < wheel.primes.size(); ++i) {
        const Prime& prime = *wheel.primes[i];
        int p = prime.p;
        std::vector<int> finite;
        for (int r = 0; r < p; ++r)
            if (prime.allowed[r] == '1') finite.push_back(r);
        for (std::size_t previous = 0; previous < (std::size_t(1) << i); ++previous) {
            const auto& base = wheel.subsets[previous];
            auto& target = wheel.subsets[previous | (std::size_t(1) << i)];
            target.period = base.period * p;
            target.values.reserve(base.values.size() * finite.size());
            int inverse = 1;
            while (base.period % p * inverse % p != 1) ++inverse;
            for (int a : base.values) {
                for (int b : finite) {
                    int r = residue(b - a, p) * inverse % p;
                    target.values.push_back(a + base.period * r);
                }
            }
        }
    }
    return wheel;
}

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5) {
        std::cerr << "usage: projection_sieve numerator_bound denominator_bound residue_file [all|nonnegative|unit]\n";
        return 2;
    }
    int P = std::stoi(argv[1]);
    int Q = std::stoi(argv[2]);
    std::string region = argc == 4 ? "all" : argv[4];
    if (region != "all" && region != "nonnegative" && region != "unit") return 2;
    if (P < 1 || Q < 1 || P > 1000000000) return 2;
    std::ifstream input(argv[3]);
    if (!input) return 2;
    std::vector<Prime> primes;
    for (std::string line; std::getline(input, line);) {
        Prime prime;
        std::istringstream row(line);
        if (!(row >> prime.p >> prime.allowed)) return 2;
        int simple_pole;
        if (row >> simple_pole) prime.simple_pole = simple_pole != 0;
        if (prime.p < 2 || prime.allowed.size() != unsigned(prime.p + 1)) return 2;
        prepare(prime, -P);
        primes.push_back(std::move(prime));
    }
    if (primes.size() < 3) return 2;
    std::stable_sort(primes.begin(), primes.end(), [](const Prime& a, const Prime& b) {
        return a.density < b.density;
    });

    // Two CRT wheels reject full words before the remaining prime masks.
    auto [first, second] = choose_wheels(primes);
    std::vector<const Prime*> later;
    for (const auto& prime : primes) {
        if (std::find(first.primes.begin(), first.primes.end(), &prime) == first.primes.end() &&
            std::find(second.primes.begin(), second.primes.end(), &prime) == second.primes.end()) {
            later.push_back(&prime);
        }
    }
    prepare(first);
    prepare(second);
    const auto rational = prepare_rational_wheel(primes, std::min(P, 1000000));

    const Word* later_rows[1024];
    if (later.size() > std::size(later_rows)) return 2;
    for (int q = 1; q <= Q; ++q) {
        bool possible = true;
        for (const auto& prime : primes) {
            if (prime.allowed.back() == '1' && prime.simple_pole) continue;
            if (q % prime.p == 0 && (prime.allowed.back() == '0' || q / prime.p % prime.p != 0)) {
                possible = false;
                break;
            }
        }
        if (!possible) continue;
        const Word* f = &first.words[(q % first.period) * first.period];
        const Word* s = &second.words[(q % second.period) * second.period];
        for (std::size_t i = 0; i < later.size(); ++i) {
            int p = later[i]->p;
            later_rows[i] = &later[i]->words[(q % p) * p];
        }
        int lower = region == "nonnegative" ? P : region == "unit" ? std::max(0, P - q) : 0;
        int upper = region == "unit" ? P + std::min(P, q) : 2 * P;
        int first_block = lower / 64;
        int last_block = upper / 64;
        std::size_t active = 0;
        for (std::size_t i = 0; i < rational.primes.size(); ++i)
            if (q % rational.primes[i]->p) active |= std::size_t(1) << i;
        const auto& wheel = rational.subsets[active];
        if (wheel.values.empty()) continue;
        if (!rational.primes.empty() &&
            wheel.values.size() * (1 + (upper - lower) / wheel.period)
                < unsigned(last_block - first_block + 1)) {
            std::vector<int> matches;
            int lo = lower - P, hi = upper - P;
            for (int slope : wheel.values) {
                int r = std::int64_t(slope) * (q % wheel.period) % wheel.period;
                int n = lo + residue(r - lo, wheel.period);
                for (; n <= hi; n += wheel.period) {
                    bool good = true;
                    for (const Prime* p : rational.rest) {
                        if (!p->pairs[(q % p->p) * p->p + residue(n, p->p)]) {
                            good = false;
                            break;
                        }
                    }
                    if (good && std::gcd(n, q) == 1) matches.push_back(n);
                }
            }
            std::sort(matches.begin(), matches.end());
            for (int n : matches) std::cout << n << ' ' << q << '\n';
            continue;
        }
        Word initial_word = ~Word(0) << (lower % 64);
        Word final_word = ~Word(0) >> (63 - upper % 64);
        auto emit = [&](int b, Word candidates) {
            if (b == first_block) candidates &= initial_word;
            if (b == last_block) candidates &= final_word;
            for (std::size_t k = 0; candidates && k < later.size(); ++k) {
                candidates &= later_rows[k][later[k]->block_index(b)];
            }
            while (candidates) {
                int n = 64 * b + std::countr_zero(candidates) - P;
                if (std::gcd(n, q) == 1) std::cout << n << ' ' << q << '\n';
                candidates &= candidates - 1;
            }
        };
        const auto& positions = first.nonzero[q % first.period];
        if (positions.empty()) continue;
        if (positions.size() * 4 < unsigned(first.period)) {
            int begin = first_block / first.period * first.period;
            for (; begin <= last_block; begin += first.period) {
                for (int position : positions) {
                    int b = begin + position;
                    if (b < first_block) continue;
                    if (b > last_block) break;
                    Word candidates = f[position] & s[b % second.period];
                    if (candidates) emit(b, candidates);
                }
            }
            continue;
        }
        int i = first_block % first.period;
        int j = first_block % second.period;
        int b = first_block;
        while (b <= last_block) {
            int n = std::min({last_block - b + 1, first.period - i, second.period - j});
            int k = 0;
            for (; k + 4 <= n; k += 4) {
                Word a = f[i+k] & s[j+k];
                Word c = f[i+k+1] & s[j+k+1];
                Word d = f[i+k+2] & s[j+k+2];
                Word e = f[i+k+3] & s[j+k+3];
                if (!(a | c | d | e)) continue;
                if (a) emit(b+k, a);
                if (c) emit(b+k+1, c);
                if (d) emit(b+k+2, d);
                if (e) emit(b+k+3, e);
            }
            for (; k < n; ++k) {
                Word candidates = f[i+k] & s[j+k];
                if (candidates) emit(b+k, candidates);
            }
            b += n;
            i += n;
            j += n;
            if (i == first.period) i = 0;
            if (j == second.period) j = 0;
        }
    }
    return std::cout ? 0 : 1;
}
