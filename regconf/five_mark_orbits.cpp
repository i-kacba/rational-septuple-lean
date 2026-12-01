// Canonical augmentation of the five-mark census. Mask and action data come from Python.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
struct Mark {
    char kind;
    int seed;
    Mask four, five, zero;
    std::vector<Mask> relations;
    std::vector<int> moves_to_seed;
};
struct Support {
    Mask four = 0, induced_four = 0, five = 0, zero = 0;
    int boards = 0, reflections = 0;

    int equations() const {
        return std::popcount(four & ~induced_four) + std::popcount(five)
            + boards + 3 * reflections + bool(zero);
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int n, nperms, ntriangles;
    std::cin >> n >> nperms >> ntriangles;
    std::vector<Mask> triangles(ntriangles);
    for (auto& mask : triangles) std::cin >> mask;
    std::vector<Mark> marks(n);
    for (auto& mark : marks) {
        int size;
        std::cin >> mark.kind >> mark.seed >> mark.four >> mark.five >> mark.zero >> size;
        mark.relations.resize(size);
        for (auto& mask : mark.relations) std::cin >> mask;
    }
    std::vector<std::uint16_t> action(n * nperms);
    std::ifstream input(argv[1], std::ios::binary);
    if (!input.read(reinterpret_cast<char*>(action.data()), action.size() * sizeof(action[0]))) return 2;
    for (int p = 0; p < nperms; ++p)
        for (int m = 0; m < n; ++m)
            if (action[p*n + m] == marks[m].seed) marks[m].moves_to_seed.push_back(p);

    std::array<int, 5> row{};
    std::array<std::uint64_t, 5> prefixes{};
    auto canonical = [&](int size) {
        const char first = marks[row[0]].kind;
        std::array<int, 5> moved;
        for (int i = 0; i < size && marks[row[i]].kind == first; ++i) {
            for (int p : marks[row[i]].moves_to_seed) {
                for (int j = 0; j < size; ++j) moved[j] = action[p*n + row[j]];
                std::sort(moved.begin(), moved.begin() + size);
                if (std::lexicographical_compare(moved.begin(), moved.begin()+size,
                                                 row.begin(), row.begin()+size)) return false;
            }
        }
        return true;
    };
    auto zero_cost = [&](Mask zero) {
        std::array<Mask, 21> basis{};
        int rank = 0;
        for (int i : row)
            for (Mask mask : marks[i].relations) {
                if (mask & zero) continue;
                while (mask) {
                    int top = std::bit_width(mask) - 1;
                    if (!basis[top]) {
                        basis[top] = mask;
                        if (++rank == 21 - bool(zero)) return true;
                        break;
                    }
                    mask ^= basis[top];
                }
            }
        return false;
    };

    auto visit = [&](auto&& recurse, int size, int first, const Support& support) -> void {
        for (int i = first; i <= n - (5 - size); ++i) {
            const auto& mark = marks[i];
            if (size == 0 && i != mark.seed) continue;
            if (mark.kind == 'F' && support.reflections) continue;
            if (mark.kind == 'Z' && support.zero) continue;
            if (mark.kind == '4' && (support.induced_four & mark.four)) continue;
            if (mark.kind == '5' && (support.five & mark.five)) continue;
            if (mark.kind == 'F' && size && (marks[row[0]].kind == 'P' || marks[row[0]].kind == 'D')) continue;
            Support next = support;
            next.four |= mark.four;
            next.five |= mark.five;
            next.zero |= mark.zero;
            next.reflections += mark.kind == 'F';
            next.boards += mark.kind == 'P';
            if (mark.kind == 'P') next.induced_four |= mark.four;
            if (next.equations() > 7 || std::popcount(next.four) > 6) continue;
            if (next.five != support.five && std::any_of(triangles.begin(), triangles.end(),
                 [&](Mask triangle){ return (next.five & triangle) == triangle; })) continue;
            row[size] = i;
            if (size == 4 && (!next.reflections || next.zero) && !zero_cost(next.zero)) continue;
            if (!canonical(size+1)) continue;
            ++prefixes[size];
            if (size == 4) {
                for (int id : row) std::cout << id << ' ';
                std::cout << 7-next.equations() << '\n';
            } else {
                recurse(recurse, size+1, i+1, next);
            }
        }
    };
    visit(visit, 0, 0, Support{});
    std::cerr << "Canonical prefixes";
    for (auto count : prefixes) std::cerr << ' ' << count;
    std::cerr << '\n';
}
