// Independent integer subdivision of the ordered bases from check_rank_eight.cpp.
#ifdef NDEBUG
#error "This verifier requires assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Mask = std::uint64_t;

struct Row {
    std::array<Mask, 5> by_value{};

    int coefficient(Mask bit) const {
        for (int value = 1; value < 5; ++value) {
            if (by_value[value] & bit) return value;
        }
        return 0;
    }

    Row times(int scalar) const {
        Row result;
        for (int value = 0; value < 5; ++value) {
            result.by_value[value * scalar % 5] = by_value[value];
        }
        return result;
    }

    void add(const Row& other) {
        std::array<Mask, 5> prior = by_value;
        for (int sum = 0; sum < 5; ++sum) {
            by_value[sum] = (prior[0] & other.by_value[sum])
                | (prior[1] & other.by_value[(sum + 4) % 5])
                | (prior[2] & other.by_value[(sum + 3) % 5])
                | (prior[3] & other.by_value[(sum + 2) % 5])
                | (prior[4] & other.by_value[(sum + 1) % 5]);
        }
    }
};

int mod5(int x) {
    return (x % 5 + 5) % 5;
}

int sign(int x) {
    return __builtin_parity(x) ? -1 : 1;
}

void walsh(std::vector<int>& table) {
    for (int b = static_cast<int>(table.size()) / 2; b; b /= 2) {
        for (int i = 0; i < static_cast<int>(table.size()); ++i) {
            if (i & b) continue;
            int low = table[i];
            int high = table[i | b];
            table[i] = low + high;
            table[i | b] = low - high;
        }
    }
}

struct Totals {
    std::array<long long, 9> stage_inputs{}, candidate_splits{}, exact_splits{};
    std::array<long long, 49> terminal_nullity{};
    long long terminal_forced_zero_in_odd_cell = 0;
};

using Domains = std::array<std::array<int, 5>, 5>;
constexpr Domains signed_domains{{
    {{0, 99, 99, 99, 99}},
    {{99, 1, 99, 99, -1}},
    {{0, 99, 2, -2, 99}},
    {{99, 1, -3, 3, -1}},
    {{0, -4, 2, -2, 4}},
}};

struct Search {
    std::array<int, 256> weight{};
    Totals& totals;

    bool refine(const std::vector<int>& projection, int energy, int cost);

    bool initialize(std::array<int, 8> basis) {
        assert(std::all_of(basis.begin(), basis.end(), [](int w) {
            return w > 0 && w < (1 << 17) && !__builtin_parity(w);
        }));
        std::array<int, 256> words{};
        for (int u = 1; u < 256; ++u) {
            for (int j = 0; j < 8; ++j) if ((u >> j) & 1) words[u] ^= basis[j];
            weight[u] = __builtin_popcount(words[u]);
        }
        auto sorted = words;
        std::sort(sorted.begin(), sorted.end());
        assert(std::adjacent_find(sorted.begin(), sorted.end()) == sorted.end());
        std::vector<int> high;
        for (int u = 1; u < 32; ++u) if (weight[u] >= 10) high.push_back(u);
        assert(high.size() <= 3);
        int patterns = 1;
        for (std::size_t i = 0; i < high.size(); ++i) patterns *= 5;
        for (int pattern = 0; pattern < patterns; ++pattern) {
            std::vector<int> projection(32, 6);
            int energy = 0, cost = 0, digits = pattern;
            for (int u : high) {
                int d = 2 * (digits % 5) - 4;
                digits /= 5;
                for (int x = 0; x < 32; ++x) projection[x] += d * sign(u & x);
                energy += d * d;
                cost += (weight[u] / 2 - 5) * d * d;
            }
            // Translations cover the opposite sign of the least high message.
            if (!high.empty() && pattern % 5 < 2) continue;
            if (std::any_of(projection.begin(), projection.end(), [](int h) {
                return h < 0 || h % 4 != 0;
            })) continue;
            for (int& h : projection) h /= 4;
            if (refine(projection, energy, cost)) return true;
        }
        return false;
    }
};

struct Split {
    Search& search;
    const std::vector<int>& projection;
    int dim, energy, cost;
    std::vector<int> cell;
    std::array<int, 48> mass{}, value{};
    std::array<std::vector<int>, 48> rows_for_free_col;
    std::array<Row, 128> reduced{};
    std::vector<int> pivot, free;
    std::array<std::vector<int>, 49> pivots_to_evaluate;

    bool candidate() {
        ++search.totals.candidate_splits[dim];
        int n = static_cast<int>(projection.size());
        std::vector<int> fourier(n);
        for (int j = 0; j < static_cast<int>(cell.size()); ++j) fourier[cell[j]] = value[j];
        walsh(fourier);
        int new_energy = energy, new_cost = cost;
        for (int u = 0; u < n; ++u) {
            int w = fourier[u];
            if (w == 0) continue;
            if (w % 8 != 0 || w < -40 || w > 40 || search.weight[n + u] < 10) return false;
            int d = w / 8;
            new_energy += d * d;
            new_cost += (search.weight[n + u] / 2 - 5) * d * d;
        }
        if (new_cost > 36 || 3 * new_energy + 4 * new_cost > 612) return false;
        ++search.totals.exact_splits[dim];
        if (dim == 8) return true;

        std::vector<int> next(2 * n);
        for (int j = 0; j < static_cast<int>(cell.size()); ++j) {
            int x = cell[j];
            next[x] = (projection[x] + value[j]) / 2;
            next[n + x] = (projection[x] - value[j]) / 2;
        }
        return search.refine(next, new_energy, new_cost);
    }

    bool check_pivots(int position) {
        for (int p : pivots_to_evaluate[position]) {
            int sum = 0;
            for (int i : rows_for_free_col[p]) {
                sum += value[i] * reduced[p].coefficient(Mask{1} << i);
            }
            int c = pivot[p];
            value[c] = signed_domains[mass[c]][mod5(-sum)];
            if (value[c] == 99) return false;
        }
        return true;
    }

    bool enumerate(std::size_t position) {
        if (!check_pivots(position)) return false;
        if (position == free.size()) return candidate();
        int c = free[position];
        for (int s = -mass[c]; s <= mass[c]; s += 2) {
            value[c] = s;
            if (enumerate(position + 1)) return true;
        }
        return false;
    }

    bool run() {
        int n = static_cast<int>(projection.size());
        assert(std::accumulate(projection.begin(), projection.end(), 0) == 48);
        assert(std::all_of(projection.begin(), projection.end(), [](int h) {
            return h >= 0 && h <= 4;
        }));
        for (int m = 4; m >= 1; --m) {
            for (int x = 0; x < n; ++x) {
                if (projection[x] == m) {
                    mass[cell.size()] = m;
                    cell.push_back(x);
                }
            }
        }
        int columns = static_cast<int>(cell.size());
        assert(columns <= 48);
        int row_count = 0;
        for (int u = 0; u < n; ++u) {
            if (search.weight[n + u] >= 10) continue;
            Row& row = reduced[row_count++];
            for (int j = 0; j < columns; ++j) {
                row.by_value[sign(u & cell[j]) > 0 ? 1 : 4] |= Mask{1} << j;
            }
        }
        for (int c = 0; c < columns; ++c) {
            Mask bit = Mask{1} << c;
            int p = static_cast<int>(pivot.size());
            int found = p;
            while (found < row_count && reduced[found].coefficient(bit) == 0) ++found;
            if (found == row_count) {
                free.push_back(c);
                continue;
            }
            pivot.push_back(c);
            std::swap(reduced[p], reduced[found]);
            constexpr int inverses[] = {0, 1, 3, 2, 4};
            reduced[p] = reduced[p].times(inverses[reduced[p].coefficient(bit)]);
            std::array<Row, 5> cancel;
            for (int r = 1; r < 5; ++r) cancel[r] = reduced[p].times(5 - r);
            for (int r = 0; r < row_count; ++r) {
                if (r == p) continue;
                int d = reduced[r].coefficient(bit);
                if (d != 0) reduced[r].add(cancel[d]);
            }
        }
        for (int p = 0; p < static_cast<int>(pivot.size()); ++p) {
            for (std::size_t i = 0; i < free.size(); ++i) {
                if (reduced[p].coefficient(Mask{1} << free[i])) rows_for_free_col[p].push_back(free[i]);
            }
            auto& columns_used = rows_for_free_col[p];
            std::size_t position = columns_used.empty() ? 0 :
                std::find(free.begin(), free.end(), columns_used.back()) - free.begin() + 1;
            pivots_to_evaluate[position].push_back(p);
        }
        if (dim == 8) {
            ++search.totals.terminal_nullity[free.size()];
            if (!check_pivots(0)) {
                ++search.totals.terminal_forced_zero_in_odd_cell;
                return false;
            }
        }
        return enumerate(0);
    }
};

bool Search::refine(const std::vector<int>& projection, int energy, int cost) {
    int dim = __builtin_ctz(static_cast<unsigned>(projection.size())) + 1;
    ++totals.stage_inputs[dim];
    Split split{*this, projection, dim, energy, cost, {}, {}, {}, {}, {}, {}, {}, {}};
    return split.run();
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::ifstream input(argv[1]);
    if (!input) return 1;
    Totals totals;
    std::array<int, 8> basis;
    int count = 0;
    int next;
    while (input >> next) {
        basis[0] = next;
        for (int i = 1; i < 8; ++i) if (!(input >> basis[i])) return 1;
        Search search{{}, totals};
        ++count;
        if (search.initialize(basis)) {
            std::cerr << "Surviving code " << count << '\n';
            return 2;
        }
        if (count % 100 == 0) {
            std::cerr << "Completed " << count << '\n';
        }
    }
    if (!input.eof() || count != 1415) return 1;
    for (int dim = 6; dim <= 8; ++dim) {
        std::cout << "k=" << dim << " input=" << totals.stage_inputs[dim]
            << " mod5=" << totals.candidate_splits[dim]
            << " exact=" << totals.exact_splits[dim] << '\n';
    }
    std::cout << "terminal forced zero in an odd-mass cell="
        << totals.terminal_forced_zero_in_odd_cell << '\n';
    for (std::size_t n = 0; n < totals.terminal_nullity.size(); ++n) {
        if (totals.terminal_nullity[n] != 0) {
            std::cout << "terminal nullity " << n << '=' << totals.terminal_nullity[n] << '\n';
        }
    }
    std::cout << "Excluded integral lifts for " << count << " codes.\n";
}
