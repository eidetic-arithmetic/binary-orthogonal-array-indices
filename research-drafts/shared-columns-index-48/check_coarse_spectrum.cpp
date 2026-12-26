// Exhaust the possible nonnegative Walsh inverses at mesh 1/16.
// Build and run: c++ -std=c++17 -O3 check_coarse_spectrum.cpp -o check && ./check
// All signed quantities below have absolute value less than 2^20.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using std::abs;
using std::vector;
using Vec = vector<int>;
constexpr int last = 9;
constexpr int space = 1 << last;
using Word = std::uint64_t;
void require(bool b) {
    if (!b) throw std::logic_error("failed check");
}
int parity(int x) {
    int s = 0;
    for (; x; x &= x - 1) s ^= 1;
    return s;
}
void walsh(Vec& a) {
    const int n = int(a.size());
    for (int h = 1; h < n; h *= 2)
        for (int i = 0; i < n; i += 2*h)
            for (int j = i; j < i+h; ++j) {
                const int u = a[j], v = a[j+h];
                a[j] = u + v;
                a[j+h] = u - v;
            }
}

// Compare against all signed linear basis changes. At a tie, image and
// sign specify the map and the character on the first b arguments.
struct Canonical {
    const Vec& d;
    int image[space] = {}, sign[space] = {1};
    bool used[space] = {true};
    static int score(int x) { return 2*abs(x) - int(x < 0); }
    bool maximal(int b = 1) {
        const int n = int(d.size());
        if (b == n) return true;
        require(d[b] > 0);
        for (int y = 1; y < n; ++y) {
            if (used[y] || abs(d[y]) < d[b]) continue;
            if (abs(d[y]) > d[b]) return false;
            const int s = (d[y] > 0 ? 1 : -1);
            int j = 1;
            for (; j < b; ++j) {
                const int candidate = score(d[y ^ image[j]] * s * sign[j]);
                if (candidate > score(d[b+j])) return false;
                if (candidate < score(d[b+j])) break;
            }
            if (j < b || 2*b == n) continue;
            for (j = 0; j < b; ++j) {
                image[b+j] = y ^ image[j];
                sign[b+j] = s * sign[j];
                used[image[b+j]] = true;
            }
            if (!maximal(2*b)) return false;
            for (j = 0; j < b; ++j) used[image[b+j]] = false;
        }
        return true;
    }
};

struct Basis {
    Word pivot[64] = {};
    int rank = 0;
    Word reduce(Word v) const {
        for (int i = 63; i >= 0; --i)
            if ((v >> i) & 1) v ^= pivot[i];
        return v;
    }
    void add(Word v) {
        v = reduce(v);
        if (!v) return;
        int i = 0;
        while (v >> (i+1)) ++i; // all vectors used have <= 45 bits
        pivot[i] = v;
        ++rank;
    }
};

// The 27-point sections need not be isomorphic. Test divisibility of
// the same column weights by evaluating quadratic polynomials on each.
void reject_by_columns(const Vec& d, int rank) {
    require(6 <= rank && rank <= 8);
    Vec rows;
    for (int u = 1; u < int(d.size()); ++u) {
        if (rank == 8 ? d[u] != 0 : (d[u] % 2 && (rank == 6 || !(u & 16))))
            rows.push_back(u);
    }
    require(int(rows.size()) == (rank == 8 ? 45 : 27));
    int counts[46] = {};
    for (int v = 0; v < int(d.size()); ++v) {
        int contribution = 0;
        for (int u : rows) contribution += parity(u & v);
        ++counts[contribution];
    }
    if (rank == 8) {
        require(counts[0] == 1 && counts[16] == 45 && counts[24] == 210);
        require(17*24 < 10*45);
        return;
    }
    int copies = (rank == 6 ? 1 : 2);
    require(counts[0] == copies && counts[12] == 36*copies &&
            counts[16] == 27*copies);
    vector<Word> lin(rank);
    for (int i = 0; i < rank; ++i)
        for (int j = 0; j < 27; ++j)
            if ((rows[j] >> i) & 1) lin[i] |= Word(1) << j;
    Basis quadratic;
    for (Word x : lin)
        for (Word y : lin) quadratic.add(x & y);
    require(quadratic.rank == (rank == 6 ? 20 : 21));
    const Word all = (Word(1) << 27) - 1;
    for (int j = 0; j < 27; ++j)
        require(quadratic.reduce(all ^ (Word(1) << j)) != 0);
}

struct Counts { long long generated = 0, canonical = 0, integral = 0; };
Counts counts[last+1];

// Extend an existing prefix of size n=2^k to size 2n. An interval
// at level l is a constraint on the Walsh transform of a block of 2^l
// unknown coefficients. The arrays hold adjacent disjoint blocks.
struct Search {
    int k, n;
    Vec d;
    vector<vector<std::array<int,3>>> forbidden;
    vector<Vec> lo, hi, value;
    explicit Search(const Vec& prefix, int dimension)
        : k(dimension), n(1 << k), d(prefix), forbidden(n),
          lo(k+1, Vec(n)), hi(lo), value(lo) {
        require(k < last && int(prefix.size()) == n);
        hi[k] = d;
        walsh(hi[k]);
        for (int j = 0; j < n; ++j) lo[k][j] = -hi[k][j];
        d.resize(2*n);
        // Each active plane in the old half gives one forbidden
        // quadruple for each of its cosets in the new half.
        for (int v = 1; v < n; ++v) if (d[v])
            for (int u = 1; u < v; ++u) if (d[u] && (u^v) > v && d[u^v])
                for (int j = 0; j < n; ++j)
                    if ((j^u) < j && (j^v) < j && (j^u^v) < j)
                        forbidden[j].push_back({j^u, j^v, j^u^v});
    }
    void complete(int energy) {
        Counts& c = counts[k+1];
        ++c.generated;
        if (!Canonical{d}.maximal()) return;
        ++c.canonical;
        Vec h = d;
        walsh(h);
        bool integral = true;
        for (int x : h) {
            require(x >= 0);
            if (x % 16) integral = false;
        }
        if (integral) {
            ++c.integral;
            reject_by_columns(d, k+1);
        }
        require(k+1 < last);
        if (energy < 60) Search(d, k+1).descend(0, k+1, energy);
    }
    // Descend through left halves using bounds on the average
    // of the two halves of a Walsh transform.
    void descend(int i, int level, int energy) {
        while (level) {
            int w = 1 << (--level);
            for (int j = i; j < i+w; ++j) {
                int a = lo[level+1][j] + lo[level+1][j+w];
                int b = hi[level+1][j] + hi[level+1][j+w];
                // Signed C++ integer division truncates towards zero.
                lo[level][j] = (a + int(a > 0)) / 2;
                hi[level][j] = (b - int(b < 0)) / 2;
                if (lo[level][j] > hi[level][j]) return;
            }
        }
        const int cap = (i ? d[n] : (n > 1 ? d[1] : 2));
        const int lower = std::max(lo[0][i], i ? -cap : 1);
        const int upper = std::min(hi[0][i], cap);
        for (int x = lower; x <= upper; ++x) {
            if (energy + x*x > 60) continue;
            bool reject = false;
            if (x) for (auto t : forbidden[i])
                if (d[n+t[0]] && d[n+t[1]] && d[n+t[2]]) {
                    reject = true;
                    break;
                }
            if (reject) continue;
            value[0][i] = d[n+i] = x;
            arrive(i, energy+x*x);
        }
    }
    // A complete left half determines intervals for its right sibling.
    // A complete right half yields the parent's actual Walsh values.
    void arrive(int i, int energy) {
        int level = 0;
        for (int w = 1; w < n; w *= 2, ++level) {
            int start = i & ~(2*w-1);
            if (!(i & w)) {
                for (int j = start; j < start+w; ++j) {
                    int x = value[level][j];
                    lo[level][j+w] = std::max(lo[level+1][j]-x, x-hi[level+1][j+w]);
                    hi[level][j+w] = std::min(hi[level+1][j]-x, x-lo[level+1][j+w]);
                    if (lo[level][j+w] > hi[level][j+w]) return;
                }
                descend(i+1, level, energy);
                return;
            }
            for (int j = start; j < start+w; ++j) {
                value[level+1][j] = value[level][j] + value[level][j+w];
                value[level+1][j+w] = value[level][j] - value[level][j+w];
            }
        }
        complete(energy);
    }
};
} // namespace

int main() {
    Search({3}, 0).descend(0, 0, 9);
    const Counts expected[] = {{}, {2,2,0}, {7,7,0}, {56,17,0}, {560,38,0},
        {4729,56,0}, {9008,36,1}, {1843,11,1}, {472,3,1}, {0,0,0}};
    std::cout << "dimension generated canonical integral\n";
    for (int k = 1; k <= last; ++k) {
        const auto& c = counts[k];
        require(c.generated == expected[k].generated &&
                c.canonical == expected[k].canonical && c.integral == expected[k].integral);
        std::cout << k << ' ' << c.generated << ' ' << c.canonical << ' ' << c.integral << '\n';
    }
    std::cout << "All three integral candidates fail the common-column tests.\n";
}
