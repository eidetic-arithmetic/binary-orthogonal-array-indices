#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Vec = std::vector<int>;

int parity(int mask) {
    int odd = 0;
    while (mask > 0) {
        odd ^= 1;
        mask &= mask - 1;
    }
    return odd;
}

Vec direct_walsh(const Vec& d) {
    Vec out(d.size());
    for (int u = 0; u < int(d.size()); ++u) {
        for (int v = 0; v < int(d.size()); ++v) {
            out[u] += parity(u & v) ? -d[v] : d[v];
        }
    }
    return out;
}

int order(int a) {
    return std::array<int, 5>{3, 1, 0, 2, 4}[2 + a];
}

// g stores the image of an entire prefix, while s is the linear mask
// of the sign character on that prefix. Compare block scores directly.
bool improved(const Vec& d, const Vec& g, int s) {
    const int n = int(g.size());
    if (n == int(d.size())) return false;
    Vec next = g;
    next.resize(2*n);
    std::vector<bool> used(d.size());
    for (int image : g) used[image] = true;
    for (int u = 1; u < int(d.size()); ++u) {
        if (used[u]) continue;
        for (int tail = 0; tail < 2; ++tail) {
            int compare = 0;
            for (int j = 0; j < n; ++j) {
                next[n+j] = u ^ g[j];
                const int sign = (tail ^ parity(j & s)) ? -1 : 1;
                const int delta = order(sign*d[next[n+j]]) - order(d[n+j]);
                if (!compare) compare = delta;
                if (compare) break;
            }
            if (compare > 0 || (!compare && improved(d, next, s + tail*n))) return true;
        }
    }
    return false;
}

struct Range { int lower, upper; };
struct Gate { int left, right, sum, difference; };
using Domains = std::vector<Range>;

Range operator+(Range a, Range b) {
    return {a.lower + b.lower, a.upper + b.upper};
}

Range operator-(Range a, Range b) {
    return {a.lower - b.upper, a.upper - b.lower};
}

Range halved(Range a) {
    return {(a.lower + (a.lower > 0))/2, (a.upper - (a.upper < 0))/2};
}

bool intersect(Range& old, Range proposed, bool& changed) {
    const Range intersection{std::max(old.lower, proposed.lower), std::min(old.upper, proposed.upper)};
    changed |= old.lower != intersection.lower || old.upper != intersection.upper;
    old = intersection;
    return old.lower <= old.upper;
}

struct Counts { int generated = 0, canonical = 0, integral = 0; };
constexpr int stop = 9;
std::array<Counts, stop+1> totals;

void extend(const Vec&, int, int);

struct Extension {
    const Vec& prefix;
    int dim;
    int size;
    int budget;
    std::vector<Gate> gates;
    std::vector<std::array<int,4>> forbidden;

    Extension(const Vec& d, int k, int remaining)
        : prefix(d), dim(k), size(int(d.size())), budget(remaining) {
        // Every stage adds one bit to the direct Walsh transform.
        for (int i = 0; i < dim; ++i) {
            const int step = 1 << i;
            const int in = i*size;
            const int out = (i+1)*size;
            for (int j = 0; j < size; ++j) if (!(j & step)) {
                gates.push_back({in+j, in+j+step, out+j, out+j+step});
            }
        }
        // Use the minimum point of each new-half coset, independently
        // of which leaf is ultimately assigned first by the search.
        for (int a = 1; a < size; ++a) if (d[a]) {
            for (int b = a+1; b < size; ++b) if (d[b] && (a^b) > b && d[a^b]) {
                for (int v = 0; v < size; ++v) {
                    if (v < std::min({v^a, v^b, v^a^b})) {
                        forbidden.push_back({v, v^a, v^b, v^a^b});
                    }
                }
            }
        }
    }

    bool propagate(Domains& d) const {
        // Domain bounds on every variable in the Walsh circuit.
        // Repeatedly impose both forward and inverse gate bounds.
        bool changed;
        do {
            changed = false;
            for (const Gate& gate : gates) {
                auto& a = d[gate.left];
                auto& b = d[gate.right];
                auto& p = d[gate.sum];
                auto& q = d[gate.difference];
                if (!intersect(p, a+b, changed) || !intersect(q, a-b, changed) ||
                    !intersect(a, halved(p+q), changed) || !intersect(b, halved(p-q), changed)) return false;
            }
            for (const auto& flat : forbidden) {
                int always_nonzero = 0;
                int zero_possible = -1;
                for (int x : flat) {
                    if (d[x].lower > 0 || d[x].upper < 0) ++always_nonzero;
                    else zero_possible = x;
                }
                if (always_nonzero == 4) return false;
                if (always_nonzero == 3 && !intersect(d[zero_possible], {0,0}, changed)) return false;
            }
        } while (changed);
        return true;
    }

    void search(Domains d) const {
        if (!propagate(d)) return;
        int cost = 0;
        int branching = -1;
        int width = 10;
        for (int j = 0; j < size; ++j) {
            const auto [low, up] = d[j];
            const int min_abs = std::max({0, low, -up});
            cost += min_abs*min_abs;
            if (up-low && up-low < width) {
                branching = j;
                width = up-low;
            }
        }
        if (cost > budget) return;
        if (branching >= 0) {
            const auto [low, up] = d[branching];
            for (int a = low; a <= up; ++a) {
                d[branching] = {a,a};
                search(d);
            }
            return;
        }
        Vec full = prefix;
        for (int j = 0; j < size; ++j) full.push_back(d[j].lower);
        const int next = dim+1;
        ++totals[next].generated;
        if (improved(full, {0}, 0)) return;
        ++totals[next].canonical;
        const Vec spectrum_inverse = direct_walsh(full);
        if (*std::min_element(spectrum_inverse.begin(), spectrum_inverse.end()) < 0) {
            throw std::logic_error("bad circuit solution");
        }
        if (std::none_of(spectrum_inverse.begin(), spectrum_inverse.end(), [](int v) { return v % 16; })) {
            ++totals[next].integral;
            std::cerr << "terminal " << next;
            for (int j = 0; j < int(full.size()); ++j) if (full[j]) std::cerr << ' ' << j << '=' << full[j];
            std::cerr << '\n';
        }
        if (next < stop && cost < budget) extend(full, next, budget-cost);
    }

    void run() const {
        const Vec inverse = direct_walsh(prefix);
        const int first_cap = (size == 1 ? 2 : prefix[1]);
        for (int cap = 1; cap <= first_cap; ++cap) {
            Domains d((dim+1)*size);
            for (int k = 0; k <= dim; ++k) {
                const int bound = cap*(1 << k);
                std::fill(d.begin()+k*size, d.begin()+(k+1)*size, Range{-bound, bound});
            }
            bool changed = false;
            bool viable = intersect(d[0], {cap, cap}, changed);
            for (int j = 0; j < size; ++j) {
                viable = intersect(d[dim*size+j], {-inverse[j], inverse[j]}, changed) && viable;
            }
            if (viable) search(d);
        }
    }
};

void extend(const Vec& prefix, int dim, int remaining) {
    Extension(prefix, dim, remaining).run();
}

int main() {
    extend({3}, 0, 51);
    std::cout << "dimension generated canonical integral\n";
    for (int k = 1; k <= stop; ++k) {
        const auto [generated, canonical, integral] = totals[k];
        std::cout << k << ' ' << generated << ' ' << canonical << ' ' << integral << '\n';
    }
}
