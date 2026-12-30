// Extend a (4,4;r) graph by a 4-clique while forbidding a packing of size 2.
// C++20. Input is one graph6 record per line (r = 14 or 15).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = unsigned;
using Family = __uint128_t;  // one bit per homogeneous triple
constexpr int N = 15;
constexpr int M = 1 << N;

struct Triple {
    Mask set;
    bool clique;
};
struct Attach {
    Family active; // one new vertex plus a triple gives a homogeneous four
    int first;
};
struct Extensions {
    Mask adj[N]{};
    int n;
    Mask size;
    std::vector<Triple> tri;
    Attach ext[M];
    bool hasEdge[M];
    Family meets[128];
    std::vector<Mask> possible[128], empty;

    void read(const std::string& s) {
        n = s.at(0) - 63;
        assert(n == 14 || n == 15);
        assert(s.size() == 1 + unsigned(n*(n-1) + 11)/12);
        size = 1u << n;
        std::fill(adj, adj+n, 0);
        int bit = 0;
        for (int j=0; j<n; ++j) {
            for (int i=0; i<j; ++i, ++bit) {
                if (((s[1+bit/6]-63) >> (5-bit%6)) & 1) {
                    adj[i] |= 1u<<j;
                    adj[j] |= 1u<<i;
                }
            }
        }
        tri.clear();
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
            const bool e = adj[i]>>j&1;
            if ((adj[i]>>k&1) != e || (adj[j]>>k&1) != e) continue;
            Mask t = (1u<<i) | (1u<<j) | (1u<<k);
            for (int l=0; l<k; ++l)
                assert((adj[l]&t) != (e ? t : 0));
            tri.push_back({t,e});
        }
        assert(!tri.empty() && tri.size() < 128);
    }

    void prepare() {
        empty.clear();
        hasEdge[0] = false;
        ext[0] = {0,-1};
        for (Mask x=1; x<size; ++x) {
            Mask y = x & (x-1);
            hasEdge[x] = hasEdge[y] || (adj[std::countr_zero(x)] & y);
            ext[x] = {0,-1};
        }
        for (int i=0; i<int(tri.size()); ++i) {
            auto [t,red] = tri[i];
            meets[i] = 0;
            for (int j=0; j<int(tri.size()); ++j)
                if (t & tri[j].set) meets[i] |= Family(1) << j;
            Mask rest = (size-1) ^ t;
            for (Mask u=rest; ; u=(u-1)&rest) {
                Mask x = red ? (u|t) : u;
                ext[x].active |= Family(1) << i;
                if (ext[x].first < 0) ext[x].first = i;
                if (!u) break;
            }
        }
        // Store all y such that every triple active for y meets triple i.
        for (int i=0; i<int(tri.size()); ++i) {
            possible[i].clear();
            for (Mask y=0; y<size; ++y)
                if (!(ext[y].active & ~meets[i])) possible[i].push_back(y);
        }
        for (Mask y=0; y<size; ++y)
            if (!ext[y].active) empty.push_back(y);
    }

    static int index(Family a) {
        auto low = std::uint64_t(a);
        return low ? std::countr_zero(low) : 64+std::countr_zero(std::uint64_t(a>>64));
    }

    Family allowed(Mask x) const {
        Family h = ~Family(0);
        for (Family f=ext[x].active; f; f &= f-1) h &= meets[index(f)];
        return h;
    }

    // One new vertex vs two. An active triple must meet every edge
    // supported on the common neighborhood of the other two vertices.
    bool blocks(Mask x, Mask pair) const {
        if (!hasEdge[pair]) return true;
        for (Family f=ext[x].active; f; f &= f-1)
            if (hasEdge[pair & ~tri[index(f)].set]) return false;
        return true;
    }
    bool three(Mask x, Mask y, Mask z) const {
        return blocks(x,y&z) && blocks(y,x&z) && blocks(z,x&y);
    }
    // One vs three. Every common neighbor of three new vertices
    // must belong to every active triple of the fourth.
    bool contains(Mask x, Mask triple) const {
        if (!triple) return true;
        for (Family f=ext[x].active; f; f &= f-1)
            if (triple & ~tri[index(f)].set) return false;
        return true;
    }
    // Two vs two. No edge in p can be disjoint from an edge in q.
    bool crossed(Mask p, Mask q) const {
        if (!hasEdge[p] || !hasEdge[q]) return true;
        while (p) {
            Mask i = p & -p;
            p ^= i;
            for (Mask u=adj[std::countr_zero(i)]&p; u; u &= u-1) {
                Mask j = u & -u;
                if (hasEdge[q & ~(i|j)]) return false;
            }
        }
        return true;
    }
    bool four(Mask x, Mask y, Mask z, Mask w) const {
        return contains(x,y&z&w) && contains(y,x&z&w)
            && contains(z,x&y&w) && contains(w,x&y&z)
            && three(x,y,w) && three(x,z,w) && three(y,z,w)
            && crossed(x&y,z&w) && crossed(x&z,y&w) && crossed(x&w,y&z);
    }

    std::uint64_t enumerate(unsigned id) {
        prepare();
        std::uint64_t count = 0;
        std::vector<Mask> list;
        std::vector<Family> mask;
        for (Mask x=0; x<size; ++x) {
            // Choose x as the least mask with an active triple, or
            // as the least of all four if no triple is active.
            auto& a = ext[x];
            auto& candidates = a.active ? possible[a.first] : empty;
            Family hx = allowed(x);
            if (!hx && empty.empty()) continue;
            list.clear();
            mask.clear();
            for (Mask y : candidates) {
                if (y < x && (ext[y].active || !a.active)) continue;
                if (ext[y].active & ~hx) continue;
                list.push_back(y);
                mask.push_back(allowed(y));
            }
            // The other three masks are in numerical order. Repetition is allowed.
            for (unsigned j=0; j<list.size(); ++j) {
                Mask y=list[j];
                for (unsigned k=j; k<list.size(); ++k) {
                    Mask z=list[k];
                    if ((ext[z].active & ~mask[j]) || !three(x,y,z)) continue;
                    for (unsigned l=k; l<list.size(); ++l) {
                        Mask w=list[l];
                        if (ext[w].active & ~(mask[j]&mask[k])) continue;
                        if (!four(x,y,z,w)) continue;
                        std::array<Mask,4> answer{x,y,z,w};
                        std::sort(answer.begin(),answer.end());
                        std::cout << id;
                        for (Mask v : answer) std::cout << ' ' << v;
                        std::cout << '\n';
                        ++count;
                    }
                }
            }
        }
        return count;
    }
};
static Extensions job;
int main() {
    std::string s;
    unsigned n=0, nonempty=0;
    std::uint64_t total=0;
    while (std::getline(std::cin,s)) {
        job.read(s);
        auto t = job.enumerate(n++);
        total += t;
        nonempty += t != 0;
        if (n % 5000 == 0) std::cerr << "read " << n << ", found " << total << '\n';
    }
    std::cerr << n << " graphs, " << nonempty << " admitting extensions, " << total
              << " neighborhood multisets\n";
}
