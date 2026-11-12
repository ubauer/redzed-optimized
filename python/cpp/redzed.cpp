// RedZeD, fully optimized: a hybrid of RedZeD and of coboundary reduction on the maximal-facet
// forest, over F2. The simplices are reduced in the edge-colexicographic order, one edge at a time. The walk
// of the steps (BlockWalker below) never generates the minimal children, which are cancelled together
// with their facets, and omits only work that is certified to change nothing. Assertion builds
// (without NDEBUG) recompute what is omitted.

#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <string>
#include <limits>
#include <chrono>
#include <stdexcept>
#include <cassert>

#ifdef _WIN32
#ifndef NOMINMAX          // libstdc++ already sets it, msvc's stl does not
#define NOMINMAX
#endif
#include <windows.h>
#include <psapi.h>
#define REDZED_FSEEK _fseeki64
#define REDZED_FTELL _ftelli64
#else
#define REDZED_FSEEK fseeko
#define REDZED_FTELL ftello
#endif

// count trailing zeros of a nonzero 64 bit word
// __builtin_ctzll is a gcc and clang extension, msvc spells it _BitScanForward64
#if defined(_MSC_VER)
#include <intrin.h>
static inline int redzed_ctz64(uint64_t x) {
    unsigned long i;
    _BitScanForward64(&i, x);
    return (int)i;
}
#else
static inline int redzed_ctz64(uint64_t x) { return __builtin_ctzll(x); }
#endif

typedef float value_t;
typedef int64_t comb_t;    // combinatorial index of a simplex

// Order of edges of equal length (option --ties): 0 by increasing combinatorial index (the
// default; the colexicographic order of the edges), 1 by decreasing index (Ripser's edge order),
// 2 pseudo-randomly, by a bijective hash of the index, 3 lexicographically, by the smaller and
// then the larger vertex. Only the sort of the edges depends on it: everything else uses the
// graph of the edges processed so far, so every choice gives the same barcode.
#ifndef TIE_ORDER
#define TIE_ORDER 0
#endif
static int tie_order = TIE_ORDER;
// e is the combinatorial index of the edge {u, v}
static inline comb_t tie_key(comb_t e, comb_t u, comb_t v) {
    if (tie_order == 1) return -e;
    if (tie_order == 2) {
        uint64_t z = (uint64_t)e + 0x9e3779b97f4a7c15ull;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
        return (comb_t)(z ^ (z >> 31));
    }
    if (tie_order == 3) return (std::min(u, v) << 32) | std::max(u, v);
    return e;
}

typedef int64_t rank_t;    // position of a simplex in its dimension's filtration order

typedef int64_t slot_t;

static const value_t VINF = std::numeric_limits<value_t>::infinity();

// (birth_spx, death_spx) as vertex lists, the death list is empty for an infinite interval
typedef std::pair<std::vector<int32_t>, std::vector<int32_t>> SimplexPair;

// ------------------------------------------------------------
// FastMap: rank_t key (must be >= 1) -> slot_t value
// Key -1 marks an empty slot
// Used by SetDict for R and Ri, by the active registry, and by FaceSlot when sparse
// ------------------------------------------------------------

// hand written rather than unordered_map: chaining means a node allocation per entry
// and a pointer chase per lookup, the scattered access this whole design avoids
// shift comes from the capacity, not hard coded: a fixed >> 40 gives only 24 distinct
// hashes and collapses into linear scanning once the table passes 2^24 slots
struct FastMap {
    std::vector<rank_t> keys;
    std::vector<slot_t> vals;
    size_t mask = 15, count = 0, limit = 14;
    int shift = 60;      // 64 - log2(capacity): Fibonacci hashing takes the top bits
    FastMap(size_t cap = 16) { init(cap); }
    void init(size_t cap) {
        size_t c = 16;
        while (c < cap) c <<= 1;
        keys.assign(c, -1); vals.assign(c, 0);
        mask = c - 1; count = 0; limit = (c * 7) >> 3;
        shift = shift_for(c);
    }
    static inline int shift_for(size_t c) {
        int b = 0;
        while (((size_t)1 << b) < c) ++b;
        return 64 - b;
    }
    static inline size_t hsh(rank_t k, int shift) {
        return (size_t)(((uint64_t)(int64_t)k * 0x9E3779B97F4A7C15ull) >> shift); // Fibonacci hashing
    }
    // Get slot for key k
    inline slot_t get(rank_t k) const {
        size_t i = hsh(k, shift);
        for (;;) {
            rank_t kk = keys[i];
            if (kk == k) return vals[i];
            if (kk == -1) return 0;
            i = (i + 1) & mask;
        }
    }
    // Grow when too full
    void grow() {
        std::vector<rank_t> ok = keys;
        std::vector<slot_t> ov = vals;
        size_t c = (mask + 1) << 1;
        keys.assign(c, -1); vals.assign(c, 0);
        mask = c - 1; limit = (c * 7) >> 3; shift = shift_for(c);
        for (size_t t = 0; t < ok.size(); ++t) {
            if (ok[t] == -1) continue;
            size_t i = hsh(ok[t], shift);
            while (keys[i] != -1) i = (i + 1) & mask;
            keys[i] = ok[t]; vals[i] = ov[t];
        }
    }
    // Set a value
    inline void set(rank_t k, slot_t v) {
        size_t i = hsh(k, shift);
        for (;;) {
            rank_t kk = keys[i];
            if (kk == k) { vals[i] = v; return; }
            if (kk == -1) {
                keys[i] = k; vals[i] = v;
                if (++count > limit) grow();
                return;
            }
            i = (i + 1) & mask;
        }
    }
    // returns k's value if present else 0, plus the index k belongs at
    inline slot_t find_or_hole(rank_t k, size_t& hole) const {
        size_t i = hsh(k, shift);
        for (;;) {
            rank_t kk = keys[i];
            if (kk == k) return vals[i];
            if (kk == -1) { hole = i; return 0; }
            i = (i + 1) & mask;
        }
    }
    // Insert at a hole from find_or_hole. Writes before growing, so the hole stays valid
    inline void insert_at(size_t hole, rank_t k, slot_t v) {
        keys[hole] = k; vals[hole] = v;
        if (++count > limit) grow();
    }
    // Backward-shift deletion: keeps the table tombstone-free so lookups never degrade after a long run of births and deaths
    void erase(rank_t k) {
        size_t i = hsh(k, shift);
        for (;;) {
            rank_t kk = keys[i];
            if (kk == -1) return;
            if (kk == k) break;
            i = (i + 1) & mask;
        }
        size_t j = i;
        for (;;) {
            j = (j + 1) & mask;
            rank_t kj = keys[j];
            if (kj == -1) break;
            size_t h = hsh(kj, shift);
            if (((j - h) & mask) >= ((j - i) & mask)) {
                keys[i] = kj; vals[i] = vals[j]; i = j;
            }
        }
        keys[i] = -1; --count;
    }
};

// ------------------------------------------------------------
// Sorted-vector set operations (SSet, ascending)
// ------------------------------------------------------------
typedef std::vector<rank_t> SSet;

// remove x from v
static inline void sset_remove(SSet& v, rank_t x) {
    auto it = std::lower_bound(v.begin(), v.end(), x);
    if (it != v.end() && *it == x) v.erase(it);
}
// toggle x in v
static inline void sset_toggle(SSet& v, rank_t x) {
    auto it = std::lower_bound(v.begin(), v.end(), x);
    if (it != v.end() && *it == x) v.erase(it); else v.insert(it, x);
}
// sorted set xor but output is a seperate vector so no buffer needs to be used
static void sset_xor2(SSet& out, const SSet& a, const SSet& b) {
    size_t na = a.size(), nb = b.size();
    if (out.size() < na + nb) out.resize(na + nb);
    size_t i = 0, j = 0, o = 0;
    while (i < na && j < nb) {
        rank_t x = a[i], y = b[j];
        if (x < y) out[o++] = x, ++i;
        else if (x > y) out[o++] = y, ++j;
        else ++i, ++j;
    }
    while (i < na) out[o++] = a[i++];
    while (j < nb) out[o++] = b[j++];
    out.resize(o);
}
// dst = dst XOR src using sorted sets
// add the smaller element and advance that set, on a tie advance both and add nothing
static void sset_xor(SSet& dst, const SSet& src, SSet& buf) {
    size_t ni = dst.size(), nj = src.size();
    if (nj == 0) return;
    if (ni == 0) { dst = src; return; }
    if (buf.size() < ni + nj) buf.resize(ni + nj);
    size_t i = 0, j = 0, o = 0;
    while (i < ni && j < nj) {
        rank_t a = dst[i], b = src[j];
        if (a < b) buf[o++] = a, ++i;
        else if (a > b) buf[o++] = b, ++j;
        else ++i, ++j;
    }
    while (i < ni) buf[o++] = dst[i++];
    while (j < nj) buf[o++] = src[j++];
    dst.assign(buf.begin(), buf.begin() + o);
}

// ------------------------------------------------------------
// SetDict: rank_t key -> sorted SSet
// ------------------------------------------------------------

// FastMap: Key --> slot
// sets[slot] is corresponding value
// freelist stores slots not in use, if nonempty, pop a slot to store a new value (if empty grow sets)

// sing is vect, sing[i]=0 means sets[i] is not a singleton. Otherwise sing[i]=x means sets[i]={x}
// Benefit is sing is generally small enough to store in cache
struct SetDict {
    FastMap map;
    std::vector<SSet> sets;
    std::vector<slot_t> freelist;
    std::vector<rank_t> sing;

    int side_vpc = 0;
    std::vector<value_t> sdiam;
    std::vector<int32_t> svert;
    // record a key's own diameter and vertex list against its pool slot
    inline void set_side(slot_t s, value_t d, const int32_t* v) {
        if (!side_vpc) return;
        sdiam[s - 1] = d;
        std::memcpy(&svert[(size_t)(s - 1) * side_vpc], v,
                    sizeof(int32_t) * side_vpc);
    }
    // rank -> its stored diameter / vertex list for live keys only
    inline value_t side_diam(rank_t k) const { return sdiam[map.get(k) - 1]; }
    inline const int32_t* side_vert(rank_t k) const {
        return &svert[(size_t)(map.get(k) - 1) * side_vpc];
    }
    SetDict() : map(64) {}

    inline slot_t slot(rank_t k) const { return map.get(k); }       // key -> slot
    inline SSet& at(slot_t s) { return sets[s - 1]; }               // slot -> sets[slot]
    inline const SSet& at(slot_t s) const { return sets[s - 1]; }
    inline bool haskey(rank_t k) const { return map.get(k) != 0; }  // Check if key is a key
    // update sing after sets[slot] has changed
    inline void touch(slot_t s) {
        const SSet& v = sets[s - 1];
        sing[s - 1] = v.size() == 1 ? v[0] : 0;
    }
    // Creates (or clears) the entry for k and returns its slot
    slot_t create(rank_t k) {
        size_t hole = 0;
        slot_t s = map.find_or_hole(k, hole);
        if (s) { sets[s - 1].clear(); sing[s - 1] = 0; return s; } // defensive, k already a key, clear its slot and return
        if (freelist.empty()) {
            sets.push_back(SSet());
            sing.push_back(0);
            if (side_vpc) { sdiam.push_back(0);
                            svert.resize(sets.size() * (size_t)side_vpc); }
            s = (slot_t)sets.size();
        } else {
            s = freelist.back(); freelist.pop_back();
            sets[s - 1].clear();
        }
        sing[s - 1] = 0;
        map.insert_at(hole, k, s);
        return s;
    }
    // Creates the entry k = {v}
    slot_t singleton(rank_t k, rank_t v) {
        slot_t s = create(k);       // create the vector for k, keeping its slot
        sets[s - 1].push_back(v);   // add v
        sing[s - 1] = v;            // update sing
        return s;
    }
    // delete k from dict
    void erase(rank_t k) {
        slot_t s = map.get(k);
        if (!s) return;
        map.erase(k);
        sets[s - 1].clear();
        sing[s - 1] = 0;
        freelist.push_back(s);
    }
    // remove y from sets[slot]
    inline void remove_elem(slot_t s, rank_t y) {
        sset_remove(sets[s - 1], y);
        touch(s);
    }
    // sets[slot] <- sets[slot] XOR src, by merging into scratch and then
    // swapping the two vectors rather than copying the result back
    inline void xor_into(slot_t s, const SSet& src, SSet& scratch) {
        SSet& dst = sets[s - 1];
        if (src.empty()) return;
        if (dst.empty()) { dst = src; touch(s); return; }
        sset_xor2(scratch, dst, src);
        dst.swap(scratch);
        touch(s);
    }
    // Iterates the live keys
    void keys(std::vector<rank_t>& out) const {
        out.clear();
        for (size_t i = 0; i < map.keys.size(); ++i)
            if (map.keys[i] != -1) out.push_back(map.keys[i]);
    }
};

// fast check done during active enumeration to avoid the entire xor if it would become zero (even if a face is active)
// observation is that the majority of the time this happens, it is something like {a}xor{a} with singletons
// this check determines if you would just get cancellations via singletons
// it is fast since sing is generally small and fast to access
// xslot = slot of x, the simplex active enumeration is run on
// beneficial to run before coface_ready to avoid the expensive check that x is the youngest face when possible too

static inline bool seeded_is_noop(const SetDict& sd, slot_t xslot,
                                  const std::vector<slot_t>& seeds) {
    int cnt = 0;
    rank_t f = 0;
    if (xslot) {
        f = sd.sing[xslot - 1];
        if (!f) return false;   // not a singleton
        cnt = 1;
    }
    for (size_t t = 0; t < seeds.size(); ++t) {
        rank_t v = sd.sing[seeds[t] - 1];
        if (!v) return false;
        if (cnt == 0) f = v;
        else if (v != f) return false;
        ++cnt;
    }
    return (cnt & 1) == 0;
}

// ------------------------------------------------------------
// UnionFind for dimension 0
//
// R_0[v] is always the singleton {rep(v)} and Ri_0[r] is
// r's connected component

// equivalent to union find where root is forced to be older
// ------------------------------------------------------------

struct UnionFind {
    std::vector<int32_t> parent;    // parent[v] is v's parent
    explicit UnionFind(int n) : parent(n) {
        for (int i = 0; i < n; ++i) parent[i] = i;
    }
    // find the root of x
    inline int32_t find(int32_t x) {
        int32_t r = x;
        while (parent[r] != r) r = parent[r];        // first pass finding root
        while (parent[x] != r) { int32_t nx = parent[x]; parent[x] = r; x = nx; } // second pass updating path
        return r;
    }
};

// ------------------------------------------------------------
// FaceSlot: combinatorial index -> reduction-set pool slot (0 = not present)
// faces come as vertex sets, so this gets R[face] by going
// comb index -> slot -> pool[slot] = R[face]

// also used by active enumeration, given a face gets
// {set of all active n-simps contianin that face} via
// comb index -> slot ->
// ar.lr[slot]  = ranks of actives containing it
// ar.lw[slot]  = each one's extra vertex
// ar.ls[slot]  = each one's R-pool slot

// when dense gets too large, switches to sparse
// ------------------------------------------------------------

static const int64_t DENSE_INDEX_CAP = 1 << 24;

// ------------------------------------------------------------
// FaceSlot: combinatorial index -> pool slot (0 = not present)
// ------------------------------------------------------------

struct FaceSlot {
    std::vector<slot_t> dense;
    FastMap sparse;
    bool isdense = true;
    FaceSlot() {}

    void init(int64_t universe) {
        dense.clear(); dense.shrink_to_fit();
        sparse.init(16);
        if (universe >= 0 && universe <= DENSE_INDEX_CAP) {
            isdense = true;
            dense.assign((size_t)universe, 0);
        } else {
            isdense = false;
        }
    }
    inline slot_t get(comb_t k) const {
        if (isdense) return dense[(size_t)k];
        return sparse.get(k);
    }
    inline void set(comb_t k, slot_t v) {
        if (isdense) dense[(size_t)k] = v;
        else if (v == 0) sparse.erase(k);   // 0 = delete
        else sparse.set(k, v);
    }
};

// ------------------------------------------------------------
// Distance matrix
// ------------------------------------------------------------

struct DistanceMatrix {
    int n = 0;      // num verts
    std::vector<value_t> mat;
    inline void resize_lower(int nv) { n = nv; mat.resize((size_t)nv * (nv - 1) / 2); }
    static inline size_t offset(int i, int j) { return (size_t)j * (j - 1) / 2 + i; }
    inline value_t operator()(int i, int j) const {
        if (i == j) return (value_t)0;
        return i < j ? mat[offset(i, j)] : mat[offset(j, i)];
    }
};

// ------------------------------------------------------------
// Binomial table
// ------------------------------------------------------------

struct BinomialTable {
    std::vector<comb_t> data;
    int kmax = 0;
    BinomialTable() {}
    BinomialTable(int nmax, int kmaxv) : kmax(kmaxv) {
        data.assign((size_t)(kmax + 1) * (nmax + 1), 0);
        for (int n = 0; n <= nmax; ++n) {
            data[(size_t)n * (kmax + 1)] = 1;
            for (int k = 1; k <= std::min(n, kmax); ++k) {
                if (k == n) data[(size_t)n * (kmax + 1) + k] = 1;
                else data[(size_t)n * (kmax + 1) + k] =
                         data[(size_t)(n - 1) * (kmax + 1) + (k - 1)] +
                         data[(size_t)(n - 1) * (kmax + 1) + k];
            }
        }
    }
    inline comb_t operator()(int n, int k) const {
        if (k > n || k < 0 || n < 0) return 0;
        return data[(size_t)n * (kmax + 1) + k];
    }
};

// Combinatorial index of an ascending vertex list of length m
static inline comb_t comb_index(const int32_t* v, int m, const BinomialTable& b) {
    comb_t idx = 0;
    for (int k = 1; k <= m; ++k) idx += b(v[k - 1], k);
    return idx;
}
// Combinatorial index of the face obtained by omitting position omit
static inline comb_t face_index_without(const int32_t* v, int m, int omit,
                                        const BinomialTable& b) {
    comb_t idx = 0;
    for (int k = 1; k <= omit - 1; ++k) idx += b(v[k - 1], k);
    for (int k = omit + 1; k <= m; ++k) idx += b(v[k - 1], k - 1);
    return idx;
}

// ------------------------------------------------------------
// EdgeList: the dimension-1 simplices in filtration order
// ------------------------------------------------------------

struct EdgeList {
    size_t count = 0;
    std::vector<value_t> diam;      // diameters
    std::vector<int32_t> verts;     // vertices, flat, 2 per edge: edge r is [2r-2, 2r-1]
    inline const int32_t* vp(size_t r) const { return &verts[2 * (r - 1)]; }
    inline value_t dm(size_t r) const { return diam[r - 1]; }
};

// ------------------------------------------------------------
// Sorting a level into filtration order
// ------------------------------------------------------------

struct SortScratch {
    std::vector<rank_t> cnt;    // histogram of bucket counts
    std::vector<value_t> dbuf, sdbuf;
    std::vector<int32_t> vbuf, svbuf;
    std::vector<std::pair<comb_t, rank_t>> kv;
    std::vector<value_t> kvd;
};

// ------------------------------------------------------------
// Bucket sort of a generated level into filtration order
// ------------------------------------------------------------

// find the bucket based on diameter d. lo = range min, inv = 1/(hi-lo), nb = num buckets
static inline int bucket_of(value_t d, value_t lo, value_t inv, int nb) {
    int b = (int)((d - lo) * inv * nb);
    if (b < 0) return 0;
    if (b >= nb) return nb - 1;
    return b;
}

// direct sort for n<=32, depth >=5, or if dim_dim==dim_max
// comparison sort used when n>32, else insertion sort
static void sort_slice_small(std::vector<value_t>& diam, std::vector<int32_t>& verts, int vpc,
                             size_t a, size_t b, const BinomialTable& bt, SortScratch& sc,
                             bool comparison) {
    size_t n = b - a + 1;
    if (n <= 1) return;
    if (sc.kv.size() < n) { sc.kv.resize(n); sc.kvd.resize(n); }
    if (sc.sdbuf.size() < n) sc.sdbuf.resize(n);
    if (sc.svbuf.size() < n * (size_t)vpc) sc.svbuf.resize(n * (size_t)vpc);
    for (size_t t = 0; t < n; ++t) {
        size_t p = a + t - 1;
        sc.kvd[t] = diam[p];
        const comb_t ci = comb_index(&verts[p * vpc], vpc, bt);
        sc.kv[t] = { vpc == 2 ? tie_key(ci, verts[p * vpc], verts[p * vpc + 1]) : ci, (rank_t)p };
    }
    std::vector<rank_t>& ord = sc.cnt;
    if (ord.size() < n) ord.resize(n);
    for (size_t t = 0; t < n; ++t) ord[t] = (rank_t)t;
    auto less = [&](rank_t x, rank_t y) {
        if (sc.kvd[x] != sc.kvd[y]) return sc.kvd[x] < sc.kvd[y];
        return sc.kv[x].first < sc.kv[y].first;
    };
    if (comparison) std::sort(ord.begin(), ord.begin() + n, less);  // built in comparison sort
    else {
        // insertion sort
        for (size_t i = 1; i < n; ++i) {
            rank_t x = ord[i];
            size_t j = i;
            while (j > 0 && less(x, ord[j - 1])) { ord[j] = ord[j - 1]; --j; }
            ord[j] = x;
        }
    }
    // order in buffer
    for (size_t t = 0; t < n; ++t) {
        size_t p = (size_t)sc.kv[ord[t]].second;
        sc.sdbuf[t] = diam[p];
        std::memcpy(&sc.svbuf[t * vpc], &verts[p * vpc], sizeof(int32_t) * vpc);
    }
    // copy back
    for (size_t t = 0; t < n; ++t) {
        diam[a + t - 1] = sc.sdbuf[t];
        std::memcpy(&verts[(a + t - 1) * vpc], &sc.svbuf[t * vpc], sizeof(int32_t) * vpc);
    }
}

// sort a bucket, a = start index, b = end index
static void sort_slice(std::vector<value_t>& diam, std::vector<int32_t>& verts, int vpc,
                       size_t a, size_t b, const BinomialTable& bt, SortScratch& sc,
                       int depth) {
    size_t n = b - a + 1;
    if (n <= 1) return;     // singleton
    if (n <= 32 || depth >= 5) { sort_slice_small(diam, verts, vpc, a, b, bt, sc, n > 32); return; } // small or depth >=5 directly sort

    value_t dmin = VINF, dmax = -VINF;
    for (size_t i = a; i <= b; ++i) {
        value_t d = diam[i - 1];
        if (d < dmin) dmin = d;
        if (d > dmax) dmax = d;
    }
    if (dmax == dmin) { sort_slice_small(diam, verts, vpc, a, b, bt, sc, true); return; } // recursive on diam offers nothing

    int nb = (int)(n >> 2);     // n/4 buckets
    if (nb < 2) nb = 2;         // floor of two, unreachable but safe if n cap changes
    value_t inv = 1.0 / (dmax - dmin);
    std::vector<rank_t> cnt(nb + 1, 0);
    for (size_t i = a; i <= b; ++i) cnt[bucket_of(diam[i - 1], dmin, inv, nb) + 1] += 1;   // make histogram
    for (int t = 1; t <= nb; ++t) cnt[t] += cnt[t - 1];  // cnt[0] = 0, cnt[bk] = number of elements in buckets 0 â€¦ bk-1 = bucket bk's 0-based start offset
    std::vector<rank_t> bounds(cnt);

    // resize diam and vertex buffs
    if (sc.dbuf.size() < n) sc.dbuf.resize(n);
    if (sc.vbuf.size() < n * (size_t)vpc) sc.vbuf.resize(n * (size_t)vpc);
    // sort into buckets
    for (size_t i = a; i <= b; ++i) {
        value_t d = diam[i - 1];
        int bk = bucket_of(d, dmin, inv, nb);
        rank_t p = cnt[bk]++;
        sc.dbuf[p] = d;
        std::memcpy(&sc.vbuf[(size_t)p * vpc], &verts[(i - 1) * vpc], sizeof(int32_t) * vpc);
    }
    // copy back
    for (size_t t = 0; t < n; ++t) {
        diam[a + t - 1] = sc.dbuf[t];
        std::memcpy(&verts[(a + t - 1) * vpc], &sc.vbuf[t * vpc], sizeof(int32_t) * vpc);
    }
    // recursion on each new bucket
    for (int bk = 0; bk < nb; ++bk) {
        size_t sa = a + (size_t)bounds[bk];
        size_t sb = a + (size_t)bounds[bk + 1] - 1;
        if (sb > sa) sort_slice(diam, verts, vpc, sa, sb, bt, sc, depth + 1);
    }
}

// diam = diameters
// verts = vertices
// vpc = vertices per simplex
// starts = starts of buckets
// nb = number of buckets
static void finish_buckets(std::vector<value_t>& diam, std::vector<int32_t>& verts, int vpc,
                           const std::vector<rank_t>& starts, int nb,
                           const BinomialTable& bt, SortScratch& sc) {
    for (int b = 0; b < nb; ++b) {
        size_t a = (size_t)starts[b] + 1;
        size_t e = (size_t)starts[b + 1];
        if (e > a) sort_slice(diam, verts, vpc, a, e, bt, sc, 1);
    }
}

// ------------------------------------------------------------
// Dimension 1: edges, in filtration order
// first scan builds the diameter histogram, second puts edges in buckets
// ------------------------------------------------------------

static void build_edges(const DistanceMatrix& dist, value_t threshold,
                        const BinomialTable& bt, SortScratch& sc, EdgeList& out) {
    int n = dist.n;
    int64_t cap = (int64_t)n * (n - 1) / 2;
    int nb = (int)(cap >> 2);           // 4 edges per bucket
    if (nb < 1024) nb = 1024;           // lower bound
    if (nb > (1 << 16)) nb = 1 << 16;   // upper bound for memory
    value_t dmin = 0.0;
    value_t inv = (std::isfinite(threshold) && threshold > 0) ? 1.0 / threshold : 0.0;
    std::vector<rank_t> cnt(nb + 1, 0);

    // pass 1: diameter histogram
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            value_t d = dist(i, j);
            if (d <= threshold) {
                cnt[bucket_of(d, dmin, inv, nb) + 1] += 1;
            }
        }
    }
    for (int t = 1; t <= nb; ++t) cnt[t] += cnt[t - 1];
    size_t count = (size_t)cnt[nb];
    out.count = count;
    if (count == 0) return;
    std::vector<rank_t> starts(cnt);

    out.diam.resize(count);
    out.verts.resize(2 * count);
    // pass 2
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            value_t d = dist(i, j);
            if (d <= threshold) {
                int b = bucket_of(d, dmin, inv, nb);
                rank_t p = cnt[b]++;
                out.diam[p] = d;
                out.verts[2 * (size_t)p] = i;
                out.verts[2 * (size_t)p + 1] = j;
            }
        }
    }
    finish_buckets(out.diam, out.verts, 2, starts, nb, bt, sc);
}

// ------------------------------------------------------------
// Dimensions >= 2: the generation forest of an edge block
//
// For the edge e = {lo, hi}, let g be the graph of the strictly earlier
// edges. A node is a set S of added vertices, listed in decreasing order,
// and represents the simplex e u S. Its children add one vertex of
//     F(S) = N_g(lo) n N_g(hi) n N_g(S) n [0, min S),
// so F(S) is also the borrowed extension frontier of e u S: its minimum f
// gives the apparent cofacet e u S u {f}. That first child is a leaf, since
// nothing in F(S) lies below f. Every node is therefore exactly one of
//   lower     F(S) nonempty; paired with its first child,
//   upper     the first child of its parent, a leaf,
//   critical  a leaf that is not a first child.
// ------------------------------------------------------------

// A borrowed extension frontier from the generation forest. Its first bit
// is the oldest cofacet for which the current simplex is the youngest facet.
struct ExtensionFrontier {
    const uint64_t* parent;
    const uint64_t* neighbor;
    int limit;
    int first() const {
        for (int word = 0; word * 64 < limit; ++word) {
            uint64_t bits = parent[word] & neighbor[word];
            if (word == (limit >> 6) && (limit & 63))
                bits &= ((uint64_t)1 << (limit & 63)) - 1;
            if (bits) return word * 64 + redzed_ctz64(bits);
        }
        return -1;
    }
};

static inline bool bit_test(const uint64_t* a, int v) {
    return (a[v >> 6] >> (v & 63)) & 1u;
}

// mask of the bits strictly below position b within its word
static inline uint64_t below_mask(int b) {
    return (b & 63) ? (((uint64_t)1 << (b & 63)) - 1) : 0;
}

// first set bit of a among words [0, wl), or -1
static inline int first_bit(const uint64_t* a, int wl) {
    for (int w = 0; w < wl; ++w)
        if (a[w]) return w * 64 + redzed_ctz64(a[w]);
    return -1;
}

//############################################################################
// RedZeD_VR algorithm
//############################################################################

// ============================================================
// Active-simplex registry
//
// The keys of R_n are exactly the active n-simplices
// The registry keeps its vertex list
// for every (n-1)-face the list of active simplices containing it (with the extra vertex)
// ============================================================

struct ActiveReg {
    int m = 0;                              // vertices per top simplex (= n + 1)
    FastMap slot_of;                        // active rank -> vertex-slot
    std::vector<int32_t> verts;             // flat, m per slot (VERTEX ids, not ranks)
    std::vector<slot_t> freelist;
    size_t nslots = 0;
    FaceSlot face_slot;                    // face comb index -> list slot
    std::vector<std::vector<rank_t>> lr;    // per list slot: active ranks
    std::vector<std::vector<int32_t>> lw;   // per list slot: the extra vertex
    std::vector<std::vector<slot_t>> ls;    // per list slot: that active's R-set pool slot
    std::vector<slot_t> lfree;
    ActiveReg() : slot_of(1024) {}
};

// ============================================================
// Whole-run state
// ============================================================

struct State {
    int nv = 0, n = 0;                  // vertex count, homology degree
    DistanceMatrix dist;                // distance matrix
    BinomialTable binom;                // binomial table
    std::vector<SetDict> R, Ri;         // vect of R's and Ri's as set dicts
    std::vector<std::vector<std::pair<value_t, value_t>>> pairs;  // pairs found
    EdgeList edges;                     // sorted edges

    // face --> pool slot lookup
    FaceSlot csmap;
    std::vector<FaceSlot> css;
    // Vertex certificates. kcnt[d][v] counts the annotated d-simplices
    // (keys of R[d], 2 <= d < n) containing v, and kbits[d] marks the
    // vertices with a nonzero count. acnt/abits do the same for the
    // registered active n-simplices; aepoch changes whenever they change.
    std::vector<std::vector<int32_t>> kcnt;
    std::vector<std::vector<uint64_t>> kbits;
    std::vector<int32_t> acnt;
    std::vector<uint64_t> abits;
    uint64_t aepoch = 0;
    bool cson = false;
    int csdim = 0;

    UnionFind* uf = nullptr;            // union find for dimension 0

    // bar = r \partial x (called bar because notation was origonally r\partial = \overline{\partial})
    // buf = buffer for xor, touched = snapshot of Ri[y], others = bar \ {j} : entries whose Ri needs updating
    // topbar = r \partial for n+1 dimensional simplices, swapbuf = buffer
    SSet bar, buf, touched, others, topbar, swapbuf;
    std::vector<rank_t> removed;        // keys removed from R
    ActiveReg act;

    // Reusable Step-1 state
    std::vector<char> seen;                         // seen verts as a vect
    std::vector<uint64_t> seenbits;                 // same info as a bitset to make step 2 subtraction fast
    std::vector<int32_t> seedverts;                 // set of candidate vertices
    std::vector<std::vector<slot_t>> seedlists;     // R-set slots of the face-sharing actives

    std::vector<uint64_t> rbits;        // bitset adjacency grown one edge at a time
    std::vector<int32_t> rlo, rhi;      // lowest / highest bit for a vertex
    size_t rptr = 1;                    // pointer into edge list
    int words = 0;                      // num words
    // coface_buf = buffer for n+1 simplex, top_buf = buffer for n simplex
    std::vector<int32_t> coface_buf, top_buf;

    // optional simplex pairs: one entry per stored interval of pairs[k] in the same order
    std::vector<std::vector<int32_t>> sbirth;   // flat birth-simplex vertices, k+1 per entry of pairs[k]
    std::vector<std::vector<int32_t>> sdeath;   // flat death-simplex vertices, k+2 per entry, all -1 = infinite
    bool want_spx = false;                      // record simplex pairs, left empty when false
};

// is b ~ a
static inline bool rbit(const State& st, int a, int b) {
    return (st.rbits[(size_t)a * st.words + (b >> 6)] >> (b & 63)) & 1ull;
}

// ============================================================
// Reduction bookkeeping
// ============================================================

// get the diameter of a p dimensional simplex r
// Ri used for diams since only ever called on alive elements
static inline value_t lvl_diam_of(State& st, int p, rank_t r) {
    if (p == 1) return st.edges.dm((size_t)r);
    return st.Ri[p].side_diam(r);
}
// get the vertices of a p dimensional simplex r
static inline const int32_t* lvl_verts_of(State& st, int p, rank_t r) {
    if (p == 1) return st.edges.vp((size_t)r);
    return st.R[p].side_vert(r);
}

// append the vertices of the p dimensional simplex r to out
static inline void append_verts(std::vector<int32_t>& out, State& st, int p, rank_t r) {
    const int32_t* v = (p == 1) ? st.edges.vp((size_t)r) : st.Ri[p].side_vert(r);
    out.insert(out.end(), v, v + (p + 1));
}

// Vertex reference counts: a set of simplices covers v when one of them contains v.
static inline void cover_add(std::vector<int32_t>& cnt, std::vector<uint64_t>& bits,
                             const int32_t* v, int m) {
    for (int i = 0; i < m; ++i)
        if (cnt[v[i]]++ == 0) bits[v[i] >> 6] |= (uint64_t)1 << (v[i] & 63);
}
static inline void cover_remove(std::vector<int32_t>& cnt, std::vector<uint64_t>& bits,
                                const int32_t* v, int m) {
    for (int i = 0; i < m; ++i)
        if (--cnt[v[i]] == 0) bits[v[i] >> 6] &= ~((uint64_t)1 << (v[i] & 63));
}
// The d-simplex with vertices v just received a nonzero annotation.
static inline void key_added(State& st, int d, const int32_t* v) {
    if (d >= 2 && d < st.n) cover_add(st.kcnt[d], st.kbits[d], v, d + 1);
}

// remove z from csmap (comb index --> slot)
// apply sometimes false since there isn't always a csmap (i.e. H1 or during AE)
// Called exactly when an annotated lower-dimensional key z is about to be erased.
static inline void cs_clear(State& st, rank_t z, bool apply) {
    if (!apply) return;
    const int32_t* v = lvl_verts_of(st, st.csdim, z);
    if (st.csdim >= 2) cover_remove(st.kcnt[st.csdim], st.kbits[st.csdim], v, st.csdim + 1);
    st.css[st.csdim].set(comb_index(v, st.csdim + 1, st.binom), 0);
}

// special case for if r \partial = {y}, remove y from each R[x] st y in R[y]
static void remove_maximal(State& st, SetDict& Rd, SetDict& Rid, rank_t y, bool apply_cs) {
    st.removed.clear();
    slot_t us = Rid.slot(y);
    st.touched = Rid.at(us);    // Ri[y]
    Rid.erase(y);               // y dies
    for (rank_t z : st.touched) {
        slot_t zs = Rd.slot(z); // never 0: z in Ri[y] means y in R[z], so z is a key of R
        Rd.remove_elem(zs, y);
        if (Rd.at(zs).empty()) {    // z now inactive, remove
            cs_clear(st, z, apply_cs);
            Rd.erase(z);
            st.removed.push_back(z);
        }
    }
}

// general case, bar = r partial size geq 2, j = youngest element
static void replace_pivot(State& st, SetDict& Rd, SetDict& Rid, const SSet& bar, rank_t j,
                          bool apply_cs) {
    st.removed.clear();
    slot_t us = Rid.slot(j);    // never 0: j = bar.back(), same as remove_maximal
    st.touched = Rid.at(us);    // Ri[j]

    st.others.clear();          // others = bar \ {j}
    for (rank_t y : bar) if (y != j) st.others.push_back(y);

    for (rank_t z : st.touched) {
        slot_t zs = Rd.slot(z); // never 0: z in Ri[j] means j in R[z], so z is a key of R
        Rd.xor_into(zs, bar, st.swapbuf);
        if (Rd.at(zs).empty()) {
            cs_clear(st, z, apply_cs);
            Rd.erase(z);
            st.removed.push_back(z);
        }
    }

    size_t K = st.touched.size();
    for (rank_t y : st.others) {
        // never 0: y in bar means y is an element of some R set, so a key of Ri
        SSet& sy = Rid.at(Rid.slot(y));
        if (K * 128 < sy.size()) {  // toggle is faster when touched is significalty smaller than sy
            for (rank_t z : st.touched) sset_toggle(sy, z);
        } else {
            sset_xor(sy, st.touched, st.buf);
        }
        if (sy.empty()) Rid.erase(y);
    }
    Rid.erase(j);
}

// doomed = set of ranks that just became inactive, remove them form active reg if present
static void unregister_active(State& st, const std::vector<rank_t>& doomed) {
    ActiveReg& ar = st.act;
    for (rank_t rk : doomed) {
        slot_t slot = ar.slot_of.get(rk);
        if (!slot) continue;
        const int32_t* base = &ar.verts[(size_t)(slot - 1) * ar.m];
        for (int omit = 1; omit <= ar.m; ++omit) {
            comb_t f = face_index_without(base, ar.m, omit, st.binom);
            slot_t lsx = ar.face_slot.get(f);
            if (!lsx) continue;
            auto& lr = ar.lr[lsx - 1];
            auto& lw = ar.lw[lsx - 1];
            auto& lsl = ar.ls[lsx - 1];
            for (size_t k = 0; k < lr.size(); ++k) {
                if (lr[k] == rk) {
                    lr[k] = lr.back(); lr.pop_back();
                    lw[k] = lw.back(); lw.pop_back();
                    lsl[k] = lsl.back(); lsl.pop_back();
                    break;
                }
            }
            if (lr.empty()) { ar.face_slot.set(f, 0); ar.lfree.push_back(lsx); }
        }
        if (st.n >= 2) { cover_remove(st.acnt, st.abits, base, ar.m); ++st.aepoch; }
        ar.slot_of.erase(rk);
        ar.freelist.push_back(slot);
    }
}

// register an active simplex that is active after active enumeration
static void register_active(State& st, rank_t rk, slot_t rslot, const int32_t* verts) {
    ActiveReg& ar = st.act;
    slot_t slot;
    // allocate a new slot if freelist is empty, otherwise pop a slot
    if (ar.freelist.empty()) {
        ++ar.nslots;
        ar.verts.resize(ar.nslots * (size_t)ar.m);
        slot = (slot_t)ar.nslots;
    } else {
        slot = ar.freelist.back(); ar.freelist.pop_back();
    }
    int32_t* base = &ar.verts[(size_t)(slot - 1) * ar.m];
    for (int i = 0; i < ar.m; ++i) base[i] = verts[i];
    if (st.n >= 2) { cover_add(st.acnt, st.abits, base, ar.m); ++st.aepoch; }
    ar.slot_of.set(rk, slot);
    for (int omit = 1; omit <= ar.m; ++omit) {
        comb_t f = face_index_without(base, ar.m, omit, st.binom);
        slot_t lsx = ar.face_slot.get(f);
        if (!lsx) {
            if (ar.lfree.empty()) {
                ar.lr.push_back({}); ar.lw.push_back({}); ar.ls.push_back({});
                lsx = (slot_t)ar.lr.size();
            } else {
                lsx = ar.lfree.back(); ar.lfree.pop_back();
            }
            ar.face_slot.set(f, lsx);
        }
        ar.lr[lsx - 1].push_back(rk);
        ar.lw[lsx - 1].push_back(base[omit - 1]);
        ar.ls[lsx - 1].push_back(rslot);
    }
}

// handles r partial x \neq 0 for x of dimension d
// sdiam = simplex diam, used to store pair
static void resolve_bar(State& st, int d, SSet& bar, value_t sdiam) {
    SetDict& Rd = st.R[d - 1];
    SetDict& Rid = st.Ri[d - 1];
    st.csdim = d - 1;
    bool apply_cs = (d - 1 < st.n);
    rank_t j = bar.back();
    value_t jdiam = lvl_diam_of(st, d - 1, j);

    // j is the birth simplex of the interval, recorded before its pool slot is freed
    // death simplex is the current d dimensional simplex
    // left in coface_buf by coface_ready in the top dimension and in top_buf by the generator below it
    if (st.want_spx && sdiam != jdiam) {
        append_verts(st.sbirth[d - 1], st, d - 1, j);
        const int32_t* dv = (d == st.n + 1) ? st.coface_buf.data() : st.top_buf.data();
        st.sdeath[d - 1].insert(st.sdeath[d - 1].end(), dv, dv + (d + 1));
    }

    if (bar.size() == 1) remove_maximal(st, Rd, Rid, j, apply_cs);
    else replace_pivot(st, Rd, Rid, bar, j, apply_cs);

    if (d == st.n + 1 && !st.removed.empty()) unregister_active(st, st.removed);  // top dimension, need to unregister no longer active
    if (sdiam != jdiam) st.pairs[d - 1].push_back({jdiam, sdiam});   // store pairs of nonzero length
}

// ============================================================
// Active enumeration
// ============================================================

// advance rbits to new radius r
static void advance_rbits(State& st, value_t r) {
    const EdgeList& lv = st.edges;
    size_t p = st.rptr, cnt = lv.count;
    while (p <= cnt && lv.diam[p - 1] <= r) {
        int i = lv.verts[2 * (p - 1)];
        int j = lv.verts[2 * (p - 1) + 1];
        int wj = j >> 6, wi = i >> 6;
        st.rbits[(size_t)i * st.words + wj] |= (uint64_t)1 << (j & 63);
        st.rbits[(size_t)j * st.words + wi] |= (uint64_t)1 << (i & 63);
        if (st.rlo[i] > wj) st.rlo[i] = wj;
        if (st.rhi[i] < wj) st.rhi[i] = wj;
        if (st.rlo[j] > wi) st.rlo[j] = wi;
        if (st.rhi[j] < wi) st.rhi[j] = wi;
        ++p;
    }
    st.rptr = p;
}

// add a vertex to a sortecd list of vertices
static inline int merge_vertex(int32_t* out, const int32_t* xv, int m, int32_t w) {
    int i = 0, j = 0;
    while (i < m && xv[i] < w) out[j++] = xv[i++];
    out[j] = w;
    int wpos = j + 1;
    ++j;
    while (i < m) out[j++] = xv[i++];
    return wpos;
}

// diameter of the face given by omitting the vertex omit
static inline value_t face_diameter(const int32_t* v, int m, int omit,
                                    const DistanceMatrix& dist) {
    value_t diam = 0.0;
    for (int a = 1; a <= m; ++a) {
        if (a == omit) continue;
        for (int b = a + 1; b <= m; ++b) {
            if (b == omit) continue;
            value_t d = dist(v[a - 1], v[b - 1]);
            if (d > diam) diam = d;
        }
    }
    return diam;
}

// Edge-primary forward order: diameter, maximum diametral edge index,
// dimension, simplex combinatorial index. The youngest facet retains the
// selected edge and deletes the smallest vertex outside that edge.
struct EdgePrimaryContext {
    comb_t edge;
    int32_t first_nonedge;
};

static EdgePrimaryContext edge_primary_context(const int32_t* x, int m,
                                               value_t r, const DistanceMatrix& dist,
                                               const BinomialTable& bt, int nv) {
    if (m == 2) return {bt(x[1], 2) + x[0], nv};
    EdgePrimaryContext ctx = {-1, nv};
    int a = -1, b = -1;
    for (int j = 1; j < m; ++j)
        for (int i = 0; i < j; ++i)
            if (dist(x[i], x[j]) == r) {
                comb_t e = bt(x[j], 2) + x[i];
                if (e > ctx.edge) { ctx.edge = e; a = x[i]; b = x[j]; }
            }
    for (int i = 0; i < m; ++i)
        if (x[i] != a && x[i] != b) { ctx.first_nonedge = x[i]; break; }
    return ctx;
}

static bool coface_ready(int32_t* cand, const int32_t* xverts, int m, int32_t w,
                         const EdgePrimaryContext& ctx, value_t D,
                         const DistanceMatrix& dist, const BinomialTable& bt) {
    // For edges, the new order is unchanged. Keep the cheaper existing test.
    if (m == 2) {
        if (w > xverts[0] && !(dist(w, xverts[1]) < D)) return false;
        if (w > xverts[1] && !(dist(w, xverts[0]) < D)) return false;
        merge_vertex(cand, xverts, m, w);
        return true;
    }
    if (w >= ctx.first_nonedge) return false;
    for (int i = 0; i < m; ++i) {
        value_t d = dist(w, xverts[i]);
        if (d > D) return false;
        if (d == D && bt(std::max(w, xverts[i]), 2) + std::min(w, xverts[i]) > ctx.edge)
            return false;
    }
    merge_vertex(cand, xverts, m, w);
    return true;
}

// Step 1: candidate vertices w such that xverts U {w} is a valid coface containing
// another active simplex
static void collect_candidates(State& st, const int32_t* xverts, int limit) {
    for (int32_t w : st.seedverts) {    // only need to reset vertices actually found, why seedverts is stored
        st.seen[w] = 0;
        st.seedlists[w].clear();
        st.seenbits[w >> 6] = 0;
    }
    st.seedverts.clear();
    ActiveReg& ar = st.act;
    int m = ar.m;
    for (int omit = 1; omit <= m; ++omit) {     // faces of x
        comb_t f = face_index_without(xverts, m, omit, st.binom);
        slot_t lsx = ar.face_slot.get(f);
        if (!lsx) continue;
        int xextra = xverts[omit - 1];
        const auto& lw = ar.lw[lsx - 1];    // extra verts
        const auto& lsl = ar.ls[lsx - 1];   // pool slots
        for (size_t t = 0; t < lw.size(); ++t) {
            int w = lw[t];
            if (w >= limit) continue;
            if (rbit(st, xextra, w)) {  // d(xextra,w)<=r, store
                if (!st.seen[w]) {
                    st.seen[w] = 1;
                    st.seedverts.push_back(w);
                    st.seenbits[w >> 6] |= (uint64_t)1 << (w & 63);
                }
                st.seedlists[w].push_back(lsl[t]);  // add (x \ omit U {w}): by end of fcn stores all other active faces of x U w
            }
        }
    }
}

// Step 2: does another coface exist not yet processed
static bool has_leftover_coface(State& st, const int32_t* xverts, int m, const EdgePrimaryContext& ctx,
                                value_t r) {
    const uint64_t* rb = st.rbits.data();
    int words = st.words, nv = st.nv;
    // only words nonzero for all verts can survive intersection
    int wlo = 0, whi = words - 1;
    for (int i = 0; i < m; ++i) {
        int v = xverts[i];
        if (st.rlo[v] > wlo) wlo = st.rlo[v];
        if (st.rhi[v] < whi) whi = st.rhi[v];
    }
    const int limit = ctx.first_nonedge;
    if (limit == 0) return false;
    whi = std::min(whi, (limit - 1) >> 6);
    for (int w = wlo; w <= whi; ++w) {
        uint64_t acc = rb[(size_t)xverts[0] * words + w];
        if (!acc) continue;
        for (int i = 1; i < m; ++i) {   // repeated intersection
            acc &= rb[(size_t)xverts[i] * words + w];
            if (!acc) break;
        }
        if (!acc) continue;
        acc &= ~st.seenbits[w];     // intersect with complement of seen
        if (w == (limit >> 6) && (limit & 63))
            acc &= ((uint64_t)1 << (limit & 63)) - 1;
        while (acc) {
            int bp = redzed_ctz64(acc);
            acc &= acc - 1;
            int cand = w * 64 + bp;
            if (cand >= nv) break;
            merge_vertex(st.coface_buf.data(), xverts, m, (int32_t)cand);
            return true;    // membership in the earlier-edge graph certifies readiness
        }
    }
    return false;
}

// writes out XOR of x and seeds into out
static void xor_many(State& st, SSet& out, SetDict& Rn, slot_t xslot,
                     const std::vector<slot_t>& seeds) {
    out.clear();
    size_t k = seeds.size();
    size_t start = 0;
    // different cases of when to use xor or xor2
    if (xslot) {
        if (k >= 1) { sset_xor2(out, Rn.at(xslot), Rn.at(seeds[0])); start = 1; }
        else { out = Rn.at(xslot); return; }
    } else if (k >= 2) {
        sset_xor2(out, Rn.at(seeds[0]), Rn.at(seeds[1])); start = 2;
    }
    for (size_t t = start; t < k; ++t) sset_xor(out, Rn.at(seeds[t]), st.buf);
}

// process boundary of top simplex = xslot U seeds
// returns true if death simplex, false if birth simplex
static bool process_seeded(State& st, slot_t xslot, const std::vector<slot_t>& seeds,
                           value_t top_diam) {
    xor_many(st, st.topbar, st.R[st.n], xslot, seeds);
    if (st.topbar.empty()) return false;
    resolve_bar(st, st.n + 1, st.topbar, top_diam);
    return true;
}

// process if step 2 finds an extra simplex
static void process_leftover(State& st, slot_t xslot, value_t top_diam) {
    st.topbar = st.R[st.n].at(xslot);
    resolve_bar(st, st.n + 1, st.topbar, top_diam);
}

// run active enumeration on a simplex with xrank, xidx, verts, and sdiam
static void run_active_enumeration(State& st, rank_t xrank, comb_t xidx, const int32_t* verts,
                                   value_t sdiam, int edge0 = -1, int edge1 = -1,
                                   const EdgePrimaryContext* prepared = nullptr) {
    int n = st.n, m = n + 1;
    EdgePrimaryContext ctx;
    if (prepared) ctx = *prepared;
    else if (edge0 < 0) ctx = edge_primary_context(verts, m, sdiam, st.dist, st.binom, st.nv);
    else {
        ctx.edge = st.binom(edge1, 2) + edge0;
        ctx.first_nonedge = st.nv;
        for (int i = 0; i < m; ++i)
            if (verts[i] != edge0 && verts[i] != edge1) {
                ctx.first_nonedge = verts[i]; break;
            }
    }
    if (!prepared) collect_candidates(st, verts, ctx.first_nonedge);      // step 1 extra vertex candinates
    SetDict& Rn = st.R[n];
    slot_t xslot = Rn.slot(xrank);

    bool dirty = false;
    for (size_t t = 0; t < st.seedverts.size(); ++t) {  // for each candidate vertex
        int32_t w = st.seedverts[t];
        const std::vector<slot_t>& sdw = st.seedlists[w];
        if (seeded_is_noop(Rn, xslot, sdw)) continue;
        merge_vertex(st.coface_buf.data(), verts, m, w);
        dirty |= process_seeded(st, xslot, sdw, sdiam);
    }

    // fast path for if step 1 did nothing
    if (!dirty) {
        if (has_leftover_coface(st, verts, m, ctx, sdiam)) {
            Rn.erase(xrank);
            st.Ri[n].erase(xrank);
            return;
        }
        register_active(st, xrank, xslot, verts);
        return;
    }

    xslot = Rn.slot(xrank);     // x could have became inactive via step 1
    if (xslot) {
        if (has_leftover_coface(st, verts, m, ctx, sdiam)) process_leftover(st, xslot, sdiam); // step 2 if still active
        xslot = Rn.slot(xrank);
    }
    if (xslot) register_active(st, xrank, xslot, verts);    // register active if still active
}

// Fuse a top-dimensional birth with its immediate zero-persistence partner.
// If no eligible cofacet has another active facet, any eligible cofacet has
// reduced boundary exactly the newborn unit. The pair can be omitted without
// creating a basis label or touching an old annotation. If no cofacet exists,
// register the newborn directly. Otherwise use the full live-annotation update.
static void start_top_birth(State& st, rank_t rank, comb_t ci,
                            const int32_t* verts, value_t diameter,
                            int edge0, int edge1,
                            const ExtensionFrontier* frontier = nullptr) {
    const int m = st.n + 1;
    EdgePrimaryContext ctx = {st.binom(edge1, 2) + edge0, st.nv};
    for (int i = 0; i < m; ++i)
        if (verts[i] != edge0 && verts[i] != edge1) {
            ctx.first_nonedge = verts[i]; break;
        }
    collect_candidates(st, verts, ctx.first_nonedge);
    const bool isolated = st.seedverts.empty();
    if (isolated && (frontier ? frontier->first() >= 0 : has_leftover_coface(st, verts, m, ctx, diameter))) return;

    SetDict& R = st.R[st.n];
    SetDict& Ri = st.Ri[st.n];
    slot_t a = R.singleton(rank, rank);
    slot_t b = Ri.singleton(rank, rank);
    R.set_side(a, diameter, verts);
    Ri.set_side(b, diameter, verts);
    if (isolated) register_active(st, rank, a, verts);
    else run_active_enumeration(st, rank, ci, verts, diameter, edge0, edge1, &ctx);
}

// Cancel a lower-dimensional apparent pair (sigma, sigma u {w}) before
// allocating the newborn basis label of sigma. The other facets of the
// partner already exist. Their annotation sum is the remaining annotation of
// sigma after eliminating the new unit. The partner is the first child of
// sigma in the generation forest, which the walker never emits.
static void cancel_lower(State& st, int d, rank_t rank, comb_t ci,
                         const int32_t* verts, value_t diameter, int w) {
    const int m = d + 1;
    const int omitted = merge_vertex(st.coface_buf.data(), verts, m, w);
    st.topbar.clear();
    for (int omit = 1; omit <= m + 1; ++omit) {
        if (omit == omitted) continue;
        comb_t face = face_index_without(st.coface_buf.data(), m + 1, omit, st.binom);
        slot_t slot = st.css[d].get(face);
        if (slot) sset_xor(st.topbar, st.R[d].at(slot), st.buf);
    }
    if (!st.topbar.empty()) {
        SetDict& R = st.R[d];
        SetDict& Ri = st.Ri[d];
        slot_t slot = R.create(rank);
        R.at(slot) = st.topbar;
        R.touch(slot);
        R.set_side(slot, diameter, verts);
        st.css[d].set(ci, slot);
        key_added(st, d, verts);
        for (rank_t label : st.topbar) {
            slot_t inverse = Ri.slot(label);
            assert(inverse);
            auto& uses = Ri.at(inverse);
            assert(uses.empty() || uses.back() < rank);
            uses.push_back(rank);
            Ri.touch(inverse);
        }
    }
}

static void emit_infinite(State& st, int p) {
    if (p < 1) return;
    std::vector<rank_t> live;
    st.Ri[p].keys(live);
    std::sort(live.begin(), live.end());
    for (rank_t x : live) {
        st.pairs[p].push_back({ lvl_diam_of(st, p, x), VINF });
        if (st.want_spx) {
            append_verts(st.sbirth[p], st, p, x);
            // no death simplex, a full width of -1 marks it infinite
            st.sdeath[p].insert(st.sdeath[p].end(), (size_t)(p + 2), -1);
        }
    }
}

// materialize the flat vertex buffers of pairs[k] into (birth_spx, death_spx) vertex lists
// bw = k+1 vertices per birth simplex (dimension k), dw = k+2 per death simplex (dimension k+1)
static std::vector<SimplexPair> spx_pairs(State& st, int k) {
    const std::vector<int32_t>& sb = st.sbirth[k];
    const std::vector<int32_t>& sd = st.sdeath[k];
    size_t bw = (size_t)k + 1, dw = (size_t)k + 2;
    size_t cnt = sb.size() / bw;
    std::vector<SimplexPair> out(cnt);
    for (size_t t = 0; t < cnt; ++t) {
        out[t].first.assign(sb.begin() + t * bw, sb.begin() + (t + 1) * bw);
        // infinite intervals have no death simplex, marked by the -1 sentinel
        if (sd[t * dw] != -1)
            out[t].second.assign(sd.begin() + t * dw, sd.begin() + (t + 1) * dw);
    }
    return out;
}

// ============================================================
// Pruned traversal of one edge block
//
// The walker visits the generation forest of the current edge in the same
// order as the full stream: one pass per dimension d = 2..n, children in
// ascending vertex order, so that every state change happens in the original
// order and ranks increase in that order. It omits only work that is
// certified to change nothing:
//
// * Upper cells. The first child of a lower node is its apparent partner and
//   a leaf. Its annotation update is performed when the lower node is
//   cancelled, so it is never emitted (this replaces deferred clearing).
// * Lower cells. A lower node and its first child form an apparent pair of
//   the edge-primary order, hence a persistence pair, so the lower node is
//   positive. Positivity depends only on cocycles of lower dimension, which
//   the processing order (top cofaces handled at their youngest facet)
//   updates identically. Its boundary annotation vanishes and is not
//   computed. Below the top dimension, its substituted annotation sum is
//   computed only when an annotated d-face of the partner may exist, which
//   requires the partner to meet the annotated vertices in at least d+1
//   vertices, including the partner vertex.
// * Isolated top births. A lower top cell is a fused no-op when no facet is
//   shared with a registered active simplex. Such a facet has n vertices, all
//   covered by active simplices, so fewer than n covered vertices certify
//   isolation. Children adjacent to the first child are lower, so whole words
//   of certified children are skipped by bit operations.
//
// Assertion-enabled builds recompute the omitted quantities and check that
// they are zero.
// ============================================================

struct BlockWalker {
    State& st;
    std::vector<rank_t>& next_rank;
    const uint64_t* g;
    int words, n, d = 2;
    int32_t lo = 0, hi = 0;
    value_t diam = 0;
    std::vector<int32_t> stack;         // added vertices in decreasing order
    std::vector<uint64_t> scratch;      // candidate sets F(S), one per depth
    std::vector<int32_t> cv;            // sorted vertices of the current cell

    BlockWalker(State& state, std::vector<rank_t>& ranks)
        : st(state), next_rank(ranks), g(state.rbits.data()), words(state.words), n(state.n) {
        stack.assign(n + 1, 0);
        scratch.assign((size_t)(n + 1) * words, 0);
        cv.assign(n + 2, 0);
    }

    // cv = {lo, hi} u stack[0..k-1] in ascending order
    inline void assemble(int k) {
        int32_t* m = cv.data();
        int i = 0, j = k - 1, t = 0;
        const int32_t base[2] = {lo, hi};
        while (i < 2 && j >= 0) m[t++] = (base[i] < stack[j]) ? base[i++] : stack[j--];
        while (i < 2) m[t++] = base[i++];
        while (j >= 0) m[t++] = stack[j--];
    }

    // st.bar = sum of the annotations of the facets of cv (a d-simplex)
    void boundary_annotation() {
        const int m = d + 1;
        st.bar.clear();
        SetDict& prev = st.R[d - 1];
        for (int omit = 1; omit <= m; ++omit) {
            comb_t f = face_index_without(cv.data(), m, omit, st.binom);
            slot_t fs = st.css[d - 1].get(f);
            if (fs) sset_xor(st.bar, prev.at(fs), st.buf);
        }
    }

#ifndef NDEBUG
    // An omitted lower cell must be positive. Below the top dimension, its
    // substituted annotation must vanish when not computed.
    void check_omitted_lower(int k, int partner, bool top) {
        assemble(k);
        boundary_annotation();
        assert(st.bar.empty());
        const int m = d + 1;
        if (!top) {
            const int omitted = merge_vertex(st.coface_buf.data(), cv.data(), m, partner);
            SSet sum;
            for (int omit = 1; omit <= m + 1; ++omit) {
                if (omit == omitted) continue;
                comb_t face = face_index_without(st.coface_buf.data(), m + 1, omit, st.binom);
                slot_t slot = st.css[d].get(face);
                if (slot) sset_xor(sum, st.R[d].at(slot), st.buf);
            }
            assert(sum.empty());
        } else {
            collect_candidates(st, cv.data(), first_nonedge(m));
            assert(st.seedverts.empty());
        }
    }
    int first_nonedge(int m) const {
        for (int i = 0; i < m; ++i)
            if (cv[i] != lo && cv[i] != hi) return cv[i];
        return st.nv;
    }
#endif

    // A critical cell: a leaf that is not a first child. Full processing.
    void critical(int k, rank_t sr, const ExtensionFrontier& frontier) {
        const int m = d + 1;
        assemble(k);
        const comb_t ci = comb_index(cv.data(), m, st.binom);
        boundary_annotation();
        if (st.bar.empty()) {
            if (d == n) {
                start_top_birth(st, sr, ci, cv.data(), diam, lo, hi, &frontier);
            } else {
                slot_t a = st.R[d].singleton(sr, sr);
                slot_t b = st.Ri[d].singleton(sr, sr);
                st.R[d].set_side(a, diam, cv.data());
                st.Ri[d].set_side(b, diam, cv.data());
                st.css[d].set(ci, a);
                key_added(st, d, cv.data());
            }
        } else {
            if (st.want_spx) std::memcpy(st.top_buf.data(), cv.data(), sizeof(int32_t) * (size_t)m);
            resolve_bar(st, d, st.bar, diam);
        }
    }

    // Emit the children of the node stack[0..depth-1] as d-simplices, d < n.
    void lower_level(const uint64_t* cand, int wl, int depth, int first) {
        ++next_rank[d];                         // the first child: an upper cell, never emitted
        const uint64_t* kb = st.kbits[d].data();
        for (int w = first >> 6; w < wl; ++w) {
            uint64_t bits = cand[w];
            if (w == (first >> 6)) bits &= ~((uint64_t)1 << (first & 63));
            while (bits) {
                const int x = w * 64 + redzed_ctz64(bits);
                bits &= bits - 1;
                const rank_t sr = ++next_rank[d];
                stack[depth] = x;
                const uint64_t* gx = g + (size_t)x * words;
                const ExtensionFrontier frontier = {cand, gx, x};
                // first is the minimum of cand and lies below x, so it is the
                // partner whenever it is adjacent to x
                const int f = bit_test(gx, first) ? first : frontier.first();
                if (f < 0) { critical(depth + 1, sr, frontier); continue; }
                bool maybe = false;
                if (bit_test(kb, f)) {
                    int c = 1 + bit_test(kb, lo) + bit_test(kb, hi) + bit_test(kb, x);
                    for (int i = 0; i < depth; ++i) c += bit_test(kb, stack[i]);
                    maybe = c >= d + 1;
                }
                if (maybe) {
                    assemble(depth + 1);
#ifndef NDEBUG
                    boundary_annotation();
                    assert(st.bar.empty());
#endif
                    cancel_lower(st, d, sr, comb_index(cv.data(), d + 1, st.binom), cv.data(), diam, f);
                }
#ifndef NDEBUG
                else check_omitted_lower(depth + 1, f, false);
#endif
            }
        }
    }

    // Emit the children of the node stack[0..depth-1] as top simplices. A top
    // rank only orders labels, so the child adding x receives r0 + 1 + x:
    // ranks stay strictly increasing in processing order without counting
    // the omitted children.
    void top_level(const uint64_t* cand, int wl, int depth, int first) {
        const rank_t r0 = next_rank[n];
        next_rank[n] = r0 + st.nv;
        const uint64_t* gf = g + (size_t)first * words;
        int last = first;                       // children up to last are done
        for (;;) {
            const uint64_t* ab = st.abits.data();
            int base = bit_test(ab, lo) + bit_test(ab, hi);
            for (int i = 0; i < depth; ++i) base += bit_test(ab, stack[i]);
            const uint64_t epoch = st.aepoch;
            bool restart = false;
            for (int w = last >> 6; w < wl && !restart; ++w) {
                const uint64_t after = (w > (last >> 6)) ? ~(uint64_t)0
                                     : ((last & 63) == 63) ? 0 : (~(uint64_t)0 << ((last & 63) + 1));
                const uint64_t lower = cand[w] & gf[w] & after;     // adjacent to first: lower cells
                uint64_t attention = cand[w] & ~gf[w] & after;      // other children: test their frontier
                if (base >= n) attention |= lower;
                else if (base == n - 1) attention |= lower & ab[w];
                uint64_t visit = attention;
#ifndef NDEBUG
                visit |= lower;                 // also revisit certified children to check them
#endif
                while (visit) {
                    const int bit = redzed_ctz64(visit);
                    visit &= visit - 1;
                    const int x = w * 64 + bit;
                    stack[depth] = x;
                    if (!((attention >> bit) & 1)) {
#ifndef NDEBUG
                        check_omitted_lower(depth + 1, first, true);
#endif
                        continue;
                    }
                    const uint64_t* gx = g + (size_t)x * words;
                    const ExtensionFrontier frontier = {cand, gx, x};
                    const rank_t sr = r0 + 1 + x;
                    const int f = bit_test(gx, first) ? first : frontier.first();
                    last = x;
                    if (f < 0) {
                        critical(depth + 1, sr, frontier);
                    } else if (base + bit_test(ab, x) < n) {
#ifndef NDEBUG
                        check_omitted_lower(depth + 1, f, true);
#endif
                    } else {
                        assemble(depth + 1);
#ifndef NDEBUG
                        boundary_annotation();
                        assert(st.bar.empty());
#endif
                        start_top_birth(st, sr, comb_index(cv.data(), n + 1, st.binom),
                                        cv.data(), diam, lo, hi, &frontier);
                    }
                    if (st.aepoch != epoch) { restart = true; break; }
                }
            }
            if (!restart) break;
        }
    }

    // Visit the subtree of the node stack[0..depth-1], whose candidate set
    // F(S) occupies the first wl words of cand, emitting depth need-1 below it.
    void walk(const uint64_t* cand, int wl, int depth, int need) {
        const int first = first_bit(cand, wl);
        if (first < 0) return;
        if (need == 1) {
            if (d < n) lower_level(cand, wl, depth, first);
            else top_level(cand, wl, depth, first);
            return;
        }
        uint64_t* nxt = &scratch[(size_t)(depth + 1) * words];
        for (int w = first >> 6; w < wl; ++w) {
            uint64_t bits = cand[w];
            if (w == (first >> 6)) bits &= ~((uint64_t)1 << (first & 63));   // the first child is a leaf
            while (bits) {
                const int x = w * 64 + redzed_ctz64(bits);
                bits &= bits - 1;
                const uint64_t* gx = g + (size_t)x * words;
                const int cw = x >> 6;
                uint64_t any = 0;
                for (int t = 0; t < cw; ++t) { nxt[t] = cand[t] & gx[t]; any |= nxt[t]; }
                nxt[cw] = cand[cw] & gx[cw] & below_mask(x);
                any |= nxt[cw];
                if (!any) continue;
                stack[depth] = x;
                walk(nxt, cw + 1, depth + 1, need - 1);
            }
        }
    }
};

// ============================================================
// Main driver
// ============================================================

// out_spx, when not null, receives the simplex pairs, one entry per interval of pairs[d]
static std::vector<std::vector<std::pair<value_t, value_t>>>
redzed(DistanceMatrix& distIn, int n, value_t threshold, bool simplex_pairs = false,
       std::vector<std::vector<SimplexPair>>* out_spx = nullptr) {
    int nv = distIn.n;
    value_t cone = VINF;    // enclosing radius
    for (int j = 0; j < nv; ++j) {
        value_t mx = -VINF;
        for (int i = 0; i < nv; ++i) mx = std::max(mx, distIn(i, j));
        cone = std::min(cone, mx);
    }
    value_t thr = std::min(threshold, cone);

    // initialize state
    State st;
    st.nv = nv; st.n = n;
    st.dist = std::move(distIn);
    st.binom = BinomialTable(nv, n + 2);
    SortScratch sortsc;

    build_edges(st.dist, thr, st.binom, sortsc, st.edges);

    st.words = (nv + 63) / 64;
    st.R.resize(n + 1);
    st.Ri.resize(n + 1);
    st.pairs.assign(n + 1, {});
    st.sbirth.assign(n + 1, {});
    st.sdeath.assign(n + 1, {});
    st.want_spx = simplex_pairs;
    UnionFind uf(nv);
    st.uf = &uf;
    st.act.m = n + 1;
    {
        comb_t fu = st.binom(nv, n);    // (n-1)-simplices have n vertices
        st.act.face_slot.init(fu);
    }
    st.seen.assign(nv, 0);
    st.seenbits.assign(st.words, 0);
    st.seedlists.assign(nv, {});
    st.rbits.assign((size_t)st.words * nv, 0);
    st.rlo.assign(nv, st.words);
    st.rhi.assign(nv, -1);
    st.coface_buf.assign(n + 2, 0);
    st.top_buf.assign(n + 1, 0);

    // Maintain face incidence for every degree needed by a later cell.
    st.css.resize(n + 1);
    for (int d = 1; d < n; ++d) st.css[d].init(st.binom(nv, d + 1));
    st.kcnt.assign(n + 1, {});
    st.kbits.assign(n + 1, {});
    for (int d = 2; d < n; ++d) {
        st.kcnt[d].assign(nv, 0);
        st.kbits[d].assign(st.words, 0);
    }
    st.acnt.assign(nv, 0);
    st.abits.assign(st.words, 0);
    for (int d = 2; d <= n; ++d) {
        st.R[d].side_vpc = d + 1;
        st.Ri[d].side_vpc = d + 1;
    }
    std::vector<rank_t> next_rank(n + 1, 0);
    std::vector<uint64_t>& g = st.rbits;
    BlockWalker walker(st, next_rank);

    // Total order: selected edge first, then dimension, then colex.
    for (size_t k = 0; k < st.edges.count; ++k) {
        int lo = st.edges.verts[2 * k], hi = st.edges.verts[2 * k + 1];
        value_t r = st.edges.diam[k];
        int a = uf.find(lo), b = uf.find(hi);
        if (a == b) {
            if (n >= 1) {
                rank_t er = (rank_t)k + 1;
                if (n == 1) {
                    st.top_buf[0] = lo; st.top_buf[1] = hi;
                    start_top_birth(st, er, st.binom(hi, 2) + lo, st.top_buf.data(), r, lo, hi);
                } else {
                    int32_t vertices[2] = {lo, hi};
                    const ExtensionFrontier frontier = {g.data() + (size_t)lo * st.words,
                                                        g.data() + (size_t)hi * st.words, nv};
                    comb_t ci = st.binom(hi, 2) + lo;
                    const int partner = frontier.first();
                    if (partner >= 0) {
                        cancel_lower(st, 1, er, ci, vertices, r, partner);
                    } else {
                        slot_t slot = st.R[1].singleton(er, er);
                        st.Ri[1].singleton(er, er);
                        st.css[1].set(ci, slot);
                    }
                }
            }
        } else {
            int young = std::max(a, b), old = std::min(a, b);
            uf.parent[young] = old;
            if (r != 0) {
                st.pairs[0].push_back({0, r});
                if (st.want_spx) {
                    st.sbirth[0].push_back(young);
                    st.sdeath[0].push_back(lo); st.sdeath[0].push_back(hi);
                }
            }
        }

        if (n >= 2) {
            const uint64_t* gu = g.data() + (size_t)lo * st.words;
            const uint64_t* gv = g.data() + (size_t)hi * st.words;
            uint64_t* cand = walker.scratch.data();
            uint64_t any = 0;
            for (int t = 0; t < st.words; ++t) { cand[t] = gu[t] & gv[t]; any |= cand[t]; }
            walker.lo = lo; walker.hi = hi; walker.diam = r;
            if (any) for (walker.d = 2; walker.d <= n; ++walker.d)
                walker.walk(cand, st.words, 0, walker.d - 1);
        }
        g[(size_t)lo * st.words + (hi >> 6)] |= (uint64_t)1 << (hi & 63);
        g[(size_t)hi * st.words + (lo >> 6)] |= (uint64_t)1 << (lo & 63);
        const int wl = lo >> 6, wh = hi >> 6;
        st.rlo[lo] = std::min(st.rlo[lo], wh);
        st.rhi[lo] = std::max(st.rhi[lo], wh);
        st.rlo[hi] = std::min(st.rlo[hi], wl);
        st.rhi[hi] = std::max(st.rhi[hi], wl);
    }

    // dimension 0 infinite intervals
    for (int v = 0; v < nv; ++v)
        if (uf.find(v) == v) {
            st.pairs[0].push_back({ 0.0, VINF });
            if (st.want_spx) {
                st.sbirth[0].push_back((int32_t)v);
                st.sdeath[0].push_back(-1); st.sdeath[0].push_back(-1);
            }
        }
    for (int d = 1; d <= n; ++d) emit_infinite(st, d);

    if (simplex_pairs && out_spx) {
        out_spx->assign(n + 1, {});
        for (int d = 0; d <= n; ++d) (*out_spx)[d] = spx_pairs(st, d);
    }
    return st.pairs;
}

// the python extension compiles this file with -DREDZED_NO_MAIN to drop the command
// line driver below: a shared library must not define main. cli builds define nothing
// and are unaffected
#ifndef REDZED_NO_MAIN

// usage: redzed <matrix.bin> <dim> [--lower] [--timing] [--threshold R] [--barcode]
//        [--simplex-pairs]
// threshold defaults to +inf, which redzed then caps at the enclosing radius
int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr,
                "usage: %s <matrix.bin> <dim> [--lower] [--timing] [--threshold R] "
                "[--barcode] [--simplex-pairs] [--ties increasing|decreasing|random|lexicographic]\n",
                argv[0]);
        return 1;
    }
    bool timing = false;
    bool lower_input = false;
    bool simplex_pairs = false;
    bool barcode = false;
    value_t threshold = VINF;
    for (int i = 3; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--timing") timing = true;
        else if (a == "--simplex-pairs") simplex_pairs = true;
        else if (a == "--barcode") barcode = true;
        else if (a == "--lower") lower_input = true;
        else if (a == "--threshold" && i + 1 < argc) threshold = (value_t)atof(argv[++i]);
        else if (a == "--ties" && i + 1 < argc) {
            const std::string o = argv[++i];
            if (o == "increasing") tie_order = 0;
            else if (o == "decreasing") tie_order = 1;
            else if (o == "random") tie_order = 2;
            else if (o == "lexicographic") tie_order = 3;
            else { fprintf(stderr, "--ties takes increasing, decreasing, random or lexicographic\n"); return 1; }
        }
        else { fprintf(stderr, "unrecognized argument: %s\n", a.c_str()); return 1; }
    }

    FILE* f = fopen(argv[1], "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", argv[1]); return 1; }
    DistanceMatrix D;
    if (lower_input) {
        if (REDZED_FSEEK(f, 0, SEEK_END) != 0) { fprintf(stderr, "seek failed\n"); return 1; }
        int64_t bytes = (int64_t)REDZED_FTELL(f);
        REDZED_FSEEK(f, 0, SEEK_SET);
        int64_t m = bytes / (int64_t)sizeof(value_t);
        int64_t nv = (int64_t)((1.0 + std::sqrt(1.0 + 8.0 * (double)m)) / 2.0 + 0.5);
        if (nv < 1 || nv * (nv - 1) / 2 != m) {
            fprintf(stderr, "%s holds %lld values, which is not a lower triangle\n",
                    argv[1], (long long)m);
            return 1;
        }
        D.resize_lower((int)nv);
        if (m && fread(D.mat.data(), sizeof(value_t), (size_t)m, f) != (size_t)m) return 1;
    } else {
        int64_t n64 = 0;
        if (fread(&n64, sizeof(int64_t), 1, f) != 1) return 1;
        D.resize_lower((int)n64);
        std::vector<double> row((size_t)n64);
        for (int64_t j = 0; j < n64; ++j) {
            if (fread(row.data(), sizeof(double), row.size(), f) != row.size()) return 1;
            value_t* dst = D.mat.data() + (size_t)(j * (j - 1) / 2);
            for (int64_t i = 0; i < j; ++i) dst[i] = (value_t)row[(size_t)i];
        }
    }
    fclose(f);

    int dim = atoi(argv[2]);
    std::vector<std::vector<SimplexPair>> spx;
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<std::vector<std::pair<value_t, value_t>>> pairs =
        redzed(D, dim, threshold, simplex_pairs, &spx);
    auto t1 = std::chrono::high_resolution_clock::now();

    for (int d = 0; d <= dim; ++d) {
        double chk = 0.0;
        long long ninf = 0;
        std::vector<std::pair<value_t, value_t>> v = pairs[d];
        std::sort(v.begin(), v.end());
        for (auto& pr : v) {
            if (std::isinf(pr.second)) { ++ninf; chk += pr.first; }
            else chk += pr.first * 3.0 + pr.second * 7.0;
        }
        printf("H%d %zu %lld %.10f\n", d, v.size(), ninf, chk);
    }
    // BAR <dim> <birth> <death>, in the same order as the SPX lines below
    if (barcode) {
        for (int d = 0; d <= dim; ++d)
            for (size_t t = 0; t < pairs[d].size(); ++t)
                printf("BAR %d %.10g %.10g\n", d, (double)pairs[d][t].first,
                       (double)pairs[d][t].second);
    }
    // SPX <dim> <birth> <death> <birth simplex> | <death simplex>, empty death = infinite
    if (simplex_pairs) {
        for (int d = 0; d <= dim; ++d)
            for (size_t t = 0; t < spx[d].size(); ++t) {
                printf("SPX %d %.10g %.10g", d, (double)pairs[d][t].first,
                       (double)pairs[d][t].second);
                for (int32_t vv : spx[d][t].first) printf(" %d", vv);
                printf(" |");
                for (int32_t vv : spx[d][t].second) printf(" %d", vv);
                printf("\n");
            }
    }
    if (timing) {
        double sec = std::chrono::duration<double>(t1 - t0).count();
        fprintf(stderr, "TIME %.6f\n", sec);
#ifdef _WIN32
        PROCESS_MEMORY_COUNTERS pmc;
        if (GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof(pmc)))
            fprintf(stderr, "PEAKRSS %llu\n", (unsigned long long)pmc.PeakWorkingSetSize);
#endif
    }
    return 0;
}

#endif  // REDZED_NO_MAIN


