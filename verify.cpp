// Integer-only verification. No matrix library or solver is used here.
// Compile with c++ -O3 -std=c++17 verify.cpp -o verify
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int mod = 65521, max_degree = 36, max_buckets = 6;
using Perm = std::array<std::uint8_t, 9>;
using Counts = std::array<int64_t, max_buckets>;
using Values = std::array<uint16_t, max_buckets>;
using Clock = std::chrono::steady_clock;

void require(bool ok, const std::string &reason) {
    if (!ok)
        throw std::runtime_error(reason);
}

int residue(int64_t x) {
    return int((x % mod + mod) % mod);
}

struct Pick {
    int degree;
    Counts weight;
};

// Interpret a file as linear combinations of powers of one value at each point.
using Table = std::map<std::pair<int, int>, std::vector<Pick>>;
void expand(Table &, int, int, int, int, const Pick &);
Table read(int n, int &buckets, std::istream &in) {
    Table t;
    int count = 0;
    require(bool(in >> count >> buckets), "missing header");
    require(count > 0 && count <= 50000 && buckets > 0 && buckets <= max_buckets, "bad header");
    for (int i = 0; i < count; ++i) {
        int x, y;
        Pick p{};
        require(bool(in >> p.degree >> x >> y), "missing point");
        require(0 <= p.degree && p.degree <= n * (n - 1) / 2, "exponent out of range");
        require(0 < x && x < mod && 0 < y && y < mod, "nonzero field inputs required");
        for (int b = 0; b < buckets; ++b)
            require(bool(in >> p.weight[b]) && p.weight[b] >= 0 && p.weight[b] < mod,
                    "bad coefficient");
        expand(t, n, buckets, x, y, p);
    }
    in >> std::ws;
    require(in.eof(), "unexpected trailing input");
    return t;
}

int parity(Perm p, int n) {
    int s = 1;
    for (int j = 0; j < n; ++j)
        while (p[j] != j) {
            int q = p[j];
            std::swap(p[j], p[q]);
            s = -s;
        }
    return s;
}

// Expand one record into eight ordinary point evaluations. The choice
// of points and coefficients is only compression. Correctness is checked
// on every permutation after expansion.
void expand(Table &table, int n, int buckets, int x, int y, const Pick &p) {
    auto powmod = [](int a, int k) {
        int64_t t = 1;
        while (k) {
            if (k % 2)
                t = t * a % mod;
            a = residue(1LL * a * a);
            k /= 2;
        }
        return int(t);
    };
    for (int i = 0; i < 8; i++) {
        int u = (i & 4) ? y : x, v = (i & 4) ? x : y;
        int r = (n * (n - 1) / 2) % 2 ? -1 : 1;
        int c = 1, e = (n - 1) * p.degree;
        if (i & 1) {
            c = residue(int64_t(c) * r * powmod(u, e));
            u = powmod(u, mod - 2);
        }
        if (i & 2) {
            c = residue(int64_t(c) * r * powmod(v, e));
            v = powmod(v, mod - 2);
        }
        Pick q{p.degree, {}};
        for (int b = 0; b < buckets; ++b)
            q.weight[b] = c * p.weight[b] % mod;
        table[{u, v}].push_back(q);
    }
}

// Precompute the powers with modular integer multiplication. Each coefficient
// is at most 65520, so even 400000 unreduced products fit in signed 64 bits.
void verify(int n, std::istream &in) {
    const auto started = Clock::now();
    require(2 <= n && n <= 9, "size out of range");
    int bcount = 0;
    auto table = read(n, bcount, in);
    std::vector<Perm> all;
    Perm p{};
    std::iota(p.begin(), p.begin() + n, 0);
    do {
        all.push_back(p);
    } while (std::next_permutation(p.begin(), p.begin() + n));

    std::vector<Counts> sums(all.size());
    std::vector<Values> lookup(mod);
    std::vector<std::array<int, max_degree + 1>> powers(mod);
    for (int w = 0; w < mod; w++) {
        powers[w][0] = 1;
        for (int k = 1; k <= max_degree; k++)
            powers[w][k] = int(1LL * w * powers[w][k - 1] % mod);
    }

    // Compute the expanded test on every single permutation.
    for (auto &entry : table) {
        const int x = entry.first.first, y = entry.first.second;
        int xy[9][9];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                xy[i][j] = int(1LL * powers[x][i] * powers[y][j] % mod);
        for (int w = 0; w < mod; w++) {
            Counts z{};
            for (const Pick &pick : entry.second)
                for (int b = 0; b < bcount; b++)
                    z[b] += pick.weight[b] * powers[w][pick.degree];
            for (int b = 0; b < bcount; b++)
                lookup[w][b] = uint16_t(z[b] % mod);
        }
        for (size_t i = 0; i < all.size(); i++) {
            int w = 0;
            for (int j = 0; j < n; j++)
                w += xy[j][all[i][j]];
            const auto &value = lookup[w % mod];
            for (int b = 0; b < bcount; b++)
                sums[i][b] += value[b];
        }
    }

    // Require one coordinate equal to 1 and all others equal to 0.
    // This defines a partition. Its classes must be smaller than mod.
    std::vector<int> sizes(bcount);
    for (size_t i = 0; i < all.size(); i++) {
        int ones = 0;
        const int sign = parity(all[i], n);
        for (int b = 0; b < bcount; b++) {
            const int c = residue(sign * sums[i][b]);
            require(c <= 1, "coefficient outside {0,1}");
            sizes[b] += c;
            ones += c;
        }
        require(ones == 1, "permutation must belong to exactly one class");
    }
    for (int size : sizes)
        require(size > 0 && size < mod, "bucket too large or empty");
    std::cout << "Verified n=" << n << " on " << all.size() << " permutations. Bucket sizes";
    for (int size : sizes)
        std::cout << ' ' << size;
    std::cout << " (" << std::chrono::duration<double>(Clock::now() - started).count()
              << " s)\n";
}
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc == 3, "usage: ./verify N FILE");
        std::ifstream in(argv[2]);
        require(bool(in), "cannot open file");
        verify(std::stoi(argv[1]), in);
    } catch (const std::exception &err) {
        std::cerr << err.what() << '\n';
        return 1;
    }
}
