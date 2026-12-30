// Integer witness for the test in Matching/Window.lean.
// Build with g++ -std=c++17 -O3 window.cpp -o window
// Run without arguments for the regression suite, or give one decimal
// bitmask per row. Bit j (starting at zero) denotes column j.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint32_t;
using L = std::uint64_t;
using Row = std::vector<U>;
constexpr U P = 1000003;
constexpr U X = 1733, Y = 179;
constexpr bool prime(U p) {
    for (U i = 2; i*i <= p; ++i) if (p % i == 0) return false;
    return p > 1;
}
static_assert(prime(P));

U mul(U a, U b) { return L(a)*b % P; }
U power(U x, int k) {
    U a = 1;
    for (; k; k >>= 1, x = mul(x,x)) if (k & 1) a = mul(a,x);
    return a;
}
U determinant(std::vector<Row> &a) {
    int n = int(a.size());
    U d = 1;
    for (int k=0; k<n; ++k) {
        int r = k;
        while (r<n && !a[r][k]) ++r;
        if (r == n) return 0;
        if (r != k) { std::swap(a[r],a[k]); d = P-d; }
        d = mul(d, a[k][k]);
        const U minus_inv = P-power(a[k][k],P-2);
        for (int i=k+1; i<n; ++i) if (a[i][k]) {
            const U q = mul(a[i][k],minus_inv);
            for (int j=k+1; j<n; ++j)
                a[i][j] = (a[i][j]+L(q)*a[k][j]) % P;
            a[i][k] = 0;
        }
    }
    return d;
}

// The theorem works with any permutation. Use an actual matching when
// possible. In particular leave a supported diagonal unchanged.
std::vector<int> labels(const Row &a) {
    const int n = int(a.size());
    std::vector<int> pi(n), at(n,-1);
    std::iota(pi.begin(),pi.end(),0);
    auto step = [&](auto &self,int i,U &seen)->bool {
        for (int h=0; h<n; ++h) {
            int j = (i+h)%n;
            if ((a[i] & ~seen) >> j & 1) {
                seen |= U(1)<<j;
                if (at[j]<0 || self(self,at[j],seen)) {
                    pi[i] = j;
                    at[j] = i;
                    return true;
                }
            }
        }
        return false;
    };
    for (int i=0; i<n; ++i) {
        U seen = 0;
        if (!step(step,i,seen)) throw std::invalid_argument("no perfect matching");
    }
    return pi;
}

struct Test {
    int n, d, size;
    std::vector<Row> bin, powers;
    std::vector<Row> w;
    explicit Test(int n) : n(n), d(n*(n-1)/2), size(n*(d+1)-d),
       bin(d+1,Row(d+1)), powers(n*n,Row(d+1,1)), w(size,Row(size)) {
        for (int m=0; m<=d; ++m) {
            bin[m][0] = 1;
            for (int l=1; l<=m; ++l) bin[m][l] = (bin[m-1][l-1]+bin[m-1][l])%P;
        }
        for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
            Row &z = powers[i*n+j];
            U a = mul(power(X,i),power(Y,j));
            for (int k=1; k<=d; ++k) z[k] = mul(a,z[k-1]);
        }
    }
    U run(const Row &a, bool display=false) {
        const auto pi = labels(a);
        // Expand the padded determinant on the coordinate rows. This
        // removes row (i,m) for m<pi[i] and column (pi[i],d-m). Its
        // possible sign has no effect on nonvanishing.
        int r = 0;
        for (int i=0; i<n; ++i) for (int m=pi[i]; m<=d; ++m,++r) {
            auto &row = w[r];
            std::fill(row.begin(),row.end(),0);
            int c = 0;
            for (int j=0; j<n; ++j) {
                if ((a[i]>>j)&1) {
                    const auto &z = powers[i*n+j];
                    for (int l=0; l<=std::min(m,d-j); ++l)
                        row[c+l] = mul(bin[m][l],z[m-l]);
                }
                c += d+1-j;
            }
            assert(c == size);
        }
        assert(r == size);
        U res = determinant(w);
        if (display) {
            std::cout << "n=" << n << " size=" << size << " pi=";
            for (int k : pi) std::cout << k << ',';
            std::cout << " residue=" << res << '\n' << std::flush;
        }
        return res;
    }
};

int main(int argc, char **argv) {
    if (argc > 1) {
        int n = argc-1;
        if (n>24) throw std::invalid_argument("up to 24 rows supported");
        Row a;
        for (int i=1; i<=n; ++i) {
            std::size_t used;
            auto v = std::stoul(argv[i],&used);
            if (used!=std::string(argv[i]).size() || v>=(1ul<<n))
                throw std::invalid_argument("invalid row");
            a.push_back(U(v));
        }
        return Test(n).run(a,true) ? 0 : 1;
    }
    for (int n=1; n<=5; ++n) {
        Test t(n);
        Row a(n);
        int count = 1 << (n*(n-1));
        for (int b=0; b<count; ++b) {
            int v = b;
            for (int i=0; i<n; ++i) {
                a[i] = U(1)<<i;
                for (int j=0; j<n; ++j) if (i!=j) {
                    a[i] |= U(v&1)<<j;
                    v >>= 1;
                }
            }
            if (!t.run(a)) {
                std::cout << "inconclusive n=" << n << " mask=" << b << '\n';
                return 1;
            }
        }
        std::cout << "n=" << n << " verified=" << count << '\n' << std::flush;
    }
    for (const Row &a : std::vector<Row>{
         {31,28,28,31,3},
         {39,127,55,62,110,119,126},
         {3,259,268,12,48,560,704,192,18,72},
         {951,951,1015,1015,1015,1015,429,606,1015,542},
         {12361,2510,1486,1023,4168,8264,2047,462,2510,72,68,258,17,33},
         {12361,2510,1486,1023,4184,8264,2047,462,2510,72,68,258,17,33},
         Row(16,65535)})
         if (!Test(int(a.size())).run(a,true)) return 1;
}
