#include "orbit.hpp"
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <random>
extern "C" void cblas_dgemm(int, int, int, int, int, int, double, const double *, int,
                            const double *, int, double, double *, int);
namespace solve {
using namespace rows;
using namespace std;
using Clock = chrono::steady_clock;
const auto start = Clock::now();
double elapsed() {
    return chrono::duration<double>(Clock::now() - start).count();
}
using Block = std::vector<double>;

// One row per orbit. Recover a different matching count for each group of
// at most 8190 orbits. Every orbit has at most 8 permutations.
constexpr int group = 8190;
struct Matrix {
    int m, w, columns, bins;
    vector<residue> data;
    vector<Point> tests;
    Matrix(int size, int extra)
        : m(size), w(size + extra + (size + group - 1) / group), columns(size + extra),
          bins((size + group - 1) / group), data(size_t(w) * size) {}
    residue *operator[](int i) { return data.data() + size_t(i) * w; }
    void swap_rows(int i, int j, int first) {
        if (i != j)
            swap_ranges((*this)[i] + first, (*this)[i] + w, (*this)[j] + first);
    }
};

// Fill a contiguous group of columns at a time. A fixed pair of points can
// be used for several exponents by walking along the powers.
void fill(int n, Matrix &a, const vector<Perm> &reps, int seed, int width) {
    const int D = n * (n - 1) / 2;
    const int flip = D % 2 ? -1 : 1;
    mt19937 rng(seed);
    vector<int> sg(a.m);
    for (int i = 0; i < a.m; i++) {
        sg[i] = sign(reps[i], n);
        a[i][a.columns + i / group] = 1;
    }
    vector<array<unsigned, 8>> table(n * n);
    for (int k0 = 0; k0 < a.columns;) {
        unsigned x = 2 + rng() % (prime - 2), y = 2 + rng() % (prime - 2);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                for (int r = 0; r < 8; r++) {
                    int u = r & 1 ? n - 1 - i : i, v = r & 2 ? n - 1 - j : j;
                    if (r & 4)
                        swap(u, v);
                    table[i * n + j][r] = uint64_t(power(x, u)) * power(y, v) % prime;
                }
            }
        int w = width;
        if (n == 9)
            w = width + (int(rng() % 3) - 1) * 4;
        int count = min(w, a.columns - k0);
        int low = D - count + 1;
        for (int k = low; k <= D; k++)
            a.tests.push_back({unsigned(k), x, y});
        for (int i = 0; i < a.m; i++) {
            const Perm &h = reps[i];
            array<unsigned, 8> v{}, c;
            for (int j = 0; j < n; j++) {
                auto z = table[j * n + h[j]];
                for (int t = 0; t < 8; t++)
                    v[t] += z[t];
            }
            for (int t = 0; t < 8; t++) {
                c[t] = v[t] % prime;
                v[t] = power(c[t], low);
            }
            for (int j = 0; j < count; j++) {
                int val = 0;
                for (int t = 0; t < 8; t++) {
                    val += int(v[t]) * (((t + 1) & 2) ? flip : 1);
                    v[t] = uint64_t(v[t]) * c[t] % prime;
                }
                a[i][k0 + j] = (8 * prime + sg[i] * val) % prime;
            }
        }
        k0 += count;
        if (k0 % 1024 < count || k0 == a.columns)
            cerr << "fill " << k0 << "/" << a.columns << " t=" << elapsed() << '\n';
    }
}

inline residue reduce(double t) {
    // All uses are integral, of magnitude at most 1024*(prime-1)^2+prime.
    return uint64_t(int64_t(t) + (int64_t(prime) << 28)) % prime;
}

void multiply(const Block &left, const Block &right, Block &dst, int rows, int depth,
              int columns) {
    cblas_dgemm(101, 111, 111, rows, columns, depth, 1., left.data(), depth, right.data(),
                columns, 0., dst.data(), columns);
}

// Choose independent rows, and record a left inverse of their pivot block.
// A missed pivot column is a free variable. Set it to zero.
vector<int> diagonal(Matrix &a, int top, int first, int width, Block &inv) {
    vector<residue> data(size_t(width) * 2 * width);
    auto row = [&](int j) { return data.data() + size_t(j) * 2 * width; };
    vector<int> piv;
    int m = 0;
    for (int r = top; r < a.m && m < width; r++) {
        auto b = row(m);
        copy_n(a[r] + first, width, b);
        fill_n(b + width, width, 0);
        b[width + m] = 1;
        for (int j = 0; j < m; j++) {
            unsigned mul = prime - b[piv[j]];
            auto x = row(j);
            if (mul != prime)
                for (int k = 0; k < width + m; k++)
                    b[k] = (b[k] + mul * x[k]) % prime;
        }
        int col = 0;
        while (col < width && !b[col])
            col++;
        if (col == width)
            continue;
        a.swap_rows(r, top + m, first);
        unsigned f = power(b[col], prime - 2);
        for (int k = 0; k <= width + m; k++)
            b[k] = b[k] * f % prime;
        for (int j = 0; j < m; j++) {
            auto x = row(j);
            unsigned mul = prime - x[col];
            if (mul != prime)
                for (int k = 0; k <= width + m; k++)
                    x[k] = (x[k] + mul * b[k]) % prime;
        }
        piv.push_back(col);
        m++;
    }
    inv.resize(size_t(m) * m);
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            inv[size_t(i) * m + j] = row(i)[width + j];
    return piv;
}
vector<int> triangular(Matrix &a, int panel) {
    vector<int> pivots;
    for (int col = 0; col < a.columns && int(pivots.size()) < a.m; col += panel) {
        int h = pivots.size(), number = min(panel, a.columns - col);
        int cc = col + number, w = a.w - cc;
        Block inv;
        auto piv = diagonal(a, h, col, number, inv);
        int r = piv.size();
        cerr << "panel " << col << " rank " << h << "+" << r << "/" << number
             << " t=" << elapsed() << '\n';
        if (!r)
            continue;
        for (int j : piv)
            pivots.push_back(col + j);
        Block b(size_t(r) * w), out(size_t(r) * w);
        for (int j = 0; j < r; j++)
            copy_n(a[h + j] + cc, w, b.data() + size_t(j) * w);
        multiply(inv, b, out, r, r, w);
        for (int j = 0; j < r; j++) {
            auto dest = a[h + j];
            fill_n(dest + col, number, residue(0));
            dest[col + piv[j]] = 1;
            for (int k = 0; k < w; k++) {
                auto index = size_t(j) * w + k;
                b[index] = dest[cc + k] = reduce(out[index]);
            }
        }
        constexpr int tile = 768;
        Block l(size_t(tile) * r);
        out.resize(size_t(tile) * w);
        for (int i = h + r; i < a.m; i += tile) {
            int nrow = min(tile, a.m - i);
            for (int j = 0; j < nrow; j++) {
                auto src = a[i + j] + col;
                for (int k = 0; k < r; k++)
                    l[size_t(j) * r + k] = src[piv[k]];
            }
            multiply(l, b, out, nrow, r, w);
            for (int j = 0; j < nrow; j++) {
                auto dst = a[i + j] + cc;
                auto v = out.data() + size_t(j) * w;
                for (int k = 0; k < w; k++)
                    dst[k] = reduce(dst[k] - v[k]);
            }
        }
    }
    return pivots;
}

void emit(Matrix &a, const vector<int> &piv, const char *fn) {
    for (int i = piv.size(); i < a.m; i++)
        for (int k = 0; k < a.bins; k++)
            if (a[i][a.columns + k]) {
                cerr << "inconsistent row " << i << " bin " << k << '\n';
                exit(2);
            }
    vector<unsigned> solution(size_t(a.bins) * a.columns);
    for (int k = 0; k < a.bins; k++) {
        auto ans = solution.data() + k * a.columns;
        for (int i = int(piv.size()) - 1; i >= 0; i--) {
            int64_t u = a[i][a.columns + k];
            for (int j = piv[i] + 1; j < a.columns; j++)
                u -= int64_t(a[i][j]) * ans[j];
            ans[piv[i]] = (u % prime + prime) % prime;
        }
    }
    ofstream o(fn);
    o << a.columns << ' ' << a.bins << '\n';
    for (int j = 0; j < a.columns; j++) {
        auto t = a.tests[j];
        o << t.k << ' ' << t.x << ' ' << t.y;
        for (int k = 0; k < a.bins; k++)
            o << ' ' << solution[k * a.columns + j];
        o << '\n';
    }
    o.flush();
    assert(o);
}
void run(int n, const char *out) {
    const int seed = 31207, panel = 512;
    const int width = n == 9 ? 14 : std::min(n * (n - 1) / 2, n - 1);
    const int extra = n == 9 ? 1780 : n == 8 ? 48 : 8;
    auto r = representatives(n);
    cerr << "orbits " << r.size() << '\n';
    Matrix a(r.size(), extra);
    fill(n, a, r, seed, width);
    auto piv = triangular(a, panel);
    cerr << "rank " << piv.size() << "/" << r.size() << " t=" << elapsed() << '\n';
    emit(a, piv, out);
    cerr << "done " << elapsed() << '\n';
}
} // namespace solve
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    const int n = std::atoi(argv[1]);
    if (n < 2 || n > 9)
        return 1;
    solve::run(n, argv[2]);
}
