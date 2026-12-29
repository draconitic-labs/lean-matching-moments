#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace rows {
using residue = std::uint16_t;
using std::array;
using std::vector;
constexpr unsigned prime = 65521;
using Perm = array<int, 9>;
unsigned power(uint64_t x, unsigned m) {
    uint64_t a = 1;
    while (m) {
        if (m % 2)
            a = a * x % prime;
        x = x * x % prime;
        m /= 2;
    }
    return a;
}
int sign(const Perm &a, int n) {
    int z = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++)
            z += a[j] > a[i];
    return z % 2 ? -1 : 1;
}
Perm invert(const Perm &a, int n) {
    Perm u{};
    for (int i = 0; i < n; i++)
        u[a[i]] = i;
    return u;
}
bool canonical(const Perm &a, int n) {
    for (Perm b : {a, invert(a, n)}) {
        for (int k = 0; k < 2; ++k) {
            if (b < a)
                return false;
            std::reverse(b.begin(), b.begin() + n);
            if (b < a)
                return false;
            for (int j = 0; j < n; j++)
                b[j] = n - 1 - b[j];
        }
    }
    return true;
}
vector<Perm> representatives(int n) {
    Perm a{};
    std::iota(a.begin(), a.begin() + n, 0);
    vector<Perm> rs;
    do {
        if (canonical(a, n))
            rs.push_back(a);
    } while (std::next_permutation(a.begin(), a.begin() + n));
    return rs;
}
struct Point {
    unsigned k, x, y;
};
} // namespace rows
