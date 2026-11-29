// Independent counts for the bounded gcd check. Build with g++ -std=c++17 -O3.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using U64 = std::uint64_t;

U64 primes_through(U64 limit) {
    std::vector<bool> composite(limit + 1);
    U64 count = 0;
    for (U64 p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        ++count;
        for (U64 n = p*p; n <= limit; n += p) composite[n] = true;
    }
    return count;
}

int main() {
    constexpr U64 cutoff = 2200000;
    const U64 excluded = primes_through(cutoff);
    for (U64 limit : {130000000ULL, 100000000000ULL, 1000000000000ULL}) {
        U64 root = std::sqrt(limit);
        while ((root + 1)*(root + 1) <= limit) ++root;
        while (root*root > limit) --root;

        // After sieving, low[i] = pi(i), high[i] = pi(floor(limit/i)).
        // Initially each count includes all integers from 2 up to its endpoint.
        std::vector<U64> low(root + 1), high(root + 1);
        for (U64 i = 1; i <= root; ++i) {
            low[i] = i - 1;
            high[i] = limit/i - 1;
        }
        for (U64 p = 2; p <= root; ++p) {
            if (low[p] == low[p - 1]) continue;
            const U64 previous = low[p - 1];
            const U64 stop = std::min(root, limit/(p*p));
            // Remove integers whose least prime factor is p, starting at p².
            for (U64 i = 1; i <= stop; ++i) {
                const U64 index = i*p;
                const U64 smaller = index <= root ? high[index] : low[limit/index];
                high[i] -= smaller - previous;
            }
            for (U64 n = root; n >= p*p; --n) low[n] -= low[n/p] - previous;
        }

        // Each cofactor t >= 26 contributes once for every cutoff < p <= limit/t.
        U64 pairs = 0;
        for (U64 t = 26; t <= limit/(cutoff + 1); ++t) pairs += high[t] - excluded;
        std::cout << limit << " primes " << high[26] - excluded << " pairs " << pairs << '\n';
    }
}
