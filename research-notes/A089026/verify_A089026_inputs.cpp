// Complete the bounded-input check above the previously certified prime cutoff.
// Build with g++ -std=c++17 -O3 -fopenmp verify_A089026_inputs.cpp -lgmpxx -lgmp
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>
#include <gmpxx.h>

using U64 = std::uint64_t;
using Wide = unsigned __int128;
constexpr U64 cutoff = 2200000;
constexpr U64 seed_index = 24;

// On a rare hit modulo p, check the same numerator at full precision modulo p³.
bool cube_hit(U64 p, U64 index) {
    // Each unreduced product is below p*limit²+p³ < 2^128.
    // Here p <= limit/26 and index < limit/p.
    const Wide modulus = Wide(p)*p*p;
    Wide num = 0, den = 1;
    for (U64 i = 1; i <= index; ++i) {
        const U64 square = i*i;
        num = (num*square+den) % modulus;
        den = den*square % modulus;
    }
    return num == 0;
}

int main(int argc, char** argv) {
    U64 limit = 0;
    const std::string_view arg = argc == 2 ? argv[1] : "";
    const auto parsed = std::from_chars(arg.begin(), arg.end(), limit);
    if (parsed.ec != std::errc{} || parsed.ptr != arg.end() ||
        limit < 1 || limit > 1000000000000ULL) {
        std::cerr << "Usage: verify_A089026_inputs LIMIT (1 through 1000000000000)\n";
        return 2;
    }

    // Derive the seed exactly. Every omitted early numerator is below p³.
    mpq_class seed(0);
    for (U64 i = 1; i <= seed_index; ++i) {
        seed += mpq_class(1, i*i);
        if (seed.get_num() >= mpz_class(cutoff)*cutoff*cutoff) return 2;
    }
    if (!seed.get_num().fits_ulong_p() || !seed.get_den().fits_ulong_p()) return 2;
    const U64 start_num = seed.get_num().get_ui(), start_den = seed.get_den().get_ui();
    // n=p(r+1), so every remaining prime has p<=limit/(seed_index+2).
    const U64 max_p = limit/(seed_index+2);
    std::vector<U64> small;
    for (U64 i = 3; i*i <= max_p; i+=2) {
        bool prime = true;
        for (const U64 q : small) {
            if (q*q>i) break;
            if (i%q==0) { prime = false; break; }
        }
        if (prime) small.push_back(i);
    }

    constexpr U64 odds = 1 << 18;
    U64 primes = 0, digits = 0, hits = 0, cubes = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:primes,digits,hits,cubes)
    for (U64 lo = cutoff+1; lo <= max_p; lo+=2*odds) {
        const U64 hi = std::min(max_p,lo+2*odds-2);
        std::vector<unsigned char> composite((hi-lo)/2+1);
        for (const U64 q : small) {
            if (q*q>hi) break;
            U64 first = std::max(q*q, ((lo+q-1)/q)*q);
            if (first%2==0) first+=q;
            for (U64 n=first; n<=hi; n+=2*q) composite[(n-lo)/2]=1;
        }
        for (std::size_t j=0; j<composite.size(); ++j) {
            if (composite[j]) continue;
            const U64 p=lo+2*j, last=limit/p-1;
            ++primes;
            digits+=last-seed_index;
            U64 num=start_num%p, den=start_den%p;
            for (U64 i=seed_index+1; i<=last; ++i) {
                const U64 square=i*i;
                // num*square+den < limit²/p+p < 2^64 on the accepted range.
                num=(num*square+den)%p;
                den=den*square%p;
                if (!num) {
                    ++hits;
                    if (cube_hit(p,i)) {
                        ++cubes;
                        #pragma omp critical
                        std::cout << "Counterexample n=" << p*(i+1) << " p=" << p
                                  << " r=" << i << '\n';
                    }
                }
            }
        }
    }
    std::cout << "Input limit " << limit << ", prime cutoff " << cutoff << ", seed "
              << seed << ", primes scanned " << primes << ", digits tested " << digits
              << ", hits modulo p " << hits << ", cube witnesses " << cubes << '\n';
    return cubes != 0;
}
