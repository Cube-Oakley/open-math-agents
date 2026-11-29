// Enumerate pairs (p,r), 0<r<p, for which p^2 divides the numerator
// of the r-th reciprocal-square sum. Pass each reported prime to the
// independent Python checker to test cubes and its second digits.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using U64 = std::uint64_t;
using Wide = unsigned __int128;

struct Montgomery {
    U64 modulus;
    U64 negative_inverse;

    explicit Montgomery(U64 m) : modulus(m) {
        U64 inverse = 1;
        for (int i = 0; i < 6; ++i) inverse *= 2 - m * inverse;
        negative_inverse = -inverse;
    }

    U64 reduce(Wide t) const {
        // For p <= 10^7, t < (p²)^2+p² and the sum below fits in 128 bits.
        const U64 factor = static_cast<U64>(t) * negative_inverse;
        const U64 value = (t + Wide(factor) * modulus) >> 64;
        return value >= modulus ? value - modulus : value;
    }
};

std::vector<unsigned> roots(unsigned p) {
    const Montgomery mod(U64(p) * p);
    U64 num = 0, den = 1;
    std::vector<unsigned> result;
    for (unsigned r = 1; r < p; ++r) {
        const U64 square = U64(r) * r;
        // Both coordinates pick up a factor of 2^-64 at each step.
        // Their ratio is the harmonic sum, and den remains a unit.
        num = mod.reduce(Wide(num) * square + den);
        den = mod.reduce(Wide(den) * square);
        if (num == 0) result.push_back(r);
    }
    return result;
}

int main(int argc, char** argv) {
    unsigned limit = 0;
    const std::string_view arg = argc == 2 ? argv[1] : "";
    const auto parsed = std::from_chars(arg.begin(), arg.end(), limit);
    if (arg.empty() || parsed.ec != std::errc{} || parsed.ptr != arg.end() ||
        limit < 5 || limit > 10000000) {
        std::cerr << "Usage: verify_A089026_first_digits LIMIT (5 to 10000000)\n";
        return 2;
    }
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p <= limit / p) {
            for (unsigned j = p*p; j <= limit; j += p) composite[j] = true;
        }
    }
    std::vector<std::vector<unsigned>> hits(primes.size());
    #pragma omp parallel for schedule(dynamic, 8)
    for (std::size_t i = 2; i < primes.size(); ++i) hits[i] = roots(primes[i]);
    U64 digits = 0;
    for (std::size_t i = 2; i < primes.size(); ++i) {
        digits += primes[i] - 1;
        for (const auto r : hits[i]) std::cout << primes[i] << ' ' << r << '\n';
    }
    std::cout << "Primes through " << limit << ": " << primes.size()
              << " (including 2 and 3); first digits tested: " << digits << '\n';
}
