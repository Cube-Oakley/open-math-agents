// Test recorded prime gaps too wide for the bounded Mordell classification.
// Build with g++ -std=c++17 -O2 verify_A397790_gaps.cpp -lgmpxx -lgmp -o gapcheck
#include <gmpxx.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

// This reader accepts the ten-column Prime Gap List snapshot. Fields with
// embedded commas are rejected; expressions are parsed without executing them.
using Integer = mpz_class;

Integer decimal(const std::string& token) {
    if (token.empty() || token.find_first_not_of("0123456789") != std::string::npos)
        throw std::runtime_error("expected a nonnegative decimal integer");
    return Integer(token, 10);
}

Integer literal_or_primorial(const std::string& token) {
    if (token.empty() || token.back() != '#') return decimal(token);
    const auto argument = decimal(token.substr(0, token.size() - 1));
    if (!argument.fits_ulong_p()) throw std::runtime_error("oversize primorial argument");
    static std::map<unsigned long, Integer> cache;
    const auto n = argument.get_ui();
    auto [entry, inserted] = cache.try_emplace(n);
    if (inserted) mpz_primorial_ui(entry->second.get_mpz_t(), n);
    return entry->second;
}

Integer gap_start(std::string expression) {
    expression.erase(std::remove_if(expression.begin(), expression.end(),
        [](unsigned char c) { return std::isspace(c) || c == '"'; }), expression.end());
    auto sign = expression.find_first_of("+-");
    if (sign == std::string::npos) return decimal(expression);
    Integer offset = decimal(expression.substr(sign + 1));
    if (expression[sign] == '-') offset = -offset;
    std::string term = expression.substr(0, sign);

    auto power = term.find('^');
    if (power != std::string::npos) {
        Integer value = decimal(term.substr(0, power));
        auto exponent = decimal(term.substr(power + 1));
        if (!exponent.fits_ulong_p()) throw std::runtime_error("oversize exponent");
        mpz_pow_ui(value.get_mpz_t(), value.get_mpz_t(), exponent.get_ui());
        return value + offset;
    }
    auto slash = term.find('/');
    Integer divisor = 1;
    if (slash != std::string::npos) {
        divisor = literal_or_primorial(term.substr(slash + 1));
        term.resize(slash);
    }
    auto times = term.find('*');
    Integer numerator = times == std::string::npos ? literal_or_primorial(term)
        : decimal(term.substr(0, times)) * literal_or_primorial(term.substr(times + 1));
    if (divisor <= 0 || !mpz_divisible_p(numerator.get_mpz_t(), divisor.get_mpz_t()))
        throw std::runtime_error("nonintegral gap start");
    mpz_divexact(numerator.get_mpz_t(), numerator.get_mpz_t(), divisor.get_mpz_t());
    return numerator + offset;
}

bool check_gap(const Integer& start, unsigned long width) {
    if (start < 2 || width % 2 != 0) throw std::runtime_error("invalid gap");
    const Integer half = width / 2;
    const Integer midpoint = start + half;
    const Integer square = midpoint * midpoint;
    Integer root;
    mpz_root(root.get_mpz_t(), square.get_mpz_t(), 3);
    ++root;
    // Smallest integer cube strictly above the midpoint squared, including a
    // possible square-distance tie at the upper end of the interval.
    if (root * root * root > square + half * half) return false;
    std::cout << "Candidate integer base " << root << " in gap starting " << start
              << " of width " << width << '\n';
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "Usage: gapcheck allgaps.csv\n"; return 2; }
    std::ifstream input(argv[1]);
    if (!input) { std::cerr << "Cannot open input\n"; return 2; }
    unsigned long rows = 0, checked = 0, candidates = 0;
    std::string line;
    try {
        while (std::getline(input, line)) {
            ++rows;
            std::array<std::string, 10> fields;
            std::size_t begin = 0;
            for (std::size_t i = 0; i < 9; ++i) {
                auto comma = line.find(',', begin);
                if (comma == std::string::npos) throw std::runtime_error("missing CSV column");
                fields[i] = line.substr(begin, comma - begin);
                begin = comma + 1;
            }
            fields[9] = line.substr(begin);
            if (fields[9].find(',') != std::string::npos) throw std::runtime_error("extra CSV column");
            Integer width = decimal(fields[0]);
            if (width < 6326) continue;
            if (!width.fits_ulong_p()) throw std::runtime_error("oversize gap width");
            candidates += check_gap(gap_start(fields[9]), width.get_ui());
            ++checked;
        }
        if (input.bad() || !checked) throw std::runtime_error("incomplete or empty input");
    } catch (const std::exception& e) {
        std::cerr << "Row " << rows << ": " << e.what() << '\n';
        return 2;
    }
    std::cout << rows << " rows, " << checked << " wide gaps, "
              << candidates << " candidate gaps\n";
    return candidates ? 1 : 0;
}
