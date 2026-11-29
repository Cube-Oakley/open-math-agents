# The Eldar–Ordowski conjecture for reciprocal-square numerators

Let $A_m$ be the reduced numerator of the sum of the first $m$ reciprocal squares. For $n>3$, the conjecture says $\gcd(n,A_{n-1})$ equals $n$ for prime $n$ and 1 for composite $n$. It reduces to proving that every $A_m$ for $m>0$ is cube-free. The original reduction proves that short checks on the first and second base-$p$ digits suffice to exclude a given prime cube at every index. [Original Lean reduction](../../reductions/oeis-a089026.R1.lean)

The Eldar–Ordowski identity holds for every input from 4 through **one trillion**. It also holds for every input whose prime factors are at most **ten million**, and for every power of a prime at most **one hundred billion**. The sections below give the computations, Lean proofs, and the published prime search used for these bounds. The full conjecture remains open.

The certificate proves that for every prime $p\le1103$ and every positive $m$, the cube $p^3$ does not divide $A_m$. For $p=16843$ the companion proof below extends the result to all positive indices. [Lean certificate](A089026Certificates.lean)

The checker works modulo a supplied modulus, updating the numerator and denominator of the factorial-cleared sum. For $p=7$, the first digit 3 gives a numerator divisible by 49 and the proof checks its children separately. Zhao studied this case explicitly. [Zhao, Example 2](https://arxiv.org/abs/0806.4947)

The certificate imports the compiled module OMAReductions.R_oeis_a089026_R1. In the project's pinned Lean environment, compile that reduction first and then check A089026Certificates.lean with the same module search path. The axiom audit for no_cube_of_scan, no_cube_through_1103 and no_first_digit_cube_16843 reported propext, Classical.choice and Quot.sound.

### The exceptional prime 16,843

The theorem `A089026Exceptional.no_cube_16843` proves that $16843^3$ never divides $A_m$ for any $m>0$. Only two positive first digits have $16843^2$ dividing the numerator, namely 8,421 and 16,842. The proof tests every second digit of both and applies the published two-digit descent. [All-index Lean proof](A089026Exceptional.lean)

To avoid building a sum of 283 million rational terms, multiply the sum by $p^2$ and calculate modulo $p^4$. The weighted contribution from the units in a complete block is affine in the block number. Lean verifies that the contributions from blocks zero and one vanish for this prime, which gives vanishing in every block. Both child scans then take only $p$ steps.

Compile A089026Certificates.lean to A089026Certificates.olean in a directory on Lean's module search path, then compile A089026Exceptional.lean with `lean -s 131072`. An independent import and `#print axioms A089026Exceptional.no_cube_16843` returned only `propext`, `Classical.choice`, and `Quot.sound` with Lean 4.33.1.

### Two first digits and a binomial congruence

For every prime $p>7$, a cube $p^3$ divides $A_{(p-1)/2}$ exactly when it divides $A_{p-1}$. Both conditions are equivalent to the classical order-five congruence $\binom{2p-1}{p-1}\equiv1\pmod{p^5}$. A Lean reduction leaves two open steps, ruling out this congruence and ruling out cubes at the remaining interior digits. It proves the endpoint formula by pairing factors of the binomial coefficient, then compares two different pairings of the same reciprocal-square sum. [Formal reduction and both equivalences](R_oeis_a089026_R1_H1_R1.lean)

Write $h=(p-1)/2$, $S=H_{p-1}$, and $T_j=\sum_{i=1}^h i^{-j}$. Pairing $i$ with $p-i$, then pairing $2i$ with $p-2i$, gives two expressions for the same full sum modulo $p^3$:
$$
S\equiv 2T_2+2pT_3+3p^2T_4,\qquad
S\equiv \tfrac12T_2+\tfrac14pT_3+\tfrac3{16}p^2T_4 .
$$
For $p\ge7$, $T_4\equiv0\pmod p$. Indeed, the full sum of inverse fourth powers is twice $T_4$ modulo $p$, and is zero by the power-sum identity on the nonzero residues. Taking eight times the second expression minus the first gives $7S\equiv2T_2\pmod{p^3}$. Both coefficients are units for $p>7$, so the two digits have the same divisibility tests through order three.

### A least counterexample must have a prime divisor of multiplicity one

Suppose a composite input $n$ fails the gcd test, and let $p$ divide both $n$ and $A_{n-1}$. There is a composite witness $m\le n$ for the **same** prime $p$ for which $p\mid m$ and $p^2\nmid m$. Consequently a least counterexample cannot be a prime power or a powerful number (an integer in which every prime divisor appears at least twice). This implication is formalized by `simple_witness_le` and `conjecture_iff_simple_divisors`. [Lean proof of the descent](A089026Witnesses.lean)

For $p>7$ and $p^2\mid n$, write $n=p^2v$. If $v>1$, the full-block equivalence $p\mid A_{pt-1}\iff p^3\mid A_{t-1}$ gives $p^3\mid A_{pv-1}$, so the smaller composite $pv$ is already a witness. If $v=1$, it gives $p^3\mid A_{p-1}$. The central-digit congruence gives $p^3\mid A_{(p-1)/2}$, so $p(p+1)/2$ is a smaller composite witness in which $p$ occurs exactly once. Iteration terminates. The previously checked primes through seven handle the small cases.

For every prime $p\ge7$, **some composite power of $p$ fails exactly when** $\binom{2p-1}{p-1}\equiv1\pmod{p^5}$. A failure at $p^k$ descends to one at $p^2$, which is equivalent to $p^3\mid A_{p-1}$. Meštrović's endpoint congruence identifies this last condition with the binomial test. Lean checks the full equivalence in `prime_power_iff_binomial`. [Meštrović, Lemma 2(3)](https://arxiv.org/pdf/1108.4178)

**Every composite prime power with base at most $10^{11}$ passes, with no restriction on the exponent.** Booker, Hathi, Mossinghoff, and Trudgian found exactly two primes through that bound satisfying the weaker modulus $p^4$ binomial test, namely 16,843 and 2,124,679. The Lean certificates for both primes exclude a numerator cube at $p-1$ and at every other positive index. All other bases in that interval fail even the weaker binomial test. The range combines their published exhaustive search, the local certificates for the two exceptions, and the theorem just proved. The large-range enumeration itself is external to Lean. [Booker et al.](https://arxiv.org/abs/2101.11157)

To check the two new modules in the same Lean environment, compile R_oeis_a089026_R1_H1_R1.lean to OMAReductions/R_oeis_a089026_R1_H1_R1.olean on the module path. Compile A089026Witnesses.lean with that module and A089026Certificates.olean available. Fresh imports and axiom audits for the equivalences and the descent reported only the three standard axioms listed above.

### The second known Wolstenholme prime

Lean proves that $2124679^3$ never divides $A_m$ at any positive index $m$. This prime has 2,124,678 positive first digits. The only digits at which the numerator reaches order two are 1,062,339 and 2,124,678. The proof excludes a cube at every first digit, eliminates the children of both exceptional digits, and applies the general descent. The smaller exceptional prime 16,843 is covered separately above.

### Reproducing the large Lean certificate

The generic checker and interval proof generator are included below. The generator emits explicit starting and ending residues for intervals of 2,048 steps. Lean checks every step modulo the required prime power with `decide +kernel`, then joins the intervals and verifies the endpoint and child conditions. A bad boundary supplied by the generator fails the equality that joins the intervals. [Generic checker](A089026TwoDigit.lean) · [Certificate generator](generate_A089026_certificate.py)

Use Lean 4.33.1 in the project's pinned Mathlib environment, with the compiled OMAReductions.R_oeis_a089026_R1 already on the module path. Run these commands from this directory with the corresponding project `LEAN_PATH` exported beforehand.

~~~sh
mkdir -p cert
export LEAN_PATH="$PWD/cert:$LEAN_PATH"
lean -s 131072 -o cert/A089026Certificates.olean A089026Certificates.lean
lean -s 131072 -o cert/A089026TwoDigit.olean A089026TwoDigit.lean
python3 generate_A089026_certificate.py 2124679 cert
(
  cd cert
  for f in A089026P2124679?*.lean; do
    lean -j 1 -s 65536 -o "${f%.lean}.olean" "$f" || exit 1
  done
  lean -s 131072 -o A089026P2124679.olean A089026P2124679.lean
)
~~~

The 232 component files in the loop can be compiled independently. The final file imports all of them and prints the resulting theorem's axioms.

### All prime divisors through ten million

For each of the 664,579 primes $p\le10^7$, the cube $p^3$ is excluded at **every positive index**. We checked all 3,203,324,329,774 positive first digits for the primes $p\ge5$ in that range. The only first digits with a numerator divisible by $p^2$ were the following five.

| Prime | First digits reaching order two |
|---:|---|
| 7 | 3 |
| 16,843 | 8,421 and 16,842 |
| 2,124,679 | 1,062,339 and 2,124,678 |

The C++ scan updates a numerator and a unit denominator modulo $p^2$. Dividing both coordinates by the same invertible power of two at each step allows fast Montgomery reduction. A separate Python program recomputed each of those five hits and tested every child. The Lean certificates above also settle all indices at the three exceptional primes. The full ten-million cutoff is an integer computation outside Lean. It implies that the original gcd test passes at every input whose prime factors are all at most ten million, irrespective of the size of the input.

~~~sh
g++ -std=c++17 -O3 -fopenmp verify_A089026_first_digits.cpp -o first_digits
OMP_NUM_THREADS=8 ./first_digits 10000000
for p in 7 16843 2124679; do
  python3 verify_A089026_prime_factors.py --prime "$p"
done
~~~

### The gcd conjecture through one trillion

The original Eldar–Ordowski identity holds for **every integer $4\le n\le10^{12}$**. This is a complete computational check of this range. The conjecture itself covers arbitrarily large inputs. The OEIS entry records an earlier check through $10^5$. [OEIS A007406](https://oeis.org/A007406)

The prime case follows from the reciprocal-square congruence. For a composite failure, choose a prime $p$ dividing both $n$ and $A_{n-1}$, and put $r=n/p-1$. The full-block equivalence gives $p^3\mid A_r$. The all-index calculation already covers $p\le2{,}200{,}000$. For larger $p$ and this input limit we have $0<r<p$, so all the denominators at this earlier index are invertible modulo $p$. Exact reduced fractions verify $A_r<(2{,}200{,}000)^3$ for $1\le r\le24$. All remaining pairs therefore satisfy
$$
2{,}200{,}000 < p \le \lfloor10^{12}/26\rfloor,\qquad
25\le r\le\lfloor10^{12}/p\rfloor-1.
$$

A segmented prime sieve and modular numerator recurrence checked all 470,096,888,984 of these pairs across 1,648,723,799 primes. There were 29,365 zero numerators modulo $p$. Recomputing each of those modulo $p^3$ gave **zero cube divisors**. The prime and pair counts agree with an independent prime-counting computation of $\pi(\lfloor N/26\rfloor)-\pi(2{,}200{,}000)$ and $\sum_{t=26}^{\lfloor N/2{,}200{,}001\rfloor}[\pi(\lfloor N/t\rfloor)-\pi(2{,}200{,}000)]$. At $N=130{,}000{,}000$, an independent calculation with exact reduced rational numerators reproduced all 2,371,175 pairs, the one hit modulo $p$, and its exclusion modulo $p^3$. That hit occurred at $r=33$, $p=2{,}815{,}507$ and $n=95{,}727{,}238$, where $A_{33}\bmod p^2=5{,}559{,}857{,}691{,}589$. These enumerations run outside Lean. [Bounded-input verifier](verify_A089026_inputs.cpp) · [Independent prime and pair counts](verify_A089026_counts.cpp)

~~~sh
g++ -std=c++17 -O3 -fopenmp verify_A089026_inputs.cpp -lgmpxx -lgmp -o bounded_inputs
OMP_NUM_THREADS=8 ./bounded_inputs 1000000000000
~~~

For a second cutoff, the $N=100{,}000{,}000{,}000$ run checked 36,627,931,745 pairs, found 2,904 hits modulo $p$, and excluded every one modulo $p^3$.
