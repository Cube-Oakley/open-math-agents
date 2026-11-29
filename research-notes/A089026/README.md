# Verified prime-cube exclusions for A089026

Let $A_m$ be the reduced numerator of the sum of the first $m$ reciprocal squares. The Eldar–Ordowski conjecture in A089026 reduces to proving that every $A_m$ for $m>0$ is cube-free. The original reduction proves that short checks on the first and second base-$p$ digits suffice to exclude a given prime cube at every index. [Original Lean reduction](../../reductions/oeis-a089026.R1.lean)

The certificate proves that for every prime $p\le1103$ and every positive $m$, the cube $p^3$ does not divide $A_m$. For $p=16843$ the companion proof below extends the result to all positive indices. [Lean certificate](A089026Certificates.lean)

The checker works modulo a supplied modulus, updating the numerator and denominator of the factorial-cleared sum. For $p=7$, the first digit 3 gives a numerator divisible by 49 and the proof checks its children separately. Zhao studied this case explicitly. [Zhao, Example 2](https://arxiv.org/abs/0806.4947)

The certificate imports the compiled module OMAReductions.R_oeis_a089026_R1. In the project's pinned Lean environment, compile that reduction first and then check A089026Certificates.lean with the same module search path. The axiom audit for no_cube_of_scan, no_cube_through_1103 and no_first_digit_cube_16843 reported propext, Classical.choice and Quot.sound.

### The exceptional prime 16,843

The theorem `A089026Exceptional.no_cube_16843` proves that $16843^3$ never divides $A_m$ for any $m>0$. Only two positive first digits have $16843^2$ dividing the numerator, namely 8,421 and 16,842. The proof tests every second digit of both and applies the published two-digit descent. [All-index Lean proof](A089026Exceptional.lean)

To avoid building a sum of 283 million rational terms, multiply the sum by $p^2$ and calculate modulo $p^4$. The weighted contribution from the units in a complete block is affine in the block number. Lean verifies that the contributions from blocks zero and one vanish for this prime, which gives vanishing in every block. Both child scans then take only $p$ steps.

Compile A089026Certificates.lean to A089026Certificates.olean in a directory on Lean's module search path, then compile A089026Exceptional.lean with `lean -s 131072`. An independent import and `#print axioms A089026Exceptional.no_cube_16843` returned only `propext`, `Classical.choice`, and `Quot.sound` with Lean 4.33.1.

### Two first digits and a binomial congruence

For every prime $p>7$, a cube $p^3$ divides $A_{(p-1)/2}$ exactly when it divides $A_{p-1}$. Both conditions are equivalent to the classical order-five congruence $\binom{2p-1}{p-1}\equiv1\pmod{p^5}$. A Lean reduction leaves two open steps, ruling out this congruence and ruling out cubes at the remaining interior digits. It proves the endpoint formula by pairing factors of the binomial coefficient, then compares two different pairings of the same reciprocal-square sum. [Formal reduction and both equivalences](R_oeis_a089026_R1_H1_R1.lean)

### A least counterexample must have a prime divisor of multiplicity one

Suppose a composite input $n$ fails the gcd test, and let $p$ divide both $n$ and $A_{n-1}$. There is a composite witness $m\le n$ for the **same** prime $p$ for which $p\mid m$ and $p^2\nmid m$. Consequently a least counterexample cannot be a prime power or a powerful number (an integer in which every prime divisor appears at least twice). This implication is formalized by `simple_witness_le` and `conjecture_iff_simple_divisors`. [Lean proof of the descent](A089026Witnesses.lean)

For $p>7$ and $p^2\mid n$, write $n=p^2v$. If $v>1$, the full-block equivalence $p\mid A_{pt-1}\iff p^3\mid A_{t-1}$ gives $p^3\mid A_{pv-1}$, so the smaller composite $pv$ is already a witness. If $v=1$, it gives $p^3\mid A_{p-1}$. The central-digit congruence gives $p^3\mid A_{(p-1)/2}$, so $p(p+1)/2$ is a smaller composite witness in which $p$ occurs exactly once. Iteration terminates. The previously checked primes through seven handle the small cases.

For every prime $p\ge7$, **some composite power of $p$ fails exactly when** $\binom{2p-1}{p-1}\equiv1\pmod{p^5}$. A failure at $p^k$ descends to one at $p^2$, which is equivalent to $p^3\mid A_{p-1}$. Meštrović's endpoint congruence identifies this last condition with the binomial test. Lean checks the full equivalence in `prime_power_iff_binomial`. [Meštrović, Lemma 2(3)](https://arxiv.org/pdf/1108.4178)

**Every composite prime power with base at most $10^{11}$ passes, with no restriction on the exponent.** Booker, Hathi, Mossinghoff, and Trudgian found exactly two primes through that bound satisfying the weaker modulus $p^4$ binomial test, namely 16,843 and 2,124,679. The independent residue calculations here exclude a numerator cube for both at $p-1$. All other bases in that interval fail even the weaker binomial test. The range combines their published exhaustive search, the local certificates for the two exceptions, and the theorem just proved. The large-range enumeration itself is external to Lean. [Booker et al.](https://arxiv.org/abs/2101.11157)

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
