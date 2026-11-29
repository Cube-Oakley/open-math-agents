# Verified prime-cube exclusions for A089026

Let $A_m$ be the reduced numerator of the sum of the first $m$ reciprocal squares. The Eldar–Ordowski conjecture in A089026 reduces to proving that every $A_m$ for $m>0$ is cube-free. The original reduction proves that short checks on the first and second base-$p$ digits suffice to exclude a given prime cube at every index. [Original Lean reduction](../../reductions/oeis-a089026.R1.lean)

The certificate proves that for every prime $p\le1103$ and every positive $m$, the cube $p^3$ does not divide $A_m$. For $p=16843$ the companion proof below extends the result to all positive indices. [Lean certificate](A089026Certificates.lean)

The checker works modulo a supplied modulus, updating the numerator and denominator of the factorial-cleared sum. For $p=7$, the first digit 3 gives a numerator divisible by 49 and the proof checks its children separately. Zhao studied this case explicitly. [Zhao, Example 2](https://arxiv.org/abs/0806.4947)

The certificate imports the compiled module OMAReductions.R_oeis_a089026_R1. In the project's pinned Lean environment, compile that reduction first and then check A089026Certificates.lean with the same module search path. The axiom audit for no_cube_of_scan, no_cube_through_1103 and no_first_digit_cube_16843 reported propext, Classical.choice and Quot.sound.

### The exceptional prime 16,843

The theorem `A089026Exceptional.no_cube_16843` proves that $16843^3$ never divides $A_m$ for any $m>0$. Only two positive first digits have $16843^2$ dividing the numerator, namely 8,421 and 16,842. The proof tests every second digit of both and applies the published two-digit descent. [All-index Lean proof](A089026Exceptional.lean)

To avoid building a sum of 283 million rational terms, multiply the sum by $p^2$ and calculate modulo $p^4$. The weighted contribution from the units in a complete block is affine in the block number. Lean verifies that the contributions from blocks zero and one vanish for this prime, which gives vanishing in every block. Both child scans then take only $p$ steps.

Compile A089026Certificates.lean to A089026Certificates.olean in a directory on Lean's module search path, then compile A089026Exceptional.lean with `lean -s 131072`. An independent import and `#print axioms A089026Exceptional.no_cube_16843` returned only `propext`, `Classical.choice`, and `Quot.sound` with Lean 4.33.1.
