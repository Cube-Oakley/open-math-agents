# Verified prime-cube exclusions for A089026

Let $A_m$ be the reduced numerator of the sum of the first $m$ reciprocal squares. The Eldar–Ordowski conjecture in A089026 reduces to proving that every $A_m$ for $m>0$ is cube-free. The original reduction proves that short checks on the first and second base-$p$ digits suffice to exclude a given prime cube at every index. [Original Lean reduction](../../reductions/oeis-a089026.R1.lean)

The certificate proves that for every prime $p\le1103$ and every positive $m$, the cube $p^3$ does not divide $A_m$. For $p=16843$ it also proves this for every $1\le m<16843$. The check for the large prime covers only the first digit. [Lean certificate](A089026Certificates.lean)

The checker works modulo a supplied modulus, updating the numerator and denominator of the factorial-cleared sum. For $p=7$, the first digit 3 gives a numerator divisible by 49 and the proof checks its children separately. Zhao studied this case explicitly. [Zhao, Example 2](https://arxiv.org/abs/0806.4947)

The certificate imports the compiled module OMAReductions.R_oeis_a089026_R1. In the project's pinned Lean environment, compile that reduction first and then check A089026Certificates.lean with the same module search path. The axiom audit for no_cube_of_scan, no_cube_through_1103 and no_first_digit_cube_16843 reported propext, Classical.choice and Quot.sound.
