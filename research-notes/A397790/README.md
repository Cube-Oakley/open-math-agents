# Where A397790 can fail

OEIS A397790 chooses the prime square closest to $q^3$ for each prime $q$. A397789 chooses the prime closest to $q^{3/2}$. The OEIS conjecture says that squaring the second choice gives the first. The results below bound the range, the prime gaps, and the frequency of any exceptions. The universal identity remains open. [A397790 and Jianing Song’s midpoint formulation](https://oeis.org/A397790) · [A397789](https://oeis.org/A397789)

## The counterexample criterion

Let $a<b$ be the consecutive primes bracketing $q^{3/2}$. For $q=2$ both choices give 3 as the prime. Otherwise both endpoints are odd. Write $m=(a+b)/2$ and $d=(b-a)/2$, both integers. The nearer prime switches from $a$ to $b$ as the root passes $m$. The nearer prime square switches as the cube passes $(a^2+b^2)/2=m^2+d^2$. Thus the choices disagree strictly precisely when

$$
    0<k=q^3-m^2<d^2.
$$

Conversely these inequalities for a prime cube and a consecutive-prime midpoint imply that the root lies in that gap. The upper endpoint $k=d^2$ gives a square tie. The lower endpoint is impossible since a prime cube is not a square. Song gives a separate proof excluding square ties in the OEIS entry. The bounds below also cover the upper endpoint directly.

## An unrestricted exclusion for short gaps

**Computational result.** Every strict counterexample must have $k>10^7$ and a bracketing prime gap at least **6,326**, with no upper bound on $q$.

Bennett and Ghadermarzi solved $Y^2=X^3+K$ in integers for $0<|K|\le 10^7$. We used all ten of their negative-parameter tables with $K=-k, X=q, Y=m$. For every row the verifier checks its equation, signed point count, and symmetry in $Y$. It rejects duplicate or out-of-order parameter rows and checks the signed-count histogram against Table 2 of the paper, including curves with zero solutions. The recovered points are distinct, satisfy the defining equations, and match the published total, so they exhaust the published classification. The classification itself is the authors’ computational result. [Paper](https://arxiv.org/abs/1311.7077) · [Authors’ data](https://personal.math.ubc.ca/~bennett/BeGa-data.html)

| Stage | Count |
|---|---:|
| Negative-parameter curves with integral points | 834,604 |
| Signed integral points | 2,005,197 |
| Points with prime $q$ and positive $m$ | 154,082 |
| Of these, midpoints of consecutive primes | 18,409 |
| Strict disagreements or square ties | 0 |

Among the 18,409 genuine midpoint candidates, the smallest ratio $k/d^2$ was **7**, attained at $q=37$. The gap is $(223,227)$, with $m=225$, $d=2$, and $37^3-225^2=28$. A strict counterexample would need a ratio below one.

A prime $m$ cannot be the interior of a consecutive-prime gap. For composite $m$, the verifier tests $m-j,m+j$ at increasing distances. Only an equal first distance on both sides gives a midpoint. The test uses exact trial division or deterministic Miller–Rabin below the proven twelve-base threshold. A gap of width at most 6,324 has $d\le 3162$ and $d^2\le 9,998,244$. The search therefore covers every possible exception in such a gap. [Primality-test bound](https://arxiv.org/abs/1509.00864)

**Numerical corollary.** The Prime Gap List reports exhaustive gap analysis through $10^{20}$. The largest gap below that point is 1,724. Consequently the identity holds for every prime
$$
q\le \lfloor 10^{40/3}\rfloor = 21{,}544{,}346{,}900{,}318 .
$$
Indeed the left endpoint of the bracketing gap is below $q^{3/2}<10^{20}$ throughout. Using only the peer-reviewed gap enumeration through $4\cdot10^{18}$, with maximum gap 1,476, already gives $q\le2{,}519{,}842{,}099{,}789$. For each cutoff the verifier exhibits a prime above the largest root and below the survey ceiling, keeping both endpoints in the surveyed interval. Both ranges use the prime itself as the input variable. [Exhaustive search limits](https://primegap-list-project.github.io/fully-analyzed/) · [Record gaps, tabulated as numbers of intervening composites](https://t5k.org/notes/GapsTable.html) · [Oliveira e Silva’s results](https://sweet.ua.pt/tos/gaps.html)

## Hall near misses

The 54 entries of OEIS A078933 each have $0<|q^3-m^2|<\sqrt q$ for some integer $m$. Exactly 21 have the positive sign required for a counterexample. All 21 cube bases have a proper factor, which the verifier finds by trial division. Aanderaa, Kristiansen, and Ruud verified completeness below $10^{29}$. Hence for every hypothetical prime-base counterexample below that bound we also have $k\ge\sqrt q$ and $b-a>2q^{1/4}$. Gaps wider than this lower bound still permit candidates. [Hall search](https://doi.org/10.1090/mcom/3298) · [54 input rows](https://oeis.org/A078933/b078933.txt)

In this range a counterexample would require a gap **more than 130 times the local mean spacing**. Write $g=b-a$ and use $a<q^{3/2}$. For $q\le10^{14}$ one has $g/\log a>6326/(21\log 10)>130$. For $10^{14}\le q<10^{29}$ one has $g/\log a>2q^{1/4}/(1.5\log q)$, an increasing function on this interval whose value at the lower end exceeds 130. The largest merit in the pinned prime-gap catalogue below is 42.5402. The record list is incomplete beyond its exhaustive survey limit.

## Direct search of recorded wide gaps

We also searched from the gap side. The pinned Prime Gap List contains 126,373 rows, including **123,210 with width at least 6,326**. For every one of these wide gaps we reconstructed the integer start $a$ from the recorded decimal, power or primorial expression. Put $m=a+g/2$. The first integer cube strictly above $m^2$ is $(\lfloor\sqrt[3]{m^2}\rfloor+1)^3$. In all 123,210 cases it exceeds $m^2+(g/2)^2$. Thus **no integer cube at all** fell in any of their disagreement windows. The test uses exact GMP integer roots and includes a possible tie at the upper endpoint. It needs no assumptions about the primality of the catalogue endpoints. Together with the short-gap result this covers every row in this snapshot, including records far beyond the contiguous survey. [Pinned catalogue](https://raw.githubusercontent.com/primegap-list-project/primegap-list-project.github.io/f9e49775b0f1e35bef5b9e0c53bb578322dac45e/_data/allgaps.csv) · [Catalogue description](https://github.com/primegap-list-project/prime-gap-list)

## A density-one result independent of the tables

**Proposition.** Let $E(X)$ count primes $q\le X$ for which the choices disagree or the nearest square is tied. Then $E(X)=O(X^{5/6})$. In particular $E(X)/\pi(X)\to0$. This proof uses no computed cases.

**Proof.** Work on $Q<q\le 2Q$ and count all integer bases satisfying $0<q^3-m^2\le d^2$, which majorizes the prime count. A relevant gap brackets $q^{3/2}$, so its midpoint is comparable to $Q^{3/2}$ and both endpoints lie in an interval of length $O(Q^{3/2})$, by Bertrand’s postulate.

If the gap width is at most $Q^{2/3}$, then
$$
0<q^{3/2}-m\le \frac{d^2}{q^{3/2}+m}\le Q^{-1/6}.
$$
For large $Q$ this is the fractional part of $q^{3/2}$. For integer $h\ge1$ put $S_h=\sum_{Q<n\le2Q}e^{2\pi i h n^{3/2}}$. The second derivative of the phase $hx^{3/2}$ is comparable to $hQ^{-1/2}$ throughout the interval. Van der Corput’s second-derivative estimate gives
$$
|S_h|\ll Q^{3/4} h^{1/2}+Q^{1/4}h^{-1/2}.
$$
Apply the Erdős–Turán inequality to the fractional parts with $H=\lfloor Q^{1/6}\rfloor$. The number in an interval of length $O(Q^{-1/6})$ is at most
$$
O\!\left(Q^{5/6}+Q/H+\sum_{h\le H}|S_h|/h\right)
=O(Q^{5/6}),
$$
since the sum is $O(Q^{3/4}\sqrt H+Q^{1/4})$. [Van der Corput’s estimate, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf) · [Erdős–Turán inequality, Theorem 5.1](https://personal.science.psu.edu/rcv4/677C05.pdf)

For gaps wider than $Q^{2/3}$, disjoint interiors give at most $O(Q^{3/2}/Q^{2/3})=O(Q^{5/6})$ relevant gaps. Each contributes at most one base for sufficiently large $Q$. Indeed the Baker–Harman–Pintz prime-gap bound gives $d\ll (Q^{3/2})^{0.525}$. For a fixed gap the allowed values of $q^{3/2}$ occupy an interval of length
$$
\sqrt{m^2+d^2}-m\le d^2/(2m)\ll Q^{3/40}.
$$
Successive values of $n^{3/2}$ on this block are separated by at least $(3/2)Q^{1/2}$, by the mean value theorem. Summation over dyadic blocks now gives the stated bound. The prime number theorem yields the density conclusion. [Baker, Harman, and Pintz](https://academic.oup.com/plms/article-abstract/83/3/532/1479119)

## A sharper bound from Mordell points and prime gaps

For each fixed $\varepsilon>0$, the exceptional count satisfies
$$
E(X)\ll_\varepsilon X^{269/400+\varepsilon}.
$$
More generally, if $\sum_{p_n\le Y}(p_{n+1}-p_n)^2\ll_\eta Y^{\sigma+\eta}$ for every $\eta>0$, with $1\le\sigma\le 5/4$, the exponent is $(3\sigma-1)/4+\varepsilon$. Stadlmann proves the hypothesis with $\sigma=123/100$. [Stadlmann, Theorem 1](https://arxiv.org/pdf/2212.10867)

To prove this, restrict to $Q<q\le2Q$. Let $g=b-a$, and choose a threshold $1\le D\le Q$. For $g\le D$ the midpoint criterion gives $|m^2-q^3|\le D^2/4$. The midpoints have size comparable to $Q^{3/2}$ by Bertrand's postulate and lie in a bounded number of dyadic ranges $N\le m\le2N$. Young's Theorem 1.1 bounds the number of integer pairs in such a range with $|m^2-q^3|\le K$ by $O_\eta(KN^{-1/3}+N^{1/3+\eta})$, provided $N\gg\sqrt{K}$. Take $K=D^2$. This gives $O_\varepsilon(D^2Q^{-1/2}+Q^{1/2+\varepsilon})$ candidate bases. Young's theorem counts both signs and all integer cube bases, so it applies directly. [Young, Theorem 1.1](https://arxiv.org/pdf/1405.7022)

For $g>D$, all candidate values of $q^{3/2}$ in one gap lie in an interval of length at most $\sqrt{m^2+g^2/4}-m\le g^2/(8m)$. Consecutive integer bases give values separated by at least $(3/2)Q^{1/2}$. Thus one gap accounts for $O(1+g^2/Q^2)$ bases. Its left endpoint is below $(2Q)^{3/2}$, and $1<g^2/D^2$. Summing gives $O_\varepsilon(Q^{3\sigma/2+\varepsilon}(D^{-2}+Q^{-2}))$. This argument also covers a gap that crosses the end of the dyadic range.

Take $D=Q^{(3\sigma+1)/8}$ to balance $D^2Q^{-1/2}$ with $Q^{3\sigma/2}D^{-2}$. The error $Q^{1/2+\varepsilon}$ is absorbed since $\sigma\ge1$. Summing the dyadic bounds proves the claim. In particular, the classical mean-square prime-gap bound under the Riemann hypothesis would give $E(X)\ll_\varepsilon X^{1/2+\varepsilon}$. The exponent $269/400$ above is unconditional. [Selberg's estimate, as recorded in Stadlmann's introduction](https://arxiv.org/pdf/2212.10867)

## Reproduction and status

The [verification script](verify_A397790.py) takes the ten negative-parameter PDFs. Download them from the authors’ data page into one directory, retaining their names. The optional Hall and OEIS cross-checks take the original b-files. Run from this directory.

~~~sh
python verify_A397790.py /path/to/tables --hall b078933.txt --oeis b397789.txt b397790.txt
~~~

The [wide-gap search](verify_A397790_gaps.cpp) uses the pinned CSV above. Its SHA-256 is `4d8ab690efa4529853fcc07e4515ec6d9c9a2470faab4476f22cabfb8750738c`.

~~~sh
g++ -std=c++17 -O2 verify_A397790_gaps.cpp -lgmpxx -lgmp -o /tmp/a397790-gapcheck
/tmp/a397790-gapcheck allgaps.csv
~~~

The independent OEIS check uses a sieve and directly compares the two distances with integer arithmetic. It reproduced both published tables for the first 10,000 primes through 104,729. These are partial results for A397790, submitted for review. The density argument is a written proof using published estimates. It has no independent review or Lean verification, and priority for these applications has not been established. [A397789 b-file](https://oeis.org/A397789/b397789.txt) · [A397790 b-file](https://oeis.org/A397790/b397790.txt)
