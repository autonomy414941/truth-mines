# The sharp real multilinear Bohnenblust–Hille constants

Status: parked

## Target

Resolve the sharp values in the [Pellegrino–Teixeira Universality
Conjecture](https://arxiv.org/abs/1604.07595), namely
B(R,m)=2^(1−1/m) for every m. Also seek an unrestricted improvement for
[optimization problem 26b](https://teorth.github.io/optimizationproblems/constants/26b.html).
Here each monomial uses exactly one sign in each of m disjoint groups
of variables. This differs essentially from 26a.

## Starting point and strategy

By reading the sources, the known lower bound for the supremum is 2,
and the listed improvements concern upper bounds. The Boolean lower
bound in [#689](https://github.com/tomato414941/truth-mines/pull/689)
relies on common vertices in adjacent groups. Simply identifying such
variables would destroy multilinearity in the required disjoint groups.

Seek a new disjoint group construction, or a proof using sharp
vector-valued inequalities. First test dimension-m codes of disjoint
events, each fixing one private selector per group with no two events
using the same list of selectors. This could create ternary forms on
which to iterate a four-copy selector. Track both the proposed sharp
bound and the uniform value, and seek an unrestricted result.

## Branch / PR

None.

## Disjoint selector attempt

In each group i there are independent pairs indexed by j. Test either
equality or inequality of the two signs in pair j via their half sum
or half difference. A codeword consists of one label bit bᵢ and one
pair index uᵢ per group. Multiply these m tests and sum the resulting
products over M codewords. Require pairwise conflicts (some shared
pair with opposite labels) and distinct tuples of pair indices.
These conditions imply a ternary-valued form with M·2^m coefficients
of modulus 2^−m by disjointness in physical and coefficient space.
By argument its ratio is 2·(M/2^m)^((m+1)/(2m)). With only two pairs
available in each group at most half the patterns are possible, since
complementary index tuples cannot conflict.

For arbitrary alphabet size, the bit vectors b are necessarily distinct.
The same is true after independent reversals of labels at any pairs.
Here are two general necessary conditions, by argument.

* Write T=2^m−M for the number of unrepresented bit strings. Sum the
parity signs of the M represented strings after random independent
pair reversals. The absolute value is at most T by cancellation over
all bit strings. The mean square is M since distinct pair-index tuples
give orthogonal characters of the reversals. Hence T²≥M.
* For every subset S of groups, project the index tuples onto S. Let
o(S) count fibers of odd cardinality. The mean square of the analogous
parity sum restricted to S is at least o(S), by grouping equal
characters. By Parseval on the distinct bit strings, summing over S
gives ∑_{S nonempty} o(S) ≤ M T. In particular if the tuples have
minimum Hamming distance h, then T≥∑_{i<h} binom(m,i). Thus codes
with small deficits require many projections with even collisions.

Computation, exploratory SAT. Represent the possible words by label
vectors b, with inclusion bits. For each group create an equivalence
relation for equality of pair indices. Require a conflicting equality
and at least one inequality for each pair of included words. Symmetry
allows the missing zero vector (by the first bound), and a closest
other missing vector with its ones first. A cardinality counter bounds
the number missing. The solver returned unsatisfiable at m=3,M≥5
and m=4,M≥9, with no external certificate audit. These half-size bounds
are attained by choosing uᵢ=bᵢ₋₁ cyclically and taking b₁=0. The search
for m=5,M≥26 timed out. No general half-size upper bound established.

## Other route

By argument, the standard uniform random sign contraction still pays
the scalar Khinchine loss near exponent 2. At an individual step
coefficient entropy need not save any of it. Equal-modulus arrays
can have independent coefficient indices in the squared law while
each individual contracted fiber is a long equal-weight sum.
A possible way forward needs joint control of several contractions.
The [anisotropic estimates](https://arxiv.org/abs/2609.04143)
also leave the same Khinchine issue beyond the first twelve levels.
No proof or counterexample to the sharp conjecture. The cube gain
does not transfer directly.

## December 2026 prior-art check, numerical lower-bound audit, and asymptotic exponent barrier

* **External prior art (checked by reading source & ledger):**
  [Kawane, Dec 15, 2026](https://doi.org/10.5281/zenodo.25234710)
  (merged into `teorth/optimizationproblems` [#864](https://github.com/teorth/optimizationproblems/pull/864))
  applies sharp Khintchine stability $\gamma_{p_m}^* = K_{\infty,p_m} - K_{2,p_m} > 0$
  across all $2^m$ multi-mode Venn cells for $3 \le m \le 13$ ($p_m = 2(m-1)/m < p_0 \approx 1.84742$),
  reporting $B_{\mathbb{R},3} \le 1.669278481$, $B_{\mathbb{R},4} \le 1.863710926$, and
  $B_{\mathbb{R},m} \le 0.9772777 \cdot \mathrm{BPSS}_m \le 1.270461\,m^{0.365}$ ($m \ge 14$)
  via zero-float interval verifiers, alongside standalone Lean 4 proofs of
  $B_{\mathbb{R},3}(3,\infty,\infty) = 2^{2/3}$, $B_{\mathbb{R},4}(3,3,\infty,\infty) = 2^{3/4}$,
  and $B_{\mathbb{R},4}(3,3,3,3) = (48 + 4\cdot 2^{8/5})^{5/8}/8 < 2^{3/4}$.
  Consequently, any new fixed-order upper bound must strictly beat the full multi-mode Venn
  bounds above, or break the BPSS asymptotic exponent $\frac{2-\gamma-\ln 2}{2} \approx 0.36481858$.
* **Computation (scale-normalized smooth L-BFGS & exact sign-enumeration audit):**
  Maximizing the exact multilinear ratio $\|c\|_{\ell_{2m/(m+1)}} / \|T\|$ via scale-invariant
  log-sum-exp smoothing and exact $2^{\sum_{r=1}^{m-1}(n_r-1)}$ sign evaluation across 16 restarts
  per shape on `(2,2,4)`, `(4,4,4)`, `(4,4,8)`, `(5,5,8)`, `(6,6,8)` ($m=3$) and `(4,4,4,4)`,
  `(2,2,4,8)`, `(4,4,4,8)`, `(4,4,4,16)` ($m=4$) found zero violations of $2^{1-1/m}$
  (peaking at $2^{2/3} - 8.78\times 10^{-6}$ on `(2,2,4)`, $2^{2/3} - 1.60\times 10^{-5}$ on `(4,4,4)`,
  and $2^{3/4} - 1.01\times 10^{-4}$ on `(4,4,4,4)`).
* **Computation (pair-selector & dense Walsh clique tests):**
  Independent SAT re-verification confirms UNSAT at $m=3, M=5$ and $m=4, M=9$, and randomized
  clique/greedy searches at $m=5$ ($A \in \{2,3,4\}$) cap at $M = 16 = 2^{m-1}$ (well below the
  threshold $M > 2^{m - 2/(m+1)} \approx 25.40$ needed for $2(M/2^m)^{(m+1)/(2m)} > 2^{1-1/m}$).
  Dense bilinear-phase trilinear tensors $c_{\xi_1,\xi_2,\xi_3} = (-1)^{\langle\xi_1,\xi_2\rangle+\langle\xi_2,\xi_3\rangle+\langle\xi_3,\xi_1\rangle}$
  on $(\mathbb{F}_2^k)^3$ yield exact ratios $1, 1, 1/2$ for $k = 1, 2, 3$ ($\|T\| = 4, 16, 128$).
* **Argument ($m \ge 14$ Gaussian-entropy barrier to breaking $m^{(2-\gamma-\ln 2)/2}$):**
  For $m \ge 14$ ($p = 2(m-1)/m > p_0 \approx 1.84742$), Haagerup's worst-case Khintchine fiber
  switches from $2$-sparse ($\frac{d}{dp}\frac{1}{p}\ln\mathbb{E}|S|^p\big|_{p=2} = \frac{\ln 2}{4}$)
  to the flat Gaussian limit ($\frac{1}{4}\mathbb{E}[G^2\ln G^2] = \frac{2-\gamma-\ln 2}{4}$).
  Although finite-$L$ fibers enjoy positive fourth-moment Khintchine stability
  $\mathbb{E}|\sum u_j\varepsilon_j|^p \ge K_{\infty,p}^{-p}(1 + c_0(2-p)\|u\|_4^4)$ (since
  $\operatorname{Var}(S^2) = 2 - 2\|u\|_4^4 < 2 = \operatorname{Var}(G^2)$ and $t \mapsto t^{p/2}$ is concave),
  as $\|u\|_4^4 \sim 1/L \to 0$ single-mode $\ell_{p_m}/\ell_2$ caps blow up as $L^{1/(m+1)}$,
  and multi-block Rademacher $L_p$ contractions over $r$ blocks simultaneously evaluate on rank-1
  Gaussian products $Z = G_1\cdots G_r$ to $\frac{1}{4}\mathbb{E}[Z^2\ln Z^2] = \frac{r}{4}(2-\gamma-\ln 2)$,
  telescoping to the exact same exponent $\frac{2-\gamma-\ln 2}{2}$.

## Next

1. **Asymptotic upper bound ($m \ge 14$):** Exploit the gap between the supremum norm
   $\sup_{\varepsilon \in \{\pm 1\}^n} \|T_\varepsilon\|$ and the Rademacher $L_p$-average
   $(\mathbb{E}_\varepsilon \|T_\varepsilon\|^p)^{1/p}$ when mode fibers have small fourth moment
   $\|u\|_4^4 \ll 1$ across multiple modes simultaneously (since flat fibers force either rank-1
   alignment $\|T\| \gg \|c\|_2$ or multi-slice $\ell_1$ amplification).
2. **Fixed-order exactness ($m = 3$):** Extend exact $B_{\mathbb{R},3}(3,\infty,\infty) = 2^{2/3}$
   to $B_{\mathbb{R},3}(4,4,4) = 2^{2/3}$ and unrestricted $B_{\mathbb{R},3} = 2^{2/3}$ by overcoming
   the $4 \times 4 \times 4$ slice-step excess without uniform Khintchine averaging.
