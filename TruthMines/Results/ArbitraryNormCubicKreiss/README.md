# Optimal Three-Dimensional Arbitrary-Norm Kreiss Matrix Constant (`C(3) = 27 / 4`)

This directory formalizes the resolution of the optimal three-dimensional arbitrary-norm Kreiss
matrix constant problem originating from R. J. LeVeque and L. N. Trefethen (*BIT* 24, 1984,
584–591) and M. N. Spijker (*BIT* 31, 1991, 551–555), modulo the finite bounded-regime scalar
resolvent-probe covering predicate `BoundedCubicResolventCoverHolds` (discharged by the
`standard`-tier and `heavy`-tier IEEE-754 `FE_UPWARD` directed-rounding interval verifier and exact
rational validator in [`certificates/three-dim-kreiss-constant/`](../../../certificates/three-dim-kreiss-constant/)):

$$C(3) = \frac{27}{4} = 6.75, \qquad C_{\|\cdot\|}(E) = \frac{27}{4} \quad \text{for every } 3\text{-dimensional complex normed space } (E, \|\cdot\|).$$

## Problem Background

For a bounded linear operator $A : E \to E$ on a complex normed space $(E, \|\cdot\|)$, let
$M(A) = \sup_{k \ge 0} \|A^k\|$ and let

$$\mathcal{K}(A) = \sup_{|z| > 1} (|z| - 1)\,\|(zI - A)^{-1}\|$$

be its Kreiss constant (with $\mathcal{K}(A) = \infty$ if $\sigma(A)$ meets $\{|z| > 1\}$). The
norm-specific Kreiss multiplier (`normKreissMultiplier E`) and the universal $d$-dimensional
arbitrary-norm Kreiss constant (`arbitraryNormKreissConstant d`) are defined as

$$C_{\|\cdot\|}(E) := \sup_{\mathcal{K}(A) < \infty} \frac{M(A)}{\mathcal{K}(A)}, \qquad
C(d) := \sup_{\dim_{\mathbb{C}} E = d} C_{\|\cdot\|}(E).$$

- **LeVeque and Trefethen (1984, *BIT* 24, 584–591; Theorem 1, eqs. (4)–(6), and Conjecture,
  pp. 584–587)**, working in the spectral (Euclidean) norm on $\mathbb{C}^d$, proved the discrete
  power upper bound $2 e d$, estimated the resolvent norm on scaled index-$d$ nilpotent Jordan
  blocks to establish asymptotic sharpness of $e d$ as $d \to \infty$, and conjectured the sharp
  $e d$ bound.
- **Spijker (1991, *BIT* 31, 551–555; Lemma and Theorem, pp. 551–555)** proved the
  LeVeque–Trefethen $e d$ conjecture via his rational-curve arc-length lemma. By Hahn–Banach norm
  duality, for any unit vector $\|x\| = 1$ and unit functional $\|\phi\| = 1$,
  $z \mapsto \phi((zI - A)^{-1} x)$ is a scalar rational function of degree at most $d$ bounded by
  $\mathcal{K}(A)/(|z| - 1)$ on $|z| > 1$, so Spijker's scalar contour-integral bound gives
  $|\phi(A^k x)| \le e d\,\mathcal{K}(A)$ and hence the universal arbitrary-norm bound
  $C(d) \le e d$ (`3e ≈ 8.154845` at $d = 3$; see also M. N. Spijker, S. Tracogna, and
  B. D. Welfert, *Math. Comp.* 72, 2003, 1859–1868, and N. Chalmoukis, S. Tsikalas, and
  D. Yakubovich, `arXiv:2512.10025`, 2025, for Euclidean and fixed-$K$ asymptotic bounds).
  Conversely, **N. Nikolski (2013, *Algebra i Analiz* 25(3), 3–51, §2.10.4(4), pp. 29–30; English
  transl. *St. Petersburg Math. J.* 25(3), 2014)** establishes the asymptotic rescaled nilpotent
  limit $\lim_{b \to \infty} M(b N) / \mathcal{K}(b N) = d\bigl(\frac{d}{d-1}\bigr)^{d-1} =
  \frac{d^d}{(d-1)^{d-1}}$ (`27/4` at $d = 3$; whereas every finite rescaling of the standard
  Euclidean Jordan shift has $M(b J) / \mathcal{K}(b J) < \frac{d^d}{(d-1)^{d-1}}$), yielding the
  supremum lower bound $C_{\|\cdot\|}(E) \ge \frac{d^d}{(d-1)^{d-1}}$ and hence
  $C(d) \ge \frac{d^d}{(d-1)^{d-1}}$. Following the repository's 2D arbitrary-norm resolution
  `TruthMines.Results.ArbitraryNormQuadraticKreiss` ($C(2) = 4 = 2^2/1^1$), whether the matching upper
  bound $C(d) \le \frac{d^d}{(d-1)^{d-1}}$ holds for $d = 3$ (and as a natural open question for
  $d > 3$) remained open. Modulo `hCert : BoundedCubicResolventCoverHolds` (discharged by the
  `standard` and `heavy` verifiers in `certificates/three-dim-kreiss-constant/`), specializing
  $C_{\|\cdot\|}(E) = 27/4$ to Euclidean space $E = (\mathbb{C}^3, \|\cdot\|_2)$ in particular pins
  the classical spectral-norm $3 \times 3$ Kreiss supremum at
  $\sup_{\mathcal{K}_2(A) < \infty} M_2(A) / \mathcal{K}_2(A) = 27/4 = 6.75 < 3e$.

## Main Results

- **Universal asymptotic index-3 nilpotent shift lower bound**
  (`twentySeven_div_four_le_normKreissMultiplier_of_three_le_finrank` in
  `NilpotentLowerBounds.lean`): on every finite-dimensional complex normed space $E$ with
  $\dim_{\mathbb{C}} E \ge 3$, choosing an operator $N$ with $N^3 = 0$, $N^2 \ne 0$ and rescaling
  $A_b = b N$ as $b \to \infty$ via $\sup_{r > 1} (r - 1) r^{-3} = \frac{4}{27}$ (attained at
  $r = \frac{3}{2}$) establishes the supremum lower bound
  $$\frac{27}{4} \le C_{\|\cdot\|}(E).$$
- **Low-power Cauchy base step and pure-analytic large-$u$ Banach power bound**
  (`norm_sq_le_twentySeven_div_four_mul_of_banach` in `SecondPower.lean`, via the classical Cauchy
  resolvent integral at radius $r = 3/2$ giving $\|A^2\| \le \frac{27}{4} K$; and
  `norm_pow_le_of_large_u` in `LargeU.lean`): on any complete complex normed space $E$, every
  operator $A$ annihilated by $(A - aI)(A - bI)(A - cI) = 0$ with $a = \rho \in (0, 1)$,
  $\|b\| \le \rho$, $\|c\| \le \rho$, $\|a - b\| \le \|a - c\|$, `IsKreissBounded A K` ($1 \le K$),
  $k \ge 3$, and $u := k(1 - \rho)/\rho \ge 28$ satisfies $\|A^k\| \le \frac{27}{4} K$.
- **Sharp arbitrary-dimension Banach cubic power bound**
  (`norm_pow_le_twentySeven_div_four_mul_banach_cubic` in `CubicSharpBanach.lean`): given
  `hCert : BoundedCubicResolventCoverHolds`, every operator $A$ on an arbitrary complex Banach space
  $E$ annihilated by a nonzero polynomial of degree at most $3$ with `IsKreissBounded A K`
  ($1 \le K$) satisfies
  $$\|A^k\| \le \frac{27}{4} K \qquad \text{for all } k \in \mathbb{N}.$$
- **Norm-independence in dimension `3` and strict improvement over Spijker's `3e` bound**
  (`normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three` in `CubicSharpBanach.lean`,
  `arbitraryNormKreissConstant_three` and `arbitraryNormKreissConstant_three_lt_spijker` in
  `Main.lean`): given `hCert : BoundedCubicResolventCoverHolds`, for every three-dimensional
  complex normed space $E$,
  $$C_{\|\cdot\|}(E) = \frac{27}{4}, \qquad C(3) = \frac{27}{4} < 3e.$$

## Proof Architecture

1. **Exact two-point and three-point operator resolvent interpolants (`Defs.lean`,
   `CubicSharpBanach.lean`)**:
   Telescoping the resolvent $(zI - A)^{-1}$ in the Newton divided-difference basis
   $\{I, A - aI, (A - aI)(A - bI)\}$ yields unconditional division-free two-point and three-point
   discrete contour identities (`cubic_resolvent_two_point`, `cubic_resolvent_three_point` in
   `Defs.lean`) valid for arbitrary confluent or distinct roots $(a, b, c) \in \mathbb{C}^3$,
   reducing $\|A^k\| / K$ on any Banach space to the scalar $L^1$ multiplier envelopes
   `cubicTwoPointEnvelope` and `cubicThreePointEnvelope` (`CubicSharpBanach.lean`).
2. **Low powers, quadratic degeneracy, and symmetry reduction (`SecondPower.lean`,
   `CubicSharpBanach.lean`)**:
   $k = 0, 1, 2$ hold across all Banach spaces without degree restrictions ($1 \le K$,
   $\|A\| \le 4K$, $\|A^2\| \le \frac{27}{4}K$). For $k \ge 3$, if any pair of linear factors
   annihilates $A$, `norm_pow_le_four_mul_banach_quadratic` yields $\|A^k\| \le 4K \le \frac{27}{4}K$.
   Otherwise $a, b, c \in \sigma(A) \subset \{|z| \le 1\}$, and radial dilation $\eta \in (0, 1)$,
   unit-modulus rotation (`isKreissBounded_unit_smul`), root ordering, and complex conjugation via
   `ConjSpace E` reduce to $a = \rho \in (0, 1)$, $\|b\| \le \rho$, $\|c\| \le \rho$,
   $\operatorname{Im}(c) \le 0$, $\|a - b\| \le \|a - c\|$.
3. **Unbounded large-$u$ regime $u = k(1 - \rho)/\rho \ge 28$ (`LargeU.lean`)**:
   Discharged analytically via zero-probe Newton expansion for $3 \le k \le 200$ and
   $u \ge \frac{3}{20} k$, and for $k \ge 200$, $28 \le u < \frac{3}{20} k$ via two-point ray
   interpolation around clustered roots combined with constant-sum exterior reflection
   `reflProbe` for separated triples.
4. **Bounded regime $0 < u < 28$, $k \ge 3$ (`certificates/three-dim-kreiss-constant/`)**:
   Discharged across both the unbounded-chord exterior $d_c = k\|a - c\|/\rho \ge 14$ ($k \ge 7$)
   and the compact core $d_c \le 14$ ($k \ge 3$, including $[681, \infty)$, via a four-branch
   scalar metric pre-filter `metric_compact_box_hi` and first-order complex Taylor models `TM1` in
   $(w_b, w_c)$ at $k_{\mathrm{ref}}$ with `EBandBounds::m012` mean-value remainder bounds in
   $t = 1/k$) by IEEE-754 `FE_UPWARD` directed-rounding interval arithmetic, together with exact
   rational verification of `grid.json`, all 2,610 `DeepInterior` cells, and 42 $\mathbb{Q}(i)$
   benchmark envelopes.

## Verification

From the repository root:

```bash
lake build TruthMines.Results.ArbitraryNormCubicKreiss.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ArbitraryNormCubicKreiss/*.lean
python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier all
```
