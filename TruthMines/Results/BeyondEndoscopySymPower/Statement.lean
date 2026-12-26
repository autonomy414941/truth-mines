/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CartanBasis
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.NormalizedSatake

/-!
# Meromorphic Continuation and Pole-Cancellation Dichotomy in the $\mathrm{GL}_2$ Symmetric-Power Beyond Endoscopy Trace Formula

In *Jacquet-Zagier treatment of the beyond endoscopy trace formula for $\mathrm{GL}_2$*
(`arXiv:2609.01990v1`, September 2026), Warade studies Langlands's Beyond Endoscopy trace
formula for $\mathrm{GL}_2$ over $\mathbb{Q}$ attached to an arbitrary $k$-th symmetric-power
representation $\sigma_k = \mathrm{Sym}^k$ of the dual group $\mathrm{GL}_2(\mathbb{C})$, using
the even-weight-$2\kappa$ ($\kappa \ge 2$) holomorphic discrete-series matrix coefficient at the
archimedean place and the unramified $\mathrm{Sym}^k$ spherical basic functions at all finite
places. Integrating the cuspidal kernel against the Godement-Jacquet Eisenstein series $E(x, s)$
and taking the residue at $s = 1$, Warade proves (Theorem 1.1 / Theorem 10.2, carried out for
even $k = 2h$ and odd primes $q \neq 2$) that the Poisson zero-mode ($\xi = 0$) dominant elliptic
contribution $T_{\mathrm{ell}}^{k, \xi = 0}(s_B)$ extends meromorphically to
$\operatorname{Re}(s_B) \ge 0$ with a pole of order $k$ at $s_B = 1$, states the expectation
(`arXiv:2609.01990v1`, §1, p. 3) that this order-$k$ pole cancels against the hyperbolic and
unipotent contributions as proved for $k = 1$ by Altuğ (`arXiv:1512.09249`, §2–§4), and poses
the meromorphic study of the remaining geometric terms in the trace formula as an immediate open
question (`arXiv:2609.01990v1`, §1, p. 3; compare also Arthur, *Problems for Beyond Endoscopy*,
Problem VI, and Altuğ, `arXiv:1512.09249`, §1.1, pp. 4–5).

Here we define the finite-place $\mathrm{Sym}^k$ basic Hecke operators intrinsically via the
inverse of the normalized Satake isomorphism `finitePlaceNormalizedSatake 1 v` on the genuine
local spherical Hecke algebra `LocalHecke 2 v` (`TruthMines.Core.NumberTheory.Automorphic.Spherical`),
together with the full-modulus (including $2$-adic) theta-smoothed $\xi = 0$ dominant elliptic
series and the hyperbolic, unipotent, and central/identity geometric trace Dirichlet series, and
establish for all $k \ge 1$ (both even and odd) and all half-weights $\kappa \ge 2$:
1. Unconditional meromorphic continuation of $T_{\mathrm{ell}, \kappa}^{k, \xi = 0}(s_B)$ to the
   open half-plane $\{\operatorname{Re}(s_B) > -1\}$ (strictly containing Warade's closed
   half-plane $\{\operatorname{Re}(s_B) \ge 0\}$), analytic continuation of
   $T_{\mathrm{id}, \kappa}^k(s_B)$ to $\{\operatorname{Re}(s_B) > 1/2\}$, meromorphic
   continuation of $T_{\mathrm{unip}}^k(s_B)$ to $\{\operatorname{Re}(s_B) > 1/2\}$ (analytic for
   odd $k$, simple pole at $s_B = 1$ with strictly negative real residue for even $k$), and
   meromorphic continuation of $T_{\mathrm{hyp}, \kappa}^k(s_B)$ across
   $\operatorname{Re}(s_B) = 1$ to $\{\operatorname{Re}(s_B) > \sigma_0\}$ with $\sigma_0 < 1$.
2. Exact opposite order-$k$ poles at $s_B = 1$ for $T_{\mathrm{ell}, \kappa}^{k, \xi = 0}(s_B)$
   and $T_{\mathrm{hyp}, \kappa}^k(s_B) + T_{\mathrm{unip}}^k(s_B)$.
3. A sharp pole-cancellation dichotomy at $s_B = 1$ for Warade's unit-split ($A = 1$) zero-mode
   geometric partial sum $T_{\mathrm{geom}, \kappa}^{k, \xi = 0} =
   T_{\mathrm{ell}, \kappa}^{k, \xi = 0} + T_{\mathrm{hyp}, \kappa}^k +
   T_{\mathrm{unip}}^k + T_{\mathrm{id}, \kappa}^k$: complete pole cancellation holds if and
   only if $k = 1$; at $k = 2$ (for $A = 1$) a simple pole with strictly negative real residue
   remains; and for every $k \ge 3$, both the order-$k$ and subleading order-$(k - 1)$ poles
   cancel, leaving an uncanceled pole of exact order $k - 2 \ge 1$ at $s_B = 1$ with strictly
   negative real leading singular coefficient. (In the full level-$1$ weight-$2\kappa \ge 4$
   trace formula, the spectral side $\sum_f L(s_B, \mathrm{Sym}^k f)$ is entire by Newton-Thorne,
   so this zero-mode dichotomy shows externally that the nonzero dual Poisson frequencies
   $T_{\mathrm{ell}, \kappa}^{k, \xi \neq 0}$ cannot be regular at $s_B = 1$ for $k \ge 2$ and
   must carry a compensating pole of order $\max(1, k - 2)$, requiring a second Voronoi/Poisson
   summation as in Cheng `arXiv:2607.25383` at $k = 2$.)
4. **Persistence across Constant and Compactly Supported Orbital-Angle Theta-Split Families**:
   Varying the split point $A(y)^2 > 0$ ($y = t / (2\sqrt{n}) \in (-1, 1)$) in Zagier's pre-Poisson
   theta integral (`arXiv:2609.01990v1`, eq. (42); compare Altuğ `arXiv:1512.09249`, §2.2):
   - Across **all constant positive splits $A > 0$**, order-$k$ cancellation ($A$-independent
     leading constant $L_{k, \kappa} > 0$) and $k = 1$ regularity hold for every $A > 0$, while
     for every $k \ge 3$ and every $A > 0$ an uncanceled pole of exact order $k - 2 \ge 1$ with
     strictly negative real leading coefficient $R_{\mathrm{const}}(A) < 0$ persists at $s_B = 1$,
     and Warade's unit split $A = 1$ strictly maximizes $R_{\mathrm{const}}(A)$ (uniquely
     minimizing $|R_{\mathrm{const}}(A)|$: $R_{\mathrm{const}}(A) < R_{\mathrm{const}}(1) < 0$
     for all $A > 0$, $A \neq 1$).
   - Across **all smooth even compactly supported orbital-angle splits $A(y) = e^{x(y)}$**
     ($x \in C^\infty(\mathbb{R})$ even and supported in $[-c, c] \subset (-1, 1)$, preserving
     endpoint incomplete-Gamma Schwartz decay), no fixed profile $x$ can eliminate the $s_B = 1$
     pole across all symmetric-power degrees at any fixed weight $\kappa \ge 2$ (there exists
     $j \ge 1$ such that an uncanceled pole of exact order $k - 2j \ge 1$ survives for every
     $k \ge 2j + 1$), nor across all weights for any fixed degree $k \ge 3$ (there exists
     $\kappa_0 \ge 2$ such that an uncanceled pole of exact order $k - 2 \ge 1$ with strictly
     negative real leading coefficient survives for every $\kappa \ge \kappa_0$).
   (Note on archimedean sign convention: `thetaArch` matches Altuğ `arXiv:1512.09249`, Lemma 4.1,
   and Warade `arXiv:2609.01990v1`, Proposition 5.1 eqs. (25)–(26), giving $(-1)^\kappa / \pi$ at
   $y = 0$; Warade Remark 5.2(3) contains an isolated $(-1)^{\kappa - 1}$ misprint.)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Filter MeasureTheory
open scoped BigOperators Topology NumberTheorySymbols
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical

noncomputable section
/-! ## 1. Intrinsic Spherical $\mathrm{Sym}^k$ Basic Hecke Operators via Normalized Satake -/

/-- Canonical bijection between finite places of `ℚ` and rational primes. -/
def ratFinPlaceEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective (FinPlace.resPrime (K := ℚ))
    ⟨FinPlace.resPrime_injective (Module.finrank_self ℚ), FinPlace.resPrime_surjective⟩

/-- The finite place of `ℚ` attached to a prime `p`. -/
def ratPlaceOfPrime (p : ℕ) (hp : p.Prime) : FinPlace ℚ :=
  ratFinPlaceEquiv.symm ⟨p, hp⟩

/-- Multi-indices `w : Fin (k + 1) → ℕ` of total degree `m`, parametrizing the monomial basis
of $\mathrm{Sym}^m(\mathrm{Sym}^k(\mathbb{C}^2))$. -/
def symPowerWeightSet (k m : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (m + 1))).filter
    (fun w => ∑ j : Fin (k + 1), w j = m)

/-- First Satake exponent $\sum_{j = 0}^k (k - j) w(j)$ of a basis vector $w$ of
$\mathrm{Sym}^m(\mathrm{Sym}^k(\mathbb{C}^2))$. -/
def symPowerExp0 (k : ℕ) (w : Fin (k + 1) → ℕ) : ℕ :=
  ∑ j : Fin (k + 1), (k - j.val) * w j

/-- Second Satake exponent $\sum_{j = 0}^k j \, w(j)$ of a basis vector $w$ of
$\mathrm{Sym}^m(\mathrm{Sym}^k(\mathbb{C}^2))$. -/
def symPowerExp1 (k : ℕ) (w : Fin (k + 1) → ℕ) : ℕ :=
  ∑ j : Fin (k + 1), j.val * w j

/-- The degree-$m$ symmetric-power trace $\operatorname{tr}(\mathrm{Sym}^m(\mathrm{Sym}^k(\mathrm{diag}(X_0, X_1))))$
as a polynomial in two Satake variables. -/
def symPowerTraceMvPoly (k m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ w ∈ symPowerWeightSet k m,
    (MvPolynomial.X (0 : Fin 2)) ^ symPowerExp0 k w *
      (MvPolynomial.X (1 : Fin 2)) ^ symPowerExp1 k w

private lemma symPowerExp0_rev (k : ℕ) (w : Fin (k + 1) → ℕ) :
    symPowerExp0 k (w ∘ Fin.rev) = symPowerExp1 k w := by
  unfold symPowerExp0 symPowerExp1
  refine (Equiv.sum_comp Fin.revPerm
    (fun j : Fin (k + 1) => (k - j.val) * (w ∘ Fin.rev) j)).symm.trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Function.comp, Fin.revPerm, Fin.val_rev, Fin.rev_rev,
    Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)]

private lemma symPowerExp1_rev (k : ℕ) (w : Fin (k + 1) → ℕ) :
    symPowerExp1 k (w ∘ Fin.rev) = symPowerExp0 k w := by
  have h := symPowerExp0_rev k (w ∘ Fin.rev)
  have hcomp : (w ∘ Fin.rev) ∘ Fin.rev = w := by
    funext j; simp [Function.comp, Fin.rev_rev]
  rw [hcomp] at h
  exact h.symm

lemma symPowerTraceMvPoly_isSymmetric (k m : ℕ) :
    (symPowerTraceMvPoly k m).IsSymmetric := by
  intro σ
  unfold symPowerTraceMvPoly
  rw [map_sum]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> simp
  by_cases h0 : σ 0 = 0
  · have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      rcases hfin2 (σ 1) with h | h
      · exact False.elim (hne h)
      · exact h
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp [map_mul, map_pow, MvPolynomial.rename_X, h0, h1]
  · have h0' : σ 0 = 1 := by
      rcases hfin2 (σ 0) with h | h
      · exact False.elim (h0 h)
      · exact h
    have h1' : σ 1 = 0 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0'] at hne
      rcases hfin2 (σ 1) with h | h
      · exact h
      · exact False.elim (hne h)
    refine Finset.sum_bij (fun w _ => w ∘ Fin.rev) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [symPowerWeightSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hw ⊢
      refine ⟨fun j => hw.1 (Fin.rev j), ?_⟩
      exact (Equiv.sum_comp Fin.revPerm w).trans hw.2
    · intro w₁ _ w₂ _ hEq
      funext j
      simpa [Function.comp, Fin.rev_rev] using congrFun hEq (Fin.rev j)
    · intro w hw
      refine ⟨w ∘ Fin.rev, ?_, by funext j; simp [Function.comp, Fin.rev_rev]⟩
      simp only [symPowerWeightSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hw ⊢
      refine ⟨fun j => hw.1 (Fin.rev j), ?_⟩
      exact (Equiv.sum_comp Fin.revPerm w).trans hw.2
    · intro w _
      simp only [map_mul, map_pow, MvPolynomial.rename_X, h0', h1',
        symPowerExp0_rev, symPowerExp1_rev, mul_comm]

/-- The degree-$m$ symmetric-power trace element in the genuine `GL_2` Satake invariant
algebra `SymmetricLaurent 2`. -/
def symPowerTraceLaurent (k m : ℕ) : SymmetricLaurent 2 :=
  symmetricPolynomialToLaurent 2 ⟨symPowerTraceMvPoly k m, symPowerTraceMvPoly_isSymmetric k m⟩

/-- The degree-$m$ spherical Hecke operator of the Braverman-Kazhdan / Langlands $\mathrm{Sym}^k$
basic function in the genuine local spherical Hecke algebra `LocalHecke 2 v` at a finite place
`v : FinPlace ℚ`, defined intrinsically as the normalized Satake inverse of `symPowerTraceLaurent k m`. -/
def symBasicHecke (v : FinPlace ℚ) (k m : ℕ) : LocalHecke 2 v :=
  (finitePlaceNormalizedSatake 1 v).symm (symPowerTraceLaurent k m)

/-- Ordered two-component Cartan weight `(a, b)` with `a ≤ b`. -/
def ascendingCartanPair (a b : ℕ) (h : a ≤ b) : AscendingWeight 2 :=
  ⟨![(a : ℤ), (b : ℤ)], fun i j hij => by
    fin_cases i <;> fin_cases j
    · simp
    · simp [h]
    · exact absurd hij (by decide)
    · simp⟩

/-- Coefficient of the Cartan double-coset indicator `GL_2(ℤ_v) diag(ϖ_v^r, ϖ_v^{km - r}) GL_2(ℤ_v)`
in `symBasicHecke v k m`. -/
def cartanBasicCoeff (v : FinPlace ℚ) (k m r : ℕ) : ℂ :=
  if h : 2 * r ≤ k * m then
    cartanCoefficients v (symBasicHecke v k m) (ascendingCartanPair r (k * m - r) (by omega))
  else 0

/-- Local normalized determinant-shell multiplicity extracted from `symBasicHecke v k m` via the
nested lattice-shell decomposition $T_{k, v}^{m, r} = \sum_{b = r}^{\lfloor km/2 \rfloor}
\mathbf{1}_{K \mathrm{diag}(\varpi_v^b, \varpi_v^{km - b}) K}$. -/
def localBasicShellCoeff (v : FinPlace ℚ) (k m r : ℕ) : ℂ :=
  if 2 * r ≤ k * m then
    ((residueCardSqrt v : ℂ) ^ (k * m - 2 * r)) *
      (cartanBasicCoeff v k m r - if r = 0 then 0 else cartanBasicCoeff v k m (r - 1))
  else 0

/-- Global multiplicative basic-function shell coefficient $C_k(d, u)$ across all finite places
dividing $d \cdot u$. -/
def globalBasicShellCoeff (k d u : ℕ) : ℂ :=
  ∏ p ∈ (d * u).primeFactors.attach,
    localBasicShellCoeff (ratPlaceOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))
      k (d.factorization p.1) (u.factorization p.1)
/-! ## 2. Elliptic Dominant ($\xi = 0$) and Non-Elliptic Geometric Trace Dirichlet Series -/

/-- The $2$-adic Kronecker quadratic character $\left(\frac{\Delta}{2}\right)$ for an integer
discriminant $\Delta \in \mathbb{Z}$. -/
def kroneckerTwo (Δ : ℤ) : ℤ :=
  if Δ % 2 = 0 then 0 else if Δ % 8 = 1 ∨ Δ % 8 = 7 then 1 else -1

/-- The Kronecker quadratic character $\left(\frac{\Delta}{l}\right)$ for $\Delta \in \mathbb{Z}$
and positive modulus $l \ge 1$ (including all powers of $2$). -/
def kroneckerPos (Δ : ℤ) (l : ℕ) : ℤ :=
  if l = 0 then 0
  else (kroneckerTwo Δ) ^ (l.factorization 2) * jacobiSym Δ (l / 2 ^ (l.factorization 2))

/-- The zero-frequency ($\xi = 0$) quadratic character sum $\mathrm{Kl}_{l, f}(0, n)$ modulo
$4 l f^2$ appearing in Poisson summation on the Steinberg-Hitchin trace variable
(Altuğ `arXiv:1512.09249`, Lemma 4.4; Warade `arXiv:2609.01990v1`, Proposition 9.2). -/
def klZero (l f n : ℕ) : ℤ :=
  ∑ a ∈ (Finset.range (4 * l * f ^ 2)).filter (fun a : ℕ =>
      ((f : ℤ) ^ 2) ∣ ((a : ℤ) ^ 2 - 4 * (n : ℤ)) ∧
        ((((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 0 ∨
          (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) % 4 = 1)),
    kroneckerPos (((a : ℤ) ^ 2 - 4 * (n : ℤ)) / ((f : ℤ) ^ 2)) l

/-- The archimedean weight-$2\kappa$ holomorphic discrete-series elliptic orbital density
$\theta_{\infty, \kappa}(y)$ on $(-1, 1)$ (Altuğ `arXiv:1512.09249`, Lemma 4.1; Warade
`arXiv:2609.01990v1`, §4.1 eq. (12) and Remark 5.2(3)). -/
def thetaArch (κ : ℕ) (y : ℝ) : ℂ :=
  if |y| < 1 then
    (Complex.I / (2 * (Real.pi : ℂ))) *
      ((((y : ℂ) + Complex.I * (Real.sqrt (1 - y ^ 2) : ℂ)) ^ (2 * κ - 1)) -
        (((y : ℂ) - Complex.I * (Real.sqrt (1 - y ^ 2) : ℂ)) ^ (2 * κ - 1)))
  else 0

/-- The upper incomplete Gamma function $\Gamma(a, x) = \int_x^\infty e^{-u} u^{a - 1} \, du$
for real $a$ and $x > 0$. -/
def upperIncompleteGamma (a x : ℝ) : ℝ :=
  ∫ u in Set.Ioi x, Real.exp (-u) * Real.rpow u (a - 1)

/-- Warade's theta-smoothed zero-mode archimedean integral $H_{l, f}^1(0, n)$ at the $s = 1$
Eisenstein residue (`arXiv:2609.01990v1`, Propositions 9.2–9.3, Theorem 9.4, and eq. (57)). -/
def thetaSmoothedZeroModeKernel (κ l f n : ℕ) : ℂ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1,
    thetaArch κ y *
      (((upperIncompleteGamma 1
          (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))) +
        (Real.sqrt Real.pi * ((l * f ^ 2 : ℕ) : ℝ) /
            (2 * Real.sqrt ((n : ℝ) * (1 - y ^ 2)))) *
          upperIncompleteGamma ((1 : ℝ) / 2)
            (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2)))) : ℝ) : ℂ)

/-- Single $(f, l)$ summand (indexed by `p = (f - 1, l - 1) : ℕ × ℕ` so $f, l \ge 1$) of the
Poisson zero-mode ($\xi = 0$) dominant elliptic orbital contribution at determinant $n \ge 1$
(Warade `arXiv:2609.01990v1`, Theorem 9.4 and eq. (58) at $s = 1$). -/
def ellipticDominantSummand (κ n : ℕ) (p : ℕ × ℕ) : ℂ :=
  let f := p.1 + 1
  let l := p.2 + 1
  ((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
    ((klZero l f n : ℂ) /
      (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ)) *
    thetaSmoothedZeroModeKernel κ l f n

/-- The Poisson zero-mode ($\xi = 0$) dominant elliptic contribution $H_{1, \kappa}^{\xi = 0}(n)$
at determinant $n \ge 1$. -/
def ellipticDominantZeroMode (κ n : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, ellipticDominantSummand κ n p

/-- The hyperbolic geometric trace contribution at determinant $n \ge 1$ and weight $2\kappa$
(Altuğ `arXiv:1512.09249`, §3, strict divisor pairs $a \mid n$ with $a^2 \neq n$). -/
def hyperbolicOrbitalTerm (κ n : ℕ) : ℂ :=
  (-(1 / 2 : ℂ)) *
    ∑ a ∈ (Nat.divisors n).filter (fun a => a * a ≠ n),
      (((min ((a : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ) / (a : ℝ))) ^ (2 * κ - 1) : ℝ) : ℂ)

/-- The unipotent geometric trace contribution $-\frac{1}{2} \mathbf{1}_{n = \square}$ at
determinant $n \ge 1$ (Altuğ `arXiv:1512.09249`, §3, diagonal divisor $a^2 = n$). -/
def unipotentOrbitalTerm (n : ℕ) : ℂ :=
  if IsSquare n then -(1 / 2 : ℂ) else 0

/-- The central/identity geometric trace contribution $\frac{2\kappa - 1}{12 \sqrt{n}}
\mathbf{1}_{n = \square}$ at determinant $n \ge 1$ and weight $2\kappa$
(Altuğ `arXiv:1512.09249`, §3). -/
def identityOrbitalTerm (κ n : ℕ) : ℂ :=
  if IsSquare n then ((((2 * κ - 1 : ℕ) : ℝ) / (12 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) else 0

/-- Admissible shell divisors $u \ge 1$ satisfying $u^2 \mid d^k$. -/
def symShellDivisors (k d : ℕ) : Finset ℕ :=
  (Nat.divisors (d ^ k)).filter (fun u => 0 < u ∧ u ^ 2 ∣ d ^ k)

/-- The $d$-th Dirichlet coefficient of Warade's dominant ($\xi = 0$) elliptic $\mathrm{Sym}^k$
Beyond Endoscopy trace series (`arXiv:2609.01990v1`, eq. (58) and Theorem 10.2). -/
def ellipticDominantDirichletCoeff (k κ d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d,
    globalBasicShellCoeff k d u * ellipticDominantZeroMode κ (d ^ k / u ^ 2)

/-- The $d$-th Dirichlet coefficient of the hyperbolic $\mathrm{Sym}^k$ Beyond Endoscopy trace
series. -/
def hyperbolicDirichletCoeff (k κ d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d,
    globalBasicShellCoeff k d u * hyperbolicOrbitalTerm κ (d ^ k / u ^ 2)

/-- The $d$-th Dirichlet coefficient of the unipotent $\mathrm{Sym}^k$ Beyond Endoscopy trace
series. -/
def unipotentDirichletCoeff (k d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d,
    globalBasicShellCoeff k d u * unipotentOrbitalTerm (d ^ k / u ^ 2)

/-- The $d$-th Dirichlet coefficient of the central/identity $\mathrm{Sym}^k$ Beyond Endoscopy
trace series. -/
def identityDirichletCoeff (k κ d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d,
    globalBasicShellCoeff k d u * identityOrbitalTerm κ (d ^ k / u ^ 2)

/-- Warade's dominant ($\xi = 0$) elliptic $\mathrm{Sym}^k$ Beyond Endoscopy Dirichlet series
$T_{\mathrm{ell}, \kappa}^{k, \xi = 0}(s_B) = \sum_{d = 1}^\infty A_{\mathrm{ell}}(d) d^{-s_B}$. -/
def ellipticDominantSeries (k κ : ℕ) (s_B : ℂ) : ℂ :=
  ∑' m : ℕ, ellipticDominantDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))

/-- The hyperbolic $\mathrm{Sym}^k$ Beyond Endoscopy Dirichlet series
$T_{\mathrm{hyp}, \kappa}^k(s_B)$. -/
def hyperbolicSeries (k κ : ℕ) (s_B : ℂ) : ℂ :=
  ∑' m : ℕ, hyperbolicDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))

/-- The unipotent $\mathrm{Sym}^k$ Beyond Endoscopy Dirichlet series
$T_{\mathrm{unip}}^k(s_B)$. -/
def unipotentSeries (k : ℕ) (s_B : ℂ) : ℂ :=
  ∑' m : ℕ, unipotentDirichletCoeff k (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))

/-- The central/identity $\mathrm{Sym}^k$ Beyond Endoscopy Dirichlet series
$T_{\mathrm{id}, \kappa}^k(s_B)$. -/
def identitySeries (k κ : ℕ) (s_B : ℂ) : ℂ :=
  ∑' m : ℕ, identityDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))

/-! ## 2b. General Pre-Poisson Positive Theta-Split Dominant ($\xi = 0$) Elliptic Series -/

/-- General positive pre-Poisson theta-split zero-mode archimedean integral $H_{l, f, A}^1(0, n)$
obtained by splitting Zagier's theta Mellin integral for $L(1, t^2 - 4n)$ at $A(y)^2 > 0$
($y = t / (2\sqrt{n}) \in (-1, 1)$). At the unit split `A = fun _ => 1`, this coincides with
Warade's `thetaSmoothedZeroModeKernel`. -/
def splitThetaZeroModeKernel (A : ℝ → ℝ) (κ l f n : ℕ) : ℂ :=
  ∫ y in Set.Ioo (-1 : ℝ) 1,
    thetaArch κ y *
      (((upperIncompleteGamma 1
          ((A y) ^ 2 * (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2)))) +
        (Real.sqrt Real.pi * ((l * f ^ 2 : ℕ) : ℝ) /
            (2 * Real.sqrt ((n : ℝ) * (1 - y ^ 2)))) *
          upperIncompleteGamma ((1 : ℝ) / 2)
            ((Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))) /
              (A y) ^ 2)) : ℝ) : ℂ)

/-- Single $(f, l)$ summand (indexed by `p = (f - 1, l - 1) : ℕ × ℕ`) of the pre-Poisson
theta-split zero-mode ($\xi = 0$) dominant elliptic orbital contribution at determinant $n \ge 1$. -/
def splitEllipticDominantSummand (A : ℝ → ℝ) (κ n : ℕ) (p : ℕ × ℕ) : ℂ :=
  let f := p.1 + 1
  let l := p.2 + 1
  ((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
    ((klZero l f n : ℂ) /
      (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ)) *
    splitThetaZeroModeKernel A κ l f n

/-- The theta-split Poisson zero-mode ($\xi = 0$) dominant elliptic contribution
$H_{1, \kappa, A}^{\xi = 0}(n)$ at determinant $n \ge 1$. -/
def splitEllipticDominantZeroMode (A : ℝ → ℝ) (κ n : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, splitEllipticDominantSummand A κ n p

/-- The $d$-th Dirichlet coefficient of the theta-split dominant ($\xi = 0$) elliptic
$\mathrm{Sym}^k$ Beyond Endoscopy trace series. -/
def splitEllipticDominantDirichletCoeff (A : ℝ → ℝ) (k κ d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d,
    globalBasicShellCoeff k d u * splitEllipticDominantZeroMode A κ (d ^ k / u ^ 2)

/-- The theta-split dominant ($\xi = 0$) elliptic $\mathrm{Sym}^k$ Beyond Endoscopy Dirichlet
series $T_{\mathrm{ell}, \kappa, A}^{k, \xi = 0}(s_B)$. -/
def splitEllipticDominantSeries (A : ℝ → ℝ) (k κ : ℕ) (s_B : ℂ) : ℂ :=
  ∑' m : ℕ, splitEllipticDominantDirichletCoeff A k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))

/-- Admissible orbital-angle log-split profiles $x : \mathbb{R} \to \mathbb{R}$ defining positive
pre-Poisson theta splits $A(y) = e^{x(y)}$: $C^\infty$-smooth, even ($x(-y) = x(y)$, preserving trace
symmetry $t \leftrightarrow -t$), and compactly supported strictly inside $(-1, 1)$ (so endpoint
incomplete-Gamma Schwartz smoothing for Poisson summation in $t$ is preserved identically). -/
def IsAdmissibleAngleSplit (x : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) x ∧
    (∀ y : ℝ, x (-y) = x y) ∧
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ y : ℝ, c ≤ |y| → x y = 0

/-! ## 3. Main Theorem Specification -/

/-- **Meromorphic continuation, $s_B = 1$ pole-cancellation dichotomy, and universal all-theta-split
structural No-Go & variational minimality for the $\mathrm{GL}_2$ $\mathrm{Sym}^k$ Beyond
Endoscopy trace formula** (advancing Warade `arXiv:2609.01990v1`, §1 & Theorem 1.1 / 10.2, and
Altuğ `arXiv:1512.09249`, §1.1 & §§3–4):

1. **Non-vacuity**: There exists a nontrivial admissible orbital-angle log-split profile
   $x$ with $x(0) \neq 0$.
2. **All constant positive splits $A > 0$ (including Warade's unit split $A = 1$) & variational
   optimality of $A = 1$**: For every $k \ge 1$ and $\kappa \ge 2$:
   - All inner $(f, l)$ zero-mode series ($n \ge 1$, all $A > 0$) and all four $\mathrm{Sym}^k$
     geometric trace Dirichlet series converge absolutely on $\{1 < \operatorname{Re}(s_B)\}$,
     with the unit split $A = 1$ agreeing identically with `ellipticDominantSeries k κ`.
   - $T_{\mathrm{id}, \kappa}^k$ extends analytically to $\{\operatorname{Re}(s_B) > 1/2\}$;
     $T_{\mathrm{unip}}^k$ extends meromorphically to $\{\operatorname{Re}(s_B) > 1/2\}$
     (analytic for odd $k$, simple pole at $s_B = 1$ with strictly negative real residue for even
     $k$); $T_{\mathrm{hyp}, \kappa}^k$ extends meromorphically to $\{\operatorname{Re}(s_B) > \sigma_0\}$
     for some $\sigma_0 < 1$; and $T_{\mathrm{ell}, \kappa, A}^{k, \xi = 0}$ extends
     meromorphically to $\{\operatorname{Re}(s_B) > -1\}$ (strictly containing $\{\operatorname{Re}(s_B) \ge 0\}$) for every $A > 0$.
   - Both $T_{\mathrm{ell}, \kappa, A}^{k, \xi = 0}$ (for every $A > 0$) and
     $T_{\mathrm{hyp}, \kappa}^k + T_{\mathrm{unip}}^k$ have poles of exact order $k$ at
     $s_B = 1$ with opposite $A$-independent leading singular coefficients $+L_{k, \kappa} > 0$
     and $-L_{k, \kappa} < 0$.
   - When $k = 1$, the combined geometric zero-mode trace is analytic at $s_B = 1$ for every $A > 0$.
   - When $k = 2$ and $A = 1$, the order-$2$ pole cancels, leaving a simple pole of exact order $1$
     at $s_B = 1$ with strictly negative real residue $R_{2, \kappa} < 0$.
   - When $k \ge 3$, for **every** constant split $A > 0$ both the order-$k$ and order-$(k - 1)$
     poles cancel, leaving an uncanceled pole of exact order $k - 2 \ge 1$ at $s_B = 1$ with
     strictly negative real leading coefficient $R_{\mathrm{const}}(A) < 0$, and Warade's unit
     split $A = 1$ is strictly variationally optimal:
     $R_{\mathrm{const}}(A) < R_{\mathrm{const}}(1) < 0$ for all $A > 0$ with $A \neq 1$.
3. **All-degree orbital-angle-dependent theta-split No-Go**: For every half-weight $\kappa \ge 2$
   and every admissible orbital-angle log-split $x$, there exists $j \ge 1$ such that for every
   symmetric-power degree $k \ge 2j + 1$, the combined geometric zero-mode trace attached to
   $A(y) = e^{x(y)}$ has an uncanceled pole of exact order $k - 2j \ge 1$ at $s_B = 1$ with
   nonzero real leading coefficient.
4. **All-weight orbital-angle-dependent theta-split No-Go**: For every symmetric-power degree
   $k \ge 3$ and every admissible orbital-angle log-split $x$, there exists $\kappa_0 \ge 2$ such
   that for every half-weight $\kappa \ge \kappa_0$, the combined geometric zero-mode trace
   attached to $A(y) = e^{x(y)}$ has an uncanceled pole of exact order $k - 2 \ge 1$ at $s_B = 1$
   with strictly negative real leading coefficient. -/
def Claim.symPower_beyondEndoscopy_pole_dichotomy : Prop :=
  (∃ x : ℝ → ℝ, IsAdmissibleAngleSplit x ∧ x 0 ≠ 0) ∧
  (∀ (k κ : ℕ), 1 ≤ k → 2 ≤ κ →
    (∀ n : ℕ, 1 ≤ n → Summable (ellipticDominantSummand κ n)) ∧
    (∀ (A : ℝ), 0 < A → ∀ n : ℕ, 1 ≤ n →
      Summable (splitEllipticDominantSummand (fun _ => A) κ n)) ∧
    ∃ (F_ell_const : ℝ → ℂ → ℂ) (F_hyp F_unip F_id : ℂ → ℂ) (σ₀ : ℝ),
      σ₀ < 1 ∧
      (∀ s_B : ℂ, 1 < s_B.re →
        Summable (fun m : ℕ =>
          ellipticDominantDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Summable (fun m : ℕ =>
          hyperbolicDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Summable (fun m : ℕ =>
          unipotentDirichletCoeff k (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Summable (fun m : ℕ =>
          identityDirichletCoeff k κ (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        F_ell_const 1 s_B = ellipticDominantSeries k κ s_B ∧
        F_hyp s_B = hyperbolicSeries k κ s_B ∧
        F_unip s_B = unipotentSeries k s_B ∧
        F_id s_B = identitySeries k κ s_B) ∧
      AnalyticOnNhd ℂ F_id {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
      MeromorphicOn F_unip {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
      (Odd k → AnalyticOnNhd ℂ F_unip {s : ℂ | (1 : ℝ) / 2 < s.re}) ∧
      (Even k →
        meromorphicOrderAt F_unip 1 = (-1 : ℤ) ∧
        ∃ R_u : ℝ, R_u < 0 ∧
          Tendsto (fun s_B : ℂ => (s_B - 1) * F_unip s_B)
            (nhdsWithin 1 ({1}ᶜ)) (nhds (R_u : ℂ))) ∧
      MeromorphicOn F_hyp {s : ℂ | σ₀ < s.re} ∧
      meromorphicOrderAt (fun s_B => F_hyp s_B + F_unip s_B) 1 = -(k : ℤ) ∧
      (∃ L : ℝ, 0 < L ∧
        Tendsto (fun s_B : ℂ => (s_B - 1) ^ k * (F_hyp s_B + F_unip s_B))
          (nhdsWithin 1 ({1}ᶜ)) (nhds (-(L : ℂ))) ∧
        ∀ A : ℝ, 0 < A →
          (∀ s_B : ℂ, 1 < s_B.re →
            Summable (fun m : ℕ =>
              splitEllipticDominantDirichletCoeff (fun _ => A) k κ (m + 1) *
                (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
            F_ell_const A s_B = splitEllipticDominantSeries (fun _ => A) k κ s_B) ∧
          MeromorphicOn (F_ell_const A) {s : ℂ | -1 < s.re} ∧
          meromorphicOrderAt (F_ell_const A) 1 = -(k : ℤ) ∧
          Tendsto (fun s_B : ℂ => (s_B - 1) ^ k * F_ell_const A s_B)
            (nhdsWithin 1 ({1}ᶜ)) (nhds (L : ℂ)) ∧
          (k = 1 →
            AnalyticAt ℂ
              (fun s_B => F_ell_const A s_B + F_hyp s_B + F_unip s_B + F_id s_B) 1)) ∧
      (k = 2 →
        meromorphicOrderAt
          (fun s_B => F_ell_const 1 s_B + F_hyp s_B + F_unip s_B + F_id s_B) 1 = (-1 : ℤ) ∧
        ∃ R₂ : ℝ, R₂ < 0 ∧
          Tendsto
            (fun s_B : ℂ =>
              (s_B - 1) * (F_ell_const 1 s_B + F_hyp s_B + F_unip s_B + F_id s_B))
            (nhdsWithin 1 ({1}ᶜ)) (nhds (R₂ : ℂ))) ∧
      (3 ≤ k →
        ∃ R_const : ℝ → ℝ,
          R_const 1 < 0 ∧
          (∀ A : ℝ, 0 < A →
            R_const A < 0 ∧
            meromorphicOrderAt
              (fun s_B => F_ell_const A s_B + F_hyp s_B + F_unip s_B + F_id s_B) 1 =
              -((k - 2 : ℕ) : ℤ) ∧
            Tendsto
              (fun s_B : ℂ =>
                (s_B - 1) ^ (k - 2) *
                  (F_ell_const A s_B + F_hyp s_B + F_unip s_B + F_id s_B))
              (nhdsWithin 1 ({1}ᶜ)) (nhds (R_const A : ℂ))) ∧
          (∀ A : ℝ, 0 < A → A ≠ 1 → R_const A < R_const 1))) ∧
  (∀ (κ : ℕ), 2 ≤ κ → ∀ x : ℝ → ℝ, IsAdmissibleAngleSplit x →
    (∀ n : ℕ, 1 ≤ n →
      Summable (splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n)) ∧
    ∃ j : ℕ, 1 ≤ j ∧
      ∀ k : ℕ, 2 * j + 1 ≤ k →
        ∃ (F_ell_x F_hyp F_unip F_id : ℂ → ℂ) (σ₀ : ℝ),
          σ₀ < 1 ∧
          (∀ s_B : ℂ, 1 < s_B.re →
            Summable (fun m : ℕ =>
              splitEllipticDominantDirichletCoeff (fun y => Real.exp (x y)) k κ (m + 1) *
                (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
            F_ell_x s_B = splitEllipticDominantSeries (fun y => Real.exp (x y)) k κ s_B ∧
            F_hyp s_B = hyperbolicSeries k κ s_B ∧
            F_unip s_B = unipotentSeries k s_B ∧
            F_id s_B = identitySeries k κ s_B) ∧
          MeromorphicOn F_ell_x {s : ℂ | -1 < s.re} ∧
          MeromorphicOn F_hyp {s : ℂ | σ₀ < s.re} ∧
          MeromorphicOn F_unip {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
          AnalyticOnNhd ℂ F_id {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
          meromorphicOrderAt (fun s_B => F_ell_x s_B + F_hyp s_B + F_unip s_B + F_id s_B) 1 =
            -((k - 2 * j : ℕ) : ℤ) ∧
          ∃ R_x : ℝ, R_x ≠ 0 ∧
            Tendsto
              (fun s_B : ℂ =>
                (s_B - 1) ^ (k - 2 * j) *
                  (F_ell_x s_B + F_hyp s_B + F_unip s_B + F_id s_B))
              (nhdsWithin 1 ({1}ᶜ)) (nhds (R_x : ℂ))) ∧
  (∀ (k : ℕ), 3 ≤ k → ∀ x : ℝ → ℝ, IsAdmissibleAngleSplit x →
    ∃ κ₀ : ℕ, 2 ≤ κ₀ ∧
      ∀ κ : ℕ, κ₀ ≤ κ →
        ∃ (F_ell_x F_hyp F_unip F_id : ℂ → ℂ) (σ₀ : ℝ),
          σ₀ < 1 ∧
          (∀ s_B : ℂ, 1 < s_B.re →
            Summable (fun m : ℕ =>
              splitEllipticDominantDirichletCoeff (fun y => Real.exp (x y)) k κ (m + 1) *
                (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
            F_ell_x s_B = splitEllipticDominantSeries (fun y => Real.exp (x y)) k κ s_B ∧
            F_hyp s_B = hyperbolicSeries k κ s_B ∧
            F_unip s_B = unipotentSeries k s_B ∧
            F_id s_B = identitySeries k κ s_B) ∧
          MeromorphicOn F_ell_x {s : ℂ | -1 < s.re} ∧
          MeromorphicOn F_hyp {s : ℂ | σ₀ < s.re} ∧
          MeromorphicOn F_unip {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
          AnalyticOnNhd ℂ F_id {s : ℂ | (1 : ℝ) / 2 < s.re} ∧
          meromorphicOrderAt (fun s_B => F_ell_x s_B + F_hyp s_B + F_unip s_B + F_id s_B) 1 =
            -((k - 2 : ℕ) : ℤ) ∧
          ∃ R_x : ℝ, R_x < 0 ∧
            Tendsto
              (fun s_B : ℂ =>
                (s_B - 1) ^ (k - 2) *
                  (F_ell_x s_B + F_hyp s_B + F_unip s_B + F_id s_B))
              (nhdsWithin 1 ({1}ᶜ)) (nhds (R_x : ℂ)))

end

end TruthMines.Results.BeyondEndoscopySymPower
