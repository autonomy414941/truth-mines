import TruthMines.MertensChebyshevRhAndLehmerBarriers.MertensSqrtAndMultipleZeroBarriers
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Laguerre Real-Rooted Concavity Obstruction, Polynomial de Bruijn–Newman Backward-Heat PDE, Quantifier-Order Barrier, and `hardyZ` Mertens Blowup

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `Polynomial.Splits`,
`Polynomial.derivative`, `Complex.isAlgClosed`, `hardyZ`, and `mertensSum` — the exact algebraic
phase transitions of **finite-degree polynomial Lehmer-pair models** under the polynomial
de Bruijn–Newman heat operator `deBruijnNewmanPoly` (`∂_λ H_λ = -∂_t² H_λ`), alongside the purely
analytic `hardyZ` close-pair blowup criterion for Ingham's open `UnboundedMertensSqrtRatioConjecture`
(for the actual Riemann `ξ` heat flow, Csordas–Smith–Varga *Constr. Approx.* 10 (1994), Theorem 1 &
Corollary 1 derive conditional `Λ` lower bounds from a close zero pair together with the remaining
zeros, and Rodgers–Tao *Forum Math. Pi* 8 (2020), e6 prove `0 ≤ Λ` unconditionally):

1. **Universal Laguerre Identity, Concavity Inequality, and Nonreal-Root Criterion
   (`laguerre_discriminant_eq_of_splits`, `laguerre_inequality_of_splits`,
   `real_polynomial_splits_iff_all_complex_roots_real`,
   `laguerre_violation_forces_nonreal_complex_root`)**:
   - Every polynomial `P : Polynomial ℝ` that splits over `ℝ` (`P.Splits`) satisfies the exact
     multiset identity
     `(P'(t))² - P(t) P''(t) = (P(t))² * ∑_{r ∈ P.roots} 1 / (t - r)²` at every `t : ℝ` with
     `P.eval t ≠ 0`, and satisfies **Laguerre's inequality** `0 ≤ (P'(t))² - P(t) P''(t)` at
     **every** `t : ℝ`.
   - For `P ≠ 0`, `P.Splits ↔ ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0`. Consequently, if
     `(P'(t_*))² < P(t_*) P''(t_*)` at even a single real point `t_* : ℝ`, then `¬ P.Splits` and
     `P` possesses an explicit nonreal complex root `z ∈ ℂ` (`Polynomial.aeval z P = 0 ∧ z.im ≠ 0`).
2. **Exact de Bruijn–Newman Differential Heat Operator on `ℝ[X]`
   (`deBruijnNewmanPoly`, `deBruijnNewmanPoly_hasDerivAt_lam`,
   `quadratic_lehmer_pair_splits_iff`)**:
   - Defines `deBruijnNewmanPoly λ P := ∑_{k=0}^{deg P} (λ^k / k!) (-∂_X²)^k P` and proves the
     exact backward-heat PDE `d/dλ [(deBruijnNewmanPoly λ P)(t)] = - (deBruijnNewmanPoly λ P)''(t)`
     for all `P : Polynomial ℝ` and `λ, t ∈ ℝ`.
   - For an isolated close pair `q₀(X) = (X - t_mid)² - Δ²` (`Δ > 0`),
     `(deBruijnNewmanPoly λ q₀).Splits ↔ -Δ² / 2 ≤ λ`.
3. **Neighboring-Zero Stabilization Barrier vs. Quartic Lehmer-Pair Breakdown Phase Transition
   (`quartic_lehmer_pair_stabilized_at_isolated_threshold`,
   `quartic_lehmer_pair_breaks_at_neg_sq`)**:
   - **Fourth-Derivative Neighbor Stabilization Barrier**: Adding even one symmetric outer zero
     pair `(X - t_mid)² - R²` with `8 * Δ² ≤ R²` stabilizes the inner pair **strictly past** its
     isolated breakdown threshold `λ = -Δ² / 2`: at `λ = -Δ² / 2`, `deBruijnNewmanPoly (-Δ² / 2) P₄`
     still splits completely into four real linear factors over `ℝ`! Naive quadratic Taylor
     truncation around a close pair is therefore mathematically invalid without controlling outer
     background curvature.
   - **Explicit Quartic Lehmer Breakdown**: Whenever `11 * Δ² < R²` (`Δ > 0`), at `λ = -Δ² < 0`,
     `deBruijnNewmanPoly (-Δ²) P₄` strictly violates Laguerre's inequality at `t_mid` and
     possesses nonreal complex roots (`z.im ≠ 0`).
4. **Fixed-Background Polynomial Breakdown vs. Moving-Background Quantifier-Order Barrier,
   Zero-Data-Derived Polynomial Thresholds, and `hardyZ` Mertens-Ratio Blowup
   (`arbitrary_background_lehmer_pair_breaks_real_splitting`,
   `moving_background_quartic_coalesces_real_at_two_thirds`,
   `quartic_lehmer_sequence_nonneg_poly_threshold`,
   `fixed_background_lehmer_sequence_nonneg_poly_threshold`,
   `hardyZ_lehmer_sequence_unbounded_mertens`)**:
   - **Fixed-background polynomial breakdown**: For any **fixed** background polynomial
     `Q : Polynomial ℝ` with `Q.eval t_mid ≠ 0` and any `κ > 1 / 2`, there exists `Δ₀ > 0`
     (depending on `Q`, `t_mid`, and `κ`) such that for every `0 < Δ < Δ₀`,
     `deBruijnNewmanPoly (-κ * Δ²) (((X - C t_mid)² - C (Δ²)) * Q)` violates Laguerre's inequality
     and possesses a nonreal complex root.
   - **Moving-background quantifier-order barrier**: The `(∀ Q, ∀ κ > 1 / 2, ∃ Δ₀)` quantifier
     order cannot be reversed to an unconstrained moving background `Q_Δ`: for
     `Q_Δ = (X - C t_mid)² - C (9 * Δ²)` (`R = 3 * Δ`) and `κ = 2 / 3 > 1 / 2`,
     `deBruijnNewmanPoly (-(2 / 3) * Δ²) (((X - C t_mid)² - C (Δ²)) * Q_Δ) = ((X - C t_mid)² - C (Δ²))²`
     splits completely into real linear factors for **every** `Δ : ℝ`, however small.
   - **Zero-data-derived polynomial heat-flow thresholds (`0 ≤ Λ`)**: When moving quartic zero
     configurations maintain scale-invariant outer separation `11 * (Δ k)² < (R k)²` with
     `0 < Δ k` and `Δ k → 0` (or when `Q` is fixed with `Q.eval t_mid ≠ 0`), breakdown of
     `deBruijnNewmanPoly` at negative parameters tending to `0` is **derived directly from the zero
     data** (with no auxiliary `hfail` assumption), forcing `0 ≤ Λ` for any uniform polynomial
     splitting threshold `Λ`.
   - **Analytic `hardyZ` Mertens-ratio blowup**: Independently of any heat-flow hypothesis, any
     sequence of `hardyZ` zero pairs `γ₁ k < γ₂ k` whose normalized second-derivative gaps
     `√(1 / 4 + (γ₁ k)²) * M₂ k * (γ₂ k - γ₁ k)` tend to `0` unconditionally forces
     `sup_{n ≥ 1} |M(n)| / √n = +∞` (`UnboundedMertensSqrtRatioConjecture`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MertensChebyshevRhAndLehmerBarriers

open scoped Real Topology
open Complex Finset Filter Polynomial

/-! ## Section 1: Universal Laguerre identity, concavity inequality, and nonreal-root criterion -/

private theorem hasDerivAt_list_sum_inv_sub (t₀ : ℝ) :
    ∀ (l : List ℝ), (∀ r ∈ l, t₀ - r ≠ 0) →
      HasDerivAt (fun t : ℝ => (l.map fun r => 1 / (t - r)).sum)
        (-(l.map fun r => 1 / (t₀ - r) ^ 2).sum) t₀
  | [], _ => by
      simpa using hasDerivAt_const t₀ (0 : ℝ)
  | r :: tl, hl => by
      have hr : t₀ - r ≠ 0 := hl r (by simp)
      have htl : ∀ s ∈ tl, t₀ - s ≠ 0 := fun s hs => hl s (by simp [hs])
      have hhead : HasDerivAt (fun t : ℝ => 1 / (t - r)) (-(1 / (t₀ - r) ^ 2)) t₀ := by
        have h1 : HasDerivAt (fun t : ℝ => (t - r)⁻¹) (-(1 : ℝ) / (t₀ - r) ^ 2) t₀ :=
          ((hasDerivAt_id t₀).sub_const r).inv hr
        convert h1 using 1
        · ext t; exact one_div (t - r)
        · ring
      have htail := hasDerivAt_list_sum_inv_sub t₀ tl htl
      have hsum := hhead.add htail
      convert hsum using 1
      · ext t; simp
      · simp; ring

private theorem hasDerivAt_multiset_sum_inv_sub (m : Multiset ℝ) (t₀ : ℝ)
    (hm : ∀ r ∈ m, t₀ - r ≠ 0) :
    HasDerivAt (fun t : ℝ => (m.map fun r => 1 / (t - r)).sum)
      (-(m.map fun r => 1 / (t₀ - r) ^ 2).sum) t₀ := by
  refine Quotient.inductionOn m (fun l hl => ?_) hm
  simpa using hasDerivAt_list_sum_inv_sub t₀ l (by simpa using hl)

private theorem multiset_sum_inv_sq_nonneg (m : Multiset ℝ) (t₀ : ℝ) :
    0 ≤ (m.map fun r => 1 / (t₀ - r) ^ 2).sum := by
  refine Multiset.sum_nonneg ?_
  intro y hy
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
  positivity

/-- **Exact Laguerre Identity for Real-Split Polynomials**:
For every polynomial `P : Polynomial ℝ` that splits over `ℝ` (`P.Splits`) and every `t₀ : ℝ` with
`P.eval t₀ ≠ 0`,
`(P'(t₀))² - P(t₀) P''(t₀) = (P(t₀))² * ∑_{r ∈ P.roots} 1 / (t₀ - r)²`. -/
theorem laguerre_discriminant_eq_of_splits {P : Polynomial ℝ} (hP : P.Splits)
    {t₀ : ℝ} (ht₀ : P.eval t₀ ≠ 0) :
    (P.derivative.eval t₀) ^ 2 - P.eval t₀ * P.derivative.derivative.eval t₀ =
      (P.eval t₀) ^ 2 * (P.roots.map fun r => 1 / (t₀ - r) ^ 2).sum := by
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, eval_zero] at ht₀; exact ht₀ rfl
  have hroots_ne : ∀ r ∈ P.roots, t₀ - r ≠ 0 := by
    intro r hr heq
    have htr : t₀ = r := sub_eq_zero.mp heq
    have hroot : P.eval r = 0 := (mem_roots hP0).mp hr
    exact ht₀ (htr ▸ hroot)
  have hderiv_lhs :
      HasDerivAt (fun t : ℝ => P.derivative.eval t / P.eval t)
        ((P.derivative.derivative.eval t₀ * P.eval t₀ -
          P.derivative.eval t₀ * P.derivative.eval t₀) / (P.eval t₀) ^ 2) t₀ :=
    (P.derivative.hasDerivAt t₀).div (P.hasDerivAt t₀) ht₀
  have hderiv_rhs :
      HasDerivAt (fun t : ℝ => (P.roots.map fun r => 1 / (t - r)).sum)
        (-(P.roots.map fun r => 1 / (t₀ - r) ^ 2).sum) t₀ :=
    hasDerivAt_multiset_sum_inv_sub P.roots t₀ hroots_ne
  have hopen : IsOpen {t : ℝ | P.eval t ≠ 0} :=
    isOpen_compl_singleton.preimage P.continuous
  have hev :
      (fun t : ℝ => P.derivative.eval t / P.eval t) =ᶠ[𝓝 t₀]
        (fun t : ℝ => (P.roots.map fun r => 1 / (t - r)).sum) := by
    filter_upwards [hopen.mem_nhds ht₀] with t ht
    exact hP.eval_derivative_div_eval_of_ne_zero ht
  have heq := (hderiv_rhs.congr_of_eventuallyEq hev).unique hderiv_lhs
  have hsq_ne : (P.eval t₀) ^ 2 ≠ 0 := pow_ne_zero 2 ht₀
  have hmul :
      P.derivative.derivative.eval t₀ * P.eval t₀ -
        P.derivative.eval t₀ * P.derivative.eval t₀ =
        -(P.roots.map fun r => 1 / (t₀ - r) ^ 2).sum * (P.eval t₀) ^ 2 :=
    (div_eq_iff hsq_ne).mp heq.symm
  linarith [hmul]

/-- **Universal Laguerre Concavity Inequality for Real-Split Polynomials**:
If `P : Polynomial ℝ` splits over `ℝ` (`P.Splits`), then at **every** `t : ℝ` (including roots of `P`),
`0 ≤ (P.derivative.eval t) ^ 2 - P.eval t * P.derivative.derivative.eval t`. -/
theorem laguerre_inequality_of_splits {P : Polynomial ℝ} (hP : P.Splits) (t : ℝ) :
    0 ≤ (P.derivative.eval t) ^ 2 - P.eval t * P.derivative.derivative.eval t := by
  by_cases ht : P.eval t = 0
  · rw [ht, zero_mul, sub_zero]
    exact sq_nonneg _
  · rw [laguerre_discriminant_eq_of_splits hP ht]
    exact mul_nonneg (sq_nonneg _) (multiset_sum_inv_sq_nonneg P.roots t)

/-- **Characterization of Real Polynomial Splitting by Complex Roots**:
A nonzero real polynomial `P : Polynomial ℝ` splits into linear factors over `ℝ` (`P.Splits`)
if and only if every complex root `z ∈ ℂ` of `P` is real (`z.im = 0`). -/
theorem real_polynomial_splits_iff_all_complex_roots_real
    {P : Polynomial ℝ} (hP0 : P ≠ 0) :
    P.Splits ↔ ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0 := by
  constructor
  · intro hP z hz
    have hisRoot : (P.map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [IsRoot.def, eval_map, ← aeval_def]
      exact hz
    obtain ⟨r, hr⟩ := hP.mem_range_of_isRoot hP0 hisRoot
    rw [← hr]
    exact Complex.ofReal_im r
  · intro hall
    have hsplits_c : (P.map (algebraMap ℝ ℂ)).Splits :=
      IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))
    refine Splits.of_splits_map (algebraMap ℝ ℂ) hsplits_c fun z hz => ?_
    have hmap_ne0 : P.map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero hP0
    have heval0 : (P.map (algebraMap ℝ ℂ)).eval z = 0 :=
      (mem_roots hmap_ne0).mp hz
    have haeval0 : Polynomial.aeval z P = 0 := by
      rw [aeval_def, ← eval_map]
      exact heval0
    have him0 : z.im = 0 := hall z haeval0
    refine ⟨z.re, ?_⟩
    apply Complex.ext
    · simp
    · simp [him0]

/-- **Laguerre Violation Forces Failure of Real Splitting and Existence of a Nonreal Complex Root**:
If `P : Polynomial ℝ` satisfies `(P'(t₀))² < P(t₀) P''(t₀)` at any single real point `t₀ : ℝ`,
then `¬ P.Splits` and there exists `z ∈ ℂ` with `Polynomial.aeval z P = 0` and `z.im ≠ 0`. -/
theorem laguerre_violation_forces_nonreal_complex_root
    {P : Polynomial ℝ} {t₀ : ℝ}
    (hviol : (P.derivative.eval t₀) ^ 2 < P.eval t₀ * P.derivative.derivative.eval t₀) :
    ¬ P.Splits ∧ ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z.im ≠ 0 := by
  have hnot_splits : ¬ P.Splits := by
    intro hP
    have hge := laguerre_inequality_of_splits hP t₀
    linarith
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hviol
    simp at hviol
  refine ⟨hnot_splits, ?_⟩
  by_contra hno
  have hall : ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0 := fun z hz =>
    Classical.byContradiction fun him => hno ⟨z, hz, him⟩
  exact hnot_splits ((real_polynomial_splits_iff_all_complex_roots_real hP0).mpr hall)

/-! ## Section 2: Exact de Bruijn–Newman differential heat operator on `ℝ[X]` -/

/-- Iterated negative spatial Laplacian `(-∂_X²)^k` on `Polynomial ℝ`. -/
noncomputable def iterNegSecondDeriv : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, P => P
  | k + 1, P => -(iterNegSecondDeriv k P).derivative.derivative

@[simp]
theorem iterNegSecondDeriv_zero (P : Polynomial ℝ) :
    iterNegSecondDeriv 0 P = P := rfl

@[simp]
theorem iterNegSecondDeriv_succ (k : ℕ) (P : Polynomial ℝ) :
    iterNegSecondDeriv (k + 1) P = -(iterNegSecondDeriv k P).derivative.derivative := rfl

theorem iterNegSecondDeriv_add (k : ℕ) (P Q : Polynomial ℝ) :
    iterNegSecondDeriv k (P + Q) = iterNegSecondDeriv k P + iterNegSecondDeriv k Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterNegSecondDeriv_succ, ih, derivative_add]
      abel

theorem iterNegSecondDeriv_sub (k : ℕ) (P Q : Polynomial ℝ) :
    iterNegSecondDeriv k (P - Q) = iterNegSecondDeriv k P - iterNegSecondDeriv k Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterNegSecondDeriv_succ, ih, derivative_sub]
      abel

theorem iterNegSecondDeriv_C_mul (k : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    iterNegSecondDeriv k (C c * P) = C c * iterNegSecondDeriv k P := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [iterNegSecondDeriv_succ, ih, derivative_C_mul]
      ring

private theorem iterNegSecondDeriv_natDegree_or_zero :
    ∀ (k : ℕ) (P : Polynomial ℝ),
      (iterNegSecondDeriv k P).natDegree + 2 * k ≤ P.natDegree ∨ iterNegSecondDeriv k P = 0
  | 0, P => Or.inl (by simp)
  | k + 1, P => by
      rcases iterNegSecondDeriv_natDegree_or_zero k P with hdeg | hzero
      · set Q := iterNegSecondDeriv k P
        by_cases hQ1 : Q.natDegree ≤ 1
        · right
          have hd1 : Q.derivative.natDegree = 0 := by
            have hle := natDegree_derivative_le Q
            omega
          have hd2 : Q.derivative.derivative = 0 := derivative_of_natDegree_zero hd1
          simp [iterNegSecondDeriv, Q, hd2]
        · left
          have hQ_deg : Q.natDegree + 2 * k ≤ P.natDegree := hdeg
          have hle1 : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_derivative_le Q
          have hle2 : Q.derivative.derivative.natDegree ≤ Q.derivative.natDegree - 1 :=
            natDegree_derivative_le Q.derivative
          rw [iterNegSecondDeriv_succ, natDegree_neg]
          change Q.derivative.derivative.natDegree + 2 * (k + 1) ≤ P.natDegree
          omega
      · right
        simp [iterNegSecondDeriv, hzero]

/-- `iterNegSecondDeriv k P` vanishes whenever `P.natDegree < 2 * k`. -/
theorem iterNegSecondDeriv_eq_zero_of_lt (P : Polynomial ℝ) {k : ℕ}
    (hk : P.natDegree < 2 * k) :
    iterNegSecondDeriv k P = 0 := by
  rcases iterNegSecondDeriv_natDegree_or_zero k P with hdeg | hzero
  · omega
  · exact hzero

/-- **Exact de Bruijn–Newman Polynomial Heat Operator**:
`deBruijnNewmanPoly λ P = ∑_{k=0}^{deg P} (λ^k / k!) (-∂_X²)^k P`. -/
noncomputable def deBruijnNewmanPoly (lam : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P

/-- Re-indexing `deBruijnNewmanPoly` up to any degree bound `M ≥ P.natDegree` leaves it unchanged. -/
theorem deBruijnNewmanPoly_eq_sum_range (lam : ℝ) (P : Polynomial ℝ) {M : ℕ}
    (hM : P.natDegree ≤ M) :
    deBruijnNewmanPoly lam P =
      ∑ k ∈ Finset.range (M + 1),
        C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P := by
  unfold deBruijnNewmanPoly
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1)) ?_
  intro k _ hk_not
  have hk_gt : P.natDegree < k := by
    rw [Finset.mem_range, not_lt] at hk_not
    omega
  rw [iterNegSecondDeriv_eq_zero_of_lt P (by omega), mul_zero]

@[simp]
theorem deBruijnNewmanPoly_zero (P : Polynomial ℝ) :
    deBruijnNewmanPoly 0 P = P := by
  unfold deBruijnNewmanPoly
  rw [Finset.sum_range_succ']
  have htail :
      ∑ k ∈ Finset.range P.natDegree,
        C ((0 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * iterNegSecondDeriv (k + 1) P = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [htail, zero_add]
  simp

/-- Second spatial derivative of `deBruijnNewmanPoly lam P`. -/
theorem derivative_derivative_deBruijnNewmanPoly (lam : ℝ) (P : Polynomial ℝ) :
    (deBruijnNewmanPoly lam P).derivative.derivative =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        C (lam ^ k / (Nat.factorial k : ℝ)) * (iterNegSecondDeriv k P).derivative.derivative := by
  unfold deBruijnNewmanPoly
  simp

/-- **Exact de Bruijn–Newman Backward-Heat PDE**:
For every polynomial `P : Polynomial ℝ` and every `(lam, t) ∈ ℝ × ℝ`,
`d/dλ [(deBruijnNewmanPoly lam P).eval t] = - (deBruijnNewmanPoly lam P).derivative.derivative.eval t`. -/
theorem deBruijnNewmanPoly_hasDerivAt_lam (P : Polynomial ℝ) (lam t : ℝ) :
    HasDerivAt (fun s : ℝ => (deBruijnNewmanPoly s P).eval t)
      (-(deBruijnNewmanPoly lam P).derivative.derivative.eval t) lam := by
  let term : ℕ → ℝ → ℝ := fun k s =>
    (s ^ k / (Nat.factorial k : ℝ)) * (iterNegSecondDeriv k P).eval t
  let term' : ℕ → ℝ := fun k =>
    if k = 0 then 0
    else (lam ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) * (iterNegSecondDeriv k P).eval t
  have hfun : (fun s : ℝ => (deBruijnNewmanPoly s P).eval t) =
      fun s : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1), term k s := by
    ext s
    unfold deBruijnNewmanPoly
    simp [term, eval_finsetSum]
  have hterm_deriv : ∀ k ∈ Finset.range (P.natDegree + 1),
      HasDerivAt (term k) (term' k) lam := by
    intro k _
    rcases k with _ | m
    · change HasDerivAt (fun _ : ℝ => ((1 : ℝ) / (Nat.factorial 0 : ℝ)) *
        (iterNegSecondDeriv 0 P).eval t) 0 lam
      exact hasDerivAt_const lam _
    · have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * lam ^ m) lam := by
        simpa using (hasDerivAt_pow (m + 1) lam)
      have hdiv : HasDerivAt (term (m + 1))
          ((((m + 1 : ℕ) : ℝ) * lam ^ m / (Nat.factorial (m + 1) : ℝ)) *
            (iterNegSecondDeriv (m + 1) P).eval t) lam :=
        (hpow.div_const (Nat.factorial (m + 1) : ℝ)).mul_const
          ((iterNegSecondDeriv (m + 1) P).eval t)
      refine hdiv.congr_deriv ?_
      change (((m + 1 : ℕ) : ℝ) * lam ^ m / (Nat.factorial (m + 1) : ℝ)) *
          (iterNegSecondDeriv (m + 1) P).eval t =
        (lam ^ m / (Nat.factorial m : ℝ)) * (iterNegSecondDeriv (m + 1) P).eval t
      have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_ne, hm1_ne]
  have hsum_deriv :
      HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1), term k s)
        (∑ k ∈ Finset.range (P.natDegree + 1), term' k) lam := by
    have h1 := HasDerivAt.sum hterm_deriv
    have hfn :
        (∑ i ∈ Finset.range (P.natDegree + 1), term i) =
          (fun s : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1), term k s) := by
      ext s; simp
    rw [← hfn]
    exact h1
  rw [hfun]
  refine hsum_deriv.congr_deriv ?_
  rw [Finset.sum_range_succ']
  change (∑ k ∈ Finset.range P.natDegree,
      (lam ^ k / (Nat.factorial k : ℝ)) * (iterNegSecondDeriv (k + 1) P).eval t) + 0 =
    -(deBruijnNewmanPoly lam P).derivative.derivative.eval t
  rw [add_zero]
  rw [derivative_derivative_deBruijnNewmanPoly, eval_finsetSum, Finset.sum_range_succ]
  have htop_zero : (iterNegSecondDeriv P.natDegree P).derivative.derivative = 0 := by
    have h1 : iterNegSecondDeriv (P.natDegree + 1) P = 0 :=
      iterNegSecondDeriv_eq_zero_of_lt P (by omega)
    rw [iterNegSecondDeriv_succ, neg_eq_zero] at h1
    exact h1
  rw [htop_zero]
  simp only [eval_zero, mul_zero, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Isolated quadratic close pair `(X - C t_mid) ^ 2 - C (Δ ^ 2)`. -/
noncomputable def quadraticLehmerPair (t_mid Δ : ℝ) : Polynomial ℝ :=
  (X - C t_mid) ^ 2 - C (Δ ^ 2)

/-- Closed-form evolution of `quadraticLehmerPair t_mid Δ` under `deBruijnNewmanPoly lam`. -/
theorem deBruijnNewmanPoly_quadraticLehmerPair (lam t_mid Δ : ℝ) :
    deBruijnNewmanPoly lam (quadraticLehmerPair t_mid Δ) =
      (X - C t_mid) ^ 2 - C (Δ ^ 2 + 2 * lam) := by
  have hdeg : (quadraticLehmerPair t_mid Δ).natDegree ≤ 2 := by
    unfold quadraticLehmerPair
    have h1 : ((X - C t_mid) ^ 2).natDegree ≤ 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    exact le_trans (natDegree_sub_le _ _) (max_le h1 (by simp))
  rw [deBruijnNewmanPoly_eq_sum_range lam _ hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hd1 : (quadraticLehmerPair t_mid Δ).derivative = C 2 * (X - C t_mid) := by
    apply Polynomial.funext
    intro x
    unfold quadraticLehmerPair
    simp [derivative_sub, derivative_pow]
  have hd2 : (quadraticLehmerPair t_mid Δ).derivative.derivative = C 2 := by
    rw [hd1]
    apply Polynomial.funext
    intro x
    simp
  have h1eq : iterNegSecondDeriv 1 (quadraticLehmerPair t_mid Δ) = -C 2 := by
    rw [iterNegSecondDeriv_succ, iterNegSecondDeriv_zero, hd2]
  have h2zero : iterNegSecondDeriv 2 (quadraticLehmerPair t_mid Δ) = 0 := by
    rw [iterNegSecondDeriv_succ, h1eq]
    simp
  rw [iterNegSecondDeriv_zero, h1eq, h2zero]
  apply Polynomial.funext
  intro x
  unfold quadraticLehmerPair
  simp
  ring

/-- **Exact Quadratic Lehmer-Pair Real-Splitting Threshold**:
For any `t_mid : ℝ` and `Δ : ℝ`, `deBruijnNewmanPoly lam ((X - C t_mid)² - C (Δ²))` splits into
real linear factors over `ℝ` **if and only if** `-Δ² / 2 ≤ lam`. In particular, for every
`lam < -Δ² / 2 < 0`, it fails to split over `ℝ` and has complex conjugate roots
`t_mid ± i √(-2 * lam - Δ²)`. -/
theorem quadratic_lehmer_pair_splits_iff (lam t_mid Δ : ℝ) :
    (deBruijnNewmanPoly lam (quadraticLehmerPair t_mid Δ)).Splits ↔ -Δ ^ 2 / 2 ≤ lam := by
  rw [deBruijnNewmanPoly_quadraticLehmerPair]
  constructor
  · intro hsplits
    have hlag := laguerre_inequality_of_splits hsplits t_mid
    let Q := (X - C t_mid) ^ 2 - C (Δ ^ 2 + 2 * lam)
    have hQ0 : Q.eval t_mid = -(Δ ^ 2 + 2 * lam) := by simp [Q]
    have hQd1 : Q.derivative = C 2 * (X - C t_mid) := by
      apply Polynomial.funext; intro x; simp [Q, derivative_sub, derivative_pow]
    have hQd2 : Q.derivative.derivative = C 2 := by
      rw [hQd1]; apply Polynomial.funext; intro x; simp
    have he1 : Q.derivative.eval t_mid = 0 := by rw [hQd1]; simp
    have he2 : Q.derivative.derivative.eval t_mid = 2 := by rw [hQd2]; simp
    change 0 ≤ (Q.derivative.eval t_mid) ^ 2 - Q.eval t_mid * Q.derivative.derivative.eval t_mid at hlag
    rw [he1, hQ0, he2] at hlag
    linarith
  · intro hle
    have hnn : 0 ≤ Δ ^ 2 + 2 * lam := by linarith
    let r : ℝ := Real.sqrt (Δ ^ 2 + 2 * lam)
    have hr_sq : r ^ 2 = Δ ^ 2 + 2 * lam := Real.sq_sqrt hnn
    have hfac :
        (X - C t_mid) ^ 2 - C (Δ ^ 2 + 2 * lam) =
          (X - C (t_mid - r)) * (X - C (t_mid + r)) := by
      apply Polynomial.funext
      intro x
      rw [← hr_sq]
      simp
      ring
    rw [hfac]
    exact (Splits.X_sub_C (t_mid - r)).mul (Splits.X_sub_C (t_mid + r))

/-! ## Section 3: Neighboring-zero stabilization barrier vs. quartic Lehmer-pair breakdown -/

/-- `deBruijnNewmanPoly` truncated to `K` terms whenever `P.natDegree < 2 * K`. -/
theorem deBruijnNewmanPoly_eq_sum_half (lam : ℝ) (P : Polynomial ℝ) {K : ℕ}
    (hK : P.natDegree < 2 * K) :
    deBruijnNewmanPoly lam P =
      ∑ k ∈ Finset.range K,
        C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P := by
  let M := max (P.natDegree + 1) K
  have h1 :
      deBruijnNewmanPoly lam P =
        ∑ k ∈ Finset.range M,
          C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P := by
    unfold deBruijnNewmanPoly
    refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) ?_
    intro k _ hk_not
    rw [Finset.mem_range, not_lt] at hk_not
    rw [iterNegSecondDeriv_eq_zero_of_lt P (by omega), mul_zero]
  have h2 :
      (∑ k ∈ Finset.range K,
        C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P) =
        ∑ k ∈ Finset.range M,
          C (lam ^ k / (Nat.factorial k : ℝ)) * iterNegSecondDeriv k P := by
    refine Finset.sum_subset (Finset.range_mono (Nat.le_max_right _ _)) ?_
    intro k _ hk_not
    rw [Finset.mem_range, not_lt] at hk_not
    rw [iterNegSecondDeriv_eq_zero_of_lt P (by omega), mul_zero]
  exact h1.trans h2.symm

/-- Symmetric quartic configuration of an inner close pair `t_mid ± Δ` flanked by an outer pair
`t_mid ± R`: `((X - C t_mid)² - C (Δ²)) * ((X - C t_mid)² - C (R²))`. -/
noncomputable def quarticLehmerPair (t_mid Δ R : ℝ) : Polynomial ℝ :=
  ((X - C t_mid) ^ 2 - C (Δ ^ 2)) * ((X - C t_mid) ^ 2 - C (R ^ 2))

/-- Exact closed-form de Bruijn–Newman heat evolution of `quarticLehmerPair t_mid Δ R`. -/
theorem deBruijnNewmanPoly_quarticLehmerPair (lam t_mid Δ R : ℝ) :
    deBruijnNewmanPoly lam (quarticLehmerPair t_mid Δ R) =
      (X - C t_mid) ^ 4 -
        C (Δ ^ 2 + R ^ 2 + 12 * lam) * (X - C t_mid) ^ 2 +
        C (Δ ^ 2 * R ^ 2 + 2 * (Δ ^ 2 + R ^ 2) * lam + 12 * lam ^ 2) := by
  have hdeg1 : ((X - C t_mid) ^ 2 - C (Δ ^ 2)).natDegree ≤ 2 := by
    have h1 : ((X - C t_mid) ^ 2).natDegree ≤ 2 := by rw [natDegree_pow, natDegree_X_sub_C]
    exact le_trans (natDegree_sub_le _ _) (max_le h1 (by simp))
  have hdeg2 : ((X - C t_mid) ^ 2 - C (R ^ 2)).natDegree ≤ 2 := by
    have h1 : ((X - C t_mid) ^ 2).natDegree ≤ 2 := by rw [natDegree_pow, natDegree_X_sub_C]
    exact le_trans (natDegree_sub_le _ _) (max_le h1 (by simp))
  have hdeg : (quarticLehmerPair t_mid Δ R).natDegree < 2 * 3 := by
    unfold quarticLehmerPair
    have hle := le_trans (natDegree_mul_le (p := (X - C t_mid) ^ 2 - C (Δ ^ 2))
      (q := (X - C t_mid) ^ 2 - C (R ^ 2))) (Nat.add_le_add hdeg1 hdeg2)
    omega
  rw [deBruijnNewmanPoly_eq_sum_half lam _ hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hexp :
      quarticLehmerPair t_mid Δ R =
        (X - C t_mid) ^ 4 - C (Δ ^ 2 + R ^ 2) * (X - C t_mid) ^ 2 + C (Δ ^ 2 * R ^ 2) := by
    apply Polynomial.funext; intro x; unfold quarticLehmerPair; simp; ring
  have hd1 :
      (quarticLehmerPair t_mid Δ R).derivative =
        C 4 * (X - C t_mid) ^ 3 - C (2 * (Δ ^ 2 + R ^ 2)) * (X - C t_mid) := by
    rw [hexp]
    apply Polynomial.funext; intro x
    simp [derivative_add, derivative_sub, derivative_pow]
    ring
  have hd2 :
      (quarticLehmerPair t_mid Δ R).derivative.derivative =
        C 12 * (X - C t_mid) ^ 2 - C (2 * (Δ ^ 2 + R ^ 2)) := by
    rw [hd1]
    apply Polynomial.funext; intro x
    simp [derivative_sub, derivative_pow]
    ring
  have hd3 :
      (quarticLehmerPair t_mid Δ R).derivative.derivative.derivative =
        C 24 * (X - C t_mid) := by
    rw [hd2]
    apply Polynomial.funext; intro x
    simp [derivative_sub, derivative_pow]
    ring
  have hd4 :
      (quarticLehmerPair t_mid Δ R).derivative.derivative.derivative.derivative = C 24 := by
    rw [hd3]
    apply Polynomial.funext; intro x
    simp
  have hiter1 :
      iterNegSecondDeriv 1 (quarticLehmerPair t_mid Δ R) =
        -(C 12 * (X - C t_mid) ^ 2 - C (2 * (Δ ^ 2 + R ^ 2))) := by
    simp [iterNegSecondDeriv, hd2]
  have hiter2 :
      iterNegSecondDeriv 2 (quarticLehmerPair t_mid Δ R) = C 24 := by
    rw [iterNegSecondDeriv_succ, iterNegSecondDeriv_succ, iterNegSecondDeriv_zero]
    simp [derivative_neg, hd4]
  rw [iterNegSecondDeriv_zero, hiter1, hiter2, hexp]
  apply Polynomial.funext; intro x
  simp [Nat.factorial]
  ring

/-- **Fourth-Derivative Neighbor Stabilization Barrier**:
For an isolated quadratic pair `(X - t_mid)² - Δ²` (`Δ > 0`), real-root breakdown occurs at
`lam = -Δ² / 2` (and every `lam < -Δ² / 2` has nonreal roots). However, when flanked by even a
single symmetric outer zero pair `(X - t_mid)² - R²` with `8 * Δ² ≤ R²` and `0 < Δ`, the quartic
`deBruijnNewmanPoly (-Δ² / 2) (quarticLehmerPair t_mid Δ R)` **still splits completely into four
distinct real linear factors over `ℝ`**! Thus quadratic local Taylor truncation around a close pair
cannot detect backward-heat root collision without controlling fourth-derivative repulsion from
neighboring zeros. -/
theorem quartic_lehmer_pair_stabilized_at_isolated_threshold
    {t_mid Δ R : ℝ} (hΔ : 0 < Δ) (hsep : 8 * Δ ^ 2 ≤ R ^ 2) :
    (deBruijnNewmanPoly (-Δ ^ 2 / 2) (quarticLehmerPair t_mid Δ R)).Splits ∧
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      deBruijnNewmanPoly (-Δ ^ 2 / 2) (quarticLehmerPair t_mid Δ R) =
        (X - C (t_mid - r₁)) * (X - C (t_mid + r₁)) *
        (X - C (t_mid - r₂)) * (X - C (t_mid + r₂)) := by
  rw [deBruijnNewmanPoly_quarticLehmerPair]
  let B : ℝ := R ^ 2 - 5 * Δ ^ 2
  let D : ℝ := B ^ 2 - 8 * Δ ^ 4
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hΔ4_pos : 0 < Δ ^ 4 := by positivity
  have hB_ge : 3 * Δ ^ 2 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hD_pos : 0 < D := by
    dsimp [D]
    have hB2_ge : (3 * Δ ^ 2) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB_ge 2
    linarith
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrtD_sq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsqrtD_lt_B : Real.sqrt D < B := by
    have hlt_sq : (Real.sqrt D) ^ 2 < B ^ 2 := by
      rw [hsqrtD_sq]; dsimp [D]; linarith
    nlinarith [hsqrtD_pos, hB_pos]
  let u₁ : ℝ := (B - Real.sqrt D) / 2
  let u₂ : ℝ := (B + Real.sqrt D) / 2
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith
  have hu₁_lt_u₂ : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
  have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hu₁_lt_u₂
  let r₁ : ℝ := Real.sqrt u₁
  let r₂ : ℝ := Real.sqrt u₂
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hu₁_pos
  have hr₁_lt_r₂ : r₁ < r₂ := Real.sqrt_lt_sqrt hu₁_pos.le hu₁_lt_u₂
  have hr₁_sq : r₁ ^ 2 = u₁ := Real.sq_sqrt hu₁_pos.le
  have hr₂_sq : r₂ ^ 2 = u₂ := Real.sq_sqrt hu₂_pos.le
  have hu_sum : u₁ + u₂ = B := by dsimp [u₁, u₂]; ring
  have hu_prod : u₁ * u₂ = 2 * Δ ^ 4 := by
    have h1 : u₁ * u₂ = (B ^ 2 - (Real.sqrt D) ^ 2) / 4 := by dsimp [u₁, u₂]; ring
    rw [h1, hsqrtD_sq]
    dsimp [D]
    ring
  have hfac :
      (X - C t_mid) ^ 4 -
        C (Δ ^ 2 + R ^ 2 + 12 * (-Δ ^ 2 / 2)) * (X - C t_mid) ^ 2 +
        C (Δ ^ 2 * R ^ 2 + 2 * (Δ ^ 2 + R ^ 2) * (-Δ ^ 2 / 2) + 12 * (-Δ ^ 2 / 2) ^ 2) =
        (X - C (t_mid - r₁)) * (X - C (t_mid + r₁)) *
        (X - C (t_mid - r₂)) * (X - C (t_mid + r₂)) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    have hprod_eval :
        (x - (t_mid - r₁)) * (x - (t_mid + r₁)) *
          (x - (t_mid - r₂)) * (x - (t_mid + r₂)) =
          (x - t_mid) ^ 4 - (r₁ ^ 2 + r₂ ^ 2) * (x - t_mid) ^ 2 + r₁ ^ 2 * r₂ ^ 2 := by
      ring
    rw [hprod_eval, hr₁_sq, hr₂_sq, hu_sum, hu_prod]
    dsimp [B]
    ring
  refine ⟨?_, r₁, r₂, hr₁_pos, hr₁_lt_r₂, hfac⟩
  rw [hfac]
  exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
    (Splits.X_sub_C _)

/-- **Explicit Non-Asymptotic Quartic Lehmer-Pair Breakdown Theorem**:
Whenever the outer pair separation satisfies `11 * Δ² < R²` (`0 < Δ`), backward heat evolution at
`lam = -Δ² < 0` strictly violates Laguerre's inequality at `t_mid`, forcing
`¬ (deBruijnNewmanPoly (-Δ²) (quarticLehmerPair t_mid Δ R)).Splits` and producing a nonreal
complex root `z ∈ ℂ` (`z.im ≠ 0`). -/
theorem quartic_lehmer_pair_breaks_at_neg_sq
    {t_mid Δ R : ℝ} (hΔ : 0 < Δ) (hlehmer : 11 * Δ ^ 2 < R ^ 2) :
    ¬ (deBruijnNewmanPoly (-Δ ^ 2) (quarticLehmerPair t_mid Δ R)).Splits ∧
    ∃ z : ℂ,
      Polynomial.aeval z (deBruijnNewmanPoly (-Δ ^ 2) (quarticLehmerPair t_mid Δ R)) = 0 ∧
      z.im ≠ 0 := by
  let P_lam := deBruijnNewmanPoly (-Δ ^ 2) (quarticLehmerPair t_mid Δ R)
  have hform :
      P_lam =
        (X - C t_mid) ^ 4 -
          C (R ^ 2 - 11 * Δ ^ 2) * (X - C t_mid) ^ 2 +
          C (Δ ^ 2 * (10 * Δ ^ 2 - R ^ 2)) := by
    dsimp [P_lam]
    rw [deBruijnNewmanPoly_quarticLehmerPair]
    apply Polynomial.funext; intro x; simp; ring
  have hd1 :
      P_lam.derivative =
        C 4 * (X - C t_mid) ^ 3 - C (2 * (R ^ 2 - 11 * Δ ^ 2)) * (X - C t_mid) := by
    rw [hform]
    apply Polynomial.funext; intro x
    simp [derivative_add, derivative_sub, derivative_pow]
    ring
  have hd2 :
      P_lam.derivative.derivative =
        C 12 * (X - C t_mid) ^ 2 - C (2 * (R ^ 2 - 11 * Δ ^ 2)) := by
    rw [hd1]
    apply Polynomial.funext; intro x
    simp [derivative_sub, derivative_pow]
    ring
  have he0 : P_lam.eval t_mid = -(Δ ^ 2 * (R ^ 2 - 10 * Δ ^ 2)) := by
    rw [hform]; simp; ring
  have he1 : P_lam.derivative.eval t_mid = 0 := by
    rw [hd1]; simp
  have he2 : P_lam.derivative.derivative.eval t_mid = -2 * (R ^ 2 - 11 * Δ ^ 2) := by
    rw [hd2]; simp

  have hviol :
      (P_lam.derivative.eval t_mid) ^ 2 <
        P_lam.eval t_mid * P_lam.derivative.derivative.eval t_mid := by
    rw [he0, he1, he2]
    have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    have h10 : 0 < R ^ 2 - 10 * Δ ^ 2 := by linarith
    have h11 : 0 < R ^ 2 - 11 * Δ ^ 2 := by linarith
    have hprod : 0 < 2 * Δ ^ 2 * (R ^ 2 - 10 * Δ ^ 2) * (R ^ 2 - 11 * Δ ^ 2) := by positivity
    linarith
  exact laguerre_violation_forces_nonreal_complex_root hviol

/-! ## Section 4: Arbitrary-degree Csordas–Smith–Varga breakdown, `0 ≤ Λ`, and Mertens blowup -/

private theorem iterNegSecondDeriv_derivative_comm :
    ∀ (k : ℕ) (P : Polynomial ℝ),
      (iterNegSecondDeriv k P).derivative = iterNegSecondDeriv k P.derivative
  | 0, _ => rfl
  | k + 1, P => by
      simp only [iterNegSecondDeriv_succ, derivative_neg,
        iterNegSecondDeriv_derivative_comm k P]

/-- Spatial differentiation commutes with `deBruijnNewmanPoly lam`. -/
theorem derivative_deBruijnNewmanPoly (lam : ℝ) (P : Polynomial ℝ) :
    (deBruijnNewmanPoly lam P).derivative = deBruijnNewmanPoly lam P.derivative := by
  have hle : P.derivative.natDegree ≤ P.natDegree :=
    le_trans (natDegree_derivative_le P) (Nat.sub_le _ _)
  rw [deBruijnNewmanPoly_eq_sum_range lam P.derivative hle]
  unfold deBruijnNewmanPoly
  simp [iterNegSecondDeriv_derivative_comm]

/-- `deBruijnNewmanPoly lam` is linear over `P - C c * Q`. -/
theorem deBruijnNewmanPoly_sub_C_mul (lam c : ℝ) (P Q : Polynomial ℝ) :
    deBruijnNewmanPoly lam (P - C c * Q) =
      deBruijnNewmanPoly lam P - C c * deBruijnNewmanPoly lam Q := by
  let M := max (P - C c * Q).natDegree (max P.natDegree Q.natDegree)
  rw [deBruijnNewmanPoly_eq_sum_range lam (P - C c * Q) (Nat.le_max_left _ _),
      deBruijnNewmanPoly_eq_sum_range lam P
        (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
      deBruijnNewmanPoly_eq_sum_range lam Q
        (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterNegSecondDeriv_sub, iterNegSecondDeriv_C_mul]
  ring

/-- **Fixed-Background Arbitrary-Degree Polynomial Lehmer-Pair Backward-Heat Breakdown Theorem**:
Let `Q : Polynomial ℝ` be any **fixed** background polynomial of arbitrary degree (symmetric or
asymmetric) with `Q.eval t_mid ≠ 0`, and let `1 / 2 < κ`. Then there exists a positive half-gap
cutoff `Δ₀ > 0` (depending on `Q`, `t_mid`, and `κ`) such that for every `0 < Δ < Δ₀`, evolving
`((X - C t_mid)² - C (Δ²)) * Q` under `deBruijnNewmanPoly` to negative parameter
`lam = -κ * Δ² < 0` strictly violates Laguerre's inequality at `t_mid`, forcing
`¬ (deBruijnNewmanPoly (-κ * Δ²) (((X - C t_mid)² - C (Δ²)) * Q)).Splits` and producing a nonreal
complex root `z ∈ ℂ` (`z.im ≠ 0`).
(As shown in `moving_background_quartic_coalesces_real_at_two_thirds` below, the quantifier order
`∀ Q, ∃ Δ₀` cannot be reversed to an unconstrained moving background `Q_Δ`.) -/
theorem arbitrary_background_lehmer_pair_breaks_real_splitting
    (Q : Polynomial ℝ) (t_mid : ℝ) (hQ : Q.eval t_mid ≠ 0)
    {κ : ℝ} (hκ : 1 / 2 < κ) :
    ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ : ℝ, 0 < Δ → Δ < Δ₀ →
      ¬ (deBruijnNewmanPoly (-κ * Δ ^ 2) (((X - C t_mid) ^ 2 - C (Δ ^ 2)) * Q)).Splits ∧
      ∃ z : ℂ,
        Polynomial.aeval z
          (deBruijnNewmanPoly (-κ * Δ ^ 2) (((X - C t_mid) ^ 2 - C (Δ ^ 2)) * Q)) = 0 ∧
        z.im ≠ 0 := by
  let P₀ : Polynomial ℝ := (X - C t_mid) ^ 2 * Q
  have hP₀_eval : P₀.eval t_mid = 0 := by simp [P₀]
  have hP₀_d1_form :
      P₀.derivative = C 2 * (X - C t_mid) * Q + (X - C t_mid) ^ 2 * Q.derivative := by
    apply Polynomial.funext; intro x
    dsimp [P₀]
    simp [derivative_mul, derivative_pow]
  have hP₀_d1_eval : P₀.derivative.eval t_mid = 0 := by
    rw [hP₀_d1_form]; simp
  have hP₀_d2_form :
      P₀.derivative.derivative =
        C 2 * Q + C 4 * (X - C t_mid) * Q.derivative +
          (X - C t_mid) ^ 2 * Q.derivative.derivative := by
    rw [hP₀_d1_form]
    apply Polynomial.funext; intro x
    simp [derivative_add, derivative_mul, derivative_pow]
    ring
  have hP₀_d2_eval : P₀.derivative.derivative.eval t_mid = 2 * Q.eval t_mid := by
    rw [hP₀_d2_form]; simp
  let lin : ℝ → ℝ := fun u => -κ * u
  have hlin_deriv : ∀ u : ℝ, HasDerivAt lin (-κ) u := by
    intro u
    simpa [lin] using (hasDerivAt_id u).const_mul (-κ)
  have hE_deriv : ∀ (R : Polynomial ℝ) (u : ℝ),
      HasDerivAt (fun v : ℝ => (deBruijnNewmanPoly (lin v) R).eval t_mid)
        (κ * (deBruijnNewmanPoly (lin u) R).derivative.derivative.eval t_mid) u := by
    intro R u
    have h1 : HasDerivAt ((fun s : ℝ => (deBruijnNewmanPoly s R).eval t_mid) ∘ lin)
        ((-(deBruijnNewmanPoly (lin u) R).derivative.derivative.eval t_mid) * (-κ)) u :=
      (deBruijnNewmanPoly_hasDerivAt_lam R (lin u) t_mid).comp u (hlin_deriv u)
    exact h1.congr_deriv (by ring)
  let V₀ : ℝ → ℝ := fun u =>
    (deBruijnNewmanPoly (lin u) P₀).eval t_mid -
      u * (deBruijnNewmanPoly (lin u) Q).eval t_mid
  let V₁ : ℝ → ℝ := fun u =>
    (deBruijnNewmanPoly (lin u) P₀.derivative).eval t_mid -
      u * (deBruijnNewmanPoly (lin u) Q.derivative).eval t_mid
  let V₂ : ℝ → ℝ := fun u =>
    (deBruijnNewmanPoly (lin u) P₀.derivative.derivative).eval t_mid -
      u * (deBruijnNewmanPoly (lin u) Q.derivative.derivative).eval t_mid
  have hV₀_zero : V₀ 0 = 0 := by
    simp [V₀, lin, hP₀_eval]
  have hV₁_zero : V₁ 0 = 0 := by
    simp [V₁, lin, hP₀_d1_eval]
  have hV₂_zero : V₂ 0 = 2 * Q.eval t_mid := by
    simp [V₂, lin, hP₀_d2_eval]
  have hV₀_deriv : HasDerivAt V₀ ((2 * κ - 1) * Q.eval t_mid) 0 := by
    have ha := hE_deriv P₀ 0
    have hb := (hasDerivAt_id (0 : ℝ)).mul (hE_deriv Q 0)
    have hc : HasDerivAt V₀ _ 0 := ha.sub hb
    refine hc.congr_deriv ?_
    have hlin0 : lin 0 = 0 := by simp [lin]
    rw [hlin0, deBruijnNewmanPoly_zero, deBruijnNewmanPoly_zero, hP₀_d2_eval]
    simp only [id_eq]
    ring
  have hV₁_sq_deriv : HasDerivAt (fun u : ℝ => (V₁ u) ^ 2) 0 0 := by
    have ha := hE_deriv P₀.derivative 0
    have hb := (hasDerivAt_id (0 : ℝ)).mul (hE_deriv Q.derivative 0)
    have hV₁_d : HasDerivAt V₁ _ 0 := ha.sub hb
    have h1 : HasDerivAt (fun u : ℝ => (V₁ u) ^ 2) _ 0 := hV₁_d.pow 2
    refine h1.congr_deriv ?_
    rw [hV₁_zero]
    ring
  have hV₂_cont : ContinuousAt V₂ 0 := by
    have ha := (hE_deriv P₀.derivative.derivative 0).continuousAt
    have hb := continuousAt_id.mul (hE_deriv Q.derivative.derivative 0).continuousAt
    exact ha.sub hb
  have hV₀_slope :
      Tendsto (fun u : ℝ => u⁻¹ * V₀ u) (𝓝[≠] 0) (𝓝 ((2 * κ - 1) * Q.eval t_mid)) := by
    have h1 := hV₀_deriv.tendsto_slope_zero
    refine h1.congr fun u => ?_
    simp [hV₀_zero, smul_eq_mul]
  have hV₁_sq_slope :
      Tendsto (fun u : ℝ => u⁻¹ * (V₁ u) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 := hV₁_sq_deriv.tendsto_slope_zero
    refine h1.congr fun u => ?_
    simp [hV₁_zero, smul_eq_mul]
  have hV₂_lim :
      Tendsto V₂ (𝓝[≠] 0) (𝓝 (2 * Q.eval t_mid)) := by
    rw [← hV₂_zero]
    exact hV₂_cont.tendsto.mono_left nhdsWithin_le_nhds
  let L_lim : ℝ := 0 - ((2 * κ - 1) * Q.eval t_mid) * (2 * Q.eval t_mid)
  have hL_neg : L_lim < 0 := by
    have h1 : L_lim = -2 * (2 * κ - 1) * (Q.eval t_mid) ^ 2 := by dsimp [L_lim]; ring
    rw [h1]
    have hκ_pos : 0 < 2 * κ - 1 := by linarith
    have hQ2_pos : 0 < (Q.eval t_mid) ^ 2 := sq_pos_of_ne_zero hQ
    nlinarith
  have hcomb :
      Tendsto (fun u : ℝ => u⁻¹ * ((V₁ u) ^ 2 - V₀ u * V₂ u)) (𝓝[≠] 0) (𝓝 L_lim) := by
    have h1 := hV₁_sq_slope.sub (hV₀_slope.mul hV₂_lim)
    refine h1.congr fun u => ?_
    ring
  have hev_neg :
      ∀ᶠ u : ℝ in 𝓝[≠] 0, u⁻¹ * ((V₁ u) ^ 2 - V₀ u * V₂ u) < 0 :=
    hcomb.eventually (isOpen_Iio.mem_nhds hL_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ_u, hδ_u_pos, hδ_u_spec⟩ := hev_neg
  refine ⟨Real.sqrt δ_u, Real.sqrt_pos.mpr hδ_u_pos, fun Δ hΔ_pos hΔ_lt => ?_⟩
  let u : ℝ := Δ ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hΔ_pos
  have hu_lt : u < δ_u := by
    have hsq := pow_lt_pow_left₀ hΔ_lt hΔ_pos.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hδ_u_pos.le] at hsq
  have hdist : dist u 0 < δ_u := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    exact hu_lt
  have hquot_neg : u⁻¹ * ((V₁ u) ^ 2 - V₀ u * V₂ u) < 0 :=
    hδ_u_spec hdist hu_pos.ne'
  have hLag_neg : (V₁ u) ^ 2 - V₀ u * V₂ u < 0 := by
    have hmul := mul_lt_mul_of_pos_left hquot_neg hu_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul, mul_zero] at hmul
  let P_Δ : Polynomial ℝ := ((X - C t_mid) ^ 2 - C (Δ ^ 2)) * Q
  have hP_Δ_eq : P_Δ = P₀ - C u * Q := by
    dsimp [P_Δ, P₀, u]
    rw [sub_mul]
  let H_Δ : Polynomial ℝ := deBruijnNewmanPoly (-κ * Δ ^ 2) P_Δ
  have hH_eq : H_Δ = deBruijnNewmanPoly (lin u) P₀ - C u * deBruijnNewmanPoly (lin u) Q := by
    dsimp [H_Δ]
    rw [hP_Δ_eq]
    exact deBruijnNewmanPoly_sub_C_mul (lin u) u P₀ Q
  have hH0 : H_Δ.eval t_mid = V₀ u := by
    rw [hH_eq]; simp [V₀]
  have hH1 : H_Δ.derivative.eval t_mid = V₁ u := by
    rw [hH_eq, derivative_sub, derivative_C_mul,
        derivative_deBruijnNewmanPoly, derivative_deBruijnNewmanPoly]
    simp [V₁]
  have hH2 : H_Δ.derivative.derivative.eval t_mid = V₂ u := by
    rw [hH_eq, derivative_sub, derivative_C_mul, derivative_sub, derivative_C_mul,
        derivative_deBruijnNewmanPoly, derivative_deBruijnNewmanPoly,
        derivative_deBruijnNewmanPoly, derivative_deBruijnNewmanPoly]
    simp [V₂]
  have hviol :
      (H_Δ.derivative.eval t_mid) ^ 2 <
        H_Δ.eval t_mid * H_Δ.derivative.derivative.eval t_mid := by
    rw [hH0, hH1, hH2]
    linarith
  exact laguerre_violation_forces_nonreal_complex_root hviol

/-- **Csordas–Smith–Varga Lower-Bound Principle (`0 ≤ Λ`)**:
Let `AllRealZeros : ℝ → Prop` represent the real-rootedness predicate of a de Bruijn–Newman heat
evolution `H_λ`, and let `Λ : ℝ` be any threshold such that `H_λ` has only real zeros for every
`λ > Λ` (`∀ lam : ℝ, Λ < lam → AllRealZeros lam`). If there exists a sequence of negative
breakdown parameters `lamSeq : ℕ → ℝ` (`lamSeq k < 0`, `¬ AllRealZeros (lamSeq k)`) tending to `0`,
then `0 ≤ Λ`. -/
theorem lehmer_pair_thresholds_imply_deBruijnNewman_nonneg
    {AllRealZeros : ℝ → Prop} {Λ : ℝ}
    (hthresh : ∀ lam : ℝ, Λ < lam → AllRealZeros lam)
    {lamSeq : ℕ → ℝ}
    (hfail : ∀ k : ℕ, ¬ AllRealZeros (lamSeq k))
    (htend : Tendsto lamSeq atTop (𝓝 0)) :
    0 ≤ Λ := by
  have hle : ∀ k : ℕ, lamSeq k ≤ Λ := fun k =>
    not_lt.mp fun hlt => hfail k (hthresh (lamSeq k) hlt)
  exact le_of_tendsto' htend hle

/-- **Moving-Background Quantifier-Order Barrier (`Q_Δ = (X - t_mid)² - 9 Δ²`, `κ = 2 / 3`)**:
When the background polynomial `Q_Δ = (X - C t_mid)² - C (9 * Δ²)` (`R = 3 * Δ`) is allowed to
scale with `Δ`, evolving `((X - C t_mid)² - C (Δ²)) * Q_Δ = quarticLehmerPair t_mid Δ (3 * Δ)`
under `deBruijnNewmanPoly` to `lam = -(2 / 3) * Δ²` (`κ = 2 / 3 > 1 / 2`) yields the exact square
`((X - C t_mid)² - C (Δ²))²`, which splits completely into real linear factors for **every** `Δ : ℝ`
(in particular at `t_mid = 0`, `deBruijnNewmanPoly (-2 * Δ² / 3) ((X² - C (Δ²)) * (X² - C (9 * Δ²)))
= (X² - C (Δ²))²`). Thus the fixed-background quantifier order `(∀ Q, ∀ κ > 1 / 2, ∃ Δ₀)` in
`arbitrary_background_lehmer_pair_breaks_real_splitting` cannot be reversed without a scale-invariant
separation condition on the moving background roots. -/
theorem moving_background_quartic_coalesces_real_at_two_thirds (t_mid Δ : ℝ) :
    deBruijnNewmanPoly (-(2 / 3 : ℝ) * Δ ^ 2) (quarticLehmerPair t_mid Δ (3 * Δ)) =
      ((X - C t_mid) ^ 2 - C (Δ ^ 2)) ^ 2 ∧
    (deBruijnNewmanPoly (-(2 / 3 : ℝ) * Δ ^ 2) (quarticLehmerPair t_mid Δ (3 * Δ))).Splits := by
  have hid :
      deBruijnNewmanPoly (-(2 / 3 : ℝ) * Δ ^ 2) (quarticLehmerPair t_mid Δ (3 * Δ)) =
        ((X - C t_mid) ^ 2 - C (Δ ^ 2)) ^ 2 := by
    rw [deBruijnNewmanPoly_quarticLehmerPair]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hfac :
      ((X - C t_mid) ^ 2 - C (Δ ^ 2)) ^ 2 =
        (X - C (t_mid - Δ)) * (X - C (t_mid + Δ)) *
          (X - C (t_mid - Δ)) * (X - C (t_mid + Δ)) := by
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [hfac]
  exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
    (Splits.X_sub_C _)

/-- Specialization of `moving_background_quartic_coalesces_real_at_two_thirds` at midpoint `0`:
`deBruijnNewmanPoly (-2 * Δ² / 3) ((X² - C (Δ²)) * (X² - C (9 * Δ²))) = (X² - C (Δ²))²`. -/
theorem moving_background_centered_quartic_eq_sq (Δ : ℝ) :
    deBruijnNewmanPoly (-2 * Δ ^ 2 / 3)
        ((X ^ 2 - C (Δ ^ 2)) * (X ^ 2 - C (9 * Δ ^ 2))) =
      (X ^ 2 - C (Δ ^ 2)) ^ 2 := by
  have h1 := (moving_background_quartic_coalesces_real_at_two_thirds 0 Δ).1
  have hq : quarticLehmerPair 0 Δ (3 * Δ) = (X ^ 2 - C (Δ ^ 2)) * (X ^ 2 - C (9 * Δ ^ 2)) := by
    have hsq : (3 * Δ) ^ 2 = 9 * Δ ^ 2 := by ring
    unfold quarticLehmerPair
    rw [hsq]
    simp only [map_zero, sub_zero]
  have hlam : -(2 / 3 : ℝ) * Δ ^ 2 = -2 * Δ ^ 2 / 3 := by ring
  have hrhs : ((X - C (0 : ℝ)) ^ 2 - C (Δ ^ 2)) ^ 2 = (X ^ 2 - C (Δ ^ 2)) ^ 2 := by
    simp only [map_zero, sub_zero]
  rwa [hq, hlam, hrhs] at h1

/-- **Zero-Data-Derived Polynomial Heat-Flow Threshold for Moving Quartic Configurations**:
If a sequence of quartic zero configurations `quarticLehmerPair (t_mid k) (Δ k) (R k)` satisfies
the scale-invariant separation `0 < Δ k` and `11 * (Δ k) ^ 2 < (R k) ^ 2` with `Δ k → 0` (even when
the outer scale `R k` moves with `k`, e.g. `R k = 4 * Δ k`), then breakdown of `deBruijnNewmanPoly`
at `lam_k = -(Δ k) ^ 2 < 0` is derived directly from the zero-separation data via
`quartic_lehmer_pair_breaks_at_neg_sq`, forcing `0 ≤ Λ` for any uniform polynomial splitting
threshold `Λ`. -/
theorem quartic_lehmer_sequence_nonneg_poly_threshold
    {t_mid Δ R : ℕ → ℝ} {Λ : ℝ}
    (hΔ_pos : ∀ k : ℕ, 0 < Δ k)
    (hsep : ∀ k : ℕ, 11 * (Δ k) ^ 2 < (R k) ^ 2)
    (hΔ_zero : Tendsto Δ atTop (𝓝 0))
    (hthresh : ∀ lam : ℝ, Λ < lam →
      ∀ k : ℕ, (deBruijnNewmanPoly lam (quarticLehmerPair (t_mid k) (Δ k) (R k))).Splits) :
    0 ≤ Λ := by
  have hfail :
      ∀ k : ℕ, ¬ ∀ j : ℕ,
        (deBruijnNewmanPoly (-(Δ k) ^ 2) (quarticLehmerPair (t_mid j) (Δ j) (R j))).Splits := by
    intro k hall
    exact (quartic_lehmer_pair_breaks_at_neg_sq (hΔ_pos k) (hsep k)).1 (hall k)
  have htend : Tendsto (fun k : ℕ => -(Δ k) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (Δ k) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hΔ_zero.pow 2
    simpa using hsq.neg
  exact lehmer_pair_thresholds_imply_deBruijnNewman_nonneg hthresh hfail htend

/-- **Zero-Data-Derived Polynomial Heat-Flow Threshold for a Fixed Background `Q`**:
For a fixed background polynomial `Q : Polynomial ℝ` with `Q.eval t_mid ≠ 0`, any `1 / 2 < κ`, and
any sequence `0 < Δ k` with `Δ k → 0`, negative-time breakdown of `deBruijnNewmanPoly` along
`P_k = ((X - C t_mid)² - C ((Δ k)²)) * Q` is derived directly via
`arbitrary_background_lehmer_pair_breaks_real_splitting`, forcing `0 ≤ Λ` for any uniform
polynomial splitting threshold `Λ` of the family. -/
theorem fixed_background_lehmer_sequence_nonneg_poly_threshold
    (Q : Polynomial ℝ) (t_mid : ℝ) (hQ : Q.eval t_mid ≠ 0)
    {κ : ℝ} (hκ : 1 / 2 < κ)
    {Δ : ℕ → ℝ} (hΔ_pos : ∀ k : ℕ, 0 < Δ k) (hΔ_zero : Tendsto Δ atTop (𝓝 0))
    {Λ : ℝ}
    (hthresh : ∀ lam : ℝ, Λ < lam →
      ∀ k : ℕ, (deBruijnNewmanPoly lam (((X - C t_mid) ^ 2 - C ((Δ k) ^ 2)) * Q)).Splits) :
    0 ≤ Λ := by
  obtain ⟨Δ₀, hΔ₀_pos, hbreak⟩ :=
    arbitrary_background_lehmer_pair_breaks_real_splitting Q t_mid hQ hκ
  by_contra hlt_neg
  have hΛ_neg : Λ < 0 := not_le.mp hlt_neg
  have hev1 : ∀ᶠ k : ℕ in atTop, Δ k < Δ₀ :=
    hΔ_zero.eventually (isOpen_Iio.mem_nhds hΔ₀_pos)
  have hlam_zero : Tendsto (fun k : ℕ => -κ * (Δ k) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ => (Δ k) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hΔ_zero.pow 2
    have hmul := tendsto_const_nhds (x := -κ).mul hsq
    simpa using hmul
  have hev2 : ∀ᶠ k : ℕ in atTop, Λ < -κ * (Δ k) ^ 2 :=
    hlam_zero.eventually (isOpen_Ioi.mem_nhds hΛ_neg)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  exact (hbreak (Δ k) (hΔ_pos k) hk1).1 (hthresh (-κ * (Δ k) ^ 2) hk2 k)

/-- **Analytic Mertens-Ratio Blowup from a Normalized `hardyZ` Close-Zero-Pair Sequence**:
Suppose `γ₁ γ₂ M₂ : ℕ → ℝ` is a sequence of critical-line `hardyZ` zero pairs (`γ₁ k < γ₂ k`,
`hardyZ (γ₁ k) = 0`, `hardyZ (γ₂ k) = 0`) with second-derivative bounds
`‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ M₂ k` on `[γ₁ k, γ₂ k]` whose normalized gaps tend
to zero:
`Tendsto (fun k => √(1 / 4 + (γ₁ k)²) * M₂ k * (γ₂ k - γ₁ k)) atTop (𝓝 0)`.
Then the square-root Mertens ratio is unconditionally unbounded
(`∀ A : ℝ, ∃ n ≥ 1, A * √n < |(mertensSum n : ℝ)|`, advancing the conditional bridge to Ingham's
open `UnboundedMertensSqrtRatioConjecture`). -/
theorem hardyZ_lehmer_sequence_unbounded_mertens
    {γ₁ γ₂ M₂ : ℕ → ℝ}
    (hlt : ∀ k : ℕ, γ₁ k < γ₂ k)
    (hZ₁ : ∀ k : ℕ, hardyZ (γ₁ k) = 0)
    (hZ₂ : ∀ k : ℕ, hardyZ (γ₂ k) = 0)
    (hM₂_bd : ∀ k : ℕ, ∀ t ∈ Set.Icc (γ₁ k) (γ₂ k),
      ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂ k)
    (hnorm_gap_zero :
      Tendsto (fun k : ℕ => Real.sqrt (1 / 4 + (γ₁ k) ^ 2) * M₂ k * (γ₂ k - γ₁ k))
        atTop (𝓝 0)) :
    ∀ A : ℝ, ∃ n : ℕ, 1 ≤ n ∧ A * Real.sqrt (n : ℝ) < |(mertensSum n : ℝ)| := by
  refine unbounded_mertens_ratio_of_small_hardyZ_deriv fun ε hε => ?_
  have hev :
      ∀ᶠ k : ℕ in atTop,
        Real.sqrt (1 / 4 + (γ₁ k) ^ 2) * M₂ k * (γ₂ k - γ₁ k) < 2 * ε :=
    hnorm_gap_zero.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < 2 * ε by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨γ₁ k, hZ₁ k, ?_⟩
  have hd_ub := hardyZ_close_zeros_bound_zeta_deriv (hlt k) (hZ₁ k) (hZ₂ k) (hM₂_bd k)
  have hsqrt_pos : 0 < Real.sqrt (1 / 4 + (γ₁ k) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  calc Real.sqrt (1 / 4 + (γ₁ k) ^ 2) *
        ‖deriv riemannZeta ((1 / 2 : ℂ) + ((γ₁ k) : ℂ) * Complex.I)‖
      ≤ Real.sqrt (1 / 4 + (γ₁ k) ^ 2) * ((M₂ k / 2) * (γ₂ k - γ₁ k)) :=
        mul_le_mul_of_nonneg_left hd_ub hsqrt_pos.le
    _ = (Real.sqrt (1 / 4 + (γ₁ k) ^ 2) * M₂ k * (γ₂ k - γ₁ k)) / 2 := by ring
    _ < (2 * ε) / 2 := div_lt_div_of_pos_right hk two_pos
    _ = ε := by ring

end TruthMines.MertensChebyshevRhAndLehmerBarriers
