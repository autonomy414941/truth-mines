/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.DivergenceOperator

/-!
# Caccioppoli Energy Inequalities and Liouville-Type Consequence

This module establishes the interior Caccioppoli energy inequalities for weak solutions of
uniformly elliptic divergence-form PDEs on open subsets `U ⊆ EuclideanSpace ℝ (Fin n)`,
following L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010, Chapter 6) and
D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*
(Springer, 2001, Chapter 8, §8.1–8.2).

## Main Results

* `hasH1GradOn_mul_smoothTest`: multiplying an `H¹(U)` function by `η ∈ C^∞_c(U)` yields a
  compactly supported `H¹(U)` function obeying the weak product rule.
* `DivergenceEllipticOp.caccioppoli_principal`: smooth-cutoff Caccioppoli inequality for
  `-div(a ∇u) = f`:
  `∫_U η² |∇u|² ≤ (4 n² Λ² / θ²) ∫_U |∇η|² u² + (2 / θ) ∫_U η² |u f|`.
* `DivergenceEllipticOp.caccioppoli_homogeneous`: homogeneous (`f = 0`) Caccioppoli inequality.
* `DivergenceEllipticOp.caccioppoli_general`: general Caccioppoli inequality with lower-order
  terms `(b, c)` and `f ∈ L²(U)`.
* `DivergenceEllipticOp.caccioppoli_general_compact`: interior gradient `L²` bound on any
  `W ⊂⊂ U` in terms of `‖f‖_{L²(U)}` and `‖u‖_{L²(U)}`.
* `DivergenceEllipticOp.caccioppoli_concentric_balls` and `caccioppoli_concentric_balls_L2`:
  scale-invariant concentric-ball Caccioppoli estimates on `B(x₀, r) ⊂ B(x₀, R) ⊂ U`.
* `DivergenceEllipticOp.caccioppoli_liouville_grad_zero` and `caccioppoli_liouville_L2`:
  global `H¹(ℝ^n)` weak solutions of `-div(a ∇u) = 0` (vanishing lower-order coefficients and
  homogeneous forcing) have zero weak gradient a.e.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal BigOperators

namespace TruthMines.Core.Analysis.EllipticRegularity

variable {n : ℕ}

/-! ### Auxiliary Product-with-Cutoff and Pointwise Cauchy–Schwarz Helpers -/

/-- Multiplying a function `u ∈ L²(U)` by a bounded measurable function `η` preserves `L²(U)`. -/
lemma memLp_mul_of_bounded {U : Set (EuclideanSpace ℝ (Fin n))}
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hη_meas : AEStronglyMeasurable η (volume.restrict U))
    (hη_bd : ∀ x, |η x| ≤ C) (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => η x * u x) 2 (volume.restrict U) := by
  refine hu.const_mul C |>.mono (hη_meas.mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hη_bd x) (abs_nonneg _)

/-- Multiplying an `H¹(U)` function by `η ∈ C^∞_c(U)` yields a function in `H¹(U)` whose weak
gradient obeys the product rule and which vanishes outside `tsupport η`. -/
lemma hasH1GradOn_mul_smoothTest {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : IsSmoothTestOn U η) (hu : HasH1GradOn U u gu) :
    HasH1GradOn U (fun x => η x * u x)
      (fun j x => partialDeriv j η x * u x + η x * gu j x) := by
  obtain ⟨Cη, hCη, hη_bd⟩ := hη.exists_bound
  refine ⟨memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd hu.1, fun j => ?_⟩
  obtain ⟨Cd, hCd, hd_bd⟩ := (hη.partialDeriv_test j).exists_bound
  refine ⟨(memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable hd_bd hu.1).add
    (memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd (hu.2 j).1),
    (hu.2 j).2.mul_left_of_contDiff hU hη.1⟩

/-- If `η ∈ C^∞_c(U)` then `η² ∈ C^∞_c(U)` with `tsupport (η²) ⊆ tsupport η`. -/
lemma IsSmoothTestOn.sq {U : Set (EuclideanSpace ℝ (Fin n))}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn U η) :
    IsSmoothTestOn U (fun x => (η x) ^ 2) := by
  refine ⟨hη.1.pow 2,
    HasCompactSupport.of_support_subset_isCompact hη.2.1.isCompact fun x hx => ?_,
    subset_trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport η)) hη.2.2⟩
  · apply subset_tsupport η
    intro h0; apply hx; simp [h0]
  · apply subset_tsupport η
    intro h0; apply hx; simp [h0]

/-- Multiplying an `H¹(U)` function by `η²` (`η ∈ C^∞_c(U)`) yields an `H¹(U)` function with weak
gradient `2 η (∂_j η) u + η² g_j`, vanishing outside `tsupport η`. -/
lemma hasH1GradOn_mul_sq_smoothTest {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : IsSmoothTestOn U η) (hu : HasH1GradOn U u gu) :
    HasH1GradOn U (fun x => (η x) ^ 2 * u x)
      (fun j x => 2 * η x * partialDeriv j η x * u x + (η x) ^ 2 * gu j x) := by
  have hsq := hasH1GradOn_mul_smoothTest hU hη.sq hu
  have hpd : ∀ j x, partialDeriv j (fun y => (η y) ^ 2) x = 2 * η x * partialDeriv j η x :=
    fun j x => partialDeriv_sq (hη.contDiff_one.differentiable one_ne_zero x)
  refine ⟨hsq.1, fun j => ?_⟩
  have heq : (fun x => partialDeriv j (fun y => (η y) ^ 2) x * u x + (η x) ^ 2 * gu j x) =
      fun x => 2 * η x * partialDeriv j η x * u x + (η x) ^ 2 * gu j x := by
    ext x; rw [hpd j x]
  dsimp only
  rw [← heq]
  exact hsq.2 j

/-- Pointwise bilinear cross-term bound: for any `Λ ≥ 0`, `ε > 0`, and vectors `p, q : Fin n → ℝ`,
`2 Λ (∑ i, |p i|) (∑ j, |q j|) ≤ ε (∑ i, (p i)²) + (n² Λ² / ε) (∑ j, (q j)²)`. -/
private lemma two_mul_sum_abs_mul_sum_abs_le {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε)
    (p q : Fin n → ℝ) :
    2 * Λ * (∑ i : Fin n, |p i|) * (∑ j : Fin n, |q j|) ≤
      ε * (∑ i : Fin n, (p i) ^ 2) + ((n : ℝ) ^ 2 * Λ ^ 2 / ε) * (∑ j : Fin n, (q j) ^ 2) := by
  set S₁ : ℝ := ∑ i : Fin n, |p i|
  set S₂ : ℝ := ∑ j : Fin n, |q j|
  set Q₁ : ℝ := ∑ i : Fin n, (p i) ^ 2
  set Q₂ : ℝ := ∑ j : Fin n, (q j) ^ 2
  have hQ1 : 0 ≤ Q₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ2 : 0 ≤ Q₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS1 : S₁ ^ 2 ≤ (n : ℝ) * Q₁ := by
    simpa [S₁, Q₁, Finset.card_univ, Fintype.card_fin] using
      DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ p
  have hS2 : S₂ ^ 2 ≤ (n : ℝ) * Q₂ := by
    simpa [S₂, Q₂, Finset.card_univ, Fintype.card_fin] using
      DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ q
  have hsq : 0 ≤ (ε * S₁ - (n : ℝ) * Λ * S₂) ^ 2 := sq_nonneg _
  have hmul : 2 * ε * ((n : ℝ) * Λ * S₁ * S₂) ≤ ε ^ 2 * S₁ ^ 2 + ((n : ℝ) * Λ) ^ 2 * S₂ ^ 2 := by
    nlinarith
  -- Direct Young inequality without dividing by n:
  -- 0 ≤ (√ε * √Q₁ - (n Λ / √ε) * √Q₂)²
  have hcs1 : S₁ ≤ Real.sqrt (n : ℝ) * Real.sqrt Q₁ := by
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt Q₁ := by positivity
    have hsq_rhs : (Real.sqrt (n : ℝ) * Real.sqrt Q₁) ^ 2 = (n : ℝ) * Q₁ := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hQ1]
    have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hcs2 : S₂ ≤ Real.sqrt (n : ℝ) * Real.sqrt Q₂ := by
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt Q₂ := by positivity
    have hsq_rhs : (Real.sqrt (n : ℝ) * Real.sqrt Q₂) ^ 2 = (n : ℝ) * Q₂ := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hQ2]
    have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hprod : 2 * Λ * S₁ * S₂ ≤ 2 * (n : ℝ) * Λ * Real.sqrt Q₁ * Real.sqrt Q₂ := by
    have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : S₁ * S₂ ≤ (Real.sqrt (n : ℝ) * Real.sqrt Q₁) * (Real.sqrt (n : ℝ) * Real.sqrt Q₂) :=
      mul_le_mul hcs1 hcs2 hS2_nn (by positivity)
    have h2 : (Real.sqrt (n : ℝ) * Real.sqrt Q₁) * (Real.sqrt (n : ℝ) * Real.sqrt Q₂) =
        (n : ℝ) * (Real.sqrt Q₁ * Real.sqrt Q₂) := by
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      linear_combination Real.sqrt Q₁ * Real.sqrt Q₂ * hsqn
    have h3 : 2 * Λ * (S₁ * S₂) ≤ 2 * Λ * ((n : ℝ) * (Real.sqrt Q₁ * Real.sqrt Q₂)) :=
      mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
    linarith
  have hyoung : 2 * (n : ℝ) * Λ * Real.sqrt Q₁ * Real.sqrt Q₂ ≤
      ε * Q₁ + ((n : ℝ) ^ 2 * Λ ^ 2 / ε) * Q₂ := by
    have hsq' : 0 ≤ (Real.sqrt ε * Real.sqrt Q₁ - ((n : ℝ) * Λ / Real.sqrt ε) * Real.sqrt Q₂) ^ 2 :=
      sq_nonneg _
    have hsε : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    have hsε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hQ1_sq : (Real.sqrt Q₁) ^ 2 = Q₁ := Real.sq_sqrt hQ1
    have hQ2_sq : (Real.sqrt Q₂) ^ 2 = Q₂ := Real.sq_sqrt hQ2
    have hexp : (Real.sqrt ε * Real.sqrt Q₁ - ((n : ℝ) * Λ / Real.sqrt ε) * Real.sqrt Q₂) ^ 2 =
        ε * Q₁ - 2 * (n : ℝ) * Λ * Real.sqrt Q₁ * Real.sqrt Q₂ +
        ((n : ℝ) ^ 2 * Λ ^ 2 / ε) * Q₂ := by
      have h1 : Real.sqrt ε * ((n : ℝ) * Λ / Real.sqrt ε) = (n : ℝ) * Λ := by
        field_simp [hsε_ne]
      have h2 : ((n : ℝ) * Λ / Real.sqrt ε) ^ 2 = (n : ℝ) ^ 2 * Λ ^ 2 / ε := by
        rw [div_pow, mul_pow, hsε]
      have h0 : (Real.sqrt ε * Real.sqrt Q₁ - ((n : ℝ) * Λ / Real.sqrt ε) * Real.sqrt Q₂) ^ 2 =
          (Real.sqrt ε) ^ 2 * (Real.sqrt Q₁) ^ 2 -
          2 * (Real.sqrt ε * ((n : ℝ) * Λ / Real.sqrt ε)) * (Real.sqrt Q₁ * Real.sqrt Q₂) +
          ((n : ℝ) * Λ / Real.sqrt ε) ^ 2 * (Real.sqrt Q₂) ^ 2 := by ring
      rw [h0, hsε, hQ1_sq, h1, h2, hQ2_sq]
      ring
    linarith
  linarith

/-- For `0 < R` and any `n : ℕ`, `ball x₀ R` and `closedBall x₀ R` agree almost everywhere with
respect to Lebesgue measure (handling both `n = 0` and `n ≥ 1`). -/
lemma ball_ae_eq_closedBall_of_pos (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    (ball x₀ R : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] closedBall x₀ R := by
  by_cases hn : n = 0
  · subst hn
    have hEq : ball x₀ R = closedBall x₀ R := by
      ext x
      have hx : x = x₀ := Subsingleton.elim x x₀
      subst hx
      simp [hR, hR.le]
    rw [hEq]
  · have : NeZero n := ⟨hn⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      refine ⟨⟨0, stdBasis ⟨0, NeZero.pos n⟩, ?_⟩⟩
      intro h0
      have hnorm : ‖stdBasis (n := n) ⟨0, NeZero.pos n⟩‖ = 0 := by rw [← h0, norm_zero]
      linarith [norm_stdBasis (n := n) ⟨0, NeZero.pos n⟩]
    have hsphere : volume (sphere x₀ R) = 0 :=
      Measure.addHaar_sphere volume x₀ R
    have hdiff : closedBall x₀ R \ ball x₀ R = sphere x₀ R := closedBall_sdiff_ball
    change ∀ᵐ x ∂volume, (x ∈ ball x₀ R) = (x ∈ closedBall x₀ R)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsphere
    have hmem : x ∈ closedBall x₀ R \ ball x₀ R := by
      by_cases h1 : x ∈ ball x₀ R
      · exact False.elim (hx (propext ⟨fun _ => ball_subset_closedBall h1, fun _ => h1⟩))
      · by_cases h2 : x ∈ closedBall x₀ R
        · exact ⟨h2, h1⟩
        · exact False.elim (hx (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩))
    rwa [hdiff] at hmem

namespace DivergenceEllipticOp

/-! ### Smooth-Cutoff Caccioppoli Energy Inequalities -/

/-- **Caccioppoli Energy Inequality (Principal-Part Form)** (Gilbarg–Trudinger §8.1–8.2; Evans Ch. 6):
For any weak solution `u` of `-div(a ∇u) = f` on an open set `U ⊆ ℝ^n` with uniformly elliptic
bounded coefficients `(θ, Λ)`, `f ∈ L²(U)`, and any smooth compactly supported cutoff
`η ∈ C^∞_c(U)`:

`∫_U η² ∑_i (∂_i u)² ≤ (4 n² Λ² / θ²) ∫_U (∑_j (∂_j η)²) u² + (2 / θ) ∫_U η² |u f|`. -/
theorem caccioppoli_principal {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 0)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc0 : ∀ x ∈ U, L.c x = 0)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn U η) :
    ∫ x in U, (η x) ^ 2 * (∑ i : Fin n, (gu i x) ^ 2) ≤
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
      (2 / θ) * ∫ x in U, (η x) ^ 2 * |u x * f x| := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  -- Test the weak equation with `v = η² u ∈ H¹₀(U)`
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (η x) ^ 2 * u x
  let gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j x => 2 * η x * partialDeriv j η x * u x + (η x) ^ 2 * gu j x
  have hv_h1 : HasH1GradOn U v gv := hasH1GradOn_mul_sq_smoothTest hU hη hsol.1
  have hv_supp : ∀ᵐ x ∂(volume.restrict U), x ∉ tsupport η → v x = 0 :=
    Eventually.of_forall fun x hx => by
      simp [v, image_eq_zero_of_notMem_tsupport hx]
  have hgv_supp : ∀ j, ∀ᵐ x ∂(volume.restrict U), x ∉ tsupport η → gv j x = 0 := fun j =>
    Eventually.of_forall fun x hx => by
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [gv, hη0]
  have hweak := hsol.bilinearFormOn_eq_of_ae_eq_zero_outside hU hbd hf hη.2.1.isCompact hη.2.2
    hv_h1 hv_supp hgv_supp
  -- Pointwise lower bound on `bilinearIntegrand u gu v gv`:
  -- `(θ / 2) η² |∇u|² ≤ bilinearIntegrand + (2 n² Λ² / θ) |∇η|² u²`
  have hpt : ∀ x ∈ U,
      (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) ≤
      L.bilinearIntegrand u gu v gv x +
        (2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) := by
    intro x hx
    unfold bilinearIntegrand
    have hb_z : ∑ i : Fin n, L.b x i * gu i x * v x = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hb0 x hx i]
    have hc_z : L.c x * u x * v x = 0 := by simp [hc0 x hx]
    rw [hb_z, hc_z, add_zero, add_zero]
    -- Split `∑ i, ∑ j, a_{ij} g_i (2 η ∂_j η u + η² g_j)` into elliptic + cross parts
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gv j x =
        (η x) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gu j x) +
        ∑ i : Fin n, ∑ j : Fin n,
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) := by
      have hterm : ∀ i j : Fin n, L.a x i j * gu i x * gv j x =
          (η x) ^ 2 * (L.a x i j * gu i x * gu j x) +
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) := fun i j => by
        simp only [gv]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hell_x : θ * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) ≤
        (η x) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gu j x) := by
      have h1 := hell.2 x hx (fun i => gu i x)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (η x))
      linarith
    have hcross : |∑ i : Fin n, ∑ j : Fin n,
        L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| ≤
        (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) +
        (2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) := by
      have ha_bd := hbd.2.2.2.2.2.2.1 x hx
      have hstep : |∑ i : Fin n, ∑ j : Fin n,
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| ≤
          2 * Λ * (∑ i : Fin n, |η x * gu i x|) * (∑ j : Fin n, |partialDeriv j η x * u x|) := by
        calc |∑ i : Fin n, ∑ j : Fin n,
              L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)|
            ≤ ∑ i : Fin n, |∑ j : Fin n,
                L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                2 * Λ * |η x * gu i x| * |partialDeriv j η x * u x| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hrew : L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) =
                  2 * L.a x i j * (η x * gu i x) * (partialDeriv j η x * u x) := by ring
              rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              have haij := ha_bd i j
              gcongr
          _ = 2 * Λ * (∑ i : Fin n, |η x * gu i x|) * (∑ j : Fin n, |partialDeriv j η x * u x|) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              rw [← Finset.mul_sum]
      have hy := two_mul_sum_abs_mul_sum_abs_le hΛ (half_pos hθ)
        (fun i => η x * gu i x) (fun j => partialDeriv j η x * u x)
      have hQ1 : ∑ i : Fin n, (η x * gu i x) ^ 2 = (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      have hQ2 : ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 =
          (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
      have hconst : (n : ℝ) ^ 2 * Λ ^ 2 / (θ / 2) = 2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ := by
        field_simp [hθ.ne']
      rw [hQ1, hQ2, hconst] at hy
      exact le_trans hstep hy
    linarith [neg_abs_le (∑ i : Fin n, ∑ j : Fin n,
      L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x))]
  -- Integrability of each term
  obtain ⟨Cη, hCη, hη_bd⟩ := hη.exists_bound
  have hLHS_int : Integrable (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) (volume.restrict U) := by
    have hfun : (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
        fun x => ∑ i : Fin n, (η x * gu i x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.mul_sum]
    rw [hfun]
    exact integrable_finsetSum _ fun i _ =>
      (memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd (hsol.1.2 i).1).integrable_sq
  have hgradη_int : Integrable (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2)
      (volume.restrict U) := by
    have hfun : (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) =
        fun x => ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.sum_mul]
    rw [hfun]
    refine integrable_finsetSum _ fun j _ => ?_
    obtain ⟨Cd, hCd, hd_bd⟩ := (hη.partialDeriv_test j).exists_bound
    exact (memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable
      hd_bd hsol.1.1).integrable_sq
  have hB_int : Integrable (L.bilinearIntegrand u gu v gv) (volume.restrict U) :=
    L.integrable_bilinearIntegrand hU.measurableSet hbd
      hsol.1.1 (fun i => (hsol.1.2 i).1) hv_h1.1 (fun j => (hv_h1.2 j).1)
  have hint := integral_mono_ae (hLHS_int.const_mul (θ / 2))
    (hB_int.add (hgradη_int.const_mul (2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ)))
    ((ae_restrict_mem hU.measurableSet).mono hpt)
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add hB_int (hgradη_int.const_mul _),
    integral_const_mul] at hint
  -- Bound `∫_U f v ≤ ∫_U η² |u f|`
  have hfv_le : L.bilinearFormOn U u gu v gv ≤ ∫ x in U, (η x) ^ 2 * |u x * f x| := by
    rw [hweak]
    have hf_int : Integrable (fun x => f x * v x) (volume.restrict U) :=
      hf.integrable_mul hv_h1.1
    have habs_int : Integrable (fun x => (η x) ^ 2 * |u x * f x|) (volume.restrict U) := by
      have h1 : Integrable (fun x => |f x * v x|) (volume.restrict U) := hf_int.abs
      refine h1.congr (Eventually.of_forall fun x => ?_)
      simp only [v]
      rw [show f x * ((η x) ^ 2 * u x) = (η x) ^ 2 * (u x * f x) by ring, abs_mul,
        abs_of_nonneg (sq_nonneg (η x))]
    refine integral_mono hf_int habs_int fun x => ?_
    simp only [v]
    rw [show f x * ((η x) ^ 2 * u x) = (η x) ^ 2 * (u x * f x) by ring]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (η x))
  have hcomb : (θ / 2) * ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 ≤
      (2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
      ∫ x in U, (η x) ^ 2 * |u x * f x| := by
    change _ ≤ L.bilinearFormOn U u gu v gv + _ at hint
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 / θ by positivity)
  have hL : (2 / θ) * ((θ / 2) * ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
      ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
    field_simp [hθ.ne']
  have hR1 : (2 / θ) * ((2 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2)) =
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) := by
    field_simp [hθ.ne']; ring
  linarith

/-- **Homogeneous Caccioppoli Inequality**: for a weak solution of `-div(a ∇u) = 0` on open `U`
and any `η ∈ C^∞_c(U)`,
`∫_U η² |∇u|² ≤ (4 n² Λ² / θ²) ∫_U |∇η|² u²`. -/
theorem caccioppoli_homogeneous {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 0)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc0 : ∀ x ∈ U, L.c x = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : L.IsWeakSolutionWithGradOn U 0 u gu)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn U η) :
    ∫ x in U, (η x) ^ 2 * (∑ i : Fin n, (gu i x) ^ 2) ≤
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) := by
  have h := L.caccioppoli_principal hU hell hbd hb0 hc0 MemLp.zero
    hsol hη
  simpa using h

/-- **General Divergence-Form Caccioppoli Inequality** (with lower-order terms `b, c`):
For any uniformly elliptic bounded operator `L` with constants `(θ, Λ, B₀, C₀)`, `f ∈ L²(U)`,
weak solution `u` of `L u = f` on open `U`, and any smooth cutoff `η ∈ C^∞_c(U)`:

`∫_U η² |∇u|² ≤ (8 n² Λ² / θ²) ∫_U |∇η|² u² + (2 n B₀² / θ² + (2 C₀ + 1) / θ) ∫_U η² u² + (1 / θ) ∫_U η² f²`. -/
theorem caccioppoli_general {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn U η) :
    ∫ x in U, (η x) ^ 2 * (∑ i : Fin n, (gu i x) ^ 2) ≤
      (8 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
      (2 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + (2 * C₀ + 1) / θ) *
        (∫ x in U, (η x) ^ 2 * (u x) ^ 2) +
      (1 / θ) * ∫ x in U, (η x) ^ 2 * (f x) ^ 2 := by
  have hθ : 0 < θ := hell.1
  have hbd' := hbd
  rcases hbd' with ⟨hΛ, hB, hC, _, _, _, ha, hb, hc⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (η x) ^ 2 * u x
  let gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j x => 2 * η x * partialDeriv j η x * u x + (η x) ^ 2 * gu j x
  have hv_h1 : HasH1GradOn U v gv := hasH1GradOn_mul_sq_smoothTest hU hη hsol.1
  have hv_supp : ∀ᵐ x ∂(volume.restrict U), x ∉ tsupport η → v x = 0 :=
    Eventually.of_forall fun x hx => by simp [v, image_eq_zero_of_notMem_tsupport hx]
  have hgv_supp : ∀ j, ∀ᵐ x ∂(volume.restrict U), x ∉ tsupport η → gv j x = 0 := fun j =>
    Eventually.of_forall fun x hx => by simp [gv, image_eq_zero_of_notMem_tsupport hx]
  have hweak := hsol.bilinearFormOn_eq_of_ae_eq_zero_outside hU hbd hf hη.2.1.isCompact hη.2.2
    hv_h1 hv_supp hgv_supp
  -- Pointwise lower bound: absorb principal cross term with θ/4 and drift term with θ/4
  have hpt : ∀ x ∈ U,
      (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) ≤
      L.bilinearIntegrand u gu v gv x +
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
        ((n : ℝ) * B₀ ^ 2 / θ + C₀) * ((η x) ^ 2 * (u x) ^ 2) := by
    intro x hx
    unfold bilinearIntegrand
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gv j x =
        (η x) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gu j x) +
        ∑ i : Fin n, ∑ j : Fin n,
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) := by
      have hterm : ∀ i j : Fin n, L.a x i j * gu i x * gv j x =
          (η x) ^ 2 * (L.a x i j * gu i x * gu j x) +
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) := fun i j => by
        simp only [gv]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hell_x : θ * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) ≤
        (η x) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gu j x) := by
      have h1 := hell.2 x hx (fun i => gu i x)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (η x))
      linarith
    have hcross : |∑ i : Fin n, ∑ j : Fin n,
        L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| ≤
        (θ / 4) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) +
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) := by
      have hstep : |∑ i : Fin n, ∑ j : Fin n,
          L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| ≤
          2 * Λ * (∑ i : Fin n, |η x * gu i x|) * (∑ j : Fin n, |partialDeriv j η x * u x|) := by
        calc |∑ i : Fin n, ∑ j : Fin n,
              L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)|
            ≤ ∑ i : Fin n, |∑ j : Fin n,
                L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                |L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                2 * Λ * |η x * gu i x| * |partialDeriv j η x * u x| := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hrew : L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x) =
                  2 * L.a x i j * (η x * gu i x) * (partialDeriv j η x * u x) := by ring
              rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
              have haij := ha x hx i j
              gcongr
          _ = 2 * Λ * (∑ i : Fin n, |η x * gu i x|) * (∑ j : Fin n, |partialDeriv j η x * u x|) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              rw [← Finset.mul_sum]
      have hy := two_mul_sum_abs_mul_sum_abs_le hΛ (by positivity : (0 : ℝ) < θ / 4)
        (fun i => η x * gu i x) (fun j => partialDeriv j η x * u x)
      have hQ1 : ∑ i : Fin n, (η x * gu i x) ^ 2 = (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      have hQ2 : ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 =
          (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
      have hconst : (n : ℝ) ^ 2 * Λ ^ 2 / (θ / 4) = 4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ := by
        field_simp [hθ.ne']
      rw [hQ1, hQ2, hconst] at hy
      exact le_trans hstep hy
    have hdrift : |∑ i : Fin n, L.b x i * gu i x * v x| ≤
        (θ / 4) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) +
        ((n : ℝ) * B₀ ^ 2 / θ) * ((η x) ^ 2 * (u x) ^ 2) := by
      have hterm : ∀ i : Fin n, |L.b x i * gu i x * v x| ≤
          (θ / 4) * (η x * gu i x) ^ 2 + (B₀ ^ 2 / θ) * (η x * u x) ^ 2 := by
        intro i
        have h1 : |L.b x i * gu i x * v x| ≤ B₀ * |η x * gu i x| * |η x * u x| := by
          have hrew : L.b x i * gu i x * v x = L.b x i * (η x * gu i x) * (η x * u x) := by
            simp only [v]; ring
          rw [hrew, abs_mul, abs_mul]
          have hbi := hb x hx i
          gcongr
        have hsq : 0 ≤ (Real.sqrt (θ / 4) * |η x * gu i x| -
            (B₀ / Real.sqrt θ) * |η x * u x|) ^ 2 := sq_nonneg _
        have hs1 : (Real.sqrt (θ / 4)) ^ 2 = θ / 4 := Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.le
        have h2eq : 2 * Real.sqrt (θ / 4) = Real.sqrt θ := by
          have : (2 * Real.sqrt (θ / 4)) ^ 2 = (Real.sqrt θ) ^ 2 := by
            calc (2 * Real.sqrt (θ / 4)) ^ 2 = 4 * (Real.sqrt (θ / 4)) ^ 2 := by ring
              _ = 4 * (θ / 4) := by rw [hs1]
              _ = θ := by ring
              _ = (Real.sqrt θ) ^ 2 := hs2.symm
          nlinarith [Real.sqrt_nonneg (θ / 4), Real.sqrt_nonneg θ]
        have hsθ_ne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
        have hcross_b : 2 * Real.sqrt (θ / 4) * (B₀ / Real.sqrt θ) = B₀ := by
          rw [h2eq]; field_simp [hsθ_ne]
        have hsq_b : (B₀ / Real.sqrt θ) ^ 2 = B₀ ^ 2 / θ := by rw [div_pow, hs2]
        have hexp : (Real.sqrt (θ / 4) * |η x * gu i x| -
            (B₀ / Real.sqrt θ) * |η x * u x|) ^ 2 =
            (θ / 4) * (η x * gu i x) ^ 2 - B₀ * |η x * gu i x| * |η x * u x| +
            (B₀ ^ 2 / θ) * (η x * u x) ^ 2 := by
          have h0 : (Real.sqrt (θ / 4) * |η x * gu i x| -
              (B₀ / Real.sqrt θ) * |η x * u x|) ^ 2 =
              (Real.sqrt (θ / 4)) ^ 2 * |η x * gu i x| ^ 2 -
              (2 * Real.sqrt (θ / 4) * (B₀ / Real.sqrt θ)) * (|η x * gu i x| * |η x * u x|) +
              (B₀ / Real.sqrt θ) ^ 2 * |η x * u x| ^ 2 := by ring
          rw [h0, hs1, hcross_b, hsq_b, sq_abs, sq_abs]
          ring
        linarith
      calc |∑ i : Fin n, L.b x i * gu i x * v x|
          ≤ ∑ i : Fin n, |L.b x i * gu i x * v x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((θ / 4) * (η x * gu i x) ^ 2 + (B₀ ^ 2 / θ) * (η x * u x) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (θ / 4) * ((η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) +
            ((n : ℝ) * B₀ ^ 2 / θ) * ((η x) ^ 2 * (u x) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            simp_rw [mul_pow, ← Finset.mul_sum]
            ring
    have hzero : -C₀ * ((η x) ^ 2 * (u x) ^ 2) ≤ L.c x * u x * v x := by
      have hrew : L.c x * u x * v x = L.c x * ((η x) ^ 2 * (u x) ^ 2) := by simp only [v]; ring
      rw [hrew]
      have hcx : -C₀ ≤ L.c x := neg_le_of_abs_le (hc x hx)
      have hsq : 0 ≤ (η x) ^ 2 * (u x) ^ 2 := by positivity
      nlinarith
    linarith [neg_abs_le (∑ i : Fin n, ∑ j : Fin n,
        L.a x i j * (η x * gu i x) * (2 * partialDeriv j η x * u x)),
      neg_abs_le (∑ i : Fin n, L.b x i * gu i x * v x)]
  -- Integrability
  obtain ⟨Cη, hCη, hη_bd⟩ := hη.exists_bound
  have hLHS_int : Integrable (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) (volume.restrict U) := by
    have hfun : (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
        fun x => ∑ i : Fin n, (η x * gu i x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.mul_sum]
    rw [hfun]
    exact integrable_finsetSum _ fun i _ =>
      (memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd (hsol.1.2 i).1).integrable_sq
  have hgradη_int : Integrable (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2)
      (volume.restrict U) := by
    have hfun : (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) =
        fun x => ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.sum_mul]
    rw [hfun]
    refine integrable_finsetSum _ fun j _ => ?_
    obtain ⟨Cd, hCd, hd_bd⟩ := (hη.partialDeriv_test j).exists_bound
    exact (memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable
      hd_bd hsol.1.1).integrable_sq
  have hηu_int : Integrable (fun x => (η x) ^ 2 * (u x) ^ 2) (volume.restrict U) := by
    have hfun : (fun x => (η x) ^ 2 * (u x) ^ 2) = fun x => (η x * u x) ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd hsol.1.1).integrable_sq
  have hηf_int : Integrable (fun x => (η x) ^ 2 * (f x) ^ 2) (volume.restrict U) := by
    have hfun : (fun x => (η x) ^ 2 * (f x) ^ 2) = fun x => (η x * f x) ^ 2 := by
      ext x; ring
    rw [hfun]
    exact (memLp_mul_of_bounded hCη hη.continuous.aestronglyMeasurable hη_bd hf).integrable_sq
  have hB_int : Integrable (L.bilinearIntegrand u gu v gv) (volume.restrict U) :=
    L.integrable_bilinearIntegrand hU.measurableSet hbd
      hsol.1.1 (fun i => (hsol.1.2 i).1) hv_h1.1 (fun j => (hv_h1.2 j).1)
  have hR_int : Integrable (fun x =>
      L.bilinearIntegrand u gu v gv x +
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
        ((n : ℝ) * B₀ ^ 2 / θ + C₀) * ((η x) ^ 2 * (u x) ^ 2)) (volume.restrict U) :=
    (hB_int.add (hgradη_int.const_mul _)).add (hηu_int.const_mul _)
  have hR12_int : Integrable (fun x =>
      L.bilinearIntegrand u gu v gv x +
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2))
      (volume.restrict U) := hB_int.add (hgradη_int.const_mul _)
  have hint := integral_mono_ae (hLHS_int.const_mul (θ / 2)) hR_int
    ((ae_restrict_mem hU.measurableSet).mono hpt)
  rw [integral_const_mul, integral_add hR12_int (hηu_int.const_mul _),
    integral_add hB_int (hgradη_int.const_mul _), integral_const_mul, integral_const_mul] at hint
  -- Bound `∫_U f v ≤ (1/2) ∫_U η² u² + (1/2) ∫_U η² f²`
  have hfv_le : L.bilinearFormOn U u gu v gv ≤
      (1 / 2) * (∫ x in U, (η x) ^ 2 * (u x) ^ 2) +
      (1 / 2) * (∫ x in U, (η x) ^ 2 * (f x) ^ 2) := by
    rw [hweak]
    have hfv_int : Integrable (fun x => f x * v x) (volume.restrict U) :=
      hf.integrable_mul hv_h1.1
    have hpt_fv : ∀ x, f x * v x ≤
        (1 / 2) * ((η x) ^ 2 * (u x) ^ 2) + (1 / 2) * ((η x) ^ 2 * (f x) ^ 2) := by
      intro x
      simp only [v]
      have hsq : 0 ≤ (η x * u x - η x * f x) ^ 2 := sq_nonneg _
      nlinarith
    have hmono := integral_mono hfv_int ((hηu_int.const_mul (1 / 2)).add (hηf_int.const_mul (1 / 2)))
      hpt_fv
    simp only [Pi.add_apply] at hmono
    rwa [integral_add (hηu_int.const_mul _) (hηf_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
  have hcomb : (θ / 2) * ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 ≤
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) +
      ((n : ℝ) * B₀ ^ 2 / θ + C₀ + 1 / 2) * (∫ x in U, (η x) ^ 2 * (u x) ^ 2) +
      (1 / 2) * (∫ x in U, (η x) ^ 2 * (f x) ^ 2) := by
    change _ ≤ L.bilinearFormOn U u gu v gv + _ + _ at hint
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 / θ by positivity)
  have hL : (2 / θ) * ((θ / 2) * ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
      ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
    field_simp [hθ.ne']
  have hC1 : (2 / θ) * (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) = 8 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 := by
    field_simp [hθ.ne']; ring
  have hC2 : (2 / θ) * ((n : ℝ) * B₀ ^ 2 / θ + C₀ + 1 / 2) =
      2 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + (2 * C₀ + 1) / θ := by
    field_simp [hθ.ne']; ring
  have hC3 : (2 / θ) * (1 / 2) = 1 / θ := by
    field_simp [hθ.ne']
  rw [hL, mul_add, mul_add, ← mul_assoc, hC1, ← mul_assoc, hC2, ← mul_assoc, hC3] at hmul2
  exact hmul2

/-- **Interior Gradient Bound on Compactly Contained Subdomains** (Caccioppoli for `W ⊂⊂ U`):
For any open `U`, compactly contained measurable subset `W` (`IsCompact (closure W)`, `closure W ⊆ U`),
and uniformly elliptic bounded `L`, there exists `C ≥ 0` (independent of `u` and `f`) such that
every weak solution of `L u = f` satisfies
`∑ i, ∫_W (∂_i u)² ≤ C * (∫_U f² + ∫_U u²)`. -/
theorem caccioppoli_general_compact {L : DivergenceEllipticOp n}
    {U W : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hW_meas : MeasurableSet W)
    (hW_comp : IsCompact (closure W)) (hWU : closure W ⊆ U)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ},
        MemLp f 2 (volume.restrict U) →
        L.IsWeakSolutionWithGradOn U f u gu →
        ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 ≤
          C * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by
  obtain ⟨η, hη, hη_nn, hη_le1, hη_one⟩ :=
    exists_smoothCutoff_of_isCompact_subset_isOpen hW_comp hU hWU
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  have hB : 0 ≤ B₀ := hbd.2.1
  have hC0 : 0 ≤ C₀ := hbd.2.2.1
  -- Bound `∑ j, (partialDeriv j η x)² ≤ M` uniformly on `ℝ^n`
  have hd_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ∑ j : Fin n, (partialDeriv j η x) ^ 2 ≤ M := by
    have hcont : Continuous (fun x => ∑ j : Fin n, (partialDeriv j η x) ^ 2) :=
      continuous_finsetSum _ fun j _ => (hη.continuous_partialDeriv j).pow 2
    obtain ⟨M, hM⟩ := hη.2.1.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport η
    · exact le_trans (le_abs_self _) (le_trans (hM x hx) (le_max_left _ _))
    · have h0 : ∀ j : Fin n, partialDeriv j η x = 0 := fun j =>
        image_eq_zero_of_notMem_tsupport fun hmem =>
          hx (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hmem)
      simp [h0]
  obtain ⟨M, hM_nn, hM_bd⟩ := hd_bd
  let C : ℝ := max
    ((8 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) * M + (2 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + (2 * C₀ + 1) / θ))
    (1 / θ)
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ 1 / θ) (le_max_right _ _),
    fun {f u gu} hf hsol => ?_⟩
  have hcacc := L.caccioppoli_general hU hell hbd hf hsol hη
  have hW_sub_U : W ⊆ U := subset_closure.trans hWU
  -- Lower bound LHS by `∑ i, ∫_W (gu i)²`
  have hLHS : ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 ≤
      ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
    have hsum_int_W : Integrable (fun x => ∑ i : Fin n, (gu i x) ^ 2) (volume.restrict W) :=
      integrable_finsetSum _ fun i _ =>
        ((hsol.1.2 i).1.mono_measure (Measure.restrict_mono hW_sub_U le_rfl)).integrable_sq
    rw [← integral_finsetSum _ fun i _ =>
      ((hsol.1.2 i).1.mono_measure (Measure.restrict_mono hW_sub_U le_rfl)).integrable_sq]
    have hη_sq_int : Integrable (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2)
        (volume.restrict U) := by
      have hfun : (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
          fun x => ∑ i : Fin n, (η x * gu i x) ^ 2 := by
        ext x; simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hfun]
      exact integrable_finsetSum _ fun i _ =>
        (memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
          (fun x => by rw [abs_of_nonneg (hη_nn x)]; exact hη_le1 x) (hsol.1.2 i).1).integrable_sq
    calc ∫ x in W, ∑ i : Fin n, (gu i x) ^ 2
        = ∫ x in W, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
          refine setIntegral_congr_fun hW_meas fun x hx => ?_
          rw [hη_one x (subset_closure hx), one_pow, one_mul]
      _ ≤ ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 :=
          setIntegral_mono_set hη_sq_int
            (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (Eventually.of_forall fun x hx => hW_sub_U hx)
  -- Upper bound each RHS integral by `∫_U u²` and `∫_U f²`
  have hI1 : ∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 ≤
      M * ∫ x in U, (u x) ^ 2 := by
    have hint1 : Integrable (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2)
        (volume.restrict U) := by
      have hfun : (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) =
          fun x => ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 := by
        ext x; simp_rw [mul_pow, ← Finset.sum_mul]
      rw [hfun]
      refine integrable_finsetSum _ fun j _ => ?_
      obtain ⟨Cd, hCd, hdb⟩ := (hη.partialDeriv_test j).exists_bound
      exact (memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable
        hdb hsol.1.1).integrable_sq
    rw [← integral_const_mul]
    exact integral_mono hint1 (hsol.1.1.integrable_sq.const_mul M) fun x =>
      mul_le_mul_of_nonneg_right (hM_bd x) (sq_nonneg _)
  have hηsq_le1 : ∀ x, (η x) ^ 2 ≤ 1 := fun x => by
    have h1 := hη_nn x; have h2 := hη_le1 x; nlinarith
  have hI2 : ∫ x in U, (η x) ^ 2 * (u x) ^ 2 ≤ ∫ x in U, (u x) ^ 2 := by
    have hint2 : Integrable (fun x => (η x) ^ 2 * (u x) ^ 2) (volume.restrict U) := by
      have hfun : (fun x => (η x) ^ 2 * (u x) ^ 2) = fun x => (η x * u x) ^ 2 := by ext x; ring
      rw [hfun]
      exact (memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
        (fun x => by rw [abs_of_nonneg (hη_nn x)]; exact hη_le1 x) hsol.1.1).integrable_sq
    exact integral_mono hint2 hsol.1.1.integrable_sq fun x => by
      nlinarith [hηsq_le1 x, sq_nonneg (u x)]
  have hI3 : ∫ x in U, (η x) ^ 2 * (f x) ^ 2 ≤ ∫ x in U, (f x) ^ 2 := by
    have hint3 : Integrable (fun x => (η x) ^ 2 * (f x) ^ 2) (volume.restrict U) := by
      have hfun : (fun x => (η x) ^ 2 * (f x) ^ 2) = fun x => (η x * f x) ^ 2 := by ext x; ring
      rw [hfun]
      exact (memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
        (fun x => by rw [abs_of_nonneg (hη_nn x)]; exact hη_le1 x) hf).integrable_sq
    exact integral_mono hint3 hf.integrable_sq fun x => by
      nlinarith [hηsq_le1 x, sq_nonneg (f x)]
  have hu2_nn : 0 ≤ ∫ x in U, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hf2_nn : 0 ≤ ∫ x in U, (f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hC_ge1 : (8 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) * M +
      (2 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + (2 * C₀ + 1) / θ) ≤ C := le_max_left _ _
  have hC_ge2 : 1 / θ ≤ C := le_max_right _ _
  have hc1_nn : 0 ≤ 8 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 := by positivity
  have hc2_nn : 0 ≤ 2 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + (2 * C₀ + 1) / θ := by positivity
  have hc3_nn : 0 ≤ 1 / θ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hI1 hc1_nn
  have h2 := mul_le_mul_of_nonneg_left hI2 hc2_nn
  have h3 := mul_le_mul_of_nonneg_left hI3 hc3_nn
  nlinarith

/-! ### Concentric-Ball Caccioppoli Inequality and Liouville Consequence -/

/-- **Concentric-Ball Caccioppoli Inequality (Squared Form)**:
For `0 ≤ r < R`, `closedBall x₀ R ⊆ U` (open `U`), uniformly elliptic bounded principal-part `L`,
`f ∈ L²(U)`, and a weak solution `u` of `-div(a ∇u) = f`:

`∑ i, ∫_{B(x₀, r)} (∂_i u)² ≤ (4 n² Λ² K² / θ² + 1 / θ) (R - r)⁻² ∫_{B(x₀, R)} u² + (1 / θ) (R - r)² ∫_{B(x₀, R)} f²`,

where `K = ballCutoffGradConst` is a universal constant independent of `n, x₀, r, R`. -/
theorem caccioppoli_concentric_balls {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 0)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc0 : ∀ x ∈ U, L.c x = 0)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hsub : closedBall x₀ R ⊆ U) :
    ∑ i : Fin n, ∫ x in ball x₀ r, (gu i x) ^ 2 ≤
      ((4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 + 1 / θ) / (R - r) ^ 2) *
        (∫ x in ball x₀ R, (u x) ^ 2) +
      ((1 / θ) * (R - r) ^ 2) * (∫ x in ball x₀ R, (f x) ^ 2) := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hR_pos : 0 < R := lt_of_le_of_lt hr hrR
  let η : EuclideanSpace ℝ (Fin n) → ℝ := ballCutoff x₀ r R
  have hη : IsSmoothTestOn U η := isSmoothTestOn_ballCutoff hr hrR hsub
  have hcacc := L.caccioppoli_principal hU hell hbd hb0 hc0 hf hsol hη
  have hbr_sub_U : ball x₀ r ⊆ U :=
    (ball_subset_ball hrR.le).trans (ball_subset_closedBall.trans hsub)
  have hbR_sub_U : ball x₀ R ⊆ U := ball_subset_closedBall.trans hsub
  -- Lower bound LHS by `∑ i, ∫_{B(x₀, r)} (gu i)²`
  have hLHS : ∑ i : Fin n, ∫ x in ball x₀ r, (gu i x) ^ 2 ≤
      ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
    rw [← integral_finsetSum _ fun i _ =>
      ((hsol.1.2 i).1.mono_measure (Measure.restrict_mono hbr_sub_U le_rfl)).integrable_sq]
    have hη_sq_int : Integrable (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2)
        (volume.restrict U) := by
      have hfun : (fun x => (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2) =
          fun x => ∑ i : Fin n, (η x * gu i x) ^ 2 := by
        ext x; simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hfun]
      exact integrable_finsetSum _ fun i _ =>
        (memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
          (fun x => by rw [abs_of_nonneg (ballCutoff_nonneg x₀ r R x)]; exact ballCutoff_le_one x₀ r R x)
          (hsol.1.2 i).1).integrable_sq
    calc ∫ x in ball x₀ r, ∑ i : Fin n, (gu i x) ^ 2
        = ∫ x in ball x₀ r, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          dsimp only [η]
          rw [ballCutoff_eq_one_of_mem_closedBall hr hrR (ball_subset_closedBall hx), one_pow, one_mul]
      _ ≤ ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 :=
          setIntegral_mono_set hη_sq_int
            (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (Eventually.of_forall fun x hx => hbr_sub_U hx)
  -- Bound `∫_U |∇η|² u² ≤ (K / (R - r))² ∫_{B(x₀, R)} u²`
  have hae_ball : (ball x₀ R : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] closedBall x₀ R :=
    ball_ae_eq_closedBall_of_pos x₀ hR_pos
  have hu2_ball_eq : ∫ x in closedBall x₀ R, (u x) ^ 2 = ∫ x in ball x₀ R, (u x) ^ 2 :=
    setIntegral_congr_set hae_ball.symm
  have hf2_ball_eq : ∫ x in closedBall x₀ R, (f x) ^ 2 = ∫ x in ball x₀ R, (f x) ^ 2 :=
    setIntegral_congr_set hae_ball.symm
  have hI_grad : ∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 ≤
      (ballCutoffGradConst ^ 2 / (R - r) ^ 2) * ∫ x in ball x₀ R, (u x) ^ 2 := by
    have hrest : ∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 =
        ∫ x in closedBall x₀ R, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2 := by
      rw [← integral_indicator hU.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext x
      by_cases hx : x ∈ closedBall x₀ R
      · simp [hx, hsub hx]
      · have hnot : x ∉ tsupport η := fun hm => hx (tsupport_ballCutoff_subset hr hrR hm)
        have h0 : ∀ j : Fin n, partialDeriv j η x = 0 := fun j =>
          image_eq_zero_of_notMem_tsupport fun hm =>
            hnot (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hm)
        simp [hx, h0]
    rw [hrest, ← hu2_ball_eq, ← integral_const_mul]
    have hint_g : Integrable (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2)
        (volume.restrict (closedBall x₀ R)) := by
      have hfun : (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (u x) ^ 2) =
          fun x => ∑ j : Fin n, (partialDeriv j η x * u x) ^ 2 := by
        ext x; simp_rw [mul_pow, ← Finset.sum_mul]
      rw [hfun]
      refine integrable_finsetSum _ fun j _ => ?_
      obtain ⟨Cd, hCd, hdb⟩ := (hη.partialDeriv_test j).exists_bound
      exact (memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable
        hdb (hsol.1.1.mono_measure (Measure.restrict_mono hsub le_rfl))).integrable_sq
    have hu_int_cB : Integrable (fun x => (u x) ^ 2) (volume.restrict (closedBall x₀ R)) :=
      (hsol.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_sq
    refine integral_mono hint_g (hu_int_cB.const_mul _) fun x => ?_
    have hbd_x : ∑ j : Fin n, (partialDeriv j η x) ^ 2 ≤ ballCutoffGradConst ^ 2 / (R - r) ^ 2 := by
      calc ∑ j : Fin n, (partialDeriv j η x) ^ 2
          ≤ ‖fderiv ℝ η x‖ ^ 2 := sum_partialDeriv_sq_le_norm_fderiv_sq
        _ ≤ (ballCutoffGradConst / (R - r)) ^ 2 := by
            have h1 : ‖fderiv ℝ η x‖ ≤ ballCutoffGradConst / (R - r) := norm_fderiv_ballCutoff_le hr hrR x
            have h2 := norm_nonneg (fderiv ℝ η x)
            nlinarith
        _ = ballCutoffGradConst ^ 2 / (R - r) ^ 2 := div_pow _ _ 2
    exact mul_le_mul_of_nonneg_right hbd_x (sq_nonneg _)
  -- Scale-invariant Young bound on `∫_U η² |u f|`:
  -- `|u f| ≤ (1 / (2 (R - r)²)) u² + ((R - r)² / 2) f²`
  have hI_uf : ∫ x in U, (η x) ^ 2 * |u x * f x| ≤
      (1 / (2 * (R - r) ^ 2)) * (∫ x in ball x₀ R, (u x) ^ 2) +
      ((R - r) ^ 2 / 2) * (∫ x in ball x₀ R, (f x) ^ 2) := by
    have hrest : ∫ x in U, (η x) ^ 2 * |u x * f x| =
        ∫ x in closedBall x₀ R, (η x) ^ 2 * |u x * f x| := by
      rw [← integral_indicator hU.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext x
      by_cases hx : x ∈ closedBall x₀ R
      · simp [hx, hsub hx]
      · have hη0 : η x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hx (tsupport_ballCutoff_subset hr hrR hm)
        simp [hx, hη0]
    rw [hrest, ← hu2_ball_eq, ← hf2_ball_eq]
    have hu_cB : MemLp u 2 (volume.restrict (closedBall x₀ R)) :=
      hsol.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hf_cB : MemLp f 2 (volume.restrict (closedBall x₀ R)) :=
      hf.mono_measure (Measure.restrict_mono hsub le_rfl)
    have huf_int : Integrable (fun x => (η x) ^ 2 * |u x * f x|) (volume.restrict (closedBall x₀ R)) := by
      have h1 : Integrable (fun x => |((η x) ^ 2 * u x) * f x|) (volume.restrict (closedBall x₀ R)) :=
        ((memLp_mul_of_bounded zero_le_one (hη.continuous.pow 2).aestronglyMeasurable
          (fun x => by
            change |(η x) ^ 2| ≤ 1
            rw [abs_of_nonneg (sq_nonneg _)]
            have h1 : 0 ≤ η x := ballCutoff_nonneg x₀ r R x
            have h2 : η x ≤ 1 := ballCutoff_le_one x₀ r R x
            nlinarith) hu_cB).integrable_mul hf_cB).abs
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hpt_uf : ∀ x, (η x) ^ 2 * |u x * f x| ≤
        (1 / (2 * (R - r) ^ 2)) * (u x) ^ 2 + ((R - r) ^ 2 / 2) * (f x) ^ 2 := by
      intro x
      have hηsq : (η x) ^ 2 ≤ 1 := by
        have h1 := ballCutoff_nonneg x₀ r R x; have h2 := ballCutoff_le_one x₀ r R x; nlinarith
      have h1 : (η x) ^ 2 * |u x * f x| ≤ |u x| * |f x| := by
        rw [← abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hηsq
      have hsq : 0 ≤ (|u x| / (R - r) - (R - r) * |f x|) ^ 2 := sq_nonneg _
      have hexp : (|u x| / (R - r) - (R - r) * |f x|) ^ 2 =
          (u x) ^ 2 / (R - r) ^ 2 - 2 * (|u x| * |f x|) + (R - r) ^ 2 * (f x) ^ 2 := by
        have hmul : (|u x| / (R - r)) * ((R - r) * |f x|) = |u x| * |f x| := by
          field_simp [hRr.ne']
        have h0 : (|u x| / (R - r) - (R - r) * |f x|) ^ 2 =
            (|u x| / (R - r)) ^ 2 - 2 * ((|u x| / (R - r)) * ((R - r) * |f x|)) +
            ((R - r) * |f x|) ^ 2 := by ring
        rw [h0, div_pow, mul_pow, hmul, sq_abs, sq_abs]
      have h2 : |u x| * |f x| ≤
          (1 / (2 * (R - r) ^ 2)) * (u x) ^ 2 + ((R - r) ^ 2 / 2) * (f x) ^ 2 := by
        have hdiv : (1 / (2 * (R - r) ^ 2)) * (u x) ^ 2 = (u x) ^ 2 / (R - r) ^ 2 / 2 := by
          field_simp [hRr.ne']
        linarith
      linarith
    have hmono := integral_mono huf_int
      ((hu_cB.integrable_sq.const_mul _).add (hf_cB.integrable_sq.const_mul _)) hpt_uf
    simp only [Pi.add_apply] at hmono
    rwa [integral_add (hu_cB.integrable_sq.const_mul _) (hf_cB.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
  have hc1_nn : 0 ≤ 4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 := by positivity
  have hc2_nn : 0 ≤ 2 / θ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hI_grad hc1_nn
  have h2 := mul_le_mul_of_nonneg_left hI_uf hc2_nn
  have hA : (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2) * (ballCutoffGradConst ^ 2 / (R - r) ^ 2) +
      (2 / θ) * (1 / (2 * (R - r) ^ 2)) =
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 + 1 / θ) / (R - r) ^ 2 := by
    field_simp [hθ.ne', hRr.ne']
  have hB : (2 / θ) * ((R - r) ^ 2 / 2) = (1 / θ) * (R - r) ^ 2 := by
    field_simp [hθ.ne']
  linear_combination hLHS + hcacc + h1 + h2 +
    (∫ x in ball x₀ R, (u x) ^ 2) * hA + (∫ x in ball x₀ R, (f x) ^ 2) * hB

/-- **Concentric-Ball Caccioppoli Inequality (`L²`-Norm Form)**:
`‖∇u‖_{L²(B_r)} ≤ C(θ, Λ, n) * ((R - r)⁻¹ ‖u‖_{L²(B_R)} + (R - r) ‖f‖_{L²(B_R)})`. -/
theorem caccioppoli_concentric_balls_L2 {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 0)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc0 : ∀ x ∈ U, L.c x = 0)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hsub : closedBall x₀ R ⊆ U) :
    Real.sqrt (∑ i : Fin n, ∫ x in ball x₀ r, (gu i x) ^ 2) ≤
      Real.sqrt (4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 + 1 / θ) *
        ((R - r)⁻¹ * Real.sqrt (∫ x in ball x₀ R, (u x) ^ 2) +
          (R - r) * Real.sqrt (∫ x in ball x₀ R, (f x) ^ 2)) := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hsq := L.caccioppoli_concentric_balls hU hell hbd hb0 hc0 hf hsol hr hrR hsub
  set C0 : ℝ := 4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 + 1 / θ
  have hC0_nn : 0 ≤ C0 := by positivity
  have h1θ_le : 1 / θ ≤ C0 := by
    have : 0 ≤ 4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 := by positivity
    linarith
  set Au : ℝ := Real.sqrt (∫ x in ball x₀ R, (u x) ^ 2)
  set Af : ℝ := Real.sqrt (∫ x in ball x₀ R, (f x) ^ 2)
  have hAu_nn : 0 ≤ Au := Real.sqrt_nonneg _
  have hAf_nn : 0 ≤ Af := Real.sqrt_nonneg _
  have hAu_sq : Au ^ 2 = ∫ x in ball x₀ R, (u x) ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hAf_sq : Af ^ 2 = ∫ x in ball x₀ R, (f x) ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt C0 * ((R - r)⁻¹ * Au + (R - r) * Af) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  have hexp : (Real.sqrt C0 * ((R - r)⁻¹ * Au + (R - r) * Af)) ^ 2 =
      C0 * ((R - r)⁻¹ ^ 2 * Au ^ 2 + 2 * (Au * Af) + (R - r) ^ 2 * Af ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hC0_nn]
    have hmul : (R - r)⁻¹ * (R - r) = 1 := inv_mul_cancel₀ hRr.ne'
    have h0 : ((R - r)⁻¹ * Au + (R - r) * Af) ^ 2 =
        (R - r)⁻¹ ^ 2 * Au ^ 2 + 2 * ((R - r)⁻¹ * (R - r)) * (Au * Af) +
        (R - r) ^ 2 * Af ^ 2 := by ring
    rw [h0, hmul, mul_one]
  rw [hexp, hAu_sq, hAf_sq]
  have hcross_nn : 0 ≤ 2 * (Au * Af) := by positivity
  have hterm1 : (C0 / (R - r) ^ 2) * (∫ x in ball x₀ R, (u x) ^ 2) =
      C0 * ((R - r)⁻¹ ^ 2 * ∫ x in ball x₀ R, (u x) ^ 2) := by
    rw [inv_pow]; ring
  have hterm2 : (1 / θ) * (R - r) ^ 2 * (∫ x in ball x₀ R, (f x) ^ 2) ≤
      C0 * ((R - r) ^ 2 * ∫ x in ball x₀ R, (f x) ^ 2) := by
    have hnn : 0 ≤ (R - r) ^ 2 * ∫ x in ball x₀ R, (f x) ^ 2 :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    nlinarith
  nlinarith

/-- **Global-`H¹` Liouville Consequence of Caccioppoli**:
If `u` is a global `H¹(ℝ^n)` weak solution of `-div(a ∇u) = 0` on `ℝ^n` (`U = Set.univ`)
satisfying `R⁻² ∫_{B(0, 2R)} u² → 0` as `R → ∞`, then `∇u = 0` almost everywhere on `ℝ^n`.
(Note that `IsWeakSolutionWithGradOn Set.univ` already assumes global `H¹(ℝ^n)` membership, so
`caccioppoli_liouville_L2` below discharges the growth hypothesis automatically.) -/
theorem caccioppoli_liouville_grad_zero {L : DivergenceEllipticOp n}
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn Set.univ θ)
    (hbd : L.IsBoundedCoeffsOn Set.univ Λ 0 0)
    (hb0 : ∀ x, ∀ i, L.b x i = 0) (hc0 : ∀ x, L.c x = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : L.IsWeakSolutionWithGradOn Set.univ 0 u gu)
    (hgrow : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R),
      (u x) ^ 2) atTop (𝓝 0)) :
    ∀ i : Fin n, gu i =ᵐ[volume] 0 := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  -- For every fixed radius `r > 0`, show `∫_{B(0, r)} (gu i)² = 0` by letting `R → ∞`
  have hball_zero : ∀ r : ℝ, 0 < r → ∀ i : Fin n, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
      (gu i x) ^ 2 = 0 := by
    intro r hr i
    have hnn : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, (gu i x) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    -- For all `R ≥ r`, `∫_{B(0, r)} (gu i)² ≤ ∫_{B(0, R)} |∇u|² ≤ C * R⁻² ∫_{B(0, 2R)} u²`
    set C0 : ℝ := 4 * (n : ℝ) ^ 2 * Λ ^ 2 * ballCutoffGradConst ^ 2 / θ ^ 2 + 1 / θ
    have hle_ev : ∀ᶠ R : ℝ in atTop,
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, (gu i x) ^ 2 ≤
        C0 * (R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2) := by
      filter_upwards [eventually_ge_atTop r] with R hR
      have hR_pos : 0 < R := lt_of_lt_of_le hr hR
      have h2R : R < 2 * R := by linarith
      have hcacc := L.caccioppoli_concentric_balls isOpen_univ hell hbd
        (fun x _ => hb0 x) (fun x _ => hc0 x)
        MemLp.zero hsol (x₀ := 0) hR_pos.le h2R (subset_univ _)
      have hsub_r : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, (gu i x) ^ 2 ≤
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (gu i x) ^ 2 :=
        setIntegral_mono_set
          ((hsol.1.2 i).1.integrable_sq.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun x hx => ball_subset_ball hR hx)
      have hsingle : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (gu i x) ^ 2 ≤
          ∑ j : Fin n, ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (gu j x) ^ 2 :=
        Finset.single_le_sum
          (f := fun j => ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, (gu j x) ^ 2)
          (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
      have hzero_f : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 = 0 := by
        simp
      rw [hzero_f, mul_zero, add_zero] at hcacc
      have hden : 2 * R - R = R := by ring
      rw [hden] at hcacc
      have hrew : C0 / R ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2 =
          C0 * (R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2) := by
        rw [inv_pow]; ring
      linarith
    have hrhs_tend : Tendsto (fun R : ℝ =>
        C0 * (R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2))
        atTop (𝓝 0) := by
      simpa using hgrow.const_mul C0
    have hle0 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, (gu i x) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend hle_ev
    linarith
  -- Exhaust `ℝ^n` by `ball 0 (m + 1)` for `m : ℕ`
  intro i
  have hball_ae : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))),
      gu i x = 0 := by
    intro m
    have h0 := hball_zero ((m : ℝ) + 1) (by positivity) i
    have hint : Integrable (fun x => (gu i x) ^ 2)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))) :=
      (hsol.1.2 i).1.integrable_sq.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
    have hae_sq : (fun x => (gu i x) ^ 2) =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
    filter_upwards [hae_sq] with x hx
    exact sq_eq_zero_iff.mp hx
  have hnull : ∀ m : ℕ, volume {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) | gu i x ≠ 0} = 0 := by
    intro m
    have h := hball_ae m
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h
    convert h using 2
    ext x; simp
  have hunion : {x : EuclideanSpace ℝ (Fin n) | gu i x ≠ 0} =
      ⋃ m : ℕ, {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) | gu i x ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_ball, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact ⟨m, by linarith, hx⟩
    · rintro ⟨_, _, hx⟩; exact hx
  rw [Filter.EventuallyEq, ae_iff]
  change volume {x : EuclideanSpace ℝ (Fin n) | ¬ gu i x = 0} = 0
  have hset : {x : EuclideanSpace ℝ (Fin n) | ¬ gu i x = 0} =
      {x : EuclideanSpace ℝ (Fin n) | gu i x ≠ 0} := rfl
  rw [hset, hunion]
  exact measure_iUnion_null hnull

/-- **Global `L²`-Liouville Theorem**: Any global weak solution `u ∈ H¹(ℝ^n)` of `-div(a ∇u) = 0`
has zero weak gradient almost everywhere. -/
theorem caccioppoli_liouville_L2 {L : DivergenceEllipticOp n}
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn Set.univ θ)
    (hbd : L.IsBoundedCoeffsOn Set.univ Λ 0 0)
    (hb0 : ∀ x, ∀ i, L.b x i = 0) (hc0 : ∀ x, L.c x = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : L.IsWeakSolutionWithGradOn Set.univ 0 u gu) :
    ∀ i : Fin n, gu i =ᵐ[volume] 0 := by
  refine L.caccioppoli_liouville_grad_zero hell hbd hb0 hc0 hsol ?_
  have hu2_int : Integrable (fun x => (u x) ^ 2) volume := by
    simpa [Measure.restrict_univ] using hsol.1.1.integrable_sq
  have hbd_ev : ∀ᶠ R : ℝ in atTop,
      0 ≤ R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2 ∧
      R⁻¹ ^ 2 * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), (u x) ^ 2 ≤
        R⁻¹ ^ 2 * ∫ x, (u x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    refine ⟨mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hu2_int (Eventually.of_forall fun _ => sq_nonneg _))
        (sq_nonneg _)⟩
  have hinv_zero : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∫ x, (u x) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun R : ℝ => R⁻¹ ^ 2) atTop (𝓝 (0 ^ 2)) := h1.pow 2
    rw [zero_pow two_ne_zero] at h2
    simpa using h2.mul_const (∫ x, (u x) ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero
    (hbd_ev.mono fun _ h => h.1) (hbd_ev.mono fun _ h => h.2)

end DivergenceEllipticOp

end TruthMines.Core.Analysis.EllipticRegularity
