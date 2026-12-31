/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.Core.Analysis.EllipticRegularity.Caccioppoli
public import TruthMines.Core.Analysis.EllipticRegularity.DifferenceQuotients

@[expose] public section

/-!
# Interior `H²` Elliptic Regularity for Uniformly Elliptic Divergence-Form PDEs

This module establishes interior `H²` regularity and quantitative `H²` a priori estimates for
weak solutions of uniformly elliptic second-order divergence-form PDEs
`-∑_{i,j} ∂_j (a_{ij} ∂_i u) + ∑_i b_i ∂_i u + c u = f` on arbitrary open sets
`U ⊆ EuclideanSpace ℝ (Fin n)`, following L. C. Evans, *Partial Differential Equations*
(2nd ed., AMS, 2010, §6.3.1, Theorem 1) and D. Gilbarg & N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Springer, 2001, §8.3, Theorem 8.8):

* `isLocallyLipschitz_of_contDiffOn_one`: on any open set `U` (not necessarily convex),
  `C¹(U)` principal coefficients are uniformly Lipschitz on every closed ball of radius `δ`
  centered in a compact `K ⊆ U` (when `∀ x ∈ K, closedBall x (2 * δ) ⊆ U`).
* `DivergenceEllipticOp.diffQuot_grad_L2_bound_principal`: Nirenberg's difference-quotient test
  `v = -D_k^{-h}(η² D_k^h u)` yields uniform `L²` bounds on `η |D_k^h (∇u)|` for all
  `0 < |h| < δ / 2`, independent of `h`.
* **Special case of Gilbarg–Trudinger Theorem 8.8** (`DivergenceEllipticOp.interior_H2_regularity_of_lipschitz`):
  if `L` is uniformly elliptic and bounded with uniformly Lipschitz principal coefficients
  `a_{ij}` on `U`, then every weak solution `u ∈ H¹(U)` of `L u = f ∈ L²(U)` lies in
  `H²(V)` on every compactly contained open `V ⊂⊂ U`, with the quantitative interior `H²`
  estimate `‖u‖²_{H²(V)} ≤ C (‖f‖²_{L²(U)} + ‖u‖²_{L²(U)})` (with `C` independent of `u, f`).
* **Evans §6.3.1, Theorem 1** (`DivergenceEllipticOp.interior_H2_regularity_evans`,
  `DivergenceEllipticOp.memH2LocOn_of_weakSolution`):
  if `L` is uniformly elliptic and bounded with `a_{ij} ∈ C¹(U)` and `f ∈ L²(U)`, then every
  weak solution `u` lies in `H²_loc(U)`, and on every compactly contained open `V ⊂⊂ U` there is
  a constant `C ≥ 0` (independent of `u` and `f`) such that
  `‖u‖²_{H²(V)} ≤ C (‖f‖²_{L²(U)} + ‖u‖²_{L²(U)})`.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace TruthMines.Core.Analysis.EllipticRegularity

variable {n : ℕ}

/-! ### 1. Elementary Algebraic and Local-Lipschitz Helpers -/

/-- Bilinear Young inequality: if `c, X, Y ≥ 0`, `α > 0`, and `A, B ≥ 0` with `A² ≤ n X`,
`B² ≤ n Y`, then `c * A * B ≤ α * X + (n² * c² / (4 * α)) * Y`. -/
private lemma young_bilinear_fin {c α A B X Y : ℝ}
    (hc : 0 ≤ c) (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hAX : A ^ 2 ≤ (n : ℝ) * X) (hBY : B ^ 2 ≤ (n : ℝ) * Y) :
    c * A * B ≤ α * X + ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y := by
  have hAB2 : (c * A * B) ^ 2 ≤ (n : ℝ) ^ 2 * c ^ 2 * X * Y := by
    have hmul : A ^ 2 * B ^ 2 ≤ ((n : ℝ) * X) * ((n : ℝ) * Y) :=
      mul_le_mul hAX hBY (sq_nonneg B) (mul_nonneg (Nat.cast_nonneg n) hX)
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    have h1 : c ^ 2 * (A ^ 2 * B ^ 2) ≤ c ^ 2 * (((n : ℝ) * X) * ((n : ℝ) * Y)) :=
      mul_le_mul_of_nonneg_left hmul hc2
    calc (c * A * B) ^ 2 = c ^ 2 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ c ^ 2 * (((n : ℝ) * X) * ((n : ℝ) * Y)) := h1
      _ = (n : ℝ) ^ 2 * c ^ 2 * X * Y := by ring
  have hRHS_nn : 0 ≤ α * X + ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y := by positivity
  have hsq : (c * A * B) ^ 2 ≤ (α * X + ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y) ^ 2 := by
    have hdiff : (α * X + ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y) ^ 2 -
        (n : ℝ) ^ 2 * c ^ 2 * X * Y =
        (α * X - ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y) ^ 2 := by
      field_simp [hα.ne']; ring
    nlinarith [sq_nonneg (α * X - ((n : ℝ) ^ 2 * c ^ 2 / (4 * α)) * Y)]
  have hLHS_nn : 0 ≤ c * A * B := by positivity
  nlinarith

/-- Multiplication by a bounded measurable function on `U` preserves `MemLp _ 2 (volume.restrict U)`. -/
private lemma memLp_mul_of_bounded_on {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {M : ℝ} {m u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict U))
    (hm_bd : ∀ x ∈ U, |m x| ≤ M)
    (hu : MemLp u 2 (volume.restrict U)) :
    MemLp (fun x => m x * u x) 2 (volume.restrict U) := by
  refine (hu.norm.const_mul M).mono' (hm_meas.mul hu.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' hU]
  exact Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm_bd x hx) (abs_nonneg _)

/-- Negation preserves `HasH1GradOn`. -/
lemma HasH1GradOn.neg {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasH1GradOn U u gu) :
    HasH1GradOn U (fun x => -u x) (fun j x => -gu j x) :=
  ⟨hu.1.neg, fun j => ⟨(hu.2 j).1.neg, (hu.2 j).2.neg⟩⟩

/-- On any open set `U` (not necessarily convex), if `a_{ij} ∈ C¹(U)` for all `i, j`, and `K ⊆ U`
is compact with `∀ x ∈ K, closedBall x (2 * δ) ⊆ U` (`δ > 0`), then there exists `M ≥ 0` such that
`|a y i j - a x i j| ≤ M * ‖y - x‖` for all `x ∈ K`, `y ∈ closedBall x δ`, and `i, j`. -/
theorem isLocallyLipschitz_of_contDiffOn_one
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    {a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
    (ha : ∀ i j : Fin n, ContDiffOn ℝ 1 (fun x => a x i j) U)
    {δ : ℝ} (hδ : 0 < δ) (hK2δ : ∀ x ∈ K, closedBall x (2 * δ) ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ K, ∀ y ∈ closedBall x δ, ∀ i j : Fin n,
        |a y i j - a x i j| ≤ M * ‖y - x‖ := by
  by_cases hKne : K.Nonempty
  · let K' : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening δ K
    have hK'_comp : IsCompact K' := hK.cthickening
    have hK'_sub : K' ⊆ U := by
      intro z hz
      rw [Metric.mem_cthickening_iff] at hz
      have hlt : Metric.infEDist z K < ENNReal.ofReal (2 * δ) :=
        lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨x, hxK, hdist⟩ := (Metric.infEDist_lt_iff).mp hlt
      refine hK2δ x hxK ?_
      rw [mem_closedBall]
      rw [edist_dist] at hdist
      exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hdist).le
    have hbd_ij : ∀ p : Fin n × Fin n, ∃ M_p : ℝ, 0 ≤ M_p ∧
        ∀ z ∈ K', ‖fderiv ℝ (fun w => a w p.1 p.2) z‖ ≤ M_p := by
      intro p
      have hcont_fd : ContinuousOn (fun z => fderiv ℝ (fun w => a w p.1 p.2) z) U := by
        have h1 : ContinuousOn (fderivWithin ℝ (fun w => a w p.1 p.2) U) U :=
          (ha p.1 p.2).continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
        exact h1.congr fun z hz => (fderivWithin_of_isOpen hU hz).symm
      have hcont_norm : ContinuousOn (fun z => ‖fderiv ℝ (fun w => a w p.1 p.2) z‖) K' :=
        (hcont_fd.mono hK'_sub).norm
      obtain ⟨C, hC⟩ := hK'_comp.exists_bound_of_continuousOn hcont_norm
      refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
      have h1 := hC z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1 (le_max_left _ _)
    choose Mf hMf_nn hMf_bd using hbd_ij
    let M : ℝ := ∑ p : Fin n × Fin n, Mf p
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => hMf_nn p
    refine ⟨M, hM_nn, fun x hxK y hy i j => ?_⟩
    have hball_sub_K' : closedBall x δ ⊆ K' := by
      intro z hz
      rw [Metric.mem_cthickening_iff]
      refine le_trans (Metric.infEDist_le_edist_of_mem hxK) ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)
    have hdiff : ∀ z ∈ closedBall x δ, DifferentiableAt ℝ (fun w => a w i j) z := fun z hz =>
      ((ha i j).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hK'_sub (hball_sub_K' hz)))
    have hbound_z : ∀ z ∈ closedBall x δ, ‖fderiv ℝ (fun w => a w i j) z‖ ≤ M := fun z hz =>
      le_trans (hMf_bd (i, j) z (hball_sub_K' hz))
        (Finset.single_le_sum (f := Mf) (fun p _ => hMf_nn p) (Finset.mem_univ (i, j)))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound_z
      (convex_closedBall x δ) (mem_closedBall_self hδ.le) hy
    simpa only [Real.norm_eq_abs] using hmvt
  · refine ⟨0, le_rfl, fun x hx => False.elim (hKne ⟨x, hx⟩)⟩

/-! ### 2. Principal-Part Uniform Difference-Quotient Energy Estimate -/

/-- Pointwise algebraic lower bound for the Nirenberg difference-quotient integrand
`∑ i j, (A_{ij} D_i + DA_{ij} g_i) * (η² D_j + 2 η dη_j Du)`. -/
private lemma diffQuot_integrand_pointwise_lower
    {θ Λ M ηVal Du : ℝ} (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hη_nn : 0 ≤ ηVal) (hη_le : ηVal ≤ 1)
    {A DA : Fin n → Fin n → ℝ} {D g dη : Fin n → ℝ}
    (hell : θ * (∑ i : Fin n, (D i) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, A i j * D i * D j)
    (hA_bd : ∀ i j : Fin n, |A i j| ≤ Λ)
    (hDA_bd : ∀ i j : Fin n, |DA i j| ≤ M) :
    (θ / 2) * (ηVal ^ 2 * ∑ i : Fin n, (D i) ^ 2) -
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
        ((∑ j : Fin n, (dη j) ^ 2) * Du ^ 2) -
      ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) *
        (∑ i : Fin n, (g i) ^ 2) ≤
    ∑ i : Fin n, ∑ j : Fin n,
      (A i j * D i + DA i j * g i) * (2 * ηVal * dη j * Du + ηVal ^ 2 * D j) := by
  let X : ℝ := ηVal ^ 2 * ∑ i : Fin n, (D i) ^ 2
  let Y : ℝ := (∑ j : Fin n, (dη j) ^ 2) * Du ^ 2
  let Z : ℝ := ηVal ^ 2 * ∑ i : Fin n, (g i) ^ 2
  have hX_nn : 0 ≤ X := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY_nn : 0 ≤ Y := mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hZ_nn : 0 ≤ Z := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hZ_le : Z ≤ ∑ i : Fin n, (g i) ^ 2 := by
    have hη2 : ηVal ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hη2
  let T1 : ℝ := ηVal ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * D i * D j
  let T2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j * D i * (2 * ηVal * dη j * Du)
  let T3 : ℝ := ∑ i : Fin n, ∑ j : Fin n, DA i j * g i * (ηVal ^ 2 * D j)
  let T4 : ℝ := ∑ i : Fin n, ∑ j : Fin n, DA i j * g i * (2 * ηVal * dη j * Du)
  have hexp : ∑ i : Fin n, ∑ j : Fin n,
      (A i j * D i + DA i j * g i) * (2 * ηVal * dη j * Du + ηVal ^ 2 * D j) =
      T1 + T2 + T3 + T4 := by
    simp only [T1, T2, T3, T4, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hT1 : θ * X ≤ T1 := by
    have hmul := mul_le_mul_of_nonneg_left hell (sq_nonneg ηVal)
    calc θ * X = ηVal ^ 2 * (θ * ∑ i : Fin n, (D i) ^ 2) := by ring
      _ ≤ T1 := hmul
  let AD : ℝ := ∑ i : Fin n, |ηVal * D i|
  let Aη : ℝ := ∑ j : Fin n, |dη j * Du|
  let Ag : ℝ := ∑ i : Fin n, |ηVal * g i|
  have hAD_sq : AD ^ 2 ≤ (n : ℝ) * X := by
    calc AD ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (ηVal * D i) ^ 2 := (by simpa [AD, Finset.card_univ, Fintype.card_fin] using DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ (fun i => ηVal * D i))
      _ = (n : ℝ) * X := by simp only [X, mul_pow, ← Finset.mul_sum]
  have hAη_sq : Aη ^ 2 ≤ (n : ℝ) * Y := by
    calc Aη ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (dη j * Du) ^ 2 := (by simpa [Aη, Finset.card_univ, Fintype.card_fin] using DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ (fun j => dη j * Du))
      _ = (n : ℝ) * Y := by simp only [Y, mul_pow, ← Finset.sum_mul]
  have hAg_sq : Ag ^ 2 ≤ (n : ℝ) * Z := by
    calc Ag ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (ηVal * g i) ^ 2 := (by simpa [Ag, Finset.card_univ, Fintype.card_fin] using DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ (fun i => ηVal * g i))
      _ = (n : ℝ) * Z := by simp only [Z, mul_pow, ← Finset.mul_sum]
  have hAD_nn : 0 ≤ AD := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAη_nn : 0 ≤ Aη := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAg_nn : 0 ≤ Ag := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Bound `|T2| ≤ (θ / 4) * X + (4 n² Λ² / θ) * Y`
  have hT2 : |T2| ≤ (θ / 4) * X + (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ) * Y := by
    have habs : |T2| ≤ (2 * Λ) * AD * Aη := by
      calc |T2| ≤ ∑ i : Fin n, |∑ j : Fin n, A i j * D i * (2 * ηVal * dη j * Du)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * D i * (2 * ηVal * dη j * Du)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * Λ * |ηVal * D i| * |dη j * Du| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hrew : |A i j * D i * (2 * ηVal * dη j * Du)| =
                2 * |A i j| * |ηVal * D i| * |dη j * Du| := by
              simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]; ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hA_bd i j) (by norm_num)) (abs_nonneg _))
              (abs_nonneg _)
        _ = (2 * Λ) * AD * Aη := by
            simp only [AD, Aη, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
    have hy := young_bilinear_fin (n := n) (c := 2 * Λ) (α := θ / 4)
      (by positivity) (by positivity) hAD_nn hAη_nn hX_nn hY_nn hAD_sq hAη_sq
    have hconst : (n : ℝ) ^ 2 * (2 * Λ) ^ 2 / (4 * (θ / 4)) = 4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ := by
      field_simp [hθ.ne']; ring
    rw [hconst] at hy
    exact le_trans habs hy
  -- Bound `|T3| ≤ (θ / 4) * X + (n² M² / θ) * Z`
  have hT3 : |T3| ≤ (θ / 4) * X + ((n : ℝ) ^ 2 * M ^ 2 / θ) * Z := by
    have habs : |T3| ≤ M * AD * Ag := by
      calc |T3| ≤ ∑ i : Fin n, |∑ j : Fin n, DA i j * g i * (ηVal ^ 2 * D j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |DA i j * g i * (ηVal ^ 2 * D j)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, M * |ηVal * D j| * |ηVal * g i| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hrew : |DA i j * g i * (ηVal ^ 2 * D j)| =
                |DA i j| * |ηVal * D j| * |ηVal * g i| := by
              simp only [sq, abs_mul]; ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hDA_bd i j) (abs_nonneg _)) (abs_nonneg _)
        _ = M * AD * Ag := by
            simp only [AD, Ag, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have hy := young_bilinear_fin (n := n) (c := M) (α := θ / 4)
      hM (by positivity) hAD_nn hAg_nn hX_nn hZ_nn hAD_sq hAg_sq
    have hconst : (n : ℝ) ^ 2 * M ^ 2 / (4 * (θ / 4)) = (n : ℝ) ^ 2 * M ^ 2 / θ := by
      field_simp [hθ.ne']
    rw [hconst] at hy
    exact le_trans habs hy
  -- Bound `|T4| ≤ (n M) * Z + (n M) * Y`
  have hT4 : |T4| ≤ (n : ℝ) * M * Z + (n : ℝ) * M * Y := by
    have habs : |T4| ≤ (2 * M) * Ag * Aη := by
      calc |T4| ≤ ∑ i : Fin n, |∑ j : Fin n, DA i j * g i * (2 * ηVal * dη j * Du)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |DA i j * g i * (2 * ηVal * dη j * Du)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, 2 * M * |ηVal * g i| * |dη j * Du| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hrew : |DA i j * g i * (2 * ηVal * dη j * Du)| =
                2 * |DA i j| * |ηVal * g i| * |dη j * Du| := by
              simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]; ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hDA_bd i j) (by norm_num)) (abs_nonneg _))
              (abs_nonneg _)
        _ = (2 * M) * Ag * Aη := by
            simp only [Ag, Aη, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
    have hsq : ((2 * M) * Ag * Aη) ^ 2 ≤ ((n : ℝ) * M * Z + (n : ℝ) * M * Y) ^ 2 := by
      have hmul : Ag ^ 2 * Aη ^ 2 ≤ ((n : ℝ) * Z) * ((n : ℝ) * Y) :=
        mul_le_mul hAg_sq hAη_sq (sq_nonneg Aη) (mul_nonneg (Nat.cast_nonneg n) hZ_nn)
      have h1 : (2 * M) ^ 2 * (Ag ^ 2 * Aη ^ 2) ≤ (2 * M) ^ 2 * (((n : ℝ) * Z) * ((n : ℝ) * Y)) :=
        mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      nlinarith [sq_nonneg ((n : ℝ) * M * Z - (n : ℝ) * M * Y)]
    have h1 : (2 * M) * Ag * Aη ≤ (n : ℝ) * M * Z + (n : ℝ) * M * Y := by
      nlinarith [show 0 ≤ (2 * M) * Ag * Aη by positivity,
        show 0 ≤ (n : ℝ) * M * Z + (n : ℝ) * M * Y by positivity]
    exact le_trans habs h1
  have hneg2 : -|T2| ≤ T2 := neg_abs_le T2
  have hneg3 : -|T3| ≤ T3 := neg_abs_le T3
  have hneg4 : -|T4| ≤ T4 := neg_abs_le T4
  have hZ_mul : ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) * Z ≤
      ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) * ∑ i : Fin n, (g i) ^ 2 :=
    mul_le_mul_of_nonneg_left hZ_le (by positivity)
  rw [hexp]
  dsimp only [X, Y, Z] at hT1 hT2 hT3 hT4 hZ_mul
  linarith

/-- **Uniform Difference-Quotient `L²` Energy Estimate for Principal-Part Operators**
(Evans §6.3.1, Step 2; Gilbarg–Trudinger Theorem 8.8, key step):
let `L` be a uniformly elliptic (`θ > 0`), bounded (`Λ ≥ 0`) principal-part divergence operator
(`b = 0, c = 0`) on open `U ⊆ ℝ^n`, and let `u` be a weak solution of `L u = f ∈ L²(U)` with weak
gradient `gu`. For any smooth cutoff `η ∈ C^∞_c(U)` with `0 ≤ η ≤ 1`, `∑_j (∂_j η)² ≤ G²`,
`∀ x ∈ tsupport η, closedBall x δ ⊆ U`, and local Lipschitz constant `M ≥ 0` of `a` on
`closedBall x δ` for `x ∈ tsupport η`, every `k : Fin n` and every `0 < |h| < δ / 2` satisfy

`∫_U η² ∑_i (D_k^h (gu i))² ≤ (8 / θ²) ∫_U f² + C(n, θ, Λ, M, G) ∑_i ∫_U (gu i)²`,

uniformly in `h`. -/
theorem DivergenceEllipticOp.diffQuot_grad_L2_bound_principal
    {L : DivergenceEllipticOp n} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ : ℝ} (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 0)
    (hb0 : ∀ x ∈ U, ∀ i : Fin n, L.b x i = 0) (hc0 : ∀ x ∈ U, L.c x = 0)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn U η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ 1)
    {G : ℝ} (hgradη : ∀ x, ∑ j : Fin n, (partialDeriv j η x) ^ 2 ≤ G ^ 2)
    {δ M : ℝ} (hM : 0 ≤ M)
    (hηδ : ∀ x ∈ tsupport η, closedBall x δ ⊆ U)
    (hLip : ∀ x ∈ tsupport η, ∀ y ∈ closedBall x δ, ∀ i j : Fin n,
      |L.a y i j - L.a x i j| ≤ M * ‖y - x‖)
    (k : Fin n) {h : ℝ} (hh : h ≠ 0) (hhδ : |h| < δ / 2) :
    ∫ x in U, (η x) ^ 2 * (∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) ≤
      (8 / θ ^ 2) * (∫ x in U, (f x) ^ 2) +
      ((16 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ + 4) * G ^ 2 +
        4 * (n : ℝ) ^ 2 * M ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ) *
        (∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  have hbd' := hbd
  rcases hbd' with ⟨_, _, _, hma, _, _, ha, _, _⟩
  have hδ_pos : 0 < δ := by linarith [abs_nonneg h]
  have hhδ_lt : |h| < δ := by linarith [abs_nonneg h]
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport η
  have hK_comp : IsCompact K := hη.2.1
  have hKU : K ⊆ U := hη.2.2
  -- Shifted open domain `W = {x ∈ U | x + h e_k ∈ U}` containing `K`
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun x => x + h • stdBasis k) ⁻¹' U
  have hW_open : IsOpen W := hU.inter (hU.preimage (continuous_id.add continuous_const))
  have hWU : W ⊆ U := Set.inter_subset_left
  have hW_shift : ∀ x ∈ W, x + h • stdBasis k ∈ U := fun _ hx => hx.2
  have hKW : K ⊆ W := by
    intro x hx
    refine ⟨hKU hx, hηδ x hx ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have : x + h • stdBasis k - x = h • stdBasis k := by abel
    rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
    exact hhδ_lt.le
  have hηW : IsSmoothTestOn W η := ⟨hη.1, hη.2.1, hKW⟩
  -- `D_k^h u ∈ H¹(W)` with gradient `D_k^h (gu j)`
  have hDu_h1W : HasH1GradOn W (diffQuot k h u) (fun j => diffQuot k h (gu j)) :=
    ⟨memLp_diffQuot hU.measurableSet hW_open.measurableSet hsol.1.1 hWU hW_shift,
      fun j => ⟨memLp_diffQuot hU.measurableSet hW_open.measurableSet (hsol.1.2 j).1 hWU hW_shift,
        hasWeakPartialDerivOn_diffQuot hW_open (hsol.1.2 j).2 hWU hW_shift⟩⟩
  -- Cutoff product `w = η² D_k^h u` and its weak gradient `gw`
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (η x) ^ 2 * diffQuot k h u x
  let gw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j x => 2 * η x * partialDeriv j η x * diffQuot k h u x + (η x) ^ 2 * diffQuot k h (gu j) x
  have hw_h1W : HasH1GradOn W w gw := hasH1GradOn_mul_sq_smoothTest hW_open hηW hDu_h1W
  have hw_zero : ∀ᵐ x ∂volume, x ∉ K → w x = 0 :=
    Eventually.of_forall fun x hx => by
      simp [w, image_eq_zero_of_notMem_tsupport hx]
  have hgw_zero : ∀ j : Fin n, ∀ᵐ x ∂volume, x ∉ K → gw j x = 0 := fun j =>
    Eventually.of_forall fun x hx => by
      have h1 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [gw, h1]
  have hw_h1U : HasH1GradOn U w gw := by
    refine ⟨(memLp_univ_of_ae_zero_outside hW_open.measurableSet hKW hw_h1W.1 hw_zero).mono_measure
        Measure.restrict_le_self, fun j => ?_⟩
    exact ⟨(memLp_univ_of_ae_zero_outside hW_open.measurableSet hKW (hw_h1W.2 j).1
        (hgw_zero j)).mono_measure Measure.restrict_le_self,
      (hasWeakPartialDerivOn_univ_of_ae_zero_outside hW_open hK_comp hKW (hw_h1W.2 j).2
        hw_zero (hgw_zero j)).mono (subset_univ U)⟩
  -- Nirenberg test function `v = -D_k^{-h} w` with gradient `gv j = -D_k^{-h} (gw j)`
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => -diffQuot k (-h) w x
  let gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => -diffQuot k (-h) (gw j) x
  have hnegh_lt : |-h| < δ := by rwa [abs_neg]
  obtain ⟨hdw_h1, hdw_supp, hdgw_supp⟩ :=
    hasH1GradOn_diffQuot_of_compact_support hU hK_comp hw_h1U hnegh_lt hηδ hw_zero hgw_zero k
  let K' : Set (EuclideanSpace ℝ (Fin n)) := K ∪ (fun y => y - (-h) • stdBasis k) '' K
  have hK'_comp : IsCompact K' := isCompact_diffQuotSupport hK_comp k (-h)
  have hK'_sub : K' ⊆ U := diffQuotSupport_subset hnegh_lt.le hηδ k
  have hv_h1 : HasH1GradOn U v gv := hdw_h1.neg
  have hv_supp : ∀ᵐ x ∂volume.restrict U, x ∉ K' → v x = 0 := by
    filter_upwards [ae_restrict_of_ae hdw_supp] with x hx hnot
    simp [v, hx hnot]
  have hgv_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict U, x ∉ K' → gv j x = 0 := fun j => by
    filter_upwards [ae_restrict_of_ae (hdgw_supp j)] with x hx hnot
    simp [gv, hx hnot]
  -- Step 1: Apply the weak PDE to `(v, gv)` and integrate by parts discretely
  have hweak := hsol.bilinearFormOn_eq_of_ae_eq_zero_outside hU hbd hf hK'_comp hK'_sub
    hv_h1 hv_supp hgv_supp
  have hagu_mem : ∀ i j : Fin n,
      MemLp (fun x => L.a x i j * gu i x) 2 (volume.restrict U) := fun i j =>
    memLp_mul_of_bounded_on hU.measurableSet (hma i j) (fun x hx => ha x hx i j) (hsol.1.2 i).1
  have hint_dq : ∀ i j : Fin n,
      Integrable (fun x => diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x)
        (volume.restrict U) := by
    intro i j
    have h1 : MemLp (diffQuot k h (fun y => L.a y i j * gu i y)) 2 (volume.restrict W) :=
      memLp_diffQuot hU.measurableSet hW_open.measurableSet (hagu_mem i j) hWU hW_shift
    have hprodW : Integrable
        (fun x => diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x)
        (volume.restrict W) :=
      h1.integrable_mul (hw_h1W.2 j).1
    have hprod_univ : Integrable
        (fun x => diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x) volume := by
      have h0 : Integrable
          (W.indicator fun x => diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x) volume :=
        (integrable_indicator_iff hW_open.measurableSet).mpr hprodW
      refine h0.congr ?_
      filter_upwards [hgw_zero j] with x hxg
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW]
      · rw [indicator_of_notMem hxW, hxg (fun hxK => hxW (hKW hxK)), mul_zero]
    exact hprod_univ.mono_measure Measure.restrict_le_self
  have hLHS_eq : L.bilinearFormOn U u gu v gv =
      ∫ x in U, ∑ i : Fin n, ∑ j : Fin n,
        diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x := by
    have hbil_eq : L.bilinearFormOn U u gu v gv =
        ∑ i : Fin n, ∑ j : Fin n, ∫ x in U, (L.a x i j * gu i x) * gv j x := by
      unfold DivergenceEllipticOp.bilinearFormOn
      have hcongr : ∫ x in U, L.bilinearIntegrand u gu v gv x =
          ∫ x in U, ∑ i : Fin n, ∑ j : Fin n, (L.a x i j * gu i x) * gv j x := by
        refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
        simp [DivergenceEllipticOp.bilinearIntegrand, hb0 x hx, hc0 x hx]
      have hint_ij : ∀ i j : Fin n,
          Integrable (fun x => (L.a x i j * gu i x) * gv j x) (volume.restrict U) :=
        fun i j => (hagu_mem i j).integrable_mul (hv_h1.2 j).1
      rw [hcongr, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finsetSum _ fun j _ => hint_ij i j
    have hibp_ij : ∀ i j : Fin n,
        ∫ x in U, (L.a x i j * gu i x) * gv j x =
          ∫ x in U, diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x := by
      intro i j
      have hneg : ∫ x in U, (L.a x i j * gu i x) * gv j x =
          - ∫ x in U, (L.a x i j * gu i x) * diffQuot k (-h) (gw j) x := by
        have hfun : (fun x => (L.a x i j * gu i x) * gv j x) =
            fun x => -((L.a x i j * gu i x) * diffQuot k (-h) (gw j) x) := by
          ext x; simp [gv]
        rw [hfun, integral_neg]
      rw [hneg, setIntegral_mul_diffQuot_neg_on hU (hagu_mem i j) (hw_h1U.2 j).1
        hh hhδ_lt hηδ (hgw_zero j) k, neg_neg]
    rw [hbil_eq]
    simp_rw [hibp_ij]
    symm
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_dq i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ => hint_dq i j
  -- Step 2: Pointwise lower bound on `S(x) := ∑ i j, D_k^h(a_{ij} gu_i)(x) * gw j x`
  have hS_pt : ∀ x ∈ U,
      (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) -
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
          ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) -
        ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) *
          (∑ i : Fin n, (gu i x) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x := by
    intro x _
    by_cases hxK : x ∈ K
    · have hxshU : x + h • stdBasis k ∈ U := (hKW hxK).2
      have hxshBall : x + h • stdBasis k ∈ closedBall x δ := by
        rw [mem_closedBall, dist_eq_norm]
        have : x + h • stdBasis k - x = h • stdBasis k := by abel
        rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
        exact hhδ_lt.le
      have hDa_bd : ∀ i j : Fin n, |diffQuot k h (fun y => L.a y i j) x| ≤ M := by
        intro i j
        rw [diffQuot, abs_div]
        have hlip := hLip x hxK (x + h • stdBasis k) hxshBall i j
        have hnorm : ‖x + h • stdBasis k - x‖ = |h| := by
          have : x + h • stdBasis k - x = h • stdBasis k := by abel
          rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
        rw [hnorm] at hlip
        exact (div_le_iff₀ (abs_pos.mpr hh)).mpr hlip
      have hell_x : θ * (∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n,
            L.a (x + h • stdBasis k) i j * diffQuot k h (gu i) x * diffQuot k h (gu j) x :=
        hell.2 (x + h • stdBasis k) hxshU (WithLp.toLp 2 fun i => diffQuot k h (gu i) x)
      have hpt := diffQuot_integrand_pointwise_lower hθ hΛ hM (hη_nn x) (hη_le x) hell_x
        (fun i j => ha (x + h • stdBasis k) hxshU i j) hDa_bd
        (g := fun i => gu i x) (dη := fun j => partialDeriv j η x) (Du := diffQuot k h u x)
      have hrew : (∑ i : Fin n, ∑ j : Fin n,
          diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x) =
          ∑ i : Fin n, ∑ j : Fin n,
            (L.a (x + h • stdBasis k) i j * diffQuot k h (gu i) x +
              diffQuot k h (fun y => L.a y i j) x * gu i x) *
            (2 * η x * partialDeriv j η x * diffQuot k h u x +
              (η x) ^ 2 * diffQuot k h (gu j) x) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [diffQuot_mul]
      rw [hrew]
      exact hpt
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have hdη0 : ∀ j : Fin n, partialDeriv j η x = 0 := fun j =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          hxK (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hm)
      have hgw0 : ∀ j : Fin n, gw j x = 0 := fun j => by simp [gw, hη0]
      simp only [hη0, hdη0, hgw0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero,
        Finset.sum_const_zero, sub_zero]
      have hnn : 0 ≤ ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) * ∑ i : Fin n, (gu i x) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
  -- Step 3: Integrate the pointwise inequality over `U`
  have hηD_mem : ∀ i : Fin n, MemLp (fun x => η x * diffQuot k h (gu i) x) 2 (volume.restrict U) := by
    intro i
    have hW_mem : MemLp (fun x => η x * diffQuot k h (gu i) x) 2 (volume.restrict W) :=
      memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
        (fun x => by rw [abs_of_nonneg (hη_nn x)]; exact hη_le x) (hDu_h1W.2 i).1
    have hzero : ∀ᵐ x ∂volume, x ∉ K → η x * diffQuot k h (gu i) x = 0 :=
      Eventually.of_forall fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    exact (memLp_univ_of_ae_zero_outside hW_open.measurableSet hKW hW_mem hzero).mono_measure
      Measure.restrict_le_self
  have hI_grad_int : Integrable (fun x => (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2)
      (volume.restrict U) := by
    have hfun : (fun x => (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) =
        fun x => ∑ i : Fin n, (η x * diffQuot k h (gu i) x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.mul_sum]
    rw [hfun]
    exact integrable_finsetSum _ fun i _ => (hηD_mem i).integrable_sq
  have hdηDu_mem : ∀ j : Fin n,
      MemLp (fun x => partialDeriv j η x * diffQuot k h u x) 2 (volume.restrict U) := by
    intro j
    obtain ⟨Cd, hCd, hdb⟩ := (hη.partialDeriv_test j).exists_bound
    have hW_mem : MemLp (fun x => partialDeriv j η x * diffQuot k h u x) 2 (volume.restrict W) :=
      memLp_mul_of_bounded hCd (hη.continuous_partialDeriv j).aestronglyMeasurable hdb hDu_h1W.1
    have hzero : ∀ᵐ x ∂volume, x ∉ K → partialDeriv j η x * diffQuot k h u x = 0 :=
      Eventually.of_forall fun x hx => by
        have h0 : partialDeriv j η x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hx (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hm)
        simp [h0]
    exact (memLp_univ_of_ae_zero_outside hW_open.measurableSet hKW hW_mem hzero).mono_measure
      Measure.restrict_le_self
  have hI_gradηDu_int : Integrable
      (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2)
      (volume.restrict U) := by
    have hfun : (fun x => (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) =
        fun x => ∑ j : Fin n, (partialDeriv j η x * diffQuot k h u x) ^ 2 := by
      ext x; simp_rw [mul_pow, ← Finset.sum_mul]
    rw [hfun]
    exact integrable_finsetSum _ fun j _ => (hdηDu_mem j).integrable_sq
  have hI_gu_int : Integrable (fun x => ∑ i : Fin n, (gu i x) ^ 2) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => (hsol.1.2 i).1.integrable_sq
  have hS_int : Integrable
      (fun x => ∑ i : Fin n, ∑ j : Fin n,
        diffQuot k h (fun y => L.a y i j * gu i y) x * gw j x)
      (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_dq i j
  have hint_main :
      (θ / 2) * (∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) -
        (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
          (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) -
        ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) *
          (∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) ≤
      ∫ x in U, f x * v x := by
    have hL1_int : Integrable
        (fun x => (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2))
        (volume.restrict U) := hI_grad_int.const_mul _
    have hL2_int : Integrable
        (fun x => (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
          ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2))
        (volume.restrict U) := hI_gradηDu_int.const_mul _
    have hL3_int : Integrable
        (fun x => ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) * ∑ i : Fin n, (gu i x) ^ 2)
        (volume.restrict U) := hI_gu_int.const_mul _
    have hL12_int : Integrable
        (fun x => (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) -
          (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
            ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2))
        (volume.restrict U) := hL1_int.sub hL2_int
    have hL123_int : Integrable
        (fun x => (θ / 2) * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) -
          (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M) *
            ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) -
          ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) * ∑ i : Fin n, (gu i x) ^ 2)
        (volume.restrict U) := hL12_int.sub hL3_int
    have hmono := setIntegral_mono_on hL123_int hS_int hU.measurableSet hS_pt
    rw [integral_sub hL12_int hL3_int, integral_sub hL1_int hL2_int,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hsol.1.2 i).1.integrable_sq] at hmono
    rw [← hLHS_eq, hweak] at hmono
    exact hmono
  -- Step 4: Bound the RHS `∫_U f * v = ∫_U f * (-D_k^{-h} w)` using Young + `diffQuot_L2_le_weakDeriv`
  have hRHS_bd : ∫ x in U, f x * v x ≤
      (2 / θ) * (∫ x in U, (f x) ^ 2) +
      (θ / 4) * (∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) +
      θ * (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) := by
    have hfv_young : ∫ x in U, f x * v x ≤
        (2 / θ) * (∫ x in U, (f x) ^ 2) + (θ / 8) * (∫ x in U, (diffQuot k (-h) w x) ^ 2) := by
      have hpt_y : ∀ x, f x * v x ≤ (2 / θ) * (f x) ^ 2 + (θ / 8) * (diffQuot k (-h) w x) ^ 2 := by
        intro x
        have hv2 : (v x) ^ 2 = (diffQuot k (-h) w x) ^ 2 := by simp [v]
        have hmul_sq : (2 / θ) * (f x) ^ 2 + (θ / 8) * (v x) ^ 2 - f x * v x =
            (2 / θ) * (f x - (θ / 4) * v x) ^ 2 := by
          field_simp [hθ.ne']; ring
        have hnn : 0 ≤ (2 / θ) * (f x - (θ / 4) * v x) ^ 2 := by positivity
        linarith
      have h1 : Integrable (fun x => (2 / θ) * (f x) ^ 2) (volume.restrict U) :=
        hf.integrable_sq.const_mul _
      have h2 : Integrable (fun x => (θ / 8) * (diffQuot k (-h) w x) ^ 2) (volume.restrict U) :=
        hdw_h1.1.integrable_sq.const_mul _
      have h12 : Integrable
          (fun x => (2 / θ) * (f x) ^ 2 + (θ / 8) * (diffQuot k (-h) w x) ^ 2)
          (volume.restrict U) := h1.add h2
      have hmono := integral_mono (hf.integrable_mul hv_h1.1) h12 hpt_y
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hdw_le : ∫ x in U, (diffQuot k (-h) w x) ^ 2 ≤ ∫ x in U, (gw k x) ^ 2 :=
      diffQuot_L2_le_weakDeriv_of_compact_support hU hK_comp (hw_h1U.2 k).2 hw_h1U.1
        (hw_h1U.2 k).1 (neg_ne_zero.mpr hh) hnegh_lt hηδ hw_zero (hgw_zero k)
    have hgw_le : ∫ x in U, (gw k x) ^ 2 ≤
        2 * (∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) +
        8 * (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) := by
      have hpt_gw : ∀ x, (gw k x) ^ 2 ≤
          2 * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) +
          8 * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) := by
        intro x
        have hη2_le : (η x) ^ 2 ≤ 1 := by nlinarith [hη_nn x, hη_le x]
        have h1 : (gw k x) ^ 2 ≤
            2 * ((η x) ^ 2 * diffQuot k h (gu k) x) ^ 2 +
            2 * (2 * η x * partialDeriv k η x * diffQuot k h u x) ^ 2 := by
          dsimp only [gw]
          nlinarith [sq_nonneg (2 * η x * partialDeriv k η x * diffQuot k h u x -
            (η x) ^ 2 * diffQuot k h (gu k) x)]
        have h2 : ((η x) ^ 2 * diffQuot k h (gu k) x) ^ 2 ≤
            (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2 := by
          have hsingle : (diffQuot k h (gu k) x) ^ 2 ≤
              ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2 :=
            Finset.single_le_sum (f := fun i => (diffQuot k h (gu i) x) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have hη4 : (η x) ^ 4 ≤ (η x) ^ 2 := by
            have : (η x) ^ 4 = (η x) ^ 2 * (η x) ^ 2 := by ring
            rw [this]
            exact mul_le_of_le_one_right (sq_nonneg _) hη2_le
          calc ((η x) ^ 2 * diffQuot k h (gu k) x) ^ 2
              = (η x) ^ 4 * (diffQuot k h (gu k) x) ^ 2 := by ring
            _ ≤ (η x) ^ 2 * (diffQuot k h (gu k) x) ^ 2 :=
                mul_le_mul_of_nonneg_right hη4 (sq_nonneg _)
            _ ≤ (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2 :=
                mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)
        have h3 : (2 * η x * partialDeriv k η x * diffQuot k h u x) ^ 2 ≤
            4 * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) := by
          have hsingle : (partialDeriv k η x) ^ 2 ≤ ∑ j : Fin n, (partialDeriv j η x) ^ 2 :=
            Finset.single_le_sum (f := fun j => (partialDeriv j η x) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have hrew : (2 * η x * partialDeriv k η x * diffQuot k h u x) ^ 2 =
              4 * ((η x) ^ 2 * ((partialDeriv k η x) ^ 2 * (diffQuot k h u x) ^ 2)) := by ring
          rw [hrew]
          have hle1 : (η x) ^ 2 * ((partialDeriv k η x) ^ 2 * (diffQuot k h u x) ^ 2) ≤
              (partialDeriv k η x) ^ 2 * (diffQuot k h u x) ^ 2 :=
            mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hη2_le
          have hle2 : (partialDeriv k η x) ^ 2 * (diffQuot k h u x) ^ 2 ≤
              (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2 :=
            mul_le_mul_of_nonneg_right hsingle (sq_nonneg _)
          linarith
        linarith
      have hgw_r1 := hI_grad_int.const_mul 2
      have hgw_r2 := hI_gradηDu_int.const_mul 8
      have hgw_r : Integrable
          (fun x => 2 * ((η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) +
            8 * ((∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2))
          (volume.restrict U) := hgw_r1.add hgw_r2
      have hmono := integral_mono (hw_h1U.2 k).1.integrable_sq hgw_r hpt_gw
      rw [integral_add hgw_r1 hgw_r2, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hθ8 : 0 ≤ θ / 8 := by positivity
    have hcomb := mul_le_mul_of_nonneg_left (le_trans hdw_le hgw_le) hθ8
    linarith
  -- Step 5: Bound `∫_U |∇η|² (D_k^h u)² ≤ G² ∑_i ∫_U (gu i)²` via `diffQuot_L2_le_weakDeriv`
  have hDu_bd : ∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2 ≤
      G ^ 2 * ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2 := by
    have hrest : ∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2 =
        ∫ x in K, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2 := by
      rw [← integral_indicator hU.measurableSet, ← integral_indicator hK_comp.isClosed.measurableSet]
      congr 1; ext x
      by_cases hxK : x ∈ K
      · simp [hxK, hKU hxK]
      · have h0 : ∀ j : Fin n, partialDeriv j η x = 0 := fun j =>
          image_eq_zero_of_notMem_tsupport fun hm =>
            hxK (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hm)
        simp [hxK, h0]
    have hDu_K_mem : MemLp (diffQuot k h u) 2 (volume.restrict K) :=
      hDu_h1W.1.mono_measure (Measure.restrict_mono hKW le_rfl)
    have hmonoK : ∫ x in K, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2 ≤
        G ^ 2 * ∫ x in K, (diffQuot k h u x) ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono
        (hI_gradηDu_int.mono_measure (Measure.restrict_mono hKU le_rfl))
        (hDu_K_mem.integrable_sq.const_mul (G ^ 2))
        (fun x => mul_le_mul_of_nonneg_right (hgradη x) (sq_nonneg _))
    have hK_dq : ∫ x in K, (diffQuot k h u x) ^ 2 ≤ ∫ x in U, (gu k x) ^ 2 :=
      diffQuot_L2_le_weakDeriv hU hK_comp.isClosed.measurableSet (hsol.1.2 k).2 hsol.1.1
        (hsol.1.2 k).1 hh hhδ_lt hηδ
    have hsingle : ∫ x in U, (gu k x) ^ 2 ≤ ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2 :=
      Finset.single_le_sum (f := fun i => ∫ x in U, (gu i x) ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
    rw [hrest]
    exact le_trans hmonoK (mul_le_mul_of_nonneg_left (le_trans hK_dq hsingle) (sq_nonneg G))
  -- Step 6: Combine Steps 3, 4, 5 and divide by `θ / 4`
  have hcomb1 : (θ / 4) * (∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) ≤
      (2 / θ) * (∫ x in U, (f x) ^ 2) +
      (4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M + θ) *
        (∫ x in U, (∑ j : Fin n, (partialDeriv j η x) ^ 2) * (diffQuot k h u x) ^ 2) +
      ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M) *
        (∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) := by
    linarith
  have hcoeff_nn : 0 ≤ 4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M + θ := by positivity
  have hcomb2 : (θ / 4) * (∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) ≤
      (2 / θ) * (∫ x in U, (f x) ^ 2) +
      ((4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M + θ) * G ^ 2 +
        ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M)) *
        (∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hDu_bd hcoeff_nn
    linarith
  have hmul4 := mul_le_mul_of_nonneg_left hcomb2 (show 0 ≤ 4 / θ by positivity)
  have hL : (4 / θ) * ((θ / 4) * ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2) =
      ∫ x in U, (η x) ^ 2 * ∑ i : Fin n, (diffQuot k h (gu i) x) ^ 2 := by
    field_simp [hθ.ne']
  have hC1 : (4 / θ) * (2 / θ) = 8 / θ ^ 2 := by field_simp [hθ.ne']; ring
  have hC2 : (4 / θ) * ((4 * (n : ℝ) ^ 2 * Λ ^ 2 / θ + (n : ℝ) * M + θ) * G ^ 2 +
      ((n : ℝ) ^ 2 * M ^ 2 / θ + (n : ℝ) * M)) =
      (16 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ + 4) * G ^ 2 +
        4 * (n : ℝ) ^ 2 * M ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ := by
    field_simp [hθ.ne']; ring
  rw [hL, mul_add, ← mul_assoc, hC1, ← mul_assoc, hC2] at hmul4
  exact hmul4

/-! ### 3. Interior `H²` Regularity for Locally Lipschitz Principal Coefficients (Gilbarg–Trudinger Theorem 8.8) -/

/-- Auxiliary `L²` bound for the effective right-hand side `f - b · ∇u - c u` when moving
lower-order terms to the right-hand side. -/
private lemma memLp_and_integral_sq_effective_rhs
    {L : DivergenceEllipticOp n} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hu : HasH1GradOn U u gu) :
    MemLp (fun x => f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) 2 (volume.restrict U) ∧
    ∫ x in U, (f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) ^ 2 ≤
      3 * (∫ x in U, (f x) ^ 2) +
      3 * (n : ℝ) * B₀ ^ 2 * (∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) +
      3 * C₀ ^ 2 * (∫ x in U, (u x) ^ 2) := by
  rcases hbd with ⟨_, hB, hC, _, hmb, hmc, _, hb, hc⟩
  have hbgu : ∀ i : Fin n, MemLp (fun x => L.b x i * gu i x) 2 (volume.restrict U) := fun i =>
    memLp_mul_of_bounded_on hU (hmb i) (fun x hx => hb x hx i) (hu.2 i).1
  have hcu : MemLp (fun x => L.c x * u x) 2 (volume.restrict U) :=
    memLp_mul_of_bounded_on hU hmc (fun x hx => hc x hx) hu.1
  have hsum_b : MemLp (fun x => ∑ i : Fin n, L.b x i * gu i x) 2 (volume.restrict U) :=
    memLp_finsetSum Finset.univ fun i _ => hbgu i
  have hmem : MemLp (fun x => f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) 2
      (volume.restrict U) := (hf.sub hsum_b).sub hcu
  refine ⟨hmem, ?_⟩
  have hpt : ∀ x ∈ U, (f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) ^ 2 ≤
      3 * (f x) ^ 2 + 3 * (n : ℝ) * B₀ ^ 2 * (∑ i : Fin n, (gu i x) ^ 2) +
        3 * C₀ ^ 2 * (u x) ^ 2 := by
    intro x hx
    have h3 : (f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) ^ 2 ≤
        3 * ((f x) ^ 2 + (∑ i : Fin n, L.b x i * gu i x) ^ 2 + (L.c x * u x) ^ 2) := by
      nlinarith [sq_nonneg (f x + ∑ i : Fin n, L.b x i * gu i x),
        sq_nonneg (f x + L.c x * u x),
        sq_nonneg ((∑ i : Fin n, L.b x i * gu i x) - L.c x * u x)]
    have hb2 : (∑ i : Fin n, L.b x i * gu i x) ^ 2 ≤
        (n : ℝ) * B₀ ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by
      have h1 : |∑ i : Fin n, L.b x i * gu i x| ≤ B₀ * ∑ i : Fin n, |gu i x| := by
        calc |∑ i : Fin n, L.b x i * gu i x|
            ≤ ∑ i : Fin n, |L.b x i * gu i x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, B₀ * |gu i x| := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb x hx i) (abs_nonneg _)
          _ = B₀ * ∑ i : Fin n, |gu i x| := by rw [← Finset.mul_sum]
      have h2 : (∑ i : Fin n, L.b x i * gu i x) ^ 2 ≤ (B₀ * ∑ i : Fin n, |gu i x|) ^ 2 := by
        rw [← sq_abs]
        have hnn : 0 ≤ B₀ * ∑ i : Fin n, |gu i x| :=
          mul_nonneg hB (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        nlinarith [abs_nonneg (∑ i : Fin n, L.b x i * gu i x)]
      calc (∑ i : Fin n, L.b x i * gu i x) ^ 2
          ≤ B₀ ^ 2 * (∑ i : Fin n, |gu i x|) ^ 2 := by rw [mul_pow] at h2; exact h2
        _ ≤ B₀ ^ 2 * ((n : ℝ) * ∑ i : Fin n, (gu i x) ^ 2) :=
            mul_le_mul_of_nonneg_left (by simpa [Finset.card_univ, Fintype.card_fin] using DivergenceEllipticOp.sum_abs_le_sqrt_mul Finset.univ (fun i => gu i x)) (sq_nonneg B₀)
        _ = (n : ℝ) * B₀ ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 := by ring
    have hc2 : (L.c x * u x) ^ 2 ≤ C₀ ^ 2 * (u x) ^ 2 := by
      rw [mul_pow]
      have h1 : (L.c x) ^ 2 ≤ C₀ ^ 2 := by
        rw [← sq_abs]
        nlinarith [hc x hx, abs_nonneg (L.c x)]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  have hi1 : Integrable (fun x => 3 * (f x) ^ 2) (volume.restrict U) :=
    hf.integrable_sq.const_mul 3
  have hi2 : Integrable (fun x => 3 * (n : ℝ) * B₀ ^ 2 * ∑ i : Fin n, (gu i x) ^ 2)
      (volume.restrict U) :=
    (integrable_finsetSum _ fun i _ => (hu.2 i).1.integrable_sq).const_mul _
  have hi3 : Integrable (fun x => 3 * C₀ ^ 2 * (u x) ^ 2) (volume.restrict U) :=
    hu.1.integrable_sq.const_mul _
  have hi12 : Integrable
      (fun x => 3 * (f x) ^ 2 + 3 * (n : ℝ) * B₀ ^ 2 * ∑ i : Fin n, (gu i x) ^ 2)
      (volume.restrict U) := hi1.add hi2
  have hi123 : Integrable
      (fun x => 3 * (f x) ^ 2 + 3 * (n : ℝ) * B₀ ^ 2 * ∑ i : Fin n, (gu i x) ^ 2 +
        3 * C₀ ^ 2 * (u x) ^ 2)
      (volume.restrict U) := hi12.add hi3
  have hmono := setIntegral_mono_on hmem.integrable_sq hi123 hU hpt
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ => (hu.2 i).1.integrable_sq] at hmono
  exact hmono

/-- Core interior `H²` regularity on `V ⊂⊂ W` assuming local Lipschitzness of `L.a` on `W`
(parameterized by a cutoff `η` equal to `1` on `closure V` inside open `W`):
produces weak second derivatives `h : Fin n → Fin n → E → ℝ` with `HasH2DerivsOn V u gu h` and
an `H¹`-based quantitative bound independent of `u, f`. -/
private theorem interior_H2_regularity_H1_bound
    {L : DivergenceEllipticOp n} {W V : Set (EuclideanSpace ℝ (Fin n))}
    (hW : IsOpen W) (hV : IsOpen V) (hVW : closure V ⊆ W)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn W θ)
    (hbd : L.IsBoundedCoeffsOn W Λ B₀ C₀)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : IsSmoothTestOn W η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ 1) (hη_one : ∀ x ∈ closure V, η x = 1)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hηδ : ∀ x ∈ tsupport η, closedBall x δ ⊆ W)
    (hLip : ∀ x ∈ tsupport η, ∀ y ∈ closedBall x δ, ∀ i j : Fin n,
      |L.a y i j - L.a x i j| ≤ M * ‖y - x‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ},
        MemLp f 2 (volume.restrict W) →
        L.IsWeakSolutionWithGradOn W f u gu →
        ∃ h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
          HasH2DerivsOn V u gu h ∧
          ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2 ≤
            C * ((∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
              ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2) := by
  have hθ : 0 < θ := hell.1
  have hΛ : 0 ≤ Λ := hbd.1
  have hB : 0 ≤ B₀ := hbd.2.1
  have hC : 0 ≤ C₀ := hbd.2.2.1
  -- Bound `∑_j (∂_j η)² ≤ G²` uniformly on `ℝ^n`
  have hgrad_cont : Continuous (fun x => ∑ j : Fin n, (partialDeriv j η x) ^ 2) :=
    continuous_finsetSum _ fun j _ => (hη.continuous_partialDeriv j).pow 2
  have hgrad_supp : HasCompactSupport (fun x => ∑ j : Fin n, (partialDeriv j η x) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hη.2.1 fun x hx => by
      by_contra hnot
      apply hx
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : partialDeriv j η x = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hnot (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport η j hm)
      simp [h0]
  obtain ⟨Gsq, hGsq⟩ := hgrad_supp.exists_bound_of_continuousOn hgrad_cont.continuousOn
  let G : ℝ := Real.sqrt (max Gsq 0)
  have hgradη : ∀ x, ∑ j : Fin n, (partialDeriv j η x) ^ 2 ≤ G ^ 2 := fun x => by
    have hnn : 0 ≤ ∑ j : Fin n, (partialDeriv j η x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ∑ j : Fin n, (partialDeriv j η x) ^ 2 ≤ max Gsq 0 := by
      by_cases hx : x ∈ tsupport (fun x => ∑ j : Fin n, (partialDeriv j η x) ^ 2)
      · have h1 := hGsq x hx
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h1
        exact le_trans h1 (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx]; exact le_max_right _ _
    rwa [Real.sq_sqrt (le_max_right _ _)]
  let C_dq : ℝ :=
    (16 * (n : ℝ) ^ 2 * Λ ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ + 4) * G ^ 2 +
      4 * (n : ℝ) ^ 2 * M ^ 2 / θ ^ 2 + 4 * (n : ℝ) * M / θ
  let C_per : ℝ :=
    max (24 / θ ^ 2) (max (24 * C₀ ^ 2 / θ ^ 2) (24 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 + C_dq))
  have hCper_nn : 0 ≤ C_per := le_trans (by positivity) (le_max_left _ _)
  let C_tot : ℝ := (n : ℝ) * ((n : ℝ) * C_per)
  refine ⟨C_tot, by positivity, fun {f u gu} hf hsol => ?_⟩
  let feff : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x
  obtain ⟨hfeff_mem, hfeff_L2⟩ :=
    memLp_and_integral_sq_effective_rhs hW.measurableSet hbd hf hsol.1
  have hsol_prin : L.principalPart.IsWeakSolutionWithGradOn W feff u gu :=
    hsol.toPrincipalPart hW.measurableSet hbd hf
  have hell_prin : L.principalPart.IsUniformlyEllipticOn W θ := hell
  have hbd_prin : L.principalPart.IsBoundedCoeffsOn W Λ 0 0 :=
    ⟨hΛ, le_rfl, le_rfl, hbd.2.2.2.1, fun _ => aestronglyMeasurable_const,
      aestronglyMeasurable_const, hbd.2.2.2.2.2.2.1,
      fun _ _ _ => by simp [DivergenceEllipticOp.principalPart],
      fun _ _ => by simp [DivergenceEllipticOp.principalPart]⟩
  have hV_sub_t : V ⊆ tsupport η := fun x hx =>
    subset_tsupport η (by rw [Function.mem_support, hη_one x (subset_closure hx)]; exact one_ne_zero)
  have hV_ball : ∀ x ∈ V, closedBall x (δ / 2) ⊆ W := fun x hx z hz =>
    hηδ x (hV_sub_t hx) (by rw [mem_closedBall] at hz ⊢; linarith)
  let E : ℝ := (∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
    ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2
  have hE_nn : 0 ≤ E :=
    add_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hderiv_exists : ∀ i j : Fin n, ∃ hij : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakPartialDerivOn V j (gu i) hij ∧
      MemLp hij 2 (volume.restrict V) ∧
      ∫ x in V, (hij x) ^ 2 ≤ C_per * E := by
    intro i j
    have hbound : ∀ h : ℝ, h ≠ 0 → |h| < δ / 2 →
        ∫ x in V, (diffQuot j h (gu i) x) ^ 2 ≤ (Real.sqrt (C_per * E)) ^ 2 := by
      intro h hh hhδ
      rw [Real.sq_sqrt (mul_nonneg hCper_nn hE_nn)]
      have hdq := L.principalPart.diffQuot_grad_L2_bound_principal hW hell_prin hbd_prin
        (fun _ _ _ => rfl) (fun _ _ => rfl) hfeff_mem hsol_prin hη hη_nn hη_le hgradη
        hM hηδ hLip j hh hhδ
      have hLHS_le : ∫ x in V, (diffQuot j h (gu i) x) ^ 2 ≤
          ∫ x in W, (η x) ^ 2 * ∑ m : Fin n, (diffQuot j h (gu m) x) ^ 2 := by
        have hV_sh : ∀ x ∈ V, x + h • stdBasis j ∈ W := fun x hx =>
          hV_ball x hx (by
            rw [mem_closedBall, dist_eq_norm]
            have : x + h • stdBasis j - x = h • stdBasis j := by abel
            rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
            exact hhδ.le)
        have hD_V : MemLp (diffQuot j h (gu i)) 2 (volume.restrict V) :=
          memLp_diffQuot hW.measurableSet hV.measurableSet (hsol.1.2 i).1
            (subset_trans subset_closure hVW) hV_sh
        let W_sh : Set (EuclideanSpace ℝ (Fin n)) := W ∩ (fun x => x + h • stdBasis j) ⁻¹' W
        have hWsh_open : IsOpen W_sh := hW.inter (hW.preimage (continuous_id.add continuous_const))
        have hK_Wsh : tsupport η ⊆ W_sh := fun x hx =>
          ⟨hη.2.2 hx, hηδ x hx (by
            rw [mem_closedBall, dist_eq_norm]
            have : x + h • stdBasis j - x = h • stdBasis j := by abel
            rw [this, norm_smul, Real.norm_eq_abs, norm_stdBasis, mul_one]
            linarith [abs_nonneg h])⟩
        have hηD_int : Integrable
            (fun x => (η x) ^ 2 * ∑ m : Fin n, (diffQuot j h (gu m) x) ^ 2)
            (volume.restrict W) := by
          have hfun : (fun x => (η x) ^ 2 * ∑ m : Fin n, (diffQuot j h (gu m) x) ^ 2) =
              fun x => ∑ m : Fin n, (η x * diffQuot j h (gu m) x) ^ 2 := by
            ext x; simp_rw [mul_pow, ← Finset.mul_sum]
          rw [hfun]
          refine integrable_finsetSum _ fun m _ => ?_
          have hDm : MemLp (diffQuot j h (gu m)) 2 (volume.restrict W_sh) :=
            memLp_diffQuot hW.measurableSet hWsh_open.measurableSet (hsol.1.2 m).1
              Set.inter_subset_left (fun _ hx => hx.2)
          have hηDm : MemLp (fun x => η x * diffQuot j h (gu m) x) 2 (volume.restrict W_sh) :=
            memLp_mul_of_bounded zero_le_one hη.continuous.aestronglyMeasurable
              (fun x => by rw [abs_of_nonneg (hη_nn x)]; exact hη_le x) hDm
          have hzero : ∀ᵐ x ∂volume, x ∉ tsupport η → η x * diffQuot j h (gu m) x = 0 :=
            Eventually.of_forall fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
          exact ((memLp_univ_of_ae_zero_outside hWsh_open.measurableSet hK_Wsh hηDm hzero).mono_measure
            Measure.restrict_le_self).integrable_sq
        calc ∫ x in V, (diffQuot j h (gu i) x) ^ 2
            ≤ ∫ x in V, (η x) ^ 2 * ∑ m : Fin n, (diffQuot j h (gu m) x) ^ 2 := by
              refine setIntegral_mono_on hD_V.integrable_sq
                (hηD_int.mono_measure (Measure.restrict_mono (subset_trans subset_closure hVW) le_rfl))
                hV.measurableSet fun x hx => ?_
              rw [hη_one x (subset_closure hx), one_pow, one_mul]
              exact Finset.single_le_sum (f := fun m => (diffQuot j h (gu m) x) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          _ ≤ ∫ x in W, (η x) ^ 2 * ∑ m : Fin n, (diffQuot j h (gu m) x) ^ 2 :=
              setIntegral_mono_set hηD_int
                (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (Eventually.of_forall fun _ hx => hVW (subset_closure hx))
      have h8θ : 0 ≤ 8 / θ ^ 2 := by positivity
      have hfeff_mul := mul_le_mul_of_nonneg_left hfeff_L2 h8θ
      have hIf_nn : 0 ≤ ∫ x in W, (f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hIu_nn : 0 ≤ ∫ x in W, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hIg_nn : 0 ≤ ∑ m : Fin n, ∫ x in W, (gu m x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hc1 : 8 / θ ^ 2 * 3 ≤ C_per := by
        have : 8 / θ ^ 2 * 3 = 24 / θ ^ 2 := by ring
        rw [this]; exact le_max_left _ _
      have hc2 : 8 / θ ^ 2 * (3 * C₀ ^ 2) ≤ C_per := by
        have : 8 / θ ^ 2 * (3 * C₀ ^ 2) = 24 * C₀ ^ 2 / θ ^ 2 := by ring
        rw [this]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hc3 : 8 / θ ^ 2 * (3 * (n : ℝ) * B₀ ^ 2) + C_dq ≤ C_per := by
        have : 8 / θ ^ 2 * (3 * (n : ℝ) * B₀ ^ 2) = 24 * (n : ℝ) * B₀ ^ 2 / θ ^ 2 := by ring
        rw [this]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : (8 / θ ^ 2 * 3) * (∫ x in W, (f x) ^ 2) ≤ C_per * (∫ x in W, (f x) ^ 2) :=
        mul_le_mul_of_nonneg_right hc1 hIf_nn
      have h2 : (8 / θ ^ 2 * (3 * C₀ ^ 2)) * (∫ x in W, (u x) ^ 2) ≤
          C_per * (∫ x in W, (u x) ^ 2) :=
        mul_le_mul_of_nonneg_right hc2 hIu_nn
      have h3 : (8 / θ ^ 2 * (3 * (n : ℝ) * B₀ ^ 2) + C_dq) *
          (∑ m : Fin n, ∫ x in W, (gu m x) ^ 2) ≤
          C_per * (∑ m : Fin n, ∫ x in W, (gu m x) ^ 2) :=
        mul_le_mul_of_nonneg_right hc3 hIg_nn
      dsimp only [E, C_dq] at *
      linarith
    obtain ⟨hij, hweak_ij, hmem_ij, hL2_ij⟩ :=
      exists_weakPartialDerivOn_of_diffQuot_bound hW hV (hsol.1.2 i).1 (half_pos hδ)
        (Real.sqrt_nonneg _) hV_ball hbound
    rw [Real.sq_sqrt (mul_nonneg hCper_nn hE_nn)] at hL2_ij
    exact ⟨hij, hweak_ij, hmem_ij, hL2_ij⟩
  choose h hh_weak hh_mem hh_L2 using hderiv_exists
  refine ⟨h, ⟨hsol.1.mono (subset_trans subset_closure hVW),
    fun i j => ⟨hh_mem i j, hh_weak i j⟩⟩, ?_⟩
  calc ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, (C_per * E) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh_L2 i j
    _ = C_tot * E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_tot]
        ring

/-- Helper: restrict a weak solution from open `U` to an open subset `W ⊆ U`. -/
private lemma isWeakSolutionWithGradOn_mono_open
    {L : DivergenceEllipticOp n} {U W : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : L.IsWeakSolutionWithGradOn U f u gu) :
    L.IsWeakSolutionWithGradOn W f u gu := by
  refine ⟨hsol.1.mono hWU, fun φ hφ => ?_⟩
  have hφU : IsSmoothTestOn U φ := hφ.mono hWU
  have hL : L.bilinearFormOn W u gu φ (fun j => partialDeriv j φ) =
      L.bilinearFormOn U u gu φ (fun j => partialDeriv j φ) := by
    unfold DivergenceEllipticOp.bilinearFormOn
    rw [← integral_indicator hW.measurableSet, ← integral_indicator hU.measurableSet]
    congr 1; ext x
    by_cases hxW : x ∈ W
    · simp [hxW, hWU hxW]
    · have hnot : x ∉ tsupport φ := fun hm => hxW (hφ.2.2 hm)
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hdφ0 : ∀ j, partialDeriv j φ x = 0 := fun j =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          hnot (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport φ j hm)
      by_cases hxU : x ∈ U <;> simp [hxW, hxU, DivergenceEllipticOp.bilinearIntegrand, hφ0, hdφ0]
  have hR : ∫ x in W, f x * φ x = ∫ x in U, f x * φ x := by
    rw [← integral_indicator hW.measurableSet, ← integral_indicator hU.measurableSet]
    congr 1; ext x
    by_cases hxW : x ∈ W
    · simp [hxW, hWU hxW]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxW (hφ.2.2 hm)
      by_cases hxU : x ∈ U <;> simp [hxW, hxU, hφ0]
  exact ⟨(hsol.2 φ hφU).1.mono_measure (Measure.restrict_mono hWU le_rfl),
    (hsol.2 φ hφU).2.1.mono_measure (Measure.restrict_mono hWU le_rfl),
    by rw [hL, hR]; exact (hsol.2 φ hφU).2.2⟩

/-- **Interior `H²` Elliptic Regularity for Lipschitz Principal Coefficients**
(special case of Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §8.3, Theorem 8.8, for uniformly elliptic operators with uniformly Lipschitz principal coefficients and bounded lower-order coefficients `(b, c)`):
let `U ⊆ ℝ^n` be open, let `L` be a uniformly elliptic (`θ > 0`) bounded (`Λ, B₀, C₀`) divergence
operator on `U` whose principal coefficients `a_{ij}` are uniformly `M`-Lipschitz on `U`.
Then for every open `V ⊂⊂ U` (`IsCompact (closure V)` and `closure V ⊆ U`), there exists a constant
`C ≥ 0` (independent of `u` and `f`) such that for every `f ∈ L²(U)` and every weak solution
`(u, gu)` of `L u = f` on `U`, there exist weak second derivatives `h : Fin n → Fin n → E → ℝ`
with `HasH2DerivsOn V u gu h` satisfying the full `H²` a priori estimate:

`(∫_V u²) + (∑_i ∫_V (gu i)²) + (∑_{i,j} ∫_V (h i j)²) ≤ C * ((∫_U f²) + ∫_U u²)`. -/
theorem DivergenceEllipticOp.interior_H2_regularity_of_lipschitz
    {L : DivergenceEllipticOp n} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hV_comp : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {θ Λ B₀ C₀ M : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) (hM : 0 ≤ M)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ∀ i j : Fin n, |L.a y i j - L.a x i j| ≤ M * ‖y - x‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ},
        MemLp f 2 (volume.restrict U) →
        L.IsWeakSolutionWithGradOn U f u gu →
        ∃ h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
          HasH2DerivsOn V u gu h ∧
          (∫ x in V, (u x) ^ 2) + (∑ i : Fin n, ∫ x in V, (gu i x) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2) ≤
            C * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by
  obtain ⟨W, hW_open, hVW, hWU, hW_comp⟩ := exists_open_between_and_isCompact_closure hV_comp hU hVU
  obtain ⟨η, hη_test, hη_nn, hη_le, hη_one⟩ :=
    exists_smoothCutoff_of_isCompact_subset_isOpen hV_comp hW_open hVW
  obtain ⟨δ, hδ_pos, hηδ⟩ :=
    exists_pos_closedBall_subset_of_isCompact_subset_isOpen hη_test.2.1 hW_open hη_test.2.2
  have hWU_sub : W ⊆ U := subset_trans subset_closure hWU
  have hellW : L.IsUniformlyEllipticOn W θ := hell.mono hWU_sub
  have hbdW : L.IsBoundedCoeffsOn W Λ B₀ C₀ := hbd.mono hWU_sub
  have hLipW : ∀ x ∈ tsupport η, ∀ y ∈ closedBall x δ, ∀ i j : Fin n,
      |L.a y i j - L.a x i j| ≤ M * ‖y - x‖ := fun x hx y hy i j =>
    hLip x (hWU_sub (hη_test.2.2 hx)) y (hWU_sub (hηδ x hx hy)) i j
  obtain ⟨C1, hC1_nn, hH2_W⟩ :=
    interior_H2_regularity_H1_bound hW_open hV hVW hellW hbdW
      hη_test hη_nn hη_le hη_one hδ_pos hM hηδ hLipW
  obtain ⟨C2, hC2_nn, hCacc⟩ :=
    L.caccioppoli_general_compact hU hW_open.measurableSet hW_comp hWU hell hbd
  let C_fin : ℝ := 1 + C2 + C1 * (1 + C2)
  refine ⟨C_fin, by positivity, fun {f u gu} hf hsol => ?_⟩
  have hfW : MemLp f 2 (volume.restrict W) :=
    hf.mono_measure (Measure.restrict_mono hWU_sub le_rfl)
  have hsolW : L.IsWeakSolutionWithGradOn W f u gu :=
    isWeakSolutionWithGradOn_mono_open hU hW_open hWU_sub hsol
  obtain ⟨h, hh2, hh_bd⟩ := hH2_W hfW hsolW
  have hgrad_W := hCacc hf hsol
  have hV_sub_W : V ⊆ W := subset_trans subset_closure hVW
  have hV_sub_U : V ⊆ U := subset_trans hV_sub_W hWU_sub
  have huV_le : ∫ x in V, (u x) ^ 2 ≤ ∫ x in U, (u x) ^ 2 :=
    setIntegral_mono_set hsol.1.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hV_sub_U hx)
  have huW_le : ∫ x in W, (u x) ^ 2 ≤ ∫ x in U, (u x) ^ 2 :=
    setIntegral_mono_set hsol.1.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hWU_sub hx)
  have hfW_le : ∫ x in W, (f x) ^ 2 ≤ ∫ x in U, (f x) ^ 2 :=
    setIntegral_mono_set hf.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hWU_sub hx)
  have hguV_le : ∑ i : Fin n, ∫ x in V, (gu i x) ^ 2 ≤ ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      setIntegral_mono_set (hsolW.1.2 i).1.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hV_sub_W hx)
  have hIf_nn : 0 ≤ ∫ x in U, (f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hIu_nn : 0 ≤ ∫ x in U, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨h, hh2, ?_⟩
  have hh_bd' : ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2 ≤
      C1 * (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by
    have hsum : (∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
        ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 ≤
        (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by linarith
    calc ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2
        ≤ C1 * ((∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
            ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2) := hh_bd
      _ ≤ C1 * ((1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hC1_nn
      _ = C1 * (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by ring
  dsimp only [C_fin]
  linarith

/-! ### 4. Interior `H²` Elliptic Regularity for `C¹` Principal Coefficients (Evans §6.3.1, Theorem 1) -/

/-- **Interior `H²` Regularity** (L. C. Evans, *Partial Differential Equations*, 2nd ed.,
§6.3.1, Theorem 1):
let `U ⊆ ℝ^n` be an arbitrary open set, let `L` be a uniformly elliptic (`θ > 0`) bounded
(`Λ, B₀, C₀`) second-order divergence-form operator on `U` with `C¹(U)` principal coefficients
(`∀ i j, ContDiffOn ℝ 1 (fun x => L.a x i j) U`).
Then for every open `V ⊂⊂ U` (`IsCompact (closure V)` and `closure V ⊆ U`), there exists a constant
`C ≥ 0` (depending only on `n, U, V, L`, independent of `u` and `f`) such that for every
`f ∈ L²(U)` and every weak solution `(u, gu)` of `L u = f` on `U`, there exist weak second
derivatives `h : Fin n → Fin n → E → ℝ` with `HasH2DerivsOn V u gu h` satisfying:

`(∫_V u²) + (∑_i ∫_V (gu i)²) + (∑_{i,j} ∫_V (h i j)²) ≤ C * ((∫_U f²) + ∫_U u²)`. -/
theorem DivergenceEllipticOp.interior_H2_regularity_evans
    {L : DivergenceEllipticOp n} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hV_comp : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (haC1 : ∀ i j : Fin n, ContDiffOn ℝ 1 (fun x => L.a x i j) U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ},
        MemLp f 2 (volume.restrict U) →
        L.IsWeakSolutionWithGradOn U f u gu →
        ∃ h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
          HasH2DerivsOn V u gu h ∧
          (∫ x in V, (u x) ^ 2) + (∑ i : Fin n, ∫ x in V, (gu i x) ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2) ≤
            C * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by
  obtain ⟨W, hW_open, hVW, hWU, hW_comp⟩ := exists_open_between_and_isCompact_closure hV_comp hU hVU
  obtain ⟨η, hη_test, hη_nn, hη_le, hη_one⟩ :=
    exists_smoothCutoff_of_isCompact_subset_isOpen hV_comp hW_open hVW
  obtain ⟨δ2, hδ2_pos, hηδ2⟩ :=
    exists_pos_closedBall_subset_of_isCompact_subset_isOpen hη_test.2.1 hW_open hη_test.2.2
  let δ : ℝ := δ2 / 2
  have hδ_pos : 0 < δ := half_pos hδ2_pos
  have hη2δ : ∀ x ∈ tsupport η, closedBall x (2 * δ) ⊆ W := fun x hx => by
    have h2 : 2 * δ = δ2 := by dsimp only [δ]; ring
    rw [h2]; exact hηδ2 x hx
  have hηδ : ∀ x ∈ tsupport η, closedBall x δ ⊆ W := fun x hx z hz =>
    hη2δ x hx (by rw [mem_closedBall] at hz ⊢; linarith)
  have hWU_sub : W ⊆ U := subset_trans subset_closure hWU
  have hellW : L.IsUniformlyEllipticOn W θ := hell.mono hWU_sub
  have hbdW : L.IsBoundedCoeffsOn W Λ B₀ C₀ := hbd.mono hWU_sub
  have haC1W : ∀ i j : Fin n, ContDiffOn ℝ 1 (fun x => L.a x i j) W := fun i j =>
    (haC1 i j).mono hWU_sub
  obtain ⟨M, hM_nn, hLipW⟩ :=
    isLocallyLipschitz_of_contDiffOn_one hW_open hη_test.2.1 haC1W hδ_pos hη2δ
  obtain ⟨C1, hC1_nn, hH2_W⟩ :=
    interior_H2_regularity_H1_bound hW_open hV hVW hellW hbdW
      hη_test hη_nn hη_le hη_one hδ_pos hM_nn hηδ hLipW
  obtain ⟨C2, hC2_nn, hCacc⟩ :=
    L.caccioppoli_general_compact hU hW_open.measurableSet hW_comp hWU hell hbd
  let C_fin : ℝ := 1 + C2 + C1 * (1 + C2)
  refine ⟨C_fin, by positivity, fun {f u gu} hf hsol => ?_⟩
  have hfW : MemLp f 2 (volume.restrict W) :=
    hf.mono_measure (Measure.restrict_mono hWU_sub le_rfl)
  have hsolW : L.IsWeakSolutionWithGradOn W f u gu :=
    isWeakSolutionWithGradOn_mono_open hU hW_open hWU_sub hsol
  obtain ⟨h, hh2, hh_bd⟩ := hH2_W hfW hsolW
  have hgrad_W := hCacc hf hsol
  have hV_sub_W : V ⊆ W := subset_trans subset_closure hVW
  have hV_sub_U : V ⊆ U := subset_trans hV_sub_W hWU_sub
  have huV_le : ∫ x in V, (u x) ^ 2 ≤ ∫ x in U, (u x) ^ 2 :=
    setIntegral_mono_set hsol.1.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hV_sub_U hx)
  have huW_le : ∫ x in W, (u x) ^ 2 ≤ ∫ x in U, (u x) ^ 2 :=
    setIntegral_mono_set hsol.1.1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hWU_sub hx)
  have hfW_le : ∫ x in W, (f x) ^ 2 ≤ ∫ x in U, (f x) ^ 2 :=
    setIntegral_mono_set hf.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hWU_sub hx)
  have hguV_le : ∑ i : Fin n, ∫ x in V, (gu i x) ^ 2 ≤ ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      setIntegral_mono_set (hsolW.1.2 i).1.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hV_sub_W hx)
  have hIf_nn : 0 ≤ ∫ x in U, (f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hIu_nn : 0 ≤ ∫ x in U, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨h, hh2, ?_⟩
  have hh_bd' : ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2 ≤
      C1 * (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by
    have hsum : (∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
        ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2 ≤
        (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by linarith
    calc ∑ i : Fin n, ∑ j : Fin n, ∫ x in V, (h i j x) ^ 2
        ≤ C1 * ((∫ x in W, (f x) ^ 2) + (∫ x in W, (u x) ^ 2) +
            ∑ i : Fin n, ∫ x in W, (gu i x) ^ 2) := hh_bd
      _ ≤ C1 * ((1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hC1_nn
      _ = C1 * (1 + C2) * ((∫ x in U, (f x) ^ 2) + ∫ x in U, (u x) ^ 2) := by ring
  dsimp only [C_fin]
  linarith

/-- **Local `H²` Regularity** (Evans §6.3.1, Theorem 1, qualitative statement):
every weak solution `u` of `L u = f ∈ L²(U)` for a uniformly elliptic bounded divergence-form
operator `L` with `C¹(U)` principal coefficients belongs to `H²_loc(U)`. -/
theorem DivergenceEllipticOp.memH2LocOn_of_weakSolution
    {L : DivergenceEllipticOp n} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (haC1 : ∀ i j : Fin n, ContDiffOn ℝ 1 (fun x => L.a x i j) U)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict U))
    (hsol : L.IsWeakSolutionOn U f u) :
    MemH2LocOn U u := by
  obtain ⟨gu, hsol_g⟩ := hsol
  intro V hV hV_comp hVU
  obtain ⟨_, _, hreg⟩ := L.interior_H2_regularity_evans hU hV hV_comp hVU hell hbd haC1
  obtain ⟨h, hh2, _⟩ := hreg hf hsol_g
  exact ⟨gu, h, hh2⟩

end TruthMines.Core.Analysis.EllipticRegularity
