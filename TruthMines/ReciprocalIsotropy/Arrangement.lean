module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Weighted hyperplane arrangements and their logarithmic gradients

A finite chamber argument bounds the norm of every reciprocal projection
relative to that of the gradient. This bound is uniform even at intersections
of several hyperplanes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise distinct central hyperplanes with unit normals and positive
weights of total mass one. No linear independence or spanning assumption. -/
structure Arrangement (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  v : ι → E
  unit : ∀ i, ‖v i‖ = 1
  distinct : ∀ i j, i ≠ j → ∀ r : ℝ, v i ≠ r • v j
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  mass : ∑ i, w i = 1

namespace Arrangement

variable (A : Arrangement ι E)

def Regular (x : E) := ∀ i, ⟪A.v i, x⟫ ≠ 0

def field (x : E) := ∑ i, (A.w i / ⟪A.v i, x⟫) • A.v i

/-- Inverse squared magnitude of the logarithmic gradient. -/
def height (x : E) := (‖A.field x‖ ^ 2)⁻¹

/-- The diagonal polarization sum, with squared masses. -/
def potential (x : E) := ∑ i, A.w i ^ 2 / ⟪A.v i, x⟫ ^ 2

def eta (i : ι) (x : E) := ⟪A.v i, x⟫⁻¹ / ‖A.field x‖

lemma ne_zero (i : ι) : A.v i ≠ 0 := norm_ne_zero_iff.mp (by rw [A.unit]; norm_num)

lemma euler {x : E} (hx : A.Regular x) : ⟪A.field x, x⟫ = 1 := by
  simp only [field, sum_inner, real_inner_smul_left, div_mul_cancel₀ _ (hx _), A.mass]

lemma field_ne {x : E} (hx : A.Regular x) : A.field x ≠ 0 := by
  intro h
  have H := A.euler hx
  simp [h] at H

lemma height_pos {x : E} (hx : A.Regular x) : 0 < A.height x :=
  inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (A.field_ne hx)))

lemma height_bound {x : E} (hx : A.Regular x) : A.height x ≤ ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm (A.field x) x
  rw [A.euler hx, abs_one] at h
  rw [height, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀
    (norm_pos_iff.mpr (A.field_ne hx))).mpr (by rwa [mul_comm])) 2

lemma field_smul (x : E) (r : ℝ) : A.field (r • x) = r⁻¹ • A.field x := by
  simp only [field, real_inner_smul_right, smul_sum, smul_smul]
  exact sum_congr rfl fun i _ => by rw [div_mul_eq_div_div_swap, div_eq_inv_mul _ r]

lemma height_smul (x : E) (r : ℝ) : A.height (r • x) = r ^ 2 * A.height x := by
  simp only [height, A.field_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, mul_inv, inv_inv]

private lemma chamber_aux (s : ι → Prop) (i : ι) :
    ∃ B : ℝ, ∀ x : E, A.Regular x → (∀ j, (0 < ⟪A.v j, x⟫ ↔ s j)) →
      |⟪A.v i, x⟫⁻¹| ≤ B * ‖A.field x‖ := by
  by_cases h : ∃ y : E, A.Regular y ∧ (∀ j, (0 < ⟪A.v j, y⟫ ↔ s j))
  · obtain ⟨y, hy, hys⟩ := h
    refine ⟨‖y‖ / (A.w i * |⟪A.v i, y⟫|), fun x hx hxs => ?_⟩
    have H : ⟪A.field x, y⟫ =
        ∑ j, A.w j * |⟪A.v j, y⟫| * |⟪A.v j, x⟫⁻¹| := by
      simp only [field, sum_inner, real_inner_smul_left]
      refine sum_congr rfl fun j _ => ?_
      have hs := (hxs j).trans (hys j).symm
      rw [abs_inv]
      rcases lt_or_gt_of_ne (hx j) with hn|hp
      · have hk := lt_of_le_of_ne (not_lt.mp (mt hs.mpr (not_lt.mpr hn.le))) (hy j)
        rw [abs_of_neg hn, abs_of_neg hk, inv_neg, div_eq_mul_inv]
        ring
      · rw [abs_of_pos hp, abs_of_pos (hs.mp hp), div_eq_mul_inv]
        ring
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (A.pos i) (abs_pos.mpr (hy i))),
      mul_comm _ (A.w i * _), mul_comm ‖y‖]
    refine le_trans (b := ⟪A.field x, y⟫) ?_
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    rw [H]
    exact single_le_sum (f := fun j => A.w j * |⟪A.v j, y⟫| * |⟪A.v j, x⟫⁻¹|)
      (fun j _ => mul_nonneg (mul_nonneg (A.pos j).le (abs_nonneg _)) (abs_nonneg _))
      (mem_univ i)
  · exact ⟨0, fun x hx hs => False.elim (h ⟨x, hx, hs⟩)⟩

theorem chamber_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ x, A.Regular x → ∀ i, |⟪A.v i, x⟫⁻¹| ≤ K * ‖A.field x‖ := by
  classical
  choose B hB using A.chamber_aux
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (Function.uncurry B)
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx i => ?_⟩
  let s := fun j => 0 < ⟪A.v j, x⟫
  exact (hB s i x hx (fun _ => Iff.rfl)).trans (mul_le_mul_of_nonneg_right
    (le_trans (hb (mem_range_self (f := Function.uncurry B) (s, i))) (le_max_left _ _))
    (norm_nonneg _))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
lemma measurableSet_regular : MeasurableSet {x | A.Regular x} := by
  unfold Regular
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => by measurability

@[fun_prop] lemma measurable_field : Measurable A.field := by unfold field; fun_prop
@[fun_prop] lemma measurable_height : Measurable A.height := by unfold height; fun_prop
omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_potential : Measurable A.potential := by unfold potential; fun_prop
@[fun_prop] lemma measurable_eta (i : ι) : Measurable (A.eta i) := by unfold eta; fun_prop

end Arrangement

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_inner (u : E) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 (‖u‖ ^ 2).toNNReal := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E u
  change (stdGaussian E).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [L]

lemma ae_inner_ne {u : E} (hu : u ≠ 0) : ∀ᵐ x ∂stdGaussian E, ⟪u, x⟫ ≠ 0 := by
  have h : (‖u‖ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne'
  apply (ae_map_iff (μ := stdGaussian E) (f := fun x => ⟪u, x⟫)
    (p := fun t => t ≠ 0) (by fun_prop) (by measurability)).mp
  rw [map_inner]
  exact ae_iff.mpr (gaussianReal_absolutelyContinuous 0 h (by simp))

lemma Arrangement.ae_regular (A : Arrangement ι E) :
    ∀ᵐ x ∂stdGaussian E, A.Regular x :=
  ae_all_iff.mpr fun i => ae_inner_ne (A.ne_zero i)

end TruthMines.ReciprocalIsotropy
