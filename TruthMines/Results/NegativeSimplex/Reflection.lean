module

public import TruthMines.Results.NegativeSimplex.Symmetry

/-!
# Separating the shared score from the winning label
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

open scoped RealInnerProductSpace
def allOnes (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  ∑ i, EuclideanSpace.basisFun ι ℝ i

def totalScore (x : V) := ∑ i, x i

omit [Nonempty ι] in
theorem total_dot (x : V) : ⟪allOnes ι,x⟫ = totalScore x := by
  simp only [allOnes, totalScore, sum_inner, coord_dot]

omit [Nonempty ι] in
theorem one_dot (i : ι) : ⟪e i,allOnes ι⟫ = 1 := by
  unfold allOnes
  simpa only [one_smul] using (e).orthonormal.inner_right_fintype (fun _ => (1:ℝ)) i

omit [Nonempty ι] in
theorem ones_sq : ‖allOnes ι‖^2 = q := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [allOnes]
  rw [sum_inner]
  simp_rw [one_dot]
  simp

omit [Nonempty ι] in
theorem total_sq_int : Integrable (fun x : V => totalScore x ^ 2) G := by
  simpa only [total_dot] using Quantization.square_int (allOnes ι)

omit [Nonempty ι] in
theorem total_sq : (∫ x : V, totalScore x ^ 2 ∂G) = q := by
  simpa only [total_dot, ones_sq] using Quantization.square_mean (allOnes ι)

private def reflectScore (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (Submodule.span ℝ ({allOnes ι} : Set (EuclideanSpace ℝ ι)))ᗮ.reflection

omit [Nonempty ι] in
private theorem reflect_coord (x : V) (i : ι) :
    reflectScore ι x i = x i - 2 * totalScore x / q := by
  rw [← coord_dot, reflectScore, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, neg_sub, inner_sub_right, coord_dot,
    two_smul ℕ, inner_add_right, real_inner_smul_right, one_dot, total_dot]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ones_sq]
  ring

private theorem reflect_total (x : V) : totalScore (reflectScore ι x) = -totalScore x := by
  unfold totalScore
  simp_rw [reflect_coord, totalScore]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  ring

omit [DecidableEq ι] in
theorem top_iff (i : ι) (x : V) : top x = x i ↔ ∀ j, x j ≤ x i := by
  constructor
  · intro h j
    exact (le_top x j).trans_eq h
  · intro h
    obtain ⟨j,hj⟩ := top_eq x
    exact le_antisymm (hj.trans_le (h _)) (le_top _ _)

private theorem reflect_simplex (i : ι) (x : V) :
    simplex i (reflectScore ι x) = simplex i x := by
  simp only [simplex, top_iff]
  simp only [reflect_coord, sub_le_sub_iff_right]

omit [Nonempty ι] [DecidableEq ι] in
theorem total_perm (p : Equiv.Perm ι) (x : V) :
    totalScore (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p x) = totalScore x := by
  unfold totalScore
  rw [← Equiv.sum_comp p]
  simp_rw [permute]

private theorem weighted_total_sq (i : ι) :
    (∫ x, simplex i x * totalScore x ^ 2 ∂G) = 1 := by
  let f (j : ι) := ∫ x, simplex j x * totalScore x ^ 2 ∂G
  have he (j : ι) : f j = f i := by
    let p := Equiv.swap i j
    have hm := (simplex_cell j).measurable
    unfold f
    rw [change_coords (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p) _ (by unfold totalScore; fun_prop)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have hw := perm_cell p x i
    rw [show p i = j from Equiv.swap_apply_left ..] at hw
    simp only [total_perm, hw]
  have hw : (∑ j, f j) = q := by
    unfold f
    rw [← integral_finsetSum _ (fun j _ => (simplex_cell j).weighted total_sq_int)]
    conv_rhs => rw [← total_sq]
    apply integral_congr_ae
    filter_upwards [simplex_partition.total] with x hx
    rw [← sum_mul, hx, one_mul]
  rw [sum_congr rfl (fun j _ => he j), sum_const, card_univ, nsmul_eq_mul] at hw
  exact mul_left_cancel₀ (show q ≠ 0 by positivity) (hw.trans (mul_one q).symm)

theorem weighted_total (i : ι) : (∫ x, simplex i x * totalScore x ∂G) = 0 := by
  have hm := (simplex_cell i).measurable
  have h := change_coords (reflectScore ι) (fun x => simplex i x * totalScore x)
    (by unfold totalScore; fun_prop)
  simp_rw [reflect_simplex, reflect_total, mul_neg, integral_neg] at h
  linarith

theorem weighted_product (i k : ι) :
    (∫ x : V, simplex i x * (x k * totalScore x) ∂G) = 1 / q := by
  have hm := (simplex_cell i).measurable
  have hi : Integrable (fun x : V => x k * totalScore x) G := by
    simpa only [coord_dot, total_dot] using pair_int (e k) (allOnes ι)
  have he (x : V) : simplex i (reflectScore ι x) *
      (reflectScore ι x k * totalScore (reflectScore ι x)) =
      (2/q)*(simplex i x * totalScore x ^ 2) - simplex i x * (x k * totalScore x) := by
    rw [reflect_simplex, reflect_total, reflect_coord]
    ring
  have h := change_coords (reflectScore ι) (fun x : V => simplex i x * (x k * totalScore x))
    (by unfold totalScore; fun_prop)
  simp_rw [he] at h
  rw [integral_sub (((simplex_cell i).weighted total_sq_int).const_mul _) ((simplex_cell i).weighted hi),
    integral_const_mul, weighted_total_sq] at h
  rw [show (2:ℝ)/q = 2*(1/q) by ring] at h
  linarith

theorem row_zero (i k : ι) : ∑ l, H i k l = 0 := by
  have hi (l : ι) : Integrable (fun x : V => x k * x l) G := by
    simpa only [coord_dot] using pair_int (e k) (e l)
  simp_rw [H_eq]
  rw [sum_sub_distrib,
    ← integral_finsetSum _ (fun j _ => (simplex_cell i).weighted (hi j)), ← mul_sum,
    ← inner_sum, ← allOnes, one_dot]
  simp_rw [← mul_sum]
  change (∫ x : V, simplex i x * (x k * totalScore x) ∂G) - 1/q * 1 = 0
  rw [weighted_product, mul_one, sub_self]

theorem winner_norm [Nontrivial ι] (i : ι) :
    radiusSq ι / q^2 ≤ ‖moment (simplex i)‖^2 := by
  have hm : ⟪bary ι,moment (simplex i)⟫ = 0 := by
    rw [bary, ← allOnes, real_inner_smul_left, ← (simplex_cell i).first_mean]
    simp_rw [total_dot, weighted_total, mul_zero]
  have hw := real_inner_le_norm (vertex i) (moment (simplex i))
  rw [show ⟪vertex i,moment (simplex i)⟫ = price ι / q by
        rw [vertex, inner_sub_left, hm, winner_first, sub_zero]] at hw
  have hs := pow_le_pow_left₀ (div_nonneg (price_pos (ι := ι)).le (by positivity)) hw 2
  rw [mul_pow, vertex_sq, div_pow] at hs
  rw [radiusSq, div_right_comm]
  exact (div_le_iff₀ shape_pos).mpr (hs.trans_eq (mul_comm _ _))
