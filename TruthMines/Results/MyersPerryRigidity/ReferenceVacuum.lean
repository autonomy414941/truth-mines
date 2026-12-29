module
public import TruthMines.Results.MyersPerryRigidity.ReferenceLowered
public import TruthMines.Results.MyersPerryRigidity.ReferenceRicci
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Identify the polynomial contractions with Ricci of the smooth ingoing metric. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open Entry TruthMines.Core.Geometry.Lorentzian Filter Topology



theorem model_det_ne (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) :
    (model a b m y).det ≠ 0 := by
  rw [model, metric_det a b m hy.2.1 hy.2.2]
  have hs := sigma_pos a b hy.1 hy.2.1 hy.2.2
  have hr := hy.1
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)

theorem rate_gTable (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j k : I) :
    rate (gTable a b m j k) i y = S a b y * pderiv5 i (fun x => model a b m x j k) y := by
  have h : (gTable a b m j k).f =ᶠ[𝓝 y] fun x => model a b m x j k := by
    filter_upwards [open_belt.mem_nhds hy] with x hx
    exact gTable_f a b m hx j k
  unfold rate
  rw [← (gTable a b m j k).rate y hy, pderiv5, Coordinate.partialAlong_congr_nhds _ h]
  rfl

theorem christoffel_num (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (l i j : I) :
    (den a b).f y * christoffel5 (model a b m) y l i j = (connection a b m l i j).f y := by
  let g := model a b m
  let p : E := fun l => (den a b).f y * christoffel5 g y l i j
  let q : E := fun l => (connection a b m l i j).f y
  have hu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr (model_det_ne a b m hy)
  suffices he : g y *ᵥ p = g y *ᵥ q by
    have hf := congrArg ((g y)⁻¹).mulVec he
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at hf
    exact congrFun hf l
  ext k
  have h := check_lowered a b m hy k i j
  unfold lowered at h
  simp only [gTable_f a b m hy, rate_gTable a b m hy] at h
  change (∑ t, model a b m y k t * ((den a b).f y * christoffel5 (model a b m) y t i j)) =
    ∑ t, model a b m y k t * (connection a b m t i j).f y
  simp only [mul_left_comm (model a b m y k _) ((den a b).f y), ← Finset.mul_sum,
    christoffel5]
  rw [Coordinate.lower_christoffel pderiv5 (model_det_ne a b m hy), den_f]
  linear_combination -h / 2

theorem d_gamma (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (k l i j : I) :
    (den a b).f y ^ 2 * pderiv5 k (fun x => christoffel5 (model a b m) x l i j) y =
      4*y 1*y 2*(1-y 2) * rate (connection a b m l i j) k y -
      (connection a b m l i j).f y * dDen a b y k := by
  have hh : (fun x => christoffel5 (model a b m) x l i j) =ᶠ[𝓝 y]
      (fun x => (connection a b m l i j).f x / (den a b).f x) := by
    filter_upwards [open_belt.mem_nhds hy] with x hx
    exact (eq_div_iff (den_pos a b hx).ne').mpr ((mul_comm _ _).trans
      (christoffel_num a b m hx l i j))
  rw [pderiv5, Coordinate.partialAlong_congr_nhds _ hh]
  exact d_quot _ hy k

theorem d_trace (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j : I) :
    (den a b).f y ^ 2 * (∑ l, pderiv5 j (fun x => christoffel5 (model a b m) x l l i) y) =
      4*y 1*y 2*(1-y 2) * rate (tr a b i) j y -
      (tr a b i).f y * dDen a b y j := by
  have hd (l : I) (_ : l ∈ Finset.univ) :
      DifferentiableAt ℝ (fun x => christoffel5 (model a b m) x l l i) y :=
    ((Coordinate.smooth_christoffel basisVec5 open_belt (smooth_model a b m)
      (fun _ hx => model_det_ne a b m hx) l l i).contDiffAt
        (open_belt.mem_nhds hy)).differentiableAt (by simp)
  have hh : (fun x => ∑ l, christoffel5 (model a b m) x l l i) =ᶠ[𝓝 y]
      (fun x => (tr a b i).f x / (den a b).f x) := by
    filter_upwards [open_belt.mem_nhds hy] with x hx
    rw [eq_div_iff (den_pos a b hx).ne', mul_comm, Finset.mul_sum]
    simp only [christoffel_num a b m hx, trace_conn]
  unfold pderiv5
  rw [← Coordinate.partialAlong_sum _ _ hd, Coordinate.partialAlong_congr_nhds _ hh]
  exact d_quot _ hy j

/-- In the first divergence the term ∂ᵣd cancels the radial
trace, leaving a single polar correction. -/
private theorem divergence (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j : I) :
    let Γ := christoffel5 (model a b m)
    let C := connection a b m
    (den a b).f y ^ 2 * (∑ l, pderiv5 l (fun x => Γ x l j i) y) +
      (∑ k, (tr a b k).f y * (C k j i).f y) =
      4*y 1*y 2*(1-y 2)*((C 1 j i).dr y + (C 2 j i).dz y) -
        4*y 1*(1-y 2-y 2)*S a b y*(C 2 j i).f y := by
  dsimp only
  rw [Finset.mul_sum]
  simp only [d_gamma a b m hy, rate, dDen, Fin.sum_univ_five]
  simp [e]
  ring

private theorem products (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j : I) :
    let Γ := christoffel5 (model a b m)
    let C := connection a b m
    (den a b).f y ^ 2 *
      (∑ l, ∑ k, (Γ y l l k * Γ y k j i - Γ y l j k * Γ y k l i)) =
      (∑ k, (tr a b k).f y * (C k j i).f y) -
      ∑ l, ∑ k, (C l j k).f y * (C k l i).f y := by
  intro Γ C
  have he (l n p q s t : I) :
      (den a b).f y ^ 2 * (Γ y l n p * Γ y q s t) =
        (C l n p).f y * (C q s t).f y := by
    dsimp only [Γ, C]
    rw [← christoffel_num a b m hy, ← christoffel_num a b m hy]
    ring
  simp only [Finset.mul_sum, mul_sub, he, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, C, trace_conn]

theorem ricci_model (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (i j : I) :
    ricci5 (model a b m) y i j = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (den_pos a b hy).ne')
  change (den a b).f y ^ 2 *
    (∑ l, (pderiv5 l (fun x => christoffel5 (model a b m) x l j i) y -
      pderiv5 j (fun x => christoffel5 (model a b m) x l l i) y +
        ∑ k, (christoffel5 (model a b m) y l l k * christoffel5 (model a b m) y k j i -
          christoffel5 (model a b m) y l j k * christoffel5 (model a b m) y k l i))) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, products a b m hy,
    d_trace a b m hy, mul_zero]
  have hd := divergence a b m hy i j
  have hz := zero_num a b m y i j
  unfold ricciNum at hz
  dsimp only at hz hd
  linear_combination hd + hz

end Ref

end TruthMines.Results.MyersPerryRigidity
