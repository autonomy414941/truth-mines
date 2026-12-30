module

public import TruthMines.Results.Zolotarev.Homogeneous
public import TruthMines.Results.Zolotarev.Coordinates

/-!
# Integrating products of linear forms
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {d n p : ℕ} {W : Profile} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

lemma Budget.low (h : Budget W p μ) (hn : n ≤ p) :
    Integrable (fun x => ‖x‖^n) μ := by
  refine ((integrable_const (1:ℝ)).add h.1).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity),Pi.add_apply]
  rcases le_total ‖x‖ 1 with hx|hx
  · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (W.cost_nn _ _))
  exact (pow_le_pow_right₀ hx hn).trans ((by simpa using W.unweighted p x :
    ‖x‖^p ≤ W.cost p x).trans (le_add_of_nonneg_left zero_le_one))

lemma Budget.diagonal_integrable (h : Budget W p μ) (hn : n ≤ p) (T : Tensor n (Space d)) :
    Integrable (diagonal T) μ := by
  refine ((h.low hn).const_mul ‖T‖).mono' (diagonal_smooth T).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  exact diagonal_bound T x

def row (n : ℕ) (x : Space d) : Tensor n (Space d) :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun _ => innerSL ℝ x)

lemma row_apply (x : Space d) (v : Fin n → Space d) :
    row n x v = ∏ j, ⟪x,v j⟫ := by
  simp [row]

lemma row_bound (x : Space d) (v : Fin n → Space d) :
    ‖row n x v‖ ≤ ‖x‖^n * ∏ j, ‖v j‖ := by
  rw [row_apply,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_inner_le_norm (𝕜 := ℝ) x (v i))).trans_eq (by simp [prod_mul_distrib])

lemma Budget.row_int (h : Budget W p μ) (hn : n ≤ p) (v : Fin n → Space d) :
    Integrable (fun x => row n x v) μ := by
  refine ((h.low hn).mul_const (∏ j, ‖v j‖)).mono' ?_
    (Eventually.of_forall fun x => row_bound x v)
  simp_rw [row_apply]
  fun_prop

def multilinear (h : Budget W p μ) (hn : n ≤ p) :
    MultilinearMap ℝ (fun _ : Fin n => Space d) ℝ where
  toFun v := ∫ x, row n x v ∂μ
  map_update_add' v i a b := by
    simp_rw [ContinuousMultilinearMap.map_update_add]
    exact integral_add (h.row_int hn _) (h.row_int hn _)
  map_update_smul' v i a b := by
    simp_rw [ContinuousMultilinearMap.map_update_smul]
    exact integral_smul _ _

def mixed (h : Budget W p μ) (hn : n ≤ p) : Tensor n (Space d) :=
  (multilinear h hn).mkContinuous (∫ x, ‖x‖^n ∂μ) (fun v => by
    change ‖∫ x, row n x v ∂μ‖ ≤ _
    rw [← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (h.row_int hn v).norm ((h.low hn).mul_const _) fun x => row_bound x v))

lemma mixed_apply (h : Budget W p μ) (hn : n ≤ p) (v : Fin n → Space d) :
    mixed h hn v = ∫ x, ∏ j, ⟪x,v j⟫ ∂μ := by
  simp_rw [← row_apply]
  rfl

lemma mixed_symmetric (h : Budget W p μ) (hn : n ≤ p) : Symmetric (mixed h hn) := by
  intro v σ
  rw [mixed_apply,mixed_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => Equiv.prod_comp σ (fun j => ⟪x,v j⟫))

end TruthMines.Zolotarev
