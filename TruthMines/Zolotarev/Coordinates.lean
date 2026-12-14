module

public import TruthMines.Zolotarev.Weighted

/-!
# Coordinate partial derivatives and operator norm
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

variable {d p : ℕ} {f : Space d → ℝ}

lemma coordinates (x : Space d) : ∑ i, x i • axis i = x := by
  ext j
  simp [axis,Pi.single_apply]

lemma manhattan (x : Space d) : (∑ i, ‖x i‖) ≤ √d * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simpa using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin d => 1) (fun i => ‖x i‖)

lemma tensor (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Space d) ℝ)
    (h : ∀ a : Fin p → Fin d, |T (fun j => axis (a j))| ≤ 1) :
    ‖T‖ ≤ (√d)^p := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro x
  have he := T.map_sum (α := fun _ => Fin d) (fun j i => x j i • axis i)
  simp only [coordinates] at he
  rw [he]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ a : Fin p → Fin d, ∏ j, ‖x j (a j)‖ := by
      apply sum_le_sum
      intro a _
      rw [T.map_smul_univ (fun j => x j (a j)) (fun j => axis (a j)),norm_smul,
        norm_prod]
      exact mul_le_of_le_one_right (by positivity) (h a)
    _ = ∏ j, ∑ i, ‖x j i‖ := (Fintype.prod_sum
      (κ := fun _ : Fin p => Fin d) fun j i => ‖x j i‖).symm
    _ ≤ ∏ j, (√d * ‖x j‖) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => manhattan _)
    _ = _ := by simp [prod_mul_distrib]

/-- The order-p partials are bounded by one, in every order of differentiation. -/
structure Coordinate (f : Space d → ℝ) (p : ℕ) : Prop where
  regular : ContDiff ℝ ∞ f
  bound : ∀ x, ∀ a : Fin p → Fin d,
    |iteratedFDeriv ℝ p f x (fun j => axis (a j))| ≤ 1

lemma Coordinate.smooth (h : Coordinate f p) : Smooth f p ((√d)^p) :=
  ⟨h.regular,fun x => tensor _ (h.bound x)⟩

end TruthMines.Zolotarev
