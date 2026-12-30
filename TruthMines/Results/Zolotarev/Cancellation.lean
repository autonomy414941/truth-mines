module

public import TruthMines.Results.Zolotarev.Products

/-!
# Cancellation of the jets forced by the projected bound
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

open TruthMines.CramerWold (unitDir unitDir_norm unitDir_scale)

variable {d n p : ℕ} {W : Profile} {D : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma monomial (hn : n < p) (a : ℝ) : Smooth (fun t : ℝ => (a*t)^n) p 0 := by
  let T : Tensor n ℝ := a^n • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ
  have he : (fun t : ℝ => (a*t)^n) = diagonal T := by
    ext x
    simp [diagonal,T,mul_pow]
  have hs : Symmetric T := by
    intro v σ
    simp [T,Equiv.prod_comp σ v]
  rw [he]
  exact ⟨diagonal_smooth T,fun x => by rw [high hs hn]; simp⟩

lemma Projected.powers (h : Projected μ ν p D) (hn : n < p) (v : Space d) :
    (∫ x, ⟪x,v⟫^n ∂μ) = ∫ x, ⟪x,v⟫^n ∂ν := by
  by_cases hv : v = 0
  · simp [hv,integral_const]
  have hu := h.test _ (unitDir_norm hv) _ _ (monomial hn ‖v‖)
  simp_rw [← real_inner_smul_right,unitDir_scale hv] at hu
  rw [zero_mul,abs_nonpos_iff,gap,sub_eq_zero] at hu
  exact hu

theorem Projected.mixed (h : Projected μ ν p D) (hμ : Budget W p μ) (hν : Budget W p ν)
    (hn : n < p) : mixed hμ hn.le = mixed hν hn.le := by
  apply diagonal_eq (mixed_symmetric _ _) (mixed_symmetric _ _)
  ext v
  simp [diagonal,mixed_apply,h.powers hn]

lemma expansion (T : Tensor n (Space d)) (x : Space d) :
    diagonal T x = ∑ a : Fin n → Fin d,
      (row n x (fun j => axis (a j))) * T (fun j => axis (a j)) := by
  have he := T.map_sum (α := fun _ => Fin d) (fun _ i => x i • axis i)
  simp only [coordinates] at he
  rw [diagonal,he]
  apply sum_congr rfl
  intro a _
  rw [T.map_smul_univ (fun j => x (a j)) (fun j => axis (a j)),row_apply]
  simp [axis,EuclideanSpace.inner_single_right]

lemma evaluated (h : Budget W p μ) (hn : n ≤ p) (T : Tensor n (Space d)) :
    (∫ x, diagonal T x ∂μ) = ∑ a : Fin n → Fin d,
      mixed h hn (fun j => axis (a j)) * T (fun j => axis (a j)) := by
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun a _ => (h.row_int hn _).mul_const _)]
  exact sum_congr rfl fun a _ => by rw [integral_mul_const]; rfl

theorem Projected.cancel (h : Projected μ ν p D) (hμ : Budget W p μ)
    (hν : Budget W p ν) (hn : n < p) (T : Tensor n (Space d)) :
    gap μ ν (diagonal T) = 0 := by
  rw [gap,evaluated hμ hn.le,evaluated hν hn.le,h.mixed hμ hν hn,sub_self]

end TruthMines.Zolotarev
