/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBundleComplementMoments
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernMonicRelation
/-! # Recovering zero-section classes by projective fiber moments -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable {K : Type u} [Field K] {T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  [_root_.AlgebraicGeometry.IsNoetherian T] (r : ℕ) (π : T ⟶ X) [IsProper π] [Flat π]
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
  {M : T.Modules} (hM : IsRankOneSchemeModule M) (hr : FibersOfPureDimension π r)
  (H : IsPolarizedBundle r K π s M)
local notation "C" => Graded.cap (π ≫ s) hM
local notation "F" => Graded.pull π s (π ≫ s) rfl hr
local notation "P" => Graded.push π s (π ≫ s) rfl
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include H hr in
theorem zeroSectionMoment_unique (a b : Graded.Family (π ≫ s))
    (h : P a = P b) (ha : C a = 0) (hb : C b = 0) : a = b := by
  apply sub_eq_zero.mp
  apply VectorTotalSpace.moments_detect r π s hM hr H
  rintro (_|j) _
  · simp only [Function.iterate_zero_apply,map_sub,h,sub_self]
  · rw [Function.iterate_succ_apply,map_sub,ha,hb,sub_self,Function.iterate_fixed (map_zero C),map_zero]

include H in
theorem push_evaluate (b : ℕ → Graded.Family s) :
    P (ChernPolynomial.evaluate C F r b) = b 0 := by
  classical
  unfold ChernPolynomial.evaluate
  rw [map_sum,Finset.sum_eq_single (0 : Fin (r+1))]
  · simp only [Fin.val_zero,pow_zero,one_smul,Nat.sub_zero,Columns.rep_apply]
    have h := projective_moment_normalization r K π s hM hr H r le_rfl (b 0)
    change Graded.integrate π s (π ≫ s) rfl hr hM r (b 0) = b 0
    simpa using h
  · intro j _ hj
    have ne : r-j.val ≠ r := by
      have hp : 0<j.val := Nat.pos_iff_ne_zero.mpr (fun hz ↦ hj (Fin.ext hz))
      omega
    rw [map_zsmul,Columns.rep_apply]
    change _ • Graded.integrate π s (π ≫ s) rfl hr hM (r-j.val) (b j.val) = 0
    rw [projective_moment_normalization r K π s hM hr H _ (Nat.sub_le ..),ite_eq_right ne,smul_zero]
  · simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
