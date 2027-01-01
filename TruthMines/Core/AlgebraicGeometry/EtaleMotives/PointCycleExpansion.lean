/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.StalkComponents
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointClosureCycle

/-! # Point expansions and fundamental multiplicities of integer cycles -/

@[expose] public noncomputable section
open IsLocalRing _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Set Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
/-- Linear extension from the integer point basis of a genuine algebraic cycle. -/
def extendPointCycles {T : Scheme.{u}} [CompactSpace T] {A : Type*} [AddCommGroup A]
    (v : T → A) : AlgebraicCycle T ℤ →+ A :=
  (Finsupp.liftAddHom (fun t ↦ zmultiplesHom A (v t))).comp (cycleFiniteEquiv T).toAddMonoidHom

/-- An evaluation on the linear extension of point cycles sees exactly one
basis coefficient if all other point evaluations vanish. -/
theorem evaluate_single_support {T : Scheme.{u}} [CompactSpace T] {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (e : G →+ H) (a : AlgebraicCycle T ℤ) (v : T → G)
    (t : T) (zero : ∀ s, s ≠ t → e (v s) = 0) :
    e (extendPointCycles v a) = a t • e (v t) := by
  classical
  simp only [extendPointCycles, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply,
    Finsupp.sum,map_sum,zmultiplesHom_apply,map_zsmul]
  apply Finset.sum_eq_single t
  · intro s _ h
    simp [zero s h]
  · intro h
    have ht : ((cycleFiniteEquiv T) a) t = 0 := Finsupp.notMem_support_iff.mp h
    change ((cycleFiniteEquiv T) a) t • e (v t) = 0
    rw [ht,zero_smul]

/-- The native integral cycle of one point, with coefficient one. -/
abbrev pointBasisOne (T : Scheme.{u}) [CompactSpace T] (x : T) : AlgebraicCycle T ℤ :=
  (cycleFiniteEquiv T).symm (Finsupp.single x 1)

/-- The integral fundamental cycle is precisely the point cycle of the generic point. -/
theorem fundamentalCycle_eq_pointBasisOne (T : Scheme.{u}) [IsIntegral T] [_root_.AlgebraicGeometry.IsNoetherian T] :
    fundamentalCycle T = pointBasisOne T (genericPoint T) := by
  ext t
  change fundamentalCycle T t = Finsupp.single (genericPoint T) (1:ℤ) t
  rw [fundamentalCycle_of_integral,Finsupp.single_apply]
  split_ifs <;> simp_all

/-- Finite local length detects a component generic point without a
reducedness assumption. -/
theorem generic_of_stalk_length_finite {T : Scheme.{u}} (t : T)
    (h : length (T.presheaf.stalk t) (T.presheaf.stalk t) ≠ ⊤) : t ∈ genericPoints T := by
  have hA := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  have hdim := Ring.krullDimLE_iff.mp (isArtinianRing_iff_krullDimLE_zero.mp hA)
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  apply (mem_genericPoints_iff_coheight_zero t).mpr
  apply le_antisymm _ bot_le
  exact_mod_cast hdim

theorem fundamentalCycle_length (X : Scheme.{u}) [_root_.AlgebraicGeometry.IsNoetherian X] (x : X) :
    fundamentalCycle X x = ((length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat : ℤ) := by
  classical
  rw [fundamentalCycle_apply]
  split_ifs with h
  · rfl
  · have ht : length (X.presheaf.stalk x) (X.presheaf.stalk x) = ⊤ :=
      Classical.byContradiction (fun hn ↦ h (generic_of_stalk_length_finite x hn))
    simp [ht]


theorem length_residue_one (A : Type u) [CommRing A] [IsLocalRing A] :
    length A (A ⧸ maximalIdeal A) = 1 := by
  rw [Module.length_eq_one_iff,
    isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := A ⧸ maximalIdeal A)
      Ideal.Quotient.mk_surjective]
  let := Ideal.Quotient.field (maximalIdeal A)
  exact instIsSimpleModule (A ⧸ maximalIdeal A)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
