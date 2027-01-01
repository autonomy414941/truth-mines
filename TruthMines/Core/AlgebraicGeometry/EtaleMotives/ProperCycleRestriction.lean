/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedPointOperations
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCurvePrincipalDegree

/-! # Restriction of coefficients to a locally closed subscheme under proper pushforward -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {A B X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
private theorem restrict_point_in {U V : Scheme.{u}} [CompactSpace U] [CompactSpace V]
    (e : U ↪ V) (x : U) : cycleRestrict e (pointBasisOne V (e x)) = pointBasisOne U x := by
  classical
  ext y
  simp [cycleRestrict_apply, pointBasisOne_apply]
private theorem restrict_point_out {U V : Scheme.{u}} [CompactSpace U] [CompactSpace V]
    (e : U ↪ V) {x : V} (h : x ∉ Set.range e) : cycleRestrict e (pointBasisOne V x) = 0 := by
  classical
  ext y
  rw [cycleRestrict_apply,pointBasisOne_apply,ite_eq_right (fun hxy ↦ h ⟨y,hxy.symm⟩)]
  rfl

/-- Coefficient restriction (not a Chow pullback) commutes with proper push along a
Cartesian locally closed subscheme: immersions preserve the actual residue fields. -/
theorem cycleRestrict_overPush_immersion (i : A ⟶ X) (g : A ⟶ B) (f : X ⟶ Y) (j : B ⟶ Y)
    (sq : IsPullback i g f j) [IsImmersion i] [IsImmersion j] [IsProper f] [IsProper g]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] (a : AlgebraicCycle X ℤ) :
    cycleRestrict ⟨j,j.isEmbedding.injective⟩ (overPush f s a) =
      overPush g (j ≫ s) (cycleRestrict ⟨i,i.isEmbedding.injective⟩ a) := by
  let ei : A ↪ X := ⟨i,i.isEmbedding.injective⟩
  let ej : B ↪ Y := ⟨j,j.isEmbedding.injective⟩
  let P := (cycleRestrict ej).comp (overPush f s)
  let Q := (overPush g (j ≫ s)).comp (cycleRestrict ei)
  have e : a ∈ (P-Q).ker := cycle_mem_of_pointBasisOne _ a (by
    intro x _
    apply sub_eq_zero.mpr
    change cycleRestrict ej (nativePushHom f _ _ (pointBasisOne X x)) =
      nativePushHom g _ _ (cycleRestrict ei (pointBasisOne X x))
    rw [push_pointBasisOne f (.ofField (f ≫ s)) (.ofField s),field_mapCoeff_eq_residueDegree,map_nsmul]
    by_cases hx : x ∈ Set.range i
    · obtain ⟨t,rfl⟩ := hx
      have hw : f (i t) = j (g t) := congrArg (fun m : A ⟶ Y ↦ m t) sq.w
      have hd := congrArg (fun m : A ⟶ Y ↦ m.residueDegree t) sq.w
      simp only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one] at hd
      rw [show i t = ei t from rfl,restrict_point_in ei t,push_pointBasisOne g
        (.ofField (g ≫ j ≫ s)) (.ofField (j ≫ s)),field_mapCoeff_eq_residueDegree]
      change f.residueDegree (i t) • cycleRestrict ej (pointBasisOne Y (f (i t))) = _
      rw [hw,show j (g t) = ej (g t) from rfl,restrict_point_in ej (g t),hd]
    · have hy : f x ∉ Set.range j := by
        have h : Set.range i = f ⁻¹' Set.range j := range_of_pullback_square sq
        rwa [h] at hx
      rw [restrict_point_out ej hy,restrict_point_out ei hx,smul_zero,map_zero])
  exact sub_eq_zero.mp e
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
