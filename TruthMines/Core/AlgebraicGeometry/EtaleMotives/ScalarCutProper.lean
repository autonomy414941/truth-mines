/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCartierProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalSupportChow

/-! # Proper covariance of the principal divisor of a scalar on integral cycles -/
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
open ChowPush
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
attribute [local instance] topOpenNonempty

private theorem principal_pull_scalar [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : Γ(Y,⊤)) :
    overPush f s (principalCycle (X.germToFunctionField ⊤ (f.appTop t))) =
      f.residueDegree (genericPoint X) • principalCycle (Y.germToFunctionField ⊤ t) := by
  let F := functionFieldMapOfGeneric f (map_generic_of_dominant f)
  let q := Y.germToFunctionField ⊤ t
  have h : F q = X.germToFunctionField ⊤ (f.appTop t) :=
    by
      let x := genericPoint X
      dsimp only [q,F]
      rw [← Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := f x) trivial t,
        ← X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial (f.appTop t),
        functionFieldMapOfGeneric_algebraMap]
      apply congrArg (@algebraMap (X.presheaf.stalk x) X.functionField _ _ (stalkFunctionFieldAlgebra X x))
      exact congr($(CommRingCat.hom_ext_iff.mp (f.germ_stalkMap ⊤ x trivial)) t)
  change overPush f s _ = _ • principalCycle q
  rw [←h]
  by_cases hz : q = 0
  · rw [hz,map_zero]
    have a : principalCycle (0 : X.functionField) = 0 := by ext x; simp
    have b : principalCycle (0 : Y.functionField) = 0 := by ext y; simp
    simp [a,b]
  · let v := Units.mk0 q hz
    have b := proper_cartierWeil_pull f s (principalCartier Y v)
    rw [pullCartierDivisor_principal,cartierWeilCycle_principal,cartierWeilCycle_principal,
      field_mapCoeff_eq_residueDegree] at b
    exact b

private theorem push_congr {A B : Scheme.{u}} [CompactSpace A] [CompactSpace B]
    {u v : A ⟶ B} [IsProper u] [IsProper v] (e : u = v)
    (δ : A → ℤ) (ε : B → ℤ) (b : AlgebraicCycle A ℤ) :
    nativePushHom u δ ε b = nativePushHom v δ ε b := by subst v; rfl

private theorem proper_scalar_on_point (f : X ⟶ Y) [IsProper f]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : Γ(Y,⊤)) (x : X) :
    overPush f s (scalarBranchCycle (f.appTop t) x) =
      f.residueDegree x • scalarBranchCycle t (f x) := by
  let W := pointClosure X x
  let V := pointClosure Y (f x)
  obtain ⟨g,hg,pg,fac⟩ := exists_proper_pointClosure_map f x
  let : IsDominant g := hg
  let : IsProper g := pg
  have fac' : g ≫ V.inclusion = W.inclusion ≫ f := fac
  have hs : g ≫ V.inclusion ≫ s = W.inclusion ≫ f ≫ s := by
    simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ s) fac'
  have ht : g.appTop (V.inclusion.appTop t) = W.inclusion.appTop (f.appTop t) := by
    change (g ≫ V.inclusion).appTop t = (W.inclusion ≫ f).appTop t
    rw [fac]
  let Q := W.carrier.germToFunctionField ⊤ (W.inclusion.appTop (f.appTop t))
  have hpr := principal_pull_scalar g (V.inclusion ≫ s) (V.inclusion.appTop t)
  rw [ht,residueDegree_pointClosure_map g fac] at hpr
  change overPush f s (W.divisor Q) = _ • V.divisor _
  rw [←push_closed_principal (f ≫ s) W Q,←push_closed_principal s V]
  have hh := nativePushHom_comp_ofField g V.inclusion s (principalCycle Q)
  rw [ofField_congr hs] at hh
  have hl := nativePushHom_comp_ofField W.inclusion f s (principalCycle Q)
  have eqtot := push_congr fac' (CycleDimensionFunction.ofField (W.inclusion ≫ f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim (principalCycle Q)
  change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = _
  rw [hl,←eqtot,←hh]
  change nativePushHom g (CycleDimensionFunction.ofField (g ≫ V.inclusion ≫ s)).dim
    (CycleDimensionFunction.ofField (V.inclusion ≫ s)).dim (principalCycle Q) = _ at hpr
  rw [ofField_congr hs] at hpr
  rw [hpr,map_nsmul]

/-- Proper covariance already holds on the integral cycle representatives,
including components contained in the zero scheme or contracted in dimension. -/
theorem scalarCut_proper (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : Γ(Y,⊤)) (a : AlgebraicCycle X ℤ) :
    overPush f s (scalarCut (f.appTop t) a) = scalarCut t (overPush f s a) := by
  let P := nativePushHom f (CycleDimensionFunction.ofField (f ≫ s)).dim (CycleDimensionFunction.ofField s).dim
  let A := P.comp (scalarCut (f.appTop t))
  let B := (scalarCut t).comp P
  have e : a ∈ (A-B).ker := cycle_mem_of_pointBasisOne _ a (by
    intro x _
    apply sub_eq_zero.mpr
    change overPush f s (scalarCut _ (pointBasisOne X x)) = scalarCut t (nativePushHom f _ _ (pointBasisOne X x))
    rw [scalarCut_point,push_pointBasisOne f (.ofField (f ≫ s)) (.ofField s),field_mapCoeff_eq_residueDegree,map_nsmul,scalarCut_point]
    exact proper_scalar_on_point f s t x)
  exact sub_eq_zero.mp e
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
