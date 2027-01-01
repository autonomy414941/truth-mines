/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NumericalCurveProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowCap

/-! # Proper and flat projection formulas on integral Chow groups

The operators in both formulas act on the actual quotient by rational
equivalence. The source and target need only have affine neighbourhoods of finite sets,
which is automatic for every quasi-projective scheme over a field. No
projective presentations or compatibility between them are required.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (hX : HasFiniteAffineNeighborhoods X) (hY : HasFiniteAffineNeighborhoods Y)

/-- Stacks, §42.26, proper projection formula, now on Chow groups in every dimension. -/
theorem proper_affineNeighborhoodChowCap (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (properChowPush f s p).comp (affineNeighborhoodChowCap hX (f ≫ s) p (isRankOneSchemeModule_pullback f hM)) =
    (affineNeighborhoodChowCap hY s p hM).comp (properChowPush f s (p+1)) := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (proper_lineBundleCapCycles f s p hM) a

/-- Stacks, §42.26, flat projection formula, with the geometric relative-dimension shift. -/
theorem flat_affineNeighborhoodChowCap (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [_root_.AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension f r)
    (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (affineNeighborhoodChowCap hX (f ≫ s) (p+r) (isRankOneSchemeModule_pullback f hM)).comp
      (fieldFlatChowPull f s (f ≫ s) rfl hr (p+1) ((p+r)+1) (by omega)) =
    (fieldFlatChowPull f s (f ≫ s) rfl hr p (p+r) rfl).comp (affineNeighborhoodChowCap hY s p hM) := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (flat_lineBundleCapCycles f s hr p hM) a

/-- A change of isomorphic sheaf does not change the descended operator. -/
theorem affineNeighborhoodChowCap_iso (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : ℤ)
    {M N : X.Modules} (e : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    affineNeighborhoodChowCap hX s p hM = affineNeighborhoodChowCap hX s p hN := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (lineBundleCapCycles_iso (.ofField s) p e hM hN) a

/-- The ordered mixed intersection number of an arbitrary tuple of line
bundles on an integral Chow class. The structural degree at the last
step counts the residue fields, not just geometric points. -/
def mixedChowIntersection (s : X ⟶ Spec (.of K)) [IsProper s] :
    (n : ℕ) → (M : Fin n → X.Modules) → (∀ a, IsRankOneSchemeModule (M a)) →
      ChowGroup (.ofField s) (n : ℤ) →+ ℤ
  | 0, _, _ => chowDegree s
  | n+1, M, hM =>
    (mixedChowIntersection s n (fun a ↦ M a.succ) (fun a ↦ hM a.succ)).comp
      (affineNeighborhoodChowCap hX s (n : ℤ) (hM 0))

/-- Moving the whole tuple of divisors through proper push preserves the
mixed intersection number in every dimension. -/
theorem mixedChowIntersection_proper (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K)) [IsProper s]
    (n : ℕ) (M : Fin n → Y.Modules) (hM : ∀ a, IsRankOneSchemeModule (M a)) :
    mixedChowIntersection hX (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a)) =
      (mixedChowIntersection hY s n M hM).comp (properChowPush f s (n : ℤ)) := by
  induction n with
  | zero => exact (chowDegree_push f s).symm
  | succ n ih =>
    apply AddMonoidHom.ext; intro c
    change mixedChowIntersection hX (f ≫ s) n _ _
      (affineNeighborhoodChowCap hX (f ≫ s) (n : ℤ) (isRankOneSchemeModule_pullback f (hM 0)) c) = _
    have h := ih (fun a ↦ M a.succ) (fun a ↦ hM a.succ)
    rw [h]
    apply congrArg (mixedChowIntersection hY s n (fun a ↦ M a.succ) (fun a ↦ hM a.succ))
    exact DFunLike.congr_fun (proper_affineNeighborhoodChowCap hX hY f s n (hM 0)) c

/-- Under a finite locally free cover of rank d, all mixed intersection
numbers scale by d, counting non-reduced and inseparable fibres. -/
theorem mixedChowIntersection_finiteFlat (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [IsProper s] (d : ℕ) (hd : ∀ y, f.finrank y = d)
    (n : ℕ) (M : Fin n → Y.Modules) (hM : ∀ a, IsRankOneSchemeModule (M a)) :
    (mixedChowIntersection hX (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a))).comp
      (fieldFlatChowPull f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) (n : ℤ) n (by simp)) =
      d • mixedChowIntersection hY s n M hM := by
  apply AddMonoidHom.ext; intro c
  rw [mixedChowIntersection_proper hX hY f s n M hM]
  have e := DFunLike.congr_fun (finiteFlat_chow_trace f s d hd (n : ℤ)) c
  change (mixedChowIntersection hY s n M hM) (properChowPush f s _
    (fieldFlatChowPull f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) _ _ (by simp) c)) = _
  rw [show properChowPush f s (n : ℤ) (fieldFlatChowPull f s (f ≫ s) rfl
    (quasiFinite_pureDimension_zero f) (n : ℤ) n (by simp) c) = d • c from e,map_nsmul]
  rfl

/-- The fundamental class in its actual dimension, with integral coefficients. -/
def integralFundamentalClass [IsIntegral X] (δ : CycleDimensionFunction X) (p : ℤ)
    (hp : δ.dim (genericPoint X) = p) : ChowGroup δ p :=
  QuotientAddGroup.mk' _ ⟨fundamentalCycle X, by
    rw [fundamentalCycle_eq_pointBasisOne]; exact pointBasisOne_mem_degree δ p _ hp⟩

/-- A proper dominant map between equal-dimensional integral schemes
pushes the fundamental class to the full generic field degree times the
target fundamental class. No finite, flat or separability assumption is made. -/
theorem proper_integralFundamentalClass [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : ℤ)
    (hx : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) = p)
    (hy : (CycleDimensionFunction.ofField s).dim (genericPoint Y) = p) :
    properChowPush f s p (integralFundamentalClass _ p hx) =
      f.residueDegree (genericPoint X) • integralFundamentalClass _ p hy := by
  unfold integralFundamentalClass
  rw [properChowPush_mk,← map_nsmul]
  apply congrArg (QuotientAddGroup.mk' _); apply Subtype.ext
  change nativePushHom f _ _ (fundamentalCycle X) = f.residueDegree (genericPoint X) • fundamentalCycle Y
  rw [fundamentalCycle_eq_pointBasisOne,fundamentalCycle_eq_pointBasisOne,push_pointBasisOne,
    field_mapCoeff_eq_residueDegree f s,map_generic_of_dominant f]

/-- The classical degree formula for mixed divisors on integral proper schemes.
A birational modification has degree one; in general the full extension
degree of their function fields scales the intersection number. -/
theorem mixedIntersectionNumber_genericDegree [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of K)) [IsProper s]
    (n : ℕ) (M : Fin n → Y.Modules) (hM : ∀ a, IsRankOneSchemeModule (M a))
    (hx : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) = n)
    (hy : (CycleDimensionFunction.ofField s).dim (genericPoint Y) = n) :
    mixedChowIntersection hX (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a)) (integralFundamentalClass _ n hx) =
      (f.residueDegree (genericPoint X) : ℤ) * (mixedChowIntersection hY s n M hM (integralFundamentalClass _ n hy)) := by
  rw [mixedChowIntersection_proper hX hY f s n M hM,AddMonoidHom.comp_apply,
    proper_integralFundamentalClass f s n hx hy,map_nsmul,nsmul_eq_mul]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
