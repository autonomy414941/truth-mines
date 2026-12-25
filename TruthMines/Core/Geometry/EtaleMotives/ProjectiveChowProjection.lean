/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.NumericalCurveProjection
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChowCap

/-! # Proper and flat projection formulas on integral Chow groups

The operators in both formulas act on the actual quotient by rational
equivalence. Embeddings of the source and target are unrelated and only
used to construct the first Chern cap; the algebraic morphism between
the schemes is arbitrary subject to the indicated proper or flat hypothesis.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u v w
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {τ : Type w} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℬ : ℕ → τ) [GradedRing ℬ]
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
variable (i : X ⟶ Proj 𝒜) [IsAffineHom i] (j : Y ⟶ Proj ℬ) [IsAffineHom j]

/-- Stacks, §42.26, proper projection formula, now on Chow groups in every dimension. -/
theorem proper_projectiveChowCap (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (properChowPush f s p).comp (projectiveChowCap 𝒜 i (f ≫ s) p (isRankOneSchemeModule_pullback f hM)) =
    (projectiveChowCap ℬ j s p hM).comp (properChowPush f s (p+1)) := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (proper_lineBundleCapCycles f s p hM) a

/-- Stacks, §42.26, flat projection formula, with the geometric relative-dimension shift. -/
theorem flat_projectiveChowCap (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension f r)
    (p : ℤ) {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (projectiveChowCap 𝒜 i (f ≫ s) (p+r) (isRankOneSchemeModule_pullback f hM)).comp
      (fieldFlatChowPull f s (f ≫ s) rfl hr (p+1) ((p+r)+1) (by omega)) =
    (fieldFlatChowPull f s (f ≫ s) rfl hr p (p+r) rfl).comp (projectiveChowCap ℬ j s p hM) := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (flat_lineBundleCapCycles f s hr p hM) a

/-- A change of isomorphic sheaf does not change the descended operator. -/
theorem projectiveChowCap_iso (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : ℤ)
    {M N : X.Modules} (e : M ≅ N) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    projectiveChowCap 𝒜 i s p hM = projectiveChowCap 𝒜 i s p hN := by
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
      (projectiveChowCap 𝒜 i s (n : ℤ) (hM 0))

/-- Moving the whole tuple of divisors through proper push preserves the
mixed intersection number in every dimension. -/
theorem mixedChowIntersection_proper (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K)) [IsProper s]
    (n : ℕ) (M : Fin n → Y.Modules) (hM : ∀ a, IsRankOneSchemeModule (M a)) :
    mixedChowIntersection 𝒜 i (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a)) =
      (mixedChowIntersection ℬ j s n M hM).comp (properChowPush f s (n : ℤ)) := by
  induction n with
  | zero => exact (chowDegree_push f s).symm
  | succ n ih =>
    apply AddMonoidHom.ext; intro c
    change mixedChowIntersection 𝒜 i (f ≫ s) n _ _
      (projectiveChowCap 𝒜 i (f ≫ s) (n : ℤ) (isRankOneSchemeModule_pullback f (hM 0)) c) = _
    have h := ih (fun a ↦ M a.succ) (fun a ↦ hM a.succ)
    rw [h]
    apply congrArg (mixedChowIntersection ℬ j s n (fun a ↦ M a.succ) (fun a ↦ hM a.succ))
    exact DFunLike.congr_fun (proper_projectiveChowCap 𝒜 ℬ i j f s n (hM 0)) c

/-- Under a finite locally free cover of rank d, all mixed intersection
numbers scale by d, counting non-reduced and inseparable fibres. -/
theorem mixedChowIntersection_finiteFlat (f : X ⟶ Y) [IsFinite f] [AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [IsProper s] (d : ℕ) (hd : ∀ y, f.finrank y = d)
    (n : ℕ) (M : Fin n → Y.Modules) (hM : ∀ a, IsRankOneSchemeModule (M a)) :
    (mixedChowIntersection 𝒜 i (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a))).comp
      (fieldFlatChowPull f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) (n : ℤ) n (by simp)) =
      d • mixedChowIntersection ℬ j s n M hM := by
  apply AddMonoidHom.ext; intro c
  rw [mixedChowIntersection_proper 𝒜 ℬ i j f s n M hM]
  have e := DFunLike.congr_fun (finiteFlat_chow_trace f s d hd (n : ℤ)) c
  change (mixedChowIntersection ℬ j s n M hM) (properChowPush f s _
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
    mixedChowIntersection 𝒜 i (f ≫ s) n (fun a ↦ (Scheme.Modules.pullback f).obj (M a))
      (fun a ↦ isRankOneSchemeModule_pullback f (hM a)) (integralFundamentalClass _ n hx) =
      (f.residueDegree (genericPoint X) : ℤ) * (mixedChowIntersection ℬ j s n M hM (integralFundamentalClass _ n hy)) := by
  rw [mixedChowIntersection_proper 𝒜 ℬ i j f s n M hM,AddMonoidHom.comp_apply,
    proper_integralFundamentalClass f s n hx hy,map_nsmul,nsmul_eq_mul]

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
