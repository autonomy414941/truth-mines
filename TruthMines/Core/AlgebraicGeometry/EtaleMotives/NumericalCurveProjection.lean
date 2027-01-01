/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatCapProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteResidueLift

/-! # Numerical projection for a Cartier divisor against curves

We evaluate the integral Chow cap by the degree of the proper structural
map. Thus closed points retain their residue-field degrees. Finite flat
covers scale this number by their scheme-theoretic (not separable) rank.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

/-- The intersection number of a line bundle with an integral-coefficient
one-cycle is the degree of its zero-dimensional cap. -/
def curveIntersectionNumber (s : X ⟶ Spec (.of K)) [IsProper s] {M : X.Modules}
    (hM : IsRankOneSchemeModule M) : degreeCycles (.ofField s) 1 →+ ℤ :=
  (chowDegree s).comp (lineBundleCapCycles (.ofField s) 0 hM)

/-- Numerical form of the proper projection formula, including contracted
curves, residue-field degrees, and non-algebraically-closed ground fields. -/
theorem curveIntersectionNumber_proper (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [IsProper s] {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    curveIntersectionNumber (f ≫ s) (isRankOneSchemeModule_pullback f hM) =
      (curveIntersectionNumber s hM).comp (gradedPush f (.ofField (f ≫ s)) (.ofField s) 1) := by
  ext c
  let a := lineBundleCapCycles (.ofField (f ≫ s)) 0 (isRankOneSchemeModule_pullback f hM) c
  have ep := DFunLike.congr_fun (proper_lineBundleCapCycles f s 0 hM) c
  exact (DFunLike.congr_fun (chowDegree_push f s) a).symm.trans (congrArg (chowDegree s) ep)

/-- Pulling back both the divisor and the curve across a finite flat
cover of constant rank multiplies their number by the full rank.
Neither an étale hypothesis nor separability is needed. -/
theorem curveIntersectionNumber_finiteFlat (f : X ⟶ Y) [IsFinite f] [_root_.AlgebraicGeometry.Flat f]
    (s : Y ⟶ Spec (.of K)) [IsProper s] (d : ℕ) (hd : ∀ y, f.finrank y = d)
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (curveIntersectionNumber (f ≫ s) (isRankOneSchemeModule_pullback f hM)).comp
      (fiberPullGradedCompatible f s (f ≫ s) rfl (quasiFinite_pureDimension_zero f) 1 1 (by simp)) =
      d • curveIntersectionNumber s hM := by
  ext c
  let h := quasiFinite_pureDimension_zero f
  let b := fiberPullGradedCompatible f s (f ≫ s) rfl h 1 1 (by simp) c
  have ep := DFunLike.congr_fun (curveIntersectionNumber_proper f s hM) b
  have ht : gradedPush f (.ofField (f ≫ s)) (.ofField s) 1 b = d • c := by
    apply Subtype.ext; ext y
    change nativePushHom f _ _ (fiberPullCycle f c.val) y = (d • c.val) y
    rw [finiteFlat_push_pull_apply f s c.val y,hd]
    change (d : ℤ) * c.val y = d • c.val y
    simp
  change curveIntersectionNumber (f ≫ s) (isRankOneSchemeModule_pullback f hM) b = _
  rw [ep]
  change curveIntersectionNumber s hM (gradedPush f _ _ 1 b) = d • curveIntersectionNumber s hM c
  rw [ht,map_nsmul]


private theorem proper_point_lift_multiple (f : X ⟶ Y) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : ℤ) (y : Y)
    (hy : (CycleDimensionFunction.ofField s).dim y = p) :
    ∃ (d : ℕ), 0 < d ∧ ∃ c : degreeCycles (.ofField (f ≫ s)) p,
      gradedPush f (.ofField (f ≫ s)) (.ofField s) p c =
      d • (⟨pointBasisOne Y y,pointBasisOne_mem_degree _ _ _ hy⟩ : degreeCycles (.ofField s) p) := by
  let x := finiteResidueLift f y
  obtain ⟨hx,hd⟩ := finiteResidueLift_spec f y
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  have hdim := fieldDimension_eq_of_residueDegree_pos f s x hd
  have hxp : δ.dim x = p := hdim.trans ((congrArg ε.dim hx).trans hy)
  refine ⟨f.residueDegree x,hd,⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hxp⟩,?_⟩
  apply Subtype.ext
  change nativePushHom f δ.dim ε.dim (pointBasisOne X x) = f.residueDegree x • pointBasisOne Y y
  rw [push_pointBasisOne,field_mapCoeff_eq_residueDegree f s,hx]

/-- A proper surjection detects numerical triviality of line bundles, without
flatness, generic finiteness, or a common degree for all target curves.
The target curves lift with positive, possibly different residue degrees. -/
theorem curveIntersectionNumber_properSurjective_eq_zero_iff (f : X ⟶ Y) [IsProper f]
    [_root_.AlgebraicGeometry.Surjective f] (s : Y ⟶ Spec (.of K)) [IsProper s]
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    curveIntersectionNumber (f ≫ s) (isRankOneSchemeModule_pullback f hM) = 0 ↔
      curveIntersectionNumber s hM = 0 := by
  constructor
  · intro hz
    apply degreeHom_ext_on_points
    intro y hy
    obtain ⟨d,hd,c,hc⟩ := proper_point_lift_multiple f s 1 y hy
    have h := DFunLike.congr_fun (curveIntersectionNumber_proper f s hM) c
    rw [hz] at h
    change (0 : ℤ) = curveIntersectionNumber s hM (gradedPush f _ _ 1 c) at h
    rw [hc,map_nsmul,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hd.ne')
  · intro hz
    rw [curveIntersectionNumber_proper f s hM,hz,AddMonoidHom.zero_comp]


/-- Nefness on a proper scheme, tested on every integral closed curve
with its reduced structure. Each such curve corresponds to its unique
generic point of transcendence degree one. This is Lazarsfeld,
*Positivity in Algebraic Geometry I*, Definition 1.4.1. -/
def IsNefLineBundle (s : X ⟶ Spec (.of K)) [IsProper s] {M : X.Modules}
    (hM : IsRankOneSchemeModule M) : Prop :=
  ∀ (x : X) (hx : (CycleDimensionFunction.ofField s).dim x = 1), 0 ≤
    curveIntersectionNumber s hM ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ x hx⟩

/-- Intersecting a proper image of an integral curve gives the true field
degree times the image intersection, or zero if it is contracted. -/
theorem curveIntersectionNumber_proper_point (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [IsProper s] {M : Y.Modules} (hM : IsRankOneSchemeModule M) (x : X)
    (hx : (CycleDimensionFunction.ofField (f ≫ s)).dim x = 1) :
    curveIntersectionNumber (f ≫ s) (isRankOneSchemeModule_pullback f hM)
      ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩ =
    if hy : (CycleDimensionFunction.ofField s).dim (f x) = 1 then
      f.residueDegree x • curveIntersectionNumber s hM
        ⟨pointBasisOne Y (f x),pointBasisOne_mem_degree _ _ _ hy⟩ else 0 := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  let a : degreeCycles δ 1 := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
  rw [curveIntersectionNumber_proper f s hM]
  change curveIntersectionNumber s hM (gradedPush f δ ε 1 a) = _
  split_ifs with hy
  · let b : degreeCycles ε 1 := ⟨pointBasisOne Y (f x),pointBasisOne_mem_degree _ _ _ hy⟩
    have he : gradedPush f δ ε 1 a = f.residueDegree x • b := by
      apply Subtype.ext
      change nativePushHom f δ.dim ε.dim (pointBasisOne X x) = f.residueDegree x • pointBasisOne Y (f x)
      rw [push_pointBasisOne,field_mapCoeff_eq_residueDegree f s]
    rw [he,map_nsmul]
  · have hne : δ.dim x ≠ ε.dim (f x) := fun h ↦ hy (h.symm.trans hx)
    have he : gradedPush f δ ε 1 a = 0 := by
      apply Subtype.ext
      change nativePushHom f δ.dim ε.dim (pointBasisOne X x) = 0
      rw [push_pointBasisOne]; simp [AlgebraicCycle.mapCoeff,hne]
    rw [he,map_zero]

/-- Lazarsfeld I, Example 1.4.4(i): the ordinary pullback of a nef line
bundle along a proper morphism is nef. -/
theorem IsNefLineBundle.proper_pullback (f : X ⟶ Y) [IsProper f] (s : Y ⟶ Spec (.of K))
    [IsProper s] {M : Y.Modules} {hM : IsRankOneSchemeModule M} (h : IsNefLineBundle s hM) :
    IsNefLineBundle (f ≫ s) (isRankOneSchemeModule_pullback f hM) := by
  intro x hx
  rw [curveIntersectionNumber_proper_point f s hM x hx]
  split_ifs with hy
  · exact nsmul_nonneg (h (f x) hy) _
  · exact le_rfl

/-- Lazarsfeld I, Example 1.4.4(ii): nefness can be tested after arbitrary
proper surjective pullback. No projectivity or flatness of the map, or
algebraic closure of the field, is assumed. -/
theorem isNefLineBundle_properSurjective_iff (f : X ⟶ Y) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
    (s : Y ⟶ Spec (.of K)) [IsProper s] {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    IsNefLineBundle (f ≫ s) (isRankOneSchemeModule_pullback f hM) ↔ IsNefLineBundle s hM := by
  refine ⟨?_,fun h ↦ h.proper_pullback f s⟩
  intro h y hy
  let x := finiteResidueLift f y
  obtain ⟨he,hd⟩ := finiteResidueLift_spec f y
  have hx := fieldDimension_eq_of_residueDegree_pos f s x hd
  have hi := hx.trans ((congrArg (CycleDimensionFunction.ofField s).dim he).trans hy)
  have ih := h x hi
  rw [curveIntersectionNumber_proper_point f s hM x hi,he,dite_eq_left hy,nsmul_eq_mul] at ih
  exact nonneg_of_mul_nonneg_right ih (by exact_mod_cast hd)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
