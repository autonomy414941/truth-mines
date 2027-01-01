/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalFamily

/-! # The global flat morphism to the affine parameter line -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))
  (I : X.IdealSheafData)

def scalarRestriction (U : X.affineOpens) : k →+* Γ(X,U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 (by simp)).hom

theorem scalarRestriction_naturality {U V : X.affineOpens} (h : U ≤ V) (a : k) :
    (affineRestriction h).hom (scalarRestriction s V a) = scalarRestriction s U a := by
  let e : V.1 ≤ s ⁻¹ᵁ ⊤ := by simp
  have hh := s.appLE_map (U := ⊤) e (homOfLE (show U.1 ≤ V.1 from h)).op
  exact congrArg (fun f ↦ f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) hh

@[simp] theorem baseParameter_C {R : Type u} [CommRing R] [Algebra k R] (J : Ideal R) (a : k) :
    baseParameter k J (Polynomial.C a) = algebraMap R (extendedRees J) (algebraMap k R a) := by
  apply Subtype.ext
  change LaurentPolynomial.invert (Polynomial.toLaurent ((Polynomial.C a).map (algebraMap k R))) =
    LaurentPolynomial.C (algebraMap k R a)
  simp

def chartTime (U : X.affineOpens) :
    deformationScheme (I.ideal U) ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  letI := (scalarRestriction s U).toAlgebra
  toAffineLine k (I.ideal U)

theorem chartMap_time {U V : X.affineOpens} (h : U ≤ V) :
    chartMap I h ≫ chartTime s I V = chartTime s I U := by
  let _ := (scalarRestriction s U).toAlgebra
  let _ := (scalarRestriction s V).toAlgebra
  change Spec.map (CommRingCat.ofHom (map (affineRestriction h).hom _ _ (I.map_ideal h).le)) ≫
    Spec.map (CommRingCat.ofHom (baseParameter k (I.ideal V))) =
      Spec.map (CommRingCat.ofHom (baseParameter k (I.ideal U)))
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · change (map _ _ _ (I.map_ideal h).le) (baseParameter k (I.ideal V) (Polynomial.C a)) = _
    rw [baseParameter_C,map_constant]
    change algebraMap _ _ ((affineRestriction h).hom (scalarRestriction s V a)) =
      baseParameter k (I.ideal U) (Polynomial.C a)
    rw [scalarRestriction_naturality,baseParameter_C]
    rfl
  · change (map _ _ _ (I.map_ideal h).le) (baseParameter k (I.ideal V) Polynomial.X) =
      baseParameter k (I.ideal U) Polynomial.X
    rw [baseParameter_X,baseParameter_X,map_parameter]

/-- The deformation of a closed subscheme of an arbitrary scheme over an affine base has
a single, canonical time morphism over the entire ambient scheme. -/
def globalTime : globalDeformation I ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  (gluing I).cover.glueMorphismsOfLocallyDirected (chartTime s I)
    (fun h ↦ chartMap_time s I (leOfHom h))

@[reassoc (attr := simp)]
theorem chart_globalTime (U : X.affineOpens) :
    (gluing I).cover.f U ≫ globalTime s I = chartTime s I U :=
  (gluing I).cover.map_glueMorphismsOfLocallyDirected (chartTime s I)
    (fun h ↦ chartMap_time s I (leOfHom h)) U

variable {F : Type u} [Field F] (p : X ⟶ Spec (CommRingCat.of F))

instance (U : X.affineOpens) : _root_.AlgebraicGeometry.Flat (chartTime p I U) := by
  let _ := (scalarRestriction p U).toAlgebra
  exact inferInstanceAs (_root_.AlgebraicGeometry.Flat (toAffineLine F (I.ideal U)))

/-- No finiteness, reducedness, smoothness, or separatedness hypothesis is needed
for the flatness over the time line. -/
instance globalTime_flat : _root_.AlgebraicGeometry.Flat (globalTime p I) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @_root_.AlgebraicGeometry.Flat) (gluing I).cover).mpr
  intro U
  rw [chart_globalTime]
  infer_instance

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
