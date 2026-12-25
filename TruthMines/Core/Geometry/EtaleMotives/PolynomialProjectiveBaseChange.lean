/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveGradedQuotient
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTwistIsomorphism

/-! # Change of coefficients of polarised projective space

The map is induced by coefficient change in the homogeneous polynomial algebra,
and it takes the positive twisting sheaf to the positive twisting sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal HomogeneousLocalization
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
universe u
variable (ι : Type u) {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Change of polynomial coefficients, with its actual homogeneous grading. -/
def coefficients : homogeneous R ι →+*ᵍ homogeneous S ι where
  __ := MvPolynomial.map φ
  map_mem := fun {_ _} ha ↦ MvPolynomial.IsHomogeneous.map ha φ

@[simp] theorem coefficients_X (i : ι) : coefficients ι φ (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

theorem coefficients_irrelevant :
    irrelevant (homogeneous S ι) ≤ (irrelevant (homogeneous R ι)).map (coefficients ι φ) := by
  let J := ((irrelevant (homogeneous R ι)).map (coefficients ι φ)).toIdeal
  have h₁ : MvPolynomial.homogeneousSubmodule ι S 1 ≤ J.restrictScalars S := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.X i ∈ J
    rw [← coefficients_X ι φ i]
    exact Ideal.mem_map_of_mem (coefficients ι φ).toRingHom
      (mem_irrelevant_of_mem (homogeneous R ι) zero_lt_one (MvPolynomial.isHomogeneous_X R i))
  apply (irrelevant_le _).mpr
  intro n hn a ha
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change a ∈ MvPolynomial.homogeneousSubmodule ι S (m+1) at ha
  rw [← MvPolynomial.homogeneousSubmodule_one_pow,pow_succ] at ha
  have hp : (MvPolynomial.homogeneousSubmodule ι S 1)^m * MvPolynomial.homogeneousSubmodule ι S 1 ≤ J.restrictScalars S :=
    Submodule.mul_le.mpr fun x _ y hy ↦ J.mul_mem_left x (h₁ hy)
  exact hp ha

def coefficientsMap : scheme ι S ⟶ scheme ι R :=
  Proj.map (coefficients ι φ) (coefficients_irrelevant ι φ)

theorem coefficientsMap_projection : coefficientsMap ι φ ≫ projection ι R =
    projection ι S ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold projection
  rw [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  apply projMap_over_scalars
  exact MvPolynomial.map_C φ

theorem coefficientsMap_preimage (i : ι) :
    coefficientsMap ι φ ⁻¹ᵁ openChart R i = openChart S i := by
  unfold coefficientsMap openChart
  rw [Proj.map_preimage_basicOpen,coefficients_X]

def coefficientsTwistIso :
    (Scheme.Modules.pullback (coefficientsMap ι φ)).obj (twistOne ι R) ≅ twistOne ι S := by
  let f := coefficients ι φ
  let e := coefficients_irrelevant ι φ
  have h : ⨆ i : ι, Proj.basicOpen (homogeneous S ι) (f (coordinate ι R i).val) = ⊤ := by
    simpa only [f,coordinate,coefficients_X] using cover (ι := ι) S
  exact @asIso (scheme ι S).Modules _ _ _ (ProjTwist.mapPullback f e 1)
    (ProjTwist.isIso_mapPullback_of_cover f e 1 (coordinate ι R) h)

/-- Dehomogenizing then changing coefficients equals changing coefficients
then evaluating the homogeneous polynomial on the distinguished chart. -/
theorem evaluateChart_change [DecidableEq ι] (i : ι) (p : MvPolynomial ι R) :
    MvPolynomial.map φ (evaluateChart R i p) = evaluateChart S i (MvPolynomial.map φ p) := by
  let e : (MvPolynomial.map φ).comp (evaluateChart R i) =
      (evaluateChart S i).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evaluateChart]
    · intro j
      by_cases h : j = i
      · subst j; simp [evaluateChart]
      · simp [evaluateChart,h]
  exact RingHom.congr_fun e p

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
