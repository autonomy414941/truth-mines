/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.CurveProjectiveLine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Polynomial.Ideal

/-! The rational origins of the two standard projective-line charts are closed sections, and each is the complement of the opposite affine chart. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def affineOrigin : baseScheme K ⟶ affineScheme K :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))

def chartOrigin (b : Bool) : baseScheme K ⟶ lineScheme K :=
  affineOrigin K ≫ chartMap K b

@[reassoc (attr := simp)]
theorem chartOrigin_toBase (b : Bool) : chartOrigin K b ≫ toBase K = 𝟙 _ := by
  rw [chartOrigin, Category.assoc, chartMap_toBase, affineOrigin, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom (0:K)).comp Polynomial.C)) = 𝟙 _
  have e : (Polynomial.evalRingHom (0:K)).comp (Polynomial.C : K →+* K[X]) = RingHom.id K := by ext a; simp
  rw [e]
  exact Scheme.Spec.map_id _

instance (b : Bool) : IsClosedImmersion (chartOrigin K b) := by
  have : IsClosedImmersion (chartOrigin K b ≫ toBase K) := by rw [chartOrigin_toBase]; infer_instance
  exact IsClosedImmersion.of_comp _ (toBase K)

theorem chart_crossing (b : Bool) : chartMap K b ⁻¹ᵁ openOfChart K (!b) =
    PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  rw [chartMap_eq_away, Scheme.Hom.comp_preimage, openOfChart,
    Proj.awayι_preimage_basicOpen (grading K) (MvPolynomial.isHomogeneous_X K b)
      zero_lt_one (MvPolynomial.isHomogeneous_X K (!b)) zero_lt_one]
  have he : Away.isLocalizationElem (MvPolynomial.isHomogeneous_X K b)
      (MvPolynomial.isHomogeneous_X K (!b)) = coord K b := by
    simp [Away.isLocalizationElem,coord]
  rw [he]
  change PrimeSpectrum.basicOpen ((chartEquiv K b) (coord K b)) = _
  rw [chartEquiv_coord]

theorem affineOrigin_range : Set.range (affineOrigin K) =
    (↑(PrimeSpectrum.basicOpen (Polynomial.X : K[X])) : Set (PrimeSpectrum K[X]))ᶜ := by
  change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0:K))) = _
  rw [range_comap_of_surjective K _ (fun a ↦ ⟨Polynomial.C a,by simp⟩),
    Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.zeroLocus_span]
  ext x
  simp [PrimeSpectrum.mem_zeroLocus]

theorem in_one_chart (b : Bool) (z : lineScheme K) : z ∈ openOfChart K b ∨ z ∈ openOfChart K (!b) := by
  have hz : z ∈ (⨆ i,openOfChart K i) := by rw [show (⨆ i,openOfChart K i) = ⊤ from charts_cover K]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
  cases b <;> cases i <;> simp_all

/-- The complement of either standard affine chart is precisely the other chart's
origin as an actual closed section over the original field. -/
theorem chartOrigin_range (b : Bool) : Set.range (chartOrigin K b) =
    (↑(openOfChart K (!b)) : Set (lineScheme K))ᶜ := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    intro h
    have ht : affineOrigin K p ∈ chartMap K b ⁻¹ᵁ openOfChart K (!b) := h
    rw [chart_crossing] at ht
    exact (affineOrigin_range K ▸ (Set.mem_range_self p : affineOrigin K p ∈ Set.range (affineOrigin K))) ht
  · intro hz
    obtain h|h := in_one_chart K b z
    · have hb : z ∈ (chartMap K b).opensRange := by simpa only [chartMap_range] using h
      obtain ⟨p,rfl⟩ := hb
      have ht : p ∉ chartMap K b ⁻¹ᵁ openOfChart K (!b) := hz
      rw [chart_crossing] at ht
      have hp : p ∈ Set.range (affineOrigin K) := by rw [affineOrigin_range]; exact ht
      obtain ⟨q,hq⟩ := hp
      exact ⟨q,congrArg (chartMap K b) hq⟩
    · exact False.elim (hz h)

end TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
