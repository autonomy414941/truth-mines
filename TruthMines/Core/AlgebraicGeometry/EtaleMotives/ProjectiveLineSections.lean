/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveCoordinateDivisor
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Polynomial.Ideal

/-! The rational origins of the two standard projective-line charts are closed sections, and each is the complement of the opposite affine chart. -/

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

instance (b : Bool) : IsClosedImmersion (markSection K b) := by
  have : IsClosedImmersion (markSection K b ≫ toBase K) := by rw [markSection_toBase]; infer_instance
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

theorem originSection_range : Set.range (originSection K) =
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
theorem markSection_range (b : Bool) : Set.range (markSection K b) =
    (↑(openOfChart K (!b)) : Set (lineScheme K))ᶜ := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    intro h
    have ht : originSection K p ∈ chartMap K b ⁻¹ᵁ openOfChart K (!b) := h
    rw [chart_crossing] at ht
    exact (originSection_range K ▸ (Set.mem_range_self p : originSection K p ∈ Set.range (originSection K))) ht
  · intro hz
    obtain h|h := in_one_chart K b z
    · have hb : z ∈ (chartMap K b).opensRange := by simpa only [chartMap_range] using h
      obtain ⟨p,rfl⟩ := hb
      have ht : p ∉ chartMap K b ⁻¹ᵁ openOfChart K (!b) := hz
      rw [chart_crossing] at ht
      have hp : p ∈ Set.range (originSection K) := by rw [originSection_range]; exact ht
      obtain ⟨q,hq⟩ := hp
      exact ⟨q,congrArg (chartMap K b) hq⟩
    · exact False.elim (hz h)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
