/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VectorZeroRegular
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ChartCovector
public import Mathlib.RingTheory.Regular.Flat
/-! # Regular diagonal equations on an étale polynomial chart
We use the polynomial translation and actual diagonal localization already
underlying the smooth affine HKR calculation. The conclusion concerns
regular sequences in the coordinate rings of open subschemes, not stalks
of a complex. -/
open RingTheory.Sequence
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
@[expose] public noncomputable section
universe u
variable (R : Type u) [CommRing R] (d : ℕ)

/-- The actual differences of left and right polynomial coordinates form
a regular sequence in the polynomial enveloping algebra. -/
theorem differences_regular :
    IsWeaklyRegular (PolynomialHKR.Envelope R d) (List.ofFn (PolynomialHKR.difference R d)) := by
  let e := (PolynomialHKR.coordinates R d).symm.toRingEquiv
  let v := List.ofFn fun i : Fin d ↦ (MvPolynomial.X i : PolynomialHKR.DiagonalChart R d)
  have key (i : Fin d) : e (MvPolynomial.X i) = PolynomialHKR.difference R d i := by
    apply (PolynomialHKR.coordinates R d).injective
    simp [e]
  have v' : v.map e.toRingHom = List.ofFn (PolynomialHKR.difference R d) := by
    ext i h <;> simp [v,key]
  have H : IsWeaklyRegular (PolynomialHKR.DiagonalChart R d) v ↔
      IsWeaklyRegular (PolynomialHKR.Envelope R d) (v.map e.toRingHom) :=
    e.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr (fun r _ x ↦ e.map_mul r x)
  rw [←v']
  exact H.mp (ZeroSection.Coordinates.coordinates_weaklyRegular (R:=PolynomialHKR.Poly R d) d)

variable (B : Type u) [CommRing B] [Algebra R B]
  [Algebra (PolynomialHKR.Poly R d) B] [IsScalarTower R (PolynomialHKR.Poly R d) B]
  [Algebra.Etale (PolynomialHKR.Poly R d) B]

/-- Explicit equations and regularity on the localized diagonal chart,
without Noetherian or field hypotheses. -/
theorem chart_difference_regular (t : Envelope R B) :
    IsWeaklyRegular (Localization.Away t)
      ((List.ofFn (PolynomialHKR.difference R d)).map (localizedEnvelopeMap R (PolynomialHKR.Poly R d) B t)) := by
  let A := PolynomialHKR.Poly R d
  let T := Envelope R B
  let U := Localization.Away t
  let f := localizedEnvelopeMap R A B t
  letI : Algebra (Envelope R A) U := f.toAlgebra
  have hρ : (algebraMap T U).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat U (Submonoid.powers t))
  have h : f.Flat := (envelopeMap_flat R A B).comp hρ
  letI : Module.Flat (Envelope R A) U := RingHom.flat_algebraMap_iff.mp h
  exact (differences_regular R d).of_flat (S:=U)

private theorem range_coordinate_ideal {D : Type u} [CommRing D] (x : Fin d → D) :
    LinearMap.range (Hochschild.coordinateCovector x) = Ideal.ofList (List.ofFn x) := by
  classical
  change _ = Ideal.span {a : D | a ∈ List.ofFn x}
  rw [show {a : D | a ∈ List.ofFn x} = Set.range x by ext a; simp]
  apply le_antisymm
  · rintro z ⟨y,rfl⟩
    simp only [Hochschild.coordinateCovector,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    exact Ideal.sum_mem _ (fun i _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    simp [Hochschild.coordinateCovector,LinearMap.sum_apply,Pi.single_apply]

theorem chart_difference_ideal (t : Envelope R B)
    (h : letI : Algebra (Envelope (PolynomialHKR.Poly R d) B) B := diagonalAlgebra (PolynomialHKR.Poly R d) B
         IsLocalization.Away (balance R (PolynomialHKR.Poly R d) B t) B) :
    RingHom.ker (localizedMultiplication R (PolynomialHKR.Poly R d) B t h) =
      Ideal.ofList ((List.ofFn (PolynomialHKR.difference R d)).map
        (localizedEnvelopeMap R (PolynomialHKR.Poly R d) B t)) := by
  rw [←range_of_covector_resolution _ _ (localizedChartResolution R d B t h) (localizedChartKoszulIso R d B t h)]
  simp only [localizedChartCovector,List.map_ofFn]
  exact range_coordinate_ideal d _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
