module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.NativePartition
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual

/-! # Exact SU(2) normalization check

The all-N expansion agrees with the existing Wilson coefficient
of every actual SU(2) irreducible (spin m/2), not merely numerical
samples or the fundamental representation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open SUNWeylIntegration SUNWeylCharacter CompactGraph CompactHarmonic SU2WilsonBessel

/-- The actual spin label in the all-N Weyl classification. -/
def su2Index (m : ℕ) : AlternantIndex 2 :=
  (weylIrrepEquiv (N := 2) (by decide)).symm (spinDualEquiv m)

/-- The genuine all-N native Wilson coefficient specializes
exactly to the existing SU(2) angular Haar coefficient, at every real
coupling and every spin. -/
theorem nativeCoefficient_su2 (β : ℝ) (m : ℕ) :
    nativeCoefficient (N := 2) (by decide) β (su2Index m) = (wilsonCharacterCoeff m β:ℂ) := by
  rw [nativeCoefficient,wilsonCoefficient,su2Index,Equiv.apply_symm_apply,characterPair_apply,
    ← integral_const_mul,wilsonCharacterCoeff,← integral_complex_ofReal]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  have hc : irrepCharacter (spinDualEquiv m) g = (spinCharacter m g:ℂ) := by
    rw [← spinDualEquiv_character,irrepCharacter_apply]
    change _ = LinearMap.trace ℂ (Fin (spinDualEquiv m).dimension → ℂ)
      ((spinDualEquiv m).representative.matrices g).val.toLin'
    simp
  change (Real.exp (-β):ℂ)*(wilsonUnshifted β g*star (irrepCharacter (spinDualEquiv m) g)) =
    ((wilsonPlaquetteKernel β g*spinCharacter m g:ℝ):ℂ)
  rw [hc,Complex.star_def,Complex.conj_ofReal,← mul_assoc]
  change wilsonWeight β g*(spinCharacter m g:ℂ) = _
  rw [wilsonWeight_apply,wilsonPlaquetteKernel,halfTrace,Complex.ofReal_mul]
  rfl

/-- In particular, the determinant-charge sum gives the previously
verified modified Bessel coefficient at every positive coupling. -/
theorem nativeToeplitz_su2 (β : ℝ) (hβ : 0<β) (m : ℕ) :
    HasSum (fun q => (Real.exp (-β):ℂ)*toeplitzSector β (su2Index m) q)
      ((Real.exp (-β) * (2*((m+1:ℕ):ℝ)*modifiedBesselI (m+1) β/β):ℝ):ℂ) := by
  rw [← wilsonCharacterCoeff_eq_bessel m hβ,← nativeCoefficient_su2 β m]
  exact nativeCoefficient_eq_toeplitz (by decide) β (su2Index m)

/-- The dimension-normalized relative coefficient is precisely the
previously verified SU(2) modified Bessel ratio. -/
theorem nativeRelativeCoefficient_su2 (β : ℝ) (hβ : 0<β) (m : ℕ) :
    nativeCoefficient (N := 2) (by decide) β (su2Index m) /
        (((weylIrrepEquiv (N := 2) (by decide) (su2Index m)).dimension:ℂ) *
          nativeCoefficient (N := 2) (by decide) β (su2Index 0)) =
      ((modifiedBesselI (m+1) β / modifiedBesselI 1 β : ℝ):ℂ) := by
  rw [nativeCoefficient_su2,nativeCoefficient_su2,su2Index,Equiv.apply_symm_apply,
    spinDualEquiv_dimension]
  exact_mod_cast wilsonNormalizedCoeff_eq_besselRatio m hβ

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
