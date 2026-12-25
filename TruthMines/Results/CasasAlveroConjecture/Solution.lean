module

public import TruthMines.Results.CasasAlveroConjecture.Statement
import TruthMines.Results.CasasAlveroConjecture.HasseDerivativesAndAffineReductions
import TruthMines.Results.CasasAlveroConjecture.ArithmeticDegreeFamilies
import TruthMines.Results.CasasAlveroConjecture.TopLevelsAlmostCounterexamples
import TruthMines.Results.CasasAlveroConjecture.ResultantRadicalIndependence

set_option autoImplicit false

namespace TruthMines.Results.CasasAlveroConjecture

open Polynomial

private theorem isTrivialPowerPolynomial_of_monic_pure_power {K : Type*} [Field K] {f : K[X]}
    (hf : f ≠ 0) (hca : IsCasasAlveroPolynomial f)
    (hmon_pure :
      ∀ {g : K[X]}, g.Monic → g.natDegree = f.natDegree → IsCasasAlveroPolynomial g →
        ∃ r : K, g = (X - C r) ^ g.natDegree) :
    IsTrivialPowerPolynomial f := by
  have hc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hcinv : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hc
  let g : K[X] := C f.leadingCoeff⁻¹ * f
  have hg_mon : g.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  have hg_deg : g.natDegree = f.natDegree := natDegree_C_mul hcinv
  have hg_ca : IsCasasAlveroPolynomial g :=
    (isCasasAlveroPolynomial_C_mul_iff f hcinv).mpr hca
  obtain ⟨r, hgr⟩ := hmon_pure hg_mon hg_deg hg_ca
  rw [hg_deg] at hgr
  refine ⟨f.leadingCoeff, r, hc, ?_⟩
  calc
    f = C f.leadingCoeff * g := by
      dsimp [g]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    _ = C f.leadingCoeff * (X - C r) ^ f.natDegree := by rw [hgr]

public theorem schaubSpivakovskyCodimension4RadicalIndependence :
    Claim.schaubSpivakovskyCodimension4RadicalIndependence :=
  fun K _ _ _ hd => schaubSpivakovsky_codimension4_radical_independence K hd

public theorem casasAlveroClassicalArithmeticDegreeFamilies :
    Claim.casasAlveroClassicalArithmeticDegreeFamilies :=
  ⟨fun _ _ _ _ _ hp he _ hf hdeg hca =>
     isTrivialPowerPolynomial_of_monic_pure_power hf hca fun hg_mon hg_deg hg_ca =>
       casasAlvero_prime_power_degree hp he hg_mon (hg_deg.trans hdeg) hg_ca,
   fun _ _ _ _ _ hp he _ hf hdeg hca =>
     isTrivialPowerPolynomial_of_monic_pure_power hf hca fun hg_mon hg_deg hg_ca =>
       casasAlvero_twice_prime_power_degree hp he hg_mon (hg_deg.trans hdeg) hg_ca,
   fun _ _ _ _ _ hp hne he _ hf hdeg hca =>
     isTrivialPowerPolynomial_of_monic_pure_power hf hca fun hg_mon hg_deg hg_ca =>
       casasAlvero_thrice_prime_power_degree hp hne he hg_mon (hg_deg.trans hdeg) hg_ca,
   fun _ _ _ _ _ hp hne_3 hne_5 hne_7 he _ hf hdeg hca =>
     isTrivialPowerPolynomial_of_monic_pure_power hf hca fun hg_mon hg_deg hg_ca =>
       casasAlvero_quadruple_prime_power_degree hp hne_3 hne_5 hne_7 he hg_mon
         (hg_deg.trans hdeg) hg_ca,
   fun _ _ _ _ hd_lo hd_hi _ hf hdeg hca =>
     isTrivialPowerPolynomial_of_monic_pure_power hf hca fun hg_mon hg_deg hg_ca =>
       casasAlvero_degrees_1_to_11 hg_mon
         (by rw [hg_deg, hdeg]; exact hd_lo) (by rw [hg_deg, hdeg]; exact hd_hi) hg_ca⟩

end TruthMines.Results.CasasAlveroConjecture
