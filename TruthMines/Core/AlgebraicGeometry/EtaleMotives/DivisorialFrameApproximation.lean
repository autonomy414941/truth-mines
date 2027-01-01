/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFractionPresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Clearing a meromorphic section at one prime while keeping another frame
In a one-dimensional local domain any nonzero denominator divides a power
of any element of its maximal ideal. Distinct height-one centres can thus
be treated independently even at nonnormal branches. -/

@[expose] public noncomputable section
open Set IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v

private theorem maximal_pow_dvd {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Ring.KrullDimLE 1 A] {b t : A} (hb : b ≠ 0) (ht : t ∈ maximalIdeal A) : ∃ n : ℕ, b ∣ t^n := by
  have hr : t ∈ (Ideal.span {b}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro J hJ
    have hJp := hJ.2
    have hmem := hJ.1 (Ideal.mem_span_singleton_self b)
    have hnot : J ∉ minimalPrimes A := by
      intro hmin
      have hz : J = ⊥ := by simpa only [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] using hmin
      exact hb (by simpa only [hz,Ideal.mem_bot] using hmem)
    have hm := ((Ring.krullDimLE_one_iff.mp inferInstance) J hJp).resolve_left hnot
    rwa [IsLocalRing.eq_maximalIdeal hm]
  obtain ⟨n,hn⟩ := hr
  exact ⟨n,Ideal.mem_span_singleton.mp hn⟩

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The punctured spectrum of a one-dimensional local domain is its fraction
field; here the clearing scalar is a power of the *specified* element. -/
theorem clearFraction_at_heightOne (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1)
    (t : R) (ht : t ∈ p.asIdeal) (x : K) :
    ∃ n : ℕ, algebraMap R K (t^n) * x ∈
      Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors := by
  let B := Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.AtPrime.isLocalRing B p.asIdeal
  let : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal B,hp]; rfl)
  obtain ⟨a,b,hb,eqx⟩ := IsFractionRing.div_surjective (A := R) x
  have hbf : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hb' : algebraMap R B b ≠ 0 := fun h ↦ hbf (congrArg Subtype.val h)
  have ht' := (IsLocalization.AtPrime.to_map_mem_maximal_iff B p.asIdeal t).mpr ht
  obtain ⟨n,c,hc⟩ := maximal_pow_dvd hb' ht'
  refine ⟨n,?_⟩
  have hc' : (algebraMap R K t)^n = algebraMap R K b * (c : K) := congrArg Subtype.val hc
  rw [← eqx,map_pow,hc']
  change (algebraMap R K b * (c : K)) * (algebraMap R K a / algebraMap R K b) ∈ B
  have he : (algebraMap R K b * (c : K)) * (algebraMap R K a / algebraMap R K b) =
      c * algebraMap R K a := by field_simp
  rw [he]
  exact B.mul_mem c.prop (B.algebraMap_mem _)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
