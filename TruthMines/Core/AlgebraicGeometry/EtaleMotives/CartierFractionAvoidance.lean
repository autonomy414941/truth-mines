/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-! # Simultaneous choice of regular numerators and denominators
A rational function that is a unit at finitely many codimension-one
points admits a single presentation with numerator and denominator
both avoiding those points. This applies on singular, nonnormal domains;
vanishing of the length order would be insufficient in their place. -/

@[expose] public noncomputable section
open Set
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The rational function belongs to the unit group of the actual local ring. -/
def isLocalFractionUnit (p : PrimeSpectrum R) (x : K) : Prop :=
  ∃ v : ((Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors))ˣ, ((v.val : (Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors)) : K) = x

theorem isLocalFractionUnit_iff (p : PrimeSpectrum R) {x : K} (hx : x ≠ 0) :
    isLocalFractionUnit p x ↔ x ∈ (Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) ∧ x⁻¹ ∈ (Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) := by
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v.val.prop,?_⟩
    have e : (((v⁻¹).val : (Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors)) : K) = (v.val.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact congrArg Subtype.val v.inv_mul
    rw [← e]; exact (v⁻¹).val.prop
  · rintro ⟨ha,hb⟩
    refine ⟨⟨⟨x,ha⟩,⟨x⁻¹,hb⟩,?_,?_⟩,rfl⟩ <;>
      apply Subtype.ext <;> simp [hx]

theorem avoid_primes_fraction (x : K) (hx : x ≠ 0) (P : Set (PrimeSpectrum R))
    (hP : P.Finite) (hv : ∀ p ∈ P, isLocalFractionUnit p x) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ algebraMap R K a / algebraMap R K b = x ∧
      ∀ p ∈ P, a ∉ p.asIdeal ∧ b ∉ p.asIdeal := by
  classical
  let m := algebraMap R K
  have minj := IsFractionRing.injective R K
  by_cases he : P.Nonempty
  · let D : Ideal R := (1 : Submodule R K).comap (LinearMap.toSpanSingleton R K x)
    have hD (p : PrimeSpectrum R) (hp : p ∈ P) : ¬ D ≤ p.asIdeal := by
      intro hle
      obtain ⟨c,d,hd,eqx⟩ := ((isLocalFractionUnit_iff p hx).mp (hv p hp)).1
      have hd0 : m d ≠ 0 := (map_ne_zero_iff _ minj).mpr (fun h ↦ hd (h ▸ p.asIdeal.zero_mem))
      apply hd (hle (show d ∈ D from ?_))
      refine ⟨c,?_⟩
      change c • (1 : K) = d • x
      simp only [Algebra.smul_def,mul_one]
      change m c = m d * x
      rw [eqx]; change m c = m d * (m c * (m d)⁻¹)
      field_simp
    obtain ⟨p₀,hp₀⟩ := he
    have hn : ¬ (D : Set R) ⊆ ⋃ p ∈ P, (p.asIdeal : Set R) := by
      rw [Ideal.subset_union_prime_finite hP p₀ p₀ (fun p _ _ _ ↦ p.isPrime)]
      rintro ⟨p,hp,h⟩
      exact hD p hp h
    obtain ⟨b,hb,hbP⟩ := Set.not_subset.mp hn
    simp only [Set.mem_iUnion,SetLike.mem_coe,not_exists] at hbP
    have hb0 : b ≠ 0 := fun h ↦ hbP p₀ hp₀ (h ▸ p₀.asIdeal.zero_mem)
    have hmb : m b ≠ 0 := (map_ne_zero_iff _ minj).mpr hb0
    obtain ⟨a,ha⟩ := hb
    change a • (1 : K) = b • x at ha
    simp only [Algebra.smul_def,mul_one] at ha
    change m a = m b * x at ha
    have ha0 : a ≠ 0 := fun h ↦ (mul_ne_zero hmb hx) (ha.symm.trans (h ▸ m.map_zero))
    refine ⟨a,b,ha0,hb0,?_,?_⟩
    · change m a / m b = x
      rw [ha]; field_simp
    · intro p hp
      refine ⟨?_,hbP p hp⟩
      obtain ⟨c,d,hd,hdc⟩ := ((isLocalFractionUnit_iff p hx).mp (hv p hp)).2
      have hd0 : m d ≠ 0 := (map_ne_zero_iff _ minj).mpr (fun h ↦ hd (h ▸ p.asIdeal.zero_mem))
      have hcd : m c = x⁻¹ * m d := by
        rw [hdc]; change m c = m c * (m d)⁻¹ * m d
        field_simp
      have hEq : a*c = b*d := minj (by
        change m (a*c) = m (b*d)
        rw [map_mul,map_mul,ha,hcd]; field_simp)
      intro hap
      exact (p.isPrime.mul_notMem (hbP p hp) hd) (hEq ▸ p.asIdeal.mul_mem_right c hap)
  · obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (A := R) x
    exact ⟨a,b,fun h ↦ hx (by rw [← hab,h,map_zero,zero_div]),mem_nonZeroDivisors_iff_ne_zero.mp hb,
      hab,fun p hp ↦ (he ⟨p,hp⟩).elim⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
