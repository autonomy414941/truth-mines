module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Extracting a square with separable quotient over the integers
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


open scoped nonZeroDivisors
open IsLocalization

variable {p : Polynomial ℤ}

private theorem integral_divisor {g : Polynomial ℚ} (hg : g ≠ 0) (hn : ¬IsUnit g) :
    ∃ r : Polynomial ℤ, r.IsPrimitive ∧ 0 < r.natDegree ∧
      r.map (algebraMap ℤ ℚ) ∣ g := by
  let f := integerNormalization ℤ⁰ g
  have hp := f.isPrimitive_primPart
  refine ⟨f.primPart, hp, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro h
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h
    apply hn
    apply Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart
      (R := ℤ) hg
    change IsUnit f.primPart
    rw [hc, Polynomial.isUnit_C]
    exact hp _ (dvd_of_eq hc.symm)
  obtain ⟨b,hb,h⟩ := integerNormalization_spec ℤ⁰ g
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  have hu : IsUnit (Polynomial.C (algebraMap ℤ ℚ b)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective ℤ ℚ) hb))
  exact hu.dvd_mul_left.mp ((Polynomial.map_dvd _ f.primPart_dvd).trans (dvd_of_eq h))

theorem square_divisor (hp : p ≠ 0) (hs : ¬(overC p).Separable) :
    ∃ r : Polynomial ℤ, 0 < r.natDegree ∧ r * r ∣ p := by
  have he : ¬Squarefree (p.map (algebraMap ℤ ℚ)) := by
    intro h
    have hh := (PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ ℂ)
    rw [Polynomial.map_map] at hh
    rw [Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)] at hh
    exact hs hh
  unfold Squarefree at he
  push Not at he
  obtain ⟨g,hd,hn⟩ := he
  have hg : g ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_dvd_iff] at hd
    exact hp ((Polynomial.map_eq_zero_iff (IsFractionRing.injective ℤ ℚ)).mp hd)
  obtain ⟨r, hr, hpos, hr'⟩ := integral_divisor hg hn
  refine ⟨r,hpos,(hr.mul hr).dvd_of_fraction_map_dvd_fraction_map (K := ℚ) ?_⟩
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul hr' hr').trans hd

theorem square_factor (hp : p ≠ 0) :
    ∃ a b : Polynomial ℤ, p = a * b^2 ∧ (overC a).Separable := by
  generalize he : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hs : (overC p).Separable
    · exact ⟨p, 1, by simp, hs⟩
    obtain ⟨r, hr, q, hq⟩ := square_divisor hp hs
    have hn : (r*r) * q ≠ 0 := hq ▸ hp
    obtain ⟨hrr,hq'⟩ := mul_ne_zero_iff.mp hn
    have hr' := (mul_ne_zero_iff.mp hrr).1
    rw [hq, Polynomial.natDegree_mul hrr hq', Polynomial.natDegree_mul hr' hr'] at he
    obtain ⟨a,b,ha,hb⟩ := ih q.natDegree (by omega) hq' rfl
    exact ⟨a,b*r,by rw [hq,ha]; ring,hb⟩

end TruthMines.Results.MahlerExponent
