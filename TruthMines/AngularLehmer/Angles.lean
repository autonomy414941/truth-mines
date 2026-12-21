module

public import TruthMines.AngularLehmer.Transfer

/-!
# Power sums of projected roots and normalization of the endpoints
-/

@[expose] public noncomputable section

namespace TruthMines.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open Core.NumberTheory.MahlerMeasure.LogKernel (phase)

/-- The positive angular Fourier modes, before division by the frequency. -/
def angles (p : Polynomial ℂ) : Series := (p.roots.map (fun x => moment (phase x))).sum

variable {p q : Polynomial ℂ} {P : Polynomial ℤ} {d : ℕ} {z : Fin d → ℂ}

theorem angles_mul (hp : p ≠ 0) (hq : q ≠ 0) : angles (p*q) = angles p + angles q := by
  simp [angles,Polynomial.roots_mul (mul_ne_zero hp hq)]

theorem angles_enum (h : univ.val.map z = p.roots) :
    angles p = powers (phase ∘ z) := by
  rw [angles,← h,Multiset.map_map]; rfl

theorem enum_mem (h : univ.val.map z = p.roots) (i : Fin d) : z i ∈ p.roots := by
  rw [← h]
  exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩

theorem enum_ne (h : univ.val.map z = p.roots) (hp : p.coeff 0 ≠ 0) (i : Fin d) :
    z i ≠ 0 := by
  intro hi
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  have hr := (Polynomial.mem_roots hn).mp (enum_mem h i)
  rw [Polynomial.IsRoot,hi,← Polynomial.coeff_zero_eq_eval_zero] at hr
  exact hp hr

private theorem angles_X : angles Polynomial.X = 0 := by
  have h : moment 0 = 0 := by
    ext n
    by_cases hn : n = 0 <;> simp [hn,zero_pow]
  simp [angles,phase,h]

private theorem shift_terms {R : Type*} [CommRing R] (p : Polynomial R) :
    #(Polynomial.X*p).support = #p.support := by
  have he : (Polynomial.X*p).support = p.support.image Nat.succ := by
    ext i
    cases i with
    | zero => simp [Polynomial.mem_support_iff]
    | succ i => simp [Polynomial.mem_support_iff,Polynomial.coeff_X_mul]
  rw [he,card_image_of_injective _ Nat.succ_injective]

theorem remove_zeros {R : Type*} [CommRing R] [IsDomain R] (f : R →+* ℂ)
    (hf : Function.Injective f) {p : Polynomial R} (hp : p ≠ 0) :
    ∃ q : Polynomial R, q.coeff 0 ≠ 0 ∧ #q.support = #p.support ∧
      angles (q.map f) = angles (p.map f) ∧ (q.map f).mahlerMeasure = (p.map f).mahlerMeasure := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : p.coeff 0 = 0
    · obtain ⟨q,rfl⟩ := Polynomial.X_dvd_iff.mpr h0
      have hq := right_ne_zero_of_mul hp
      rw [Polynomial.natDegree_X_mul hq] at hd
      obtain ⟨r,hr,hs,ha,hm⟩ := ih q.natDegree (by omega) hq rfl
      have hx : (Polynomial.X : Polynomial ℂ).mahlerMeasure = 1 := by
        simpa using Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
      refine ⟨r,hr,?_,?_,?_⟩
      · rw [shift_terms,hs]
      · rw [Polynomial.map_mul,Polynomial.map_X,angles_mul Polynomial.X_ne_zero
          ((Polynomial.map_ne_zero_iff hf).mpr hq),angles_X,zero_add,ha]
      · rw [Polynomial.map_mul,Polynomial.map_X,Polynomial.mahlerMeasure_mul,hx,one_mul,hm]
    · exact ⟨p,h0,rfl,rfl,rfl⟩

theorem standardize (hp : P ≠ 0) (hm : (overC P).mahlerMeasure < 2) :
    ∃ Q : Polynomial ℤ, Q.Monic ∧ Q.coeff 0 ≠ 0 ∧ angles (overC Q) = angles (overC P) ∧
      (overC Q).mahlerMeasure = (overC P).mahlerMeasure := by
  obtain ⟨q,hq,_,ha,h⟩ := remove_zeros (Int.castRingHom ℂ) Int.cast_injective hp
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  have hl := (Polynomial.leadingCoeff_le_mahlerMeasure (overC q)).trans_lt
    (lt_of_eq_of_lt h hm)
  rw [overC_lead,Complex.norm_intCast] at hl
  have hu : |q.leadingCoeff| < 2 := by exact_mod_cast hl
  have hx : q.leadingCoeff = 1 ∨ q.leadingCoeff = -1 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hq'
    rw [abs_lt] at hu
    omega
  rcases hx with hx | hx
  · exact ⟨q,hx,hq,ha,h⟩
  · refine ⟨-q,by rw [Polynomial.Monic,Polynomial.leadingCoeff_neg,hx,neg_neg],
      by rwa [Polynomial.coeff_neg,neg_ne_zero],?_,?_⟩
    · simpa only [overC,Polynomial.map_neg,angles,Polynomial.roots_neg] using ha
    · have he : overC (-q) = Polynomial.C (-1 : ℂ) * overC q := by simp [overC]
      rw [he,Polynomial.mahlerMeasure_mul,Polynomial.mahlerMeasure_const,norm_neg,norm_one,
        one_mul]
      exact h

end TruthMines.AngularLehmer
