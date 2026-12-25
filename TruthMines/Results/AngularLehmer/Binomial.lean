module

public import TruthMines.Results.AngularLehmer.Realize

/-!
# Removing powers of binomials preserves the discrepancy
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

def pulse (n : ℕ) : Series := mk fun i => if 0 < i ∧ n ∣ i then n else 0

theorem pulse_coeff (n i : ℕ) :
    coeff i (pulse n) = if 0 < i ∧ n ∣ i then (n:ℂ) else 0 := by
  simp [pulse]

private def binomial (n : ℕ) : Polynomial ℤ := Polynomial.X ^ n - 1

private theorem unit_measure {n : ℕ} (hn : 0 < n) :
    (overC (binomial n)).mahlerMeasure = 1 := by
  rw [binomial,← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ]
  suffices ∀ s : Finset ℕ, (overC (∏ i ∈ s, Polynomial.cyclotomic i ℤ)).mahlerMeasure = 1 from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [overC]
  | @insert a s ha ih =>
    rw [prod_insert ha,overC,Polynomial.map_mul,Polynomial.mahlerMeasure_mul]
    change (Polynomial.map (algebraMap ℤ ℂ) (Polynomial.cyclotomic a ℤ)).mahlerMeasure *
      (overC _).mahlerMeasure = 1
    rw [ih,Polynomial.cyclotomic_mahlerMeasure_eq_one,one_mul]

private theorem rev_binomial (n : ℕ) : reciprocal (binomial n) = 1 - X ^ n := by
  have hd : ((Polynomial.X : Polynomial ℂ) ^ n - 1).natDegree = n := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℂ))
  have hr : Polynomial.reflect n ((Polynomial.X : Polynomial ℂ) ^ n) = 1 := by
    simpa only [Polynomial.reflect_one] using
      (Polynomial.reflect_reflect (N := n) (p := (1 : Polynomial ℂ)))
  simp only [reciprocal,overC,binomial,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_one,Polynomial.reverse,hd,Polynomial.reflect_sub,hr,
    Polynomial.reflect_one,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X]

private theorem trace_binomial {n : ℕ} (hn : 0 < n) :
    Traces (binomial n) (pulse n) := by
  refine ⟨by simpa [binomial] using Polynomial.monic_X_pow_sub_C (1:ℤ) hn.ne',?_⟩
  rw [rev_binomial,sub_mul,one_mul,show euler (1 - (X:Series)^n) = -euler (X^n) by
    simp [euler],neg_neg]
  ext i
  rw [map_sub,coeff_X_pow_mul',coeff_euler,coeff_X_pow,pulse_coeff,pulse_coeff]
  rcases lt_trichotomy i n with h|rfl|h
  · have he : ¬ (0 < i ∧ n ∣ i) := fun hi => h.not_ge (Nat.le_of_dvd hi.1 hi.2)
    simp [h.not_ge,he,h.ne]
  · simp [hn]
  · simp [h.le,h.ne',Nat.sub_pos_of_lt h,hn.trans h,Nat.dvd_sub_iff_left h.le (dvd_refl n)]

theorem Realized.subtract {U : Series} (h : Realized U) {n : ℕ} (hn : 0 < n) (a : ℤ) :
    Realized (U - C (a:ℂ) * pulse n) := by
  induction a using Int.induction_on with
  | zero => simpa
  | succ i ih =>
    obtain ⟨p,q,u,v,hp,hq,ne,he⟩ := ih
    refine ⟨p,q * binomial n,u,v + pulse n,hp,hq.mul (trace_binomial hn),?_,?_⟩
    · simpa only [overC,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,
        show ((binomial n).map (Int.castRingHom ℂ)).mahlerMeasure = 1 from unit_measure hn,
        mul_one] using ne
    · rw [Int.cast_add,Int.cast_one,map_add,map_one]
      linear_combination he
  | pred i ih =>
    obtain ⟨p,q,u,v,hp,hq,ne,he⟩ := ih
    refine ⟨p * binomial n,q,u + pulse n,v,hp.mul (trace_binomial hn),hq,?_,?_⟩
    · simpa only [overC,Polynomial.map_mul,Polynomial.mahlerMeasure_mul,
        show ((binomial n).map (Int.castRingHom ℂ)).mahlerMeasure = 1 from unit_measure hn,
        mul_one] using ne
    · rw [Int.cast_sub,Int.cast_one,map_sub,map_one]
      linear_combination he

end TruthMines.Results.AngularLehmer
