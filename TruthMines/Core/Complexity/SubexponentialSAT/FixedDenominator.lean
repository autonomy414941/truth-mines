module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScaledClause
public import Mathlib.Data.Rat.Lemmas

/-! A fixed integer denominator for any finite table of rational
constants, with explicit and exact numerator extraction. This prevents
exponential-size unreduced fractions when the entries are subsequently
added and multiplied in the counting algorithm. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

/-- Product of the denominators of the fixed local table. -/
noncomputable def tableDenominator {ι : Type*} [Fintype ι] (q : ι → ℚ) : ℕ :=
  ∏ i, (q i).den

lemma tableDenominator_pos {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    0 < tableDenominator q := by
  unfold tableDenominator
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _)

lemma den_dvd_tableDenominator {ι : Type*} [Fintype ι] (q : ι → ℚ) (i : ι) :
    (q i).den ∣ tableDenominator q :=
  dvd_prod_of_mem _ (mem_univ i)

/-- Actual integer used for a table entry at its common denominator. -/
def clearRat (D : ℕ) (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)

theorem clearRat_cast (D : ℕ) (q : ℚ) (hd : q.den ∣ D) :
    (clearRat D q : ℚ) = (D : ℚ) * q := by
  unfold clearRat
  rw [Int.cast_mul, Int.cast_natCast]
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hnat := Nat.div_mul_cancel hd
  have h : ((D / q.den : ℕ) : ℚ) * q.den = D := by exact_mod_cast hnat
  calc
    _ = (D : ℚ) * ((q.num : ℚ) / q.den) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff hden).mpr
      calc
        _ = (q.num : ℚ) * (((D / q.den : ℕ) : ℚ) * q.den) := by ring
        _ = _ := by rw [h]; ring
    _ = _ := by rw [q.num_div_den]

/-- A fixed denominator admits an honest integer representative.
The set of these rationals is closed under addition/subtraction and
multiplication by integer scalars. -/
def HasDenominator (D : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q

theorem hasDenominator_of_dvd (D : ℕ) (q : ℚ) (h : q.den ∣ D) :
    HasDenominator D q := ⟨clearRat D q, clearRat_cast D q h⟩

theorem HasDenominator.zero (D : ℕ) : HasDenominator D 0 := ⟨0, by simp⟩

theorem HasDenominator.int (D : ℕ) (z : ℤ) : HasDenominator D z :=
  ⟨D * z, by push_cast; ring⟩

theorem HasDenominator.add {D : ℕ} {q r : ℚ}
    (hq : HasDenominator D q) (hr : HasDenominator D r) : HasDenominator D (q + r) := by
  obtain ⟨x, hx⟩ := hq
  obtain ⟨y, hy⟩ := hr
  exact ⟨x + y, by push_cast; rw [hx, hy]; ring⟩

theorem HasDenominator.sub {D : ℕ} {q r : ℚ}
    (hq : HasDenominator D q) (hr : HasDenominator D r) : HasDenominator D (q - r) := by
  obtain ⟨x, hx⟩ := hq
  obtain ⟨y, hy⟩ := hr
  exact ⟨x - y, by push_cast; rw [hx, hy]; ring⟩

theorem HasDenominator.mul_int {D : ℕ} {q : ℚ} (hq : HasDenominator D q) (z : ℤ) :
    HasDenominator D (q * (z : ℚ)) := by
  obtain ⟨x, hx⟩ := hq
  exact ⟨x * z, by push_cast; rw [hx]; ring⟩

theorem HasDenominator.sum {ι : Type*} {D : ℕ} (s : Finset ι)
    (q : ι → ℚ) (h : ∀ i ∈ s, HasDenominator D (q i)) :
    HasDenominator D (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp [HasDenominator.zero]
  | insert a s ha ih =>
      rw [sum_insert ha]
      exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Only the finite support of a table polynomial is needed to build
its scaled, integral representative. -/
noncomputable def clearPolynomial (D : ℕ) (p : Polynomial ℚ) : Polynomial ℤ :=
  ∑ j ∈ p.support, C (clearRat D (p.coeff j)) * X ^ j

theorem clearPolynomial_map (D : ℕ) (p : Polynomial ℚ)
    (h : ∀ j ∈ p.support, (p.coeff j).den ∣ D) :
    (clearPolynomial D p).map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  unfold clearPolynomial
  rw [Polynomial.map_sum]
  conv_rhs => rw [← Polynomial.sum_monomial_eq p]
  change _ = C (D : ℚ) * ∑ j ∈ p.support, monomial j (p.coeff j)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  change C (clearRat D (p.coeff j) : ℚ) * X ^ j = _
  rw [clearRat_cast D _ (h j hj), ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
  ring

end TruthMines.Core.Complexity.SubexponentialSAT

