module

public import TruthMines.Core.NumberTheory.PowerFree.ExactExtraction
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Power classes of rational values

We count absolute labels during the proof. Each comes from one or two
signed labels. Positive m-free integers are unique in their rational
power class, including when the multiplier has a denominator.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

/-- Equality up to multiplication by a positive rational m-th power. -/
def Related (m : ℕ) (u v : ℚ) : Prop := ∃ t : ℚ, 0 < t ∧ u = v * t^m

variable {m a b : ℕ} {u v w : ℚ}

lemma Related.symm (h : Related m u v) : Related m v u := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t⁻¹,by positivity,by rw [inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]⟩

lemma Related.trans (h : Related m u v) (k : Related m v w) : Related m u w := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨t*s,by positivity,by rw [mul_pow,mul_assoc]⟩

lemma Related.mul (h : Related m u v) (x : ℚ) : Related m (x*u) (x*v) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht,(mul_assoc ..).symm⟩

lemma exponent_lt (h : Free m a) (p : Nat.Primes) : a.factorization p.val < m :=
  lt_of_not_ge (fun he => h p ((p.property.pow_dvd_iff_le_factorization (free_ne_zero h)).mpr he))

private lemma free_dvd {x y : ℕ} (h : Free m a) (hb : b ≠ 0) (hy : y ≠ 0)
    (he : a*x^m = b*y^m) : a ∣ b := by
  have ha := free_ne_zero h
  have hx : x^m ≠ 0 := fun h₀ => (mul_ne_zero hb (pow_ne_zero m hy))
    (by rw [← he,h₀,mul_zero])
  apply (Nat.factorization_le_iff_dvd ha hb).mp
  intro p
  by_cases hp : Nat.Prime p
  · have hi := congrArg (fun z : ℕ => z.factorization p) he
    simp only [Nat.factorization_mul ha hx,Nat.factorization_mul hb (pow_ne_zero m hy),
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hi
    have hl := exponent_lt h ⟨p,hp⟩
    change a.factorization p < m at hl
    have hs : y.factorization p ≤ x.factorization p := by
      by_contra! hlt
      have hh := Nat.mul_le_mul_left m hlt
      rw [Nat.mul_succ] at hh
      omega
    have hm := Nat.mul_le_mul_left m hs
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

lemma unique_label (ha : Free m a) (hb : Free m b) (h : Related m a b) : a = b := by
  obtain ⟨t,ht,he⟩ := h
  have hx : 0 < t.num := Rat.num_pos.mpr ht
  have hh : a*t.den^m = b*t.num.natAbs^m := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [he,mul_assoc,← mul_pow,Rat.mul_den_eq_num,Nat.cast_natAbs,Int.cast_abs,
      abs_of_pos (by exact_mod_cast hx)]
  exact Nat.dvd_antisymm (free_dvd ha (free_ne_zero hb) (Int.natAbs_pos.mpr hx.ne').ne' hh)
    (free_dvd hb (free_ne_zero ha) t.den_pos.ne' hh.symm)

lemma factor_out (hm : 0 < m) (ha : a ≠ 0) :
    ∃ d y : ℕ, Free m d ∧ 0 < y ∧ a = d*y^m := by
  obtain ⟨y,hy,h⟩ := TruthMines.Core.NumberTheory.PowerFree.exists_exact ha hm.ne'
  obtain ⟨d,hd⟩ := h.2.1
  rw [hd] at h
  exact ⟨d,y,(TruthMines.Core.NumberTheory.PowerFree.exact_mul hy).mp h,hy,hd.trans (mul_comm ..)⟩

lemma related_nat {y : ℕ} (hy : 0 < y) (h : a = b*y^m) : Related m a b :=
  ⟨y,by positivity,by exact_mod_cast h⟩

lemma free_mul (ha : Free m a) (hb : Free m b) (hab : a.Coprime b) : Free m (a*b) := by
  intro p hp
  by_cases h : p.val ∣ b
  · have hc : p.val.Coprime a := Nat.Coprime.of_dvd_left h hab.symm
    exact hb p ((hc.pow_left m).dvd_of_dvd_mul_left hp)
  exact ha p (((p.property.coprime_iff_not_dvd.mpr h).pow_left m).dvd_of_dvd_mul_right hp)

end PowerTwists
