module

public import TruthMines.Results.OddFuglede.Digits

/-!
# Twisting a frequency by a character of the low digit
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma chooseMultiplier (hp : p.Prime) (b : ℕ) {d t : ℤ} (hm : m = p^n)
    (hd : ¬ ((p*m : ℕ) : ℤ) ∣ d)
    (he : ¬ ((p*m : ℕ) : ℤ) ∣ d + ((m*b : ℕ) : ℤ)*t) :
    ∃ a : ℤ, ¬ (p : ℤ) ∣ a ∧ IsCoprime a (b : ℤ) ∧
      ((p*m*b : ℕ) : ℤ) ∣ d + ((m*b : ℕ) : ℤ)*t - a*d := by
  induction n generalizing m d with
  | _ =>
    by_cases h : (p : ℤ) ∣ d
    · first
      | (have e : m = 1 := hm
         simp [e, h] at hd)
      | (rename_i l ih
         obtain ⟨v, rfl⟩ := h
         rw [pow_succ'] at hm
         subst m
         have hx : ¬ ((p*p^l : ℕ) : ℤ) ∣ v := by
           intro hx
           apply hd
           rw [Nat.cast_mul]
           exact mul_dvd_mul_left _ hx
         have hy : ¬ ((p*p^l : ℕ) : ℤ) ∣ v + ((p^l*b : ℕ) : ℤ)*t := by
           intro hy
           apply he
           convert mul_dvd_mul_left (p : ℤ) hy using 1 <;> push_cast <;> ring
         obtain ⟨a, ha, hb, hv⟩ := ih rfl hx hy
         refine ⟨a, ha, hb, ?_⟩
         convert mul_dvd_mul_left (p : ℤ) hv using 1 <;> push_cast <;> ring)
    obtain ⟨x, y, hxy⟩ := coprime_cast.mpr (coprime_int hp h)
    let a : ℤ := 1 + x * (m : ℤ) * b * t
    have hu : ((p*m*b : ℕ) : ℤ) ∣ d + ((m*b : ℕ) : ℤ)*t - a*d := by
      refine ⟨y*t, ?_⟩
      unfold a
      push_cast
      linear_combination -(m : ℤ)*b*t*hxy
    refine ⟨a, ?_, ⟨1, -x*m*t, by unfold a; ring⟩, hu⟩
    intro ha
    by_cases e : m = 1
    · apply he
      apply (dvd_sub_left (show ((p*m : ℕ) : ℤ) ∣ a*d by
        simpa [e] using dvd_mul_of_dvd_left ha d)).mp
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) hu
    have hmp : (p : ℤ) ∣ (m : ℤ) := by
      apply Int.natCast_dvd_natCast.mpr
      rw [hm]
      exact dvd_pow_self _ (by intro hn; simp [hn] at hm; contradiction)
    have h1 : (p : ℤ) ∣ 1 :=
      (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hmp x) (b : ℤ)) t)).mp ha
    exact hp.not_dvd_one (by exact_mod_cast h1)

lemma Pair.shift (h : Pair K (p*m*b) A B) (hp : p.Prime) (hm : m = p^n)
    (hz : IsPrimitiveRoot z (p*m*b)) {i j : I}
    {d : ℤ} (hd : ¬ ((p*m : ℕ) : ℤ) ∣ A i - A j)
    (he : ¬ ((p*m : ℕ) : ℤ) ∣ d) (hs : ((m*b : ℕ) : ℤ) ∣ d - (A i - A j)) :
    ∑ k, z ^ (d * B k) = 0 := by
  obtain ⟨t, ht⟩ := hs
  have ed : d = A i - A j + ((m*b : ℕ) : ℤ)*t := by linear_combination ht
  rw [ed] at he
  obtain ⟨a, ha, hb, hv⟩ := chooseMultiplier hp b hm hd he
  rw [← ed] at hv
  have hw : IsPrimitiveRoot (z^a) (p*m*b) := by
    apply root_pow_int hz
    rw [hm, ← pow_succ']
    exact ((coprime_int hp ha).pow_right _).mul_right (coprime_cast.mp hb)
  have ne : i ≠ j := by rintro rfl; simp at hd
  rw [← h.rows _ hw i j ne]
  refine sum_congr rfl fun k _ => ?_
  rw [← zpow_mul, ← mul_assoc]
  apply phase_eq hz h.pos.ne'
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left hv _

end TruthMines.Results.OddFuglede
