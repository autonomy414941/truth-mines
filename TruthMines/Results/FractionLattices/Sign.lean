module

public import TruthMines.Results.FractionLattices.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.FractionLattices
open Matrix

/-! If all nonzero outputs reverse the desired sign, a positive total
can never be reached. The key is that the residues are nondecreasing. -/

private theorem advance {n a r s T L U v : ℝ} (ha : 0 ≤ a) (hn : a < n)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : a + s ≤ n) (hT : 0 ≤ T)
    (he : v = n * U - r * L - a * T)
    (hsign : v ≠ 0 → v * (n * (U - L) - v) < 0)
    (hL : (n - r) * L ≤ a * T) (hlt : 0 < T → L < T) (hz : T = 0 → L = 0) :
    (n - s) * U ≤ a * T ∧ (0 < T → U < T) ∧ (T = 0 → U = 0) := by
  have hn0 := ha.trans_lt hn
  have hv : v ≤ 0 := by
    by_contra! h
    exact (hsign h.ne').not_ge (mul_nonneg h.le (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total U 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans (mul_nonneg ha hT)
    · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hrs n) h)
      apply le_of_mul_le_mul_left _ hn0
      have hU : n * U ≤ r * L + a * T := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hU (show 0 ≤ n - r by linarith),
        mul_le_mul_of_nonneg_left hL hr]
  · intro hp
    apply lt_of_mul_lt_mul_left _ hn0.le
    rcases hr.eq_or_lt with h | h
    · rw [← h, zero_mul] at he
      linarith [mul_lt_mul_of_pos_right hn hp]
    · linarith [mul_lt_mul_of_pos_left (hlt hp) h,
        mul_le_mul_of_nonneg_right (show a + r ≤ n by linarith) hT]
  · intro h
    rw [hz h, h, mul_zero, mul_zero, sub_zero, sub_zero] at he
    have hv0 : v = 0 := by
      by_contra h'
      have hn' := hsign h'
      rw [hz h, sub_zero, ← he, sub_self, mul_zero] at hn'
      exact lt_irrefl _ hn'
    exact (mul_eq_zero.mp (he.symm.trans hv0)).resolve_left hn0.ne'

variable {t b a d : ℕ}

private def rate (t b i : ℕ) : ℝ := b * remAt t b i

private theorem rate_le (t b i : ℕ) :
    rate t b i ≤ rate t b (i + 1) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold remAt
  have he : t % b ^ (i + 1) % b ^ i = t % b ^ i :=
    Nat.mod_mod_of_dvd t (pow_dvd_pow _ (Nat.le_succ _))
  exact_mod_cast he ▸ Nat.mod_le (t % b ^ (i + 1)) (b ^ i)

private theorem scaled_row (x : Fin d → ℝ) (i : Fin d) :
    (scaled t b a d *ᵥ x) i = (width t b a : ℝ) * pref x (i.val + 1) -
      rate t b i.val * pref x i.val - a * pref x d := by
  unfold rate
  rw [← lower_row, pref_end]
  simp only [mulVec, dotProduct, scaled, of_apply, sub_mul, sum_sub_distrib, mul_sum]

private theorem vanish (ht : 0 < t) (hb : 0 < b) (x : Fin d → ℝ)
    (hT : 0 ≤ pref x d)
    (h : ∀ i, (scaled t b a d *ᵥ x) i ≠ 0 → (scaled t b a d *ᵥ x) i *
      ((width t b a : ℝ) * x i - (scaled t b a d *ᵥ x) i) < 0) :
    scaled t b a d *ᵥ x = 0 := by
  have hn : (a : ℝ) < width t b a := by
    exact_mod_cast (show a < b * t + a from Nat.lt_add_of_pos_left (Nat.mul_pos hb ht))
  have hi (k : ℕ) (hk : k ≤ d) :
      ((width t b a : ℝ) - rate t b k) * pref x k ≤ a * pref x d ∧
      (0 < pref x d → pref x k < pref x d) ∧ (pref x d = 0 → pref x k = 0) := by
    induction k with
    | zero =>
      rw [pref_zero, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hT, id, fun _ => rfl⟩
    | succ k ih =>
      have hr : 0 ≤ rate t b k := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hs : (a : ℝ) + rate t b (k + 1) ≤ width t b a := by
        unfold rate remAt width
        rw [add_comm]
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.mod_le t (b^(k+1)))) a
      obtain ⟨hl, hh, hz⟩ := ih (by omega)
      let i : Fin d := ⟨k, hk⟩
      have he := pref_step x i
      apply advance (Nat.cast_nonneg _) hn hr (rate_le t b k) hs hT (scaled_row x i) _ hl hh hz
      rw [he, add_sub_cancel_left]
      exact h i
  have he := hT.eq_or_lt.resolve_right fun hp => (lt_irrefl _ ((hi d le_rfl).2.1 hp))
  have hz (k : ℕ) (hk : k ≤ d) := (hi k hk).2.2 he.symm
  funext i
  rw [scaled_row, hz _ i.isLt, hz _ i.isLt.le, he.symm]
  simp

/-- Sign witness for a scaled relation. The total is allowed either sign. -/
theorem scaled_sign (ht : 0 < t) (hb : 0 < b) (x : Fin d → ℝ)
    (hx : scaled t b a d *ᵥ x ≠ 0) :
    ∃ i, (scaled t b a d *ᵥ x) i ≠ 0 ∧ 0 ≤ (scaled t b a d *ᵥ x) i *
      ((width t b a : ℝ) * x i - (scaled t b a d *ᵥ x) i) := by
  by_contra! h
  rcases le_total 0 (pref x d) with hp | hp
  · exact hx (vanish ht hb x hp h)
  · have hn : 0 ≤ pref (-x) d := by
      rw [pref_end] at hp ⊢
      simpa using hp
    have he : scaled t b a d *ᵥ (-x) = 0 := by
      apply vanish ht hb _ hn
      intro i
      rw [mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_ne_zero]
      intro hi
      nlinarith only [h i hi]
    rw [mulVec_neg, neg_eq_zero] at he
    exact hx he

end TruthMines.Results.FractionLattices
