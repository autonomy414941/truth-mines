module

public import TruthMines.Results.TotallyRealFiniteFold.PellDescent

/-!
# Small representatives modulo a Pell parameter

If `a` is large at v and small elsewhere, the norm of `a-1` is large.
Thus two sufficiently small algebraic integers congruent modulo `a-1`
must coincide, including when the ring is not principal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def Small (M : ℝ) (t : 𝓞 K) : Prop := ∀ w, (4 * |ev w t|) ^ places K < M

variable {a t z : 𝓞 K} {v : InfinitePlace K} {M : ℝ}

lemma Tall.norm (ha : Tall v a) (hm : M ≤ ev v a) (hm0 : 0 ≤ M) :
    M ≤ ∏ w, (2 * |ev w (a - 1)|) := by
  classical
  have he (w : InfinitePlace K) : (if w = v then M else 1) ≤ 2 * |ev w (a - 1)| := by
    rw [map_sub, map_one]
    by_cases hw : w = v
    · subst w
      rw [ite_eq_left rfl]
      linarith [ha.large, le_abs_self (ev v a - 1)]
    · rw [ite_eq_right hw]
      linarith [(abs_le.mp (ha.2 w hw)).2, neg_le_abs (ev w a - 1)]
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => by split <;> positivity)
      (fun w _ => he w)

lemma Tall.multiple (ha : Tall v a) (hm : M ≤ ev v a) (hm0 : 0 ≤ M)
    (hd : a - 1 ∣ z) (hz : z ≠ 0) : M ≤ ∏ w, (2 * |ev w z|) := by
  obtain ⟨b, rfl⟩ := hd
  have hb : b ≠ 0 := right_ne_zero_of_mul hz
  simp only [map_mul, abs_mul, ← mul_assoc, Finset.prod_mul_distrib]
  have h := ha.norm hm hm0
  rw [Finset.prod_mul_distrib] at h
  exact h.trans (le_mul_of_one_le_right (hm0.trans h) (prod_ev_ge_one hb))

lemma Small.sub_lt (ht : Small M t) (hz : Small M z) (w : InfinitePlace K) :
    (2 * |ev w (t - z)|) ^ places K < M := by
  rw [map_sub]
  rcases le_total |ev w t| |ev w z| with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (by linarith [abs_sub (ev w t) (ev w z)] : 2 * |ev w t - ev w z| ≤ 4 * |ev w z|)
      (places K)) (hz w)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (by linarith [abs_sub (ev w t) (ev w z)] : 2 * |ev w t - ev w z| ≤ 4 * |ev w t|)
      (places K)) (ht w)

/-- The modulus determines the small representative uniquely. -/
theorem Tall.pin (ha : Tall v a) (hm : M ≤ ev v a) (ht : Small M t) (hz : Small M z)
    (hd : a - 1 ∣ t - z) : t = z := by
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image (fun w => 2 * |ev w (t - z)|)
    Finset.univ_nonempty
  have h0 : 0 ≤ M := le_trans (by positivity) (ht u).le
  by_contra hne
  apply (ht.sub_lt hz u).not_ge
  apply (ha.multiple hm h0 hd (sub_ne_zero.mpr hne)).trans
  simpa only [Finset.prod_const, Finset.card_univ, places] using
    Finset.prod_le_prod₀ (fun w _ => by positivity) hu

lemma small_of_scale {T : 𝓞 K} (hm : 0 ≤ M)
    (ht : ∀ w, (places K : ℝ) * (16 * (1 + ev w t ^ 2)) ^ places K ≤ ev w T)
    (hu : ∀ w, ev w T ≤ places K * M ^ 2) : Small M t := by
  intro w
  have hd : (0 : ℝ) < places K := by exact_mod_cast places_pos K
  have hh := le_of_mul_le_mul_left ((ht w).trans (hu w)) hd
  apply (pow_lt_pow_iff_left₀ (by positivity) hm (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_comm (places K), pow_mul]
  have h : (4 * |ev w t|) ^ 2 < 16 * (1 + ev w t ^ 2) := by
    rw [mul_pow, sq_abs]
    linarith
  exact (pow_lt_pow_left₀ h (sq_nonneg _) (places_pos K).ne').trans_le hh

end TruthMines.Results.TotallyRealFiniteFold
