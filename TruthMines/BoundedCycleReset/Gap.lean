import TruthMines.BoundedCycleReset.Counting

/-!
# Separating frequent and rare cycles

There are at most R cycles. Starting at exponent one, consider R
successive gaps in stationary probability on a power scale. At
least one gap does not separate any new index from the rare set.
-/

open Finset

namespace TruthMines.BoundedCycleReset

def next (R a : ℕ) := (R+1)*(a+10)

def level (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => next R (level R i)

/-- The reciprocal of the power saving. -/
def exponent (R : ℕ) := level R R

lemma next_large (R a) : a + 10 ≤ next R a :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma level_mono (R : ℕ) {i j : ℕ} (h : i ≤ j) : level R i ≤ level R j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [level]
    exact ih.trans ((Nat.le_add_right ..).trans (next_large ..))

lemma exponent_pos (R) : 0 < exponent R := level_mono R (Nat.zero_le R)

variable {ι : Type*} [Fintype ι] {p : ι → ℚ} {R k : ℕ}

theorem gap (hr : Fintype.card ι ≤ R) (hk : R ≤ k) (hk' : 0 < k)
    (hp : ∀ i, 0 < p i) (hs : mass p = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ next R a ≤ exponent R ∧
      (∃ i, 1 ≤ ((k^a:ℕ):ℚ) * p i) ∧
      ∀ i, ((k^a:ℕ):ℚ) * p i < 1 → ((k^(next R a):ℕ):ℚ) * p i ≤ 1 := by
  let S := fun j => univ.filter (fun i => 1 ≤ ((k^(level R j):ℕ):ℚ) * p i)
  have he (j) (i) : i ∈ S j ↔ 1 ≤ ((k^(level R j):ℕ):ℚ) * p i := by simp [S]
  have h₀ : (S 0).Nonempty := by
    have hu : (univ : Finset ι).Nonempty := by
      by_contra! h
      rw [mass,h,sum_empty] at hs
      norm_num at hs
    by_contra hn
    have hl (i) (_ : i ∈ (univ : Finset ι)) : (k:ℚ)*p i < 1 := by
      by_contra! h
      exact hn ⟨i,(he _ _).mpr (by simpa [level] using h)⟩
    have h := sum_lt_sum_of_nonempty hu hl
    unfold mass at hs
    rw [← mul_sum,hs,mul_one,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact h.not_ge (by exact_mod_cast hr.trans hk)
  have hm (i) : S i ⊆ S (i+1) := by
    intro x hx
    apply (he ..).mpr
    apply ((he ..).mp hx).trans
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_right hk' (level_mono R (Nat.le_succ i))) (hp x).le
  have h : ∃ i < R, S (i+1) ⊆ S i ∧ (S i).Nonempty := by
    by_contra! hh
    have hsize (i : ℕ) (hi : i ≤ R) : i < #(S i) := by
      induction i with
      | zero => exact card_pos.mpr h₀
      | succ i ih =>
        have hs' := ih (by omega)
        have hlt : #(S i) < #(S (i+1)) :=
          card_lt_card ⟨hm i,fun e => (card_pos.mp (Nat.zero_lt_of_lt hs')).ne_empty (hh i hi e)⟩
        omega
    exact (hsize R le_rfl).not_ge ((card_le_univ _).trans hr)
  obtain ⟨i,hi,hsub,x,hx⟩ := h
  refine ⟨level R i,level_mono R (Nat.zero_le i),level_mono R (i := i+1) hi,
    ⟨x,(he ..).mp hx⟩,?_⟩
  intro j hj
  exact le_of_not_gt fun h' => hj.not_ge ((he ..).mp (hsub ((he ..).mpr h'.le)))

end TruthMines.BoundedCycleReset
