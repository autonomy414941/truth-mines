module

public import TruthMines.Results.RepeatChannel.Reservation

/-!
# Guessing a missing letter or reading a retained letter
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ}

def hidden (K : ℕ) (w : Counters q) (a : Fin q) (x : Word q) :=
  if w a = 0 then exp (credit K w x / q) else 0

lemma hidden_nn (K : ℕ) (w : Counters q) (a : Fin q) (x : Word q) :
    0 ≤ hidden K w a x := ite_nonneg (exp_pos _).le le_rfl

lemma hidden_total (hk : K < q) (w : Counters q) (x : Word q) :
    ∑ a : Fin q, chance K a x * hidden K w a x ≤ 1 := by
  let c := credit K w x
  let D := choices K x
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hD : 0 < D := degree_pos hk x
  have hq : D ≤ q := by
    unfold D
    linarith only [degree_id K x,Nat.cast_nonneg (α := ℝ) (window K x).card]
  have hq0 := hD.trans_le hq
  have he (a : Fin q) : chance K a x * hidden K w a x =
      (chance K a x - (if a ∈ free K x then (if 0 < w a then (1:ℝ) else 0) else 0) * D⁻¹) *
        exp (c/q) := by
    by_cases h : w a = 0
    · simp [hidden,h,c]
    simp [hidden,h,chance,Nat.pos_of_ne_zero h,D,ite_mul]
  simp_rw [he]
  rw [← sum_mul, sum_sub_distrib, chance_sum hk, ← sum_mul, sum_ite_mem, univ_inter,
    ← credit_sum]
  have hu : 1 - c * D⁻¹ ≤ exp (-(c/q)) := by
    have hh := div_le_div_of_nonneg_left hc hD hq
    rw [div_eq_mul_inv c D] at hh
    linarith only [hh,add_one_le_exp (-(c/q))]
  exact (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans (by rw [← exp_add,neg_add_cancel,exp_zero])

lemma visible (hk : K < q) (a : Fin q) (x : Word q) :
    chance K a x * choices K x ≤ 1 :=
  (mul_le_mul_of_nonneg_right (chance_bound hk _ _) (degree_pos hk x).le).trans
    (inv_mul_cancel₀ (degree_pos hk x).ne').le

lemma log_choices (hk : K < q) (x : Word q) :
    log q - (min K x.length : ℕ)/((q:ℝ)-K) ≤ log (choices K x) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he := sub_pos.mpr (by exact_mod_cast hk : (K:ℝ) < q)
  have hd := degree_pos hk x
  have h := log_le_sub_one_of_pos (div_pos hqr hd)
  rw [log_div hqr.ne' hd.ne'] at h
  have ht : (q:ℝ)/choices K x - 1 = ((window K x).card:ℝ) / choices K x := by
    rw [div_sub_one hd.ne']
    congr 1
    linarith [degree_id K x]
  have hc : ((window K x).card:ℝ) ≤ (min K x.length : ℕ) := by
    exact_mod_cast (show (window K x).card ≤ min K x.length from
      (List.toFinset_card_le _).trans (List.length_take.le))
  have hg := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (window K x).card) he
    (degree_ge K x)).trans (div_le_div_of_nonneg_right hc he.le)
  linarith only [h, ht, hg]

end

end TruthMines.Results.RepeatChannel
