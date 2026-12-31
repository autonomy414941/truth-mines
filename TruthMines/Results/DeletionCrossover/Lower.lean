module

public import TruthMines.Results.DeletionCrossover.Repetition

/-!
# Repetition achieves the envelope uniformly
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

/-- A rate per input symbol using groups of k equal letters. -/
def repetitionRate (q k : ℕ) (d : ℝ) : ℝ :=
  benchmark q d + (1-d)*(gain ((1-d)*log q) k - (k+1)*(1-d))

lemma repetitionRate_le (hd : 0 < d) (hd' : d < 1) (hk : 0 < k) (q : ℕ) :
    repetitionRate q k d ≤ (1-d)*(log q - (k-1)*((1-d)*log q)/2) +
      (1-d)*(log ((1-d)*k) - 1 - (1-d)*k) := by
  have hp := sub_pos.mpr hd'
  rw [repetitionRate, benchmark, gain, log_mul hp.ne' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hd) hd.le]

lemma revealed_leakage (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hn : n ≤ k) :
    n*((1-d)*(log q - (k-1)*((1-d)*log q)/2)) ≤ (1-d^n)*log q := by
  have hp := sub_pos.mpr hd'
  have hl : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have h := waste_upper hd hd' n
  unfold waste at h
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (show 0 ≤ (1-d)^2*n by positivity)
  linarith only [mul_le_mul_of_nonneg_right h hl, mul_le_mul_of_nonneg_right h₁ hl]

lemma full_group_rate (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k) :
    k * repetitionRate q k d ≤ groupRate q k d := by
  apply (mul_le_mul_of_nonneg_left (repetitionRate_le hd hd' hk q) (by positivity)).trans
  rw [groupRate, mul_add]
  apply add_le_add (revealed_leakage hq hd hd' le_rfl)
  exact le_of_eq (by ring)

lemma partial_group_rate (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k)
    (hs : (1-d)*k ≤ 1) (hn : n ≤ k) :
    n * repetitionRate q k d ≤ (1-d^n)*log q := by
  apply le_trans _ (revealed_leakage hq hd hd' hn)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (repetitionRate_le hd hd' hk _).trans
  have hp := sub_pos.mpr hd'
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos hp.le
    (by linarith only [log_nonpos (by positivity) hs, show 0 ≤ (1-d)*k by positivity])

theorem repetition_decoder (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k)
    (hs : (1-d)*k ≤ 1) (n : ℕ) :
    ∃ R, n * repetitionRate q k d ≤ R ∧ Nonempty (Decoder q n d R) := by
  have hq' : 0 < q := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total n k with h|h
    · exact ⟨_, partial_group_rate hq hd hd' hk hs h, ⟨finalGroup hq' hd hd' n⟩⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨R,hr,⟨T⟩⟩ := ih m (by omega)
    refine ⟨_, ?_, ⟨T.prepend hq' hd hd' hk⟩⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add (full_group_rate hq hd hd' hk) hr

theorem capacity_repetition (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hk : 0 < k)
    (hs : (1-d)*k ≤ 1) : repetitionRate q k d ≤ capacity q d := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  obtain ⟨R, hr, ⟨T⟩⟩ := repetition_decoder hq hd hd' hk hs (n+1)
  apply le_trans _ (T.block_bound (by omega) hd hd' (by omega))
  rw [le_div_iff₀' (by positivity)]
  exact hr

theorem capacity_lower (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (hL : 4 ≤ log q) :
    envelope ((1-d)*log q) - 6/log q ≤ (capacity q d - benchmark q d)/(1-d) := by
  let L := log q
  let A := (1-d)*L
  let k := copies A
  have hp := sub_pos.mpr hd'
  have hL₀ : 0 < L := by unfold L; linarith
  have hA := mul_pos hp hL₀
  have hk : 0 < k := copies_pos hA
  rcases (show k = 1 ∨ 2 ≤ k by omega) with he|hk₂
  · have eq : envelope A = 0 := by
      change gain A k = 0
      simp [he, gain]
    have b := capacity_ge hq hd hd'
    have h : 0 < bonus d/q := div_pos (bonus_pos hd hd') (by positivity)
    change envelope A - 6/L ≤ _
    rw [eq]
    exact le_trans (sub_nonpos.mpr (by positivity))
      (div_nonneg (by linarith only [b,h]) hp.le)
  have hc : ((k:ℝ)-1)*A ≤ 2 := copies_size hA
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk₂
  have h₁ : (k+1)*(1-d) ≤ 6/L := by
    rw [le_div_iff₀ hL₀]
    change ((k:ℝ)+1)*(1-d)*L ≤ 6
    rw [mul_assoc, ← show A = (1-d)*L by rfl]
    nlinarith only [hc, mul_le_mul_of_nonneg_right hk' hA.le]
  have h₂ : (1-d)*k ≤ 1 := by
    have h : (1-d)*k*L ≤ 4 := by
      rw [mul_comm (1-d), mul_assoc, ← show A = (1-d)*L by rfl]
      nlinarith only [hc, mul_le_mul_of_nonneg_right hk' hA.le]
    exact (mul_le_mul_iff_left₀ hL₀).mp (by rw [one_mul]; exact h.trans hL)
  have b := capacity_repetition hq hd hd' hk h₂
  rw [repetitionRate] at b
  rw [le_div_iff₀ hp, envelope]
  change (gain A k - 6/L)*(1-d) ≤ _
  change benchmark q d + (1-d)*(gain A k - (k+1)*(1-d)) ≤ capacity q d at b
  linarith only [b,mul_le_mul_of_nonneg_right h₁ hp.le]

end

end TruthMines.Results.DeletionCrossover
