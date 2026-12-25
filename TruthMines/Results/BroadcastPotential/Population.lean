module

public import TruthMines.Results.BroadcastPotential.Game

/-!
# Attaining every sufficiently large population size

The unpadded game has at most 2^(m + height m m) players. Pick the last
depth for which that bound fits, and place the remainder at the unique
highest source. The growth estimate is log log n = O(m log m).
-/

@[expose] public section

namespace TruthMines.Results.BroadcastPotential

open Finset Real

def capacity (m : ℕ) : ℕ := 2 ^ (m + height m m)

lemma capacity_gt (m : ℕ) : m < capacity m :=
  (Nat.lt_two_pow_self (n := m)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

lemma fit (n : ℕ) (hn : capacity 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ capacity m ≤ n ∧ n < capacity (m+1) := by
  let m := Nat.findGreatest (fun j => capacity j ≤ n) n
  have hn' := (capacity_gt 1).le.trans hn
  have hm : capacity m ≤ n := Nat.findGreatest_spec (P := fun j => capacity j ≤ n) hn' hn
  refine ⟨m, Nat.le_findGreatest (P := fun j => capacity j ≤ n) hn' hn, hm, lt_of_not_ge ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun j => capacity j ≤ n)
    (Nat.lt_succ_self m) ((capacity_gt m).trans_le hm)

lemma highest {m : ℕ} (hm : 1 ≤ m) :
    ∃ t : V m, t ≠ 0 ∧ ∀ x : V m, x ≠ 0 → (level x + 1 = m ↔ x = t) := by
  let k := m - 1
  have he : k + 1 = m := Nat.sub_add_cancel hm
  let t : V m := ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) (by omega)⟩
  have ht : AtLevel k t := atLevel_odd (a := 0) (by simp [t])
  refine ⟨t, ht.1, fun x hx => ⟨fun h => ?_, fun h => h ▸ by rw [ht.2, he]⟩⟩
  have hl : AtLevel k x := ⟨hx, by omega⟩
  by_contra hn
  have hs := hl.separated ht hn
  rw [← mul_two, ← pow_succ, he] at hs
  unfold Nat.dist at hs
  omega

lemma population (m a : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Players m a) = Fintype.card (Players m 0) + a := by
  obtain ⟨t, ht, htop⟩ := highest hm
  have h (x : V m) : mass a x = mass 0 x + if x = t then a else 0 := by
    by_cases hx : x = 0
    · simp [hx, mass, Ne.symm ht]
    simp [mass, hx, copies, htop x hx]
  simp only [Players, Fintype.card_sigma, Fintype.card_fin]
  rw [sum_congr rfl (fun x _ => h x), sum_add_distrib, sum_ite_eq']
  simp

lemma base_size (m : ℕ) : Fintype.card (Players m 0) ≤ capacity m := by
  have h (x : V m) : mass 0 x ≤ 2 ^ height m m := by
    by_cases hx : x = 0
    · simp [mass, hx]
    simp only [mass, hx, ↓reduceIte, copies, ite_self, add_zero]
    exact Nat.pow_le_pow_right (by decide) (height_mono m (level_lt hx))
  simp only [Players, Fintype.card_sigma, Fintype.card_fin]
  simpa [V, capacity, pow_add] using sum_le_sum (s := univ) (fun x _ => h x)

lemma attainable {m n : ℕ} (hm : 1 ≤ m) (hn : capacity m ≤ n) :
    ∃ a : ℕ, Fintype.card (Players m a) = n := by
  refine ⟨n - Fintype.card (Players m 0), ?_⟩
  rw [population _ _ hm, Nat.add_sub_of_le ((base_size m).trans hn)]

private lemma height_log (m : ℕ) :
    log (height m m) = 3 * (m : ℝ) * log 2 +
      ((m : ℝ) + 1) * log (16 * (2 * (m : ℝ) + 3)) := by
  unfold height
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  ring

private lemma log_bounds (m : ℕ) :
    log (height m m) - log 2 ≤ log (log (capacity m)) ∧
    log (log (capacity m)) ≤ log 2 + log (height m m) := by
  have he : log (capacity m) = ((m : ℝ) + height m m) * log 2 := by
    unfold capacity
    push_cast
    rw [log_pow]
    push_cast
    rfl
  have hp : (m : ℝ) + 1 ≤ height m m := by exact_mod_cast height_ge m m
  have hh : (0 : ℝ) < height m m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hl : (height m m : ℝ) / 2 ≤ log (capacity m) := by
    rw [he]
    nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) m]
  have hu : log (capacity m) ≤ 2 * height m m := by
    rw [he]
    nlinarith [log_two_le_one, Nat.cast_nonneg (α := ℝ) m]
  rw [← log_div hh.ne' (by norm_num), ← log_mul (by norm_num) hh.ne']
  exact ⟨log_le_log (by positivity) hl, log_le_log (by linarith) hu⟩

private lemma loglog_mono {m n : ℕ} (hm : 1 < m) (h : m ≤ n) :
    log (log m) ≤ log (log n) :=
  log_le_log (log_pos (by exact_mod_cast hm))
    (log_le_log (by positivity) (by exact_mod_cast h))

lemma depth_lower {m n : ℕ} (hm : 1 ≤ m) (h : capacity m ≤ n) :
    (m : ℝ) + 1 ≤ log (log n) := by
  apply le_trans _ (loglog_mono (hm.trans_lt (capacity_gt m)) h)
  apply le_trans _ (log_bounds m).1
  rw [height_log]
  have hl : 3 * log 2 ≤ log (16 * (2 * (m : ℝ) + 3)) := by
    have := log_le_log (show (0 : ℝ) < 2 ^ 3 by norm_num)
      (show (2 : ℝ) ^ 3 ≤ 16 * (2 * (m : ℝ) + 3) by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [log_pow] at this
    norm_num at this
    exact this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m : ℝ) + 1 by positivity),
    half_le_log_two, log_two_le_one]

lemma loglog_estimate {m n : ℕ} (hm : 1 ≤ m) (hl : capacity m ≤ n) (hu : n < capacity (m+1)) :
    log (log n) ≤ 64 * (m : ℝ) * log (log (log n)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd := depth_lower hm hl
  have hlog := log_le_log (show 0 < (m : ℝ) + 1 by positivity) hd
  have hb : 1 / 2 ≤ log (log (log n)) :=
    half_le_log_two.trans ((log_le_log (by norm_num) (by linarith : 2 ≤ (m : ℝ) + 1)).trans hlog)
  have hc : log (16 * (2 * ((m : ℝ) + 1) + 3)) ≤ 7 + log (log (log n)) := by
    calc
      _ ≤ log (2 ^ 7 * ((m : ℝ) + 1)) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by positivity) (by positivity), log_pow]
        push_cast
        linarith [log_two_le_one]
  apply le_trans (loglog_mono ((hm.trans_lt (capacity_gt m)).trans_le hl) hu.le)
  apply le_trans (log_bounds _).2
  rw [height_log, Nat.cast_succ]
  have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ (m : ℝ) + 1 + 1 by positivity)
  have hq := mul_le_mul_of_nonneg_left log_two_le_one
    (show 0 ≤ 3 * ((m : ℝ) + 1) by positivity)
  nlinarith [log_two_le_one, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hm' (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hb)]

end TruthMines.Results.BroadcastPotential
