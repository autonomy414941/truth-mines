import TruthMines.ExceptionalAbc.Words

/-!
# Congruent words with equal total exponents

We can insist on an arbitrary residue condition. For abc this will be the
residue of the product of prime powers. The second color, the total
exponent, makes the one-sided distances in the two directions identical.
-/

open Finset Real Filter
noncomputable section

namespace ExceptionalAbc

variable {ι : Type*} [Fintype ι] {d : ℕ} {s ε X : ℝ}

private lemma choose_power {u : ℝ} (hu : 0 ≤ u) :
    ∃ m : ℕ, 1 ≤ m ∧ u + log 2 ≤ m * log 2 ∧ ((2 : ℝ)^m) ≤ 4 * exp u := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine ⟨⌈u / log 2⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · push_cast
    linarith [(div_le_iff₀ hp).mp (Nat.le_ceil (u / log 2))]
  · have h := (lt_div_iff₀ hp).mp (show (⌈u / log 2⌉₊ : ℝ) - 1 < u / log 2 by
      linarith [Nat.ceil_lt_add_one (div_nonneg hu hp.le)])
    calc
      _ = exp (((⌈u / log 2⌉₊ + 1 : ℕ) : ℝ) * log 2) := by
        rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ exp (log 2 + log 2 + u) := by
        rw [exp_le_exp]
        push_cast
        linarith
      _ = _ := by
        rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
        ring

private lemma total_le {w : Fin d → ℕ} (hw : ∑ j, (w j : ℝ) ≤ s ^ 2)
    (x : ι → Letter w) : ∑ i, code w (x i) ≤ ⌊Fintype.card ι * s^2⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i : ι, s ^ 2 := by
      apply sum_le_sum
      intro i _
      refine le_trans ?_ hw
      exact_mod_cast code_le w (x i)
    _ = _ := by simp

private lemma color_count {n m k : ℕ} (hε : 0 < ε)
    (hexp : 4 * (n * s^2 + 1) * (1 + 1 / ε) < exp (ε * n))
    (hm : (2 : ℝ)^m ≤ 4 * exp (n * log X + (k + ε * n))) :
    #(range (⌊n * s^2⌋₊ + 1) ×ˢ range (2 ^ m)) • (1 + 1 / ε) <
      exp (n * (log X + 3 * ε) - ε * n + k) := by
  rw [card_product, card_range, card_range, nsmul_eq_mul]
  push_cast
  calc
    _ ≤ (n * s^2 + 1) * (4 * exp (n * log X + (k + ε * n))) * (1 + 1 / ε) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = (4 * (n * s^2 + 1) * (1 + 1 / ε)) * exp (n * log X + (k + ε * n)) := by ring
    _ < exp (ε * n) * exp (n * log X + (k + ε * n)) :=
      mul_lt_mul_of_pos_right hexp (exp_pos _)
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- At scale `s = exp (4ε - 1) X`, a power of two can absorb the full
cost of the selected level as well as a positive multiple of the dimension. -/
theorem congruent_words (f : (ι → ℕ) → ℕ) (hε : 0 < ε) (hX : 1 ≤ X) (hs : 1 ≤ s)
    (hscale : log s + 1 - ε = log X + 3 * ε)
    (hblocks : ∃ (d : ℕ) (w : Fin d → ℕ) (t : Fin d → ℝ),
      (∀ j, 0 < w j) ∧ (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ j, (w j : ℝ)) ≤ s^2 ∧
      exp (log s + 1 - ε) ≤ ∑ a : Letter w, exp (-(price w t a.1 / s)))
    (hn : 1 ≤ ε * Fintype.card ι)
    (hexp : 4 * (Fintype.card ι * s^2 + 1) * (1 + 1 / ε) < exp (ε * Fintype.card ι)) :
    ∃ (m : ℕ) (K : ℝ) (x y : ι → ℕ), 1 ≤ m ∧ ε * Fintype.card ι ≤ K ∧
      Fintype.card ι * log X + K + log 2 ≤ m * log 2 ∧
      x ≠ y ∧ f x ≡ f y [MOD 2^m] ∧
      dist x y ≤ (1 + ε) * (s * K) ∧ dist y x ≤ (1 + ε) * (s * K) := by
  classical
  obtain ⟨d, w, t, hw, ht, hwidth, hZ⟩ := hblocks
  rw [hscale] at hZ
  let n := Fintype.card ι
  have hδ : 2 * n * s + 1 < exp (ε * n) := by
    refine lt_of_le_of_lt ?_ hexp
    have h₁ : s ≤ s^2 := by nlinarith
    have h₂ : (n : ℝ) * s ≤ n * s^2 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    have h₃ : 0 ≤ (n * s^2 + 1) * (1 / ε) := by positivity
    change 2 * (n : ℝ) * s + 1 ≤ 4 * ((n : ℝ) * s^2 + 1) * _
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg s)]
  obtain ⟨k, C, hC, hcost⟩ := exists_level w t ι hs hwidth ht hZ hδ
  let K := k + ε * n
  have hK : 0 < K := by
    unfold K n
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨m, hm, hlo, hhi⟩ := choose_power (u := n * log X + K)
    (add_nonneg (mul_nonneg (by positivity) (log_nonneg hX)) hK.le)
  let color := fun x : ι → Letter w => (∑ i, code w (x i), f (code w ∘ x) % 2^m)
  have hmap : ∀ x ∈ C, color x ∈ range (⌊n * s^2⌋₊ + 1) ×ˢ range (2^m) := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (total_le hwidth x)),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  obtain ⟨c, _, hc⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hmap
    ((color_count hε hexp hhi).trans hC)
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := close_pair w t hw (by linarith : 0 < s) hK hε _ hc
    (by
      intro x hx
      exact (hcost x (mem_filter.mp hx).1).le.trans (add_le_add_right hn _))
  have e : color x = color y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have eq : ∑ i, code w (x i) = ∑ i, code w (y i) := congrArg Prod.fst e
  have eq' : dist (code w ∘ x) (code w ∘ y) = dist (code w ∘ y) (code w ∘ x) :=
    dist_comm_of_sum_eq eq
  exact ⟨m, K, code w ∘ x, code w ∘ y, hm, le_add_of_nonneg_left (Nat.cast_nonneg k), hlo,
    (code_injective w).comp_left.ne hxy, congrArg Prod.snd e, hd, eq'.symm.trans_le hd⟩

end ExceptionalAbc
