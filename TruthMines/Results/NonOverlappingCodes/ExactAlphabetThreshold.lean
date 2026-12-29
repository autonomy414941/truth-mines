/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.Results.NonOverlappingCodes.SkewedAndThresholdLowerBound

/-!
# Exact Closed-Form Alphabet Threshold `q_0(n)` for Blackburn's Conjecture

This module completes the determination of the exact least alphabet threshold `q_0(n)` for
Blackburn's conjecture on non-overlapping codes for every block length `n ≥ 2` (settling
Open Problem 1 of Chee, `arXiv:2611.28776`):

- `q_0(2) = q_0(3) = q_0(4) = 2`,
- `q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for every `n ≥ 5`.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### Finite generating polynomials and Chee's root-tail identity -/

noncomputable def lBar {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) : ℝ :=
  (F.l i : ℝ) / (q : ℝ) ^ i

noncomputable def rBar {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) : ℝ :=
  (F.r i : ℝ) / (q : ℝ) ^ i

noncomputable def MBar {q n : ℕ} (F : FeasibleProfile q n) : ℝ :=
  (F.size : ℝ) / (q : ℝ) ^ n

noncomputable def FintBar {q n : ℕ} (F : FeasibleProfile q n) : ℝ :=
  ∑ i ∈ Finset.Icc 2 (n - 2), lBar F i * rBar F (n - i)

noncomputable def polyL {q n : ℕ} (F : FeasibleProfile q n) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), lBar F i * t ^ (n - 1 - i)

noncomputable def polyR {q n : ℕ} (F : FeasibleProfile q n) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), rBar F i * t ^ (n - 1 - i)

def tailIndexSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter (fun p => n + 1 ≤ p.1 + p.2)

noncomputable def polyTail {q n : ℕ} (F : FeasibleProfile q n) (t : ℝ) : ℝ :=
  ∑ p ∈ tailIndexSet n, lBar F p.1 * rBar F p.2 * t ^ ((2 * n - 2) - (p.1 + p.2))

lemma lBar_nonneg {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) : 0 ≤ lBar F i := by
  unfold lBar; positivity

lemma rBar_nonneg {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) : 0 ≤ rBar F i := by
  unfold rBar; positivity

lemma lBar_add_rBar_one {q n : ℕ} (hq : 2 ≤ q) (F : FeasibleProfile q n) :
    lBar F 1 + rBar F 1 = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  unfold lBar rBar
  simp only [pow_one, ← add_div]
  have h1 : (F.l 1 : ℝ) + (F.r 1 : ℝ) = (q : ℝ) := by exact_mod_cast F.level1_sum
  rw [h1, div_self hq_ne]

lemma lBar_add_rBar_step {q n : ℕ} (_hq : 2 ≤ q) (F : FeasibleProfile q n)
    {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n - 1) :
    lBar F m + rBar F m = ∑ i ∈ Finset.Icc 1 (m - 1), lBar F i * rBar F (m - i) := by
  unfold lBar rBar
  rw [← add_div]
  have hstep : (F.l m : ℝ) + (F.r m : ℝ) =
      ∑ i ∈ Finset.Icc 1 (m - 1), (F.l i : ℝ) * (F.r (m - i) : ℝ) := by
    simpa using congrArg (Nat.cast : ℕ → ℝ) (F.level_step m hm2 hmn)
  rw [hstep, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
  have hexp : (q : ℝ) ^ m = (q : ℝ) ^ i * (q : ℝ) ^ (m - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, div_mul_div_comm]

lemma MBar_eq_sum {q n : ℕ} (F : FeasibleProfile q n) :
    MBar F = ∑ i ∈ Finset.Icc 1 (n - 1), lBar F i * rBar F (n - i) := by
  unfold MBar lBar rBar FeasibleProfile.size
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
  have hexp : (q : ℝ) ^ n = (q : ℝ) ^ i * (q : ℝ) ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, div_mul_div_comm]

/-- Finite polynomial form of Chee's identity:
`(P_L(t) - t^{n-1}) (P_R(t) - t^{n-1}) = t^{n-2} (t^{n-1} (t - 1) + M) + T_tail(t)`. -/
theorem polyL_sub_mul_polyR_sub {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n)
    (F : FeasibleProfile q n) (t : ℝ) :
    (polyL F t - t ^ (n - 1)) * (polyR F t - t ^ (n - 1)) =
      t ^ (n - 2) * (t ^ (n - 1) * (t - 1) + MBar F) + polyTail F t := by
  let S := Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)
  let term : ℕ × ℕ → ℝ := fun p => lBar F p.1 * rBar F p.2 * t ^ ((2 * n - 2) - (p.1 + p.2))
  have hprod : polyL F t * polyR F t = ∑ p ∈ S, term p := by
    unfold polyL polyR
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨h2a, h2b⟩
    dsimp [term]
    have hexp : (n - 1 - p.1) + (n - 1 - p.2) = (2 * n - 2) - (p.1 + p.2) := by omega
    rw [← hexp, pow_add]
    ring
  have hsplit1 : ∑ p ∈ S, term p =
      (∑ p ∈ S.filter (fun p => n + 1 ≤ p.1 + p.2), term p) +
      (∑ p ∈ S.filter (fun p => ¬(n + 1 ≤ p.1 + p.2)), term p) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => n + 1 ≤ p.1 + p.2) term).symm
  let S_le := S.filter (fun p => ¬(n + 1 ≤ p.1 + p.2))
  have hsplit2 : ∑ p ∈ S_le, term p =
      (∑ p ∈ S_le.filter (fun p => p.1 + p.2 = n), term p) +
      (∑ p ∈ S_le.filter (fun p => ¬(p.1 + p.2 = n)), term p) :=
    (Finset.sum_filter_add_sum_filter_not S_le (fun p => p.1 + p.2 = n) term).symm
  have h_eq_n : ∑ p ∈ S_le.filter (fun p => p.1 + p.2 = n), term p = MBar F * t ^ (n - 2) := by
    rw [MBar_eq_sum F, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨p.1, Finset.mem_Icc.mpr hp.1.1.1, ?_⟩
      apply Prod.ext; rfl; dsimp; omega
    · intro i hi
      dsimp [term]
      have h1 : i + (n - i) = n := by
        have := (Finset.mem_Icc.mp hi).2; omega
      have h2 : (2 * n - 2) - n = n - 2 := by omega
      rw [h1, h2]
  let S_lt := S_le.filter (fun p => ¬(p.1 + p.2 = n))
  have h_lt_n : ∑ p ∈ S_lt, term p =
      ∑ m ∈ Finset.Icc 2 (n - 1), (lBar F m + rBar F m) * t ^ ((2 * n - 2) - m) := by
    have hbiU : S_lt = (Finset.Icc 2 (n - 1)).biUnion
        (fun m => S_lt.filter (fun p => p.1 + p.2 = m)) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, S_lt, S_le, S,
        Finset.mem_product, Finset.mem_Icc]
      constructor
      · intro hp; refine ⟨p.1 + p.2, ?_, hp, rfl⟩; omega
      · rintro ⟨m, _, hp, _⟩; exact hp
    rw [hbiU, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
      rw [lBar_add_rBar_step hq F hm2 hmn, Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
        simp only [S_lt, S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
      · intro p hp
        simp only [S_lt, S_le, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        refine ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1.1.1, by omega⟩, ?_⟩
        apply Prod.ext; rfl; dsimp; omega
      · intro i hi
        dsimp [term]
        have : i + (m - i) = m := by have := (Finset.mem_Icc.mp hi).2; omega
        rw [this]
    · intro m1 _ m2 _ hne s hs1 hs2 p hp
      have h1 := (Finset.mem_filter.mp (hs1 hp)).2
      have h2 := (Finset.mem_filter.mp (hs2 hp)).2
      exact False.elim (hne (h1.symm.trans h2))
  have hlin_sum : ∑ m ∈ Finset.Icc 2 (n - 1), (lBar F m + rBar F m) * t ^ ((2 * n - 2) - m) =
      t ^ (n - 1) * (polyL F t + polyR F t) - t ^ (2 * n - 3) := by
    unfold polyL polyR
    rw [← Finset.sum_add_distrib]
    have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hfirst, Finset.sum_insert (by simp)]
    have h1 : lBar F 1 * t ^ (n - 1 - 1) + rBar F 1 * t ^ (n - 1 - 1) = t ^ (n - 2) := by
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub, ← add_mul, lBar_add_rBar_one hq F, one_mul]
    rw [h1, mul_add, Finset.mul_sum]
    have hp1 : t ^ (n - 1) * t ^ (n - 2) = t ^ (2 * n - 3) := by
      rw [← pow_add]; congr 1; omega
    have hrest_eq : ∑ x ∈ Finset.Icc 2 (n - 1),
          t ^ (n - 1) * (lBar F x * t ^ (n - 1 - x) + rBar F x * t ^ (n - 1 - x)) =
        ∑ m ∈ Finset.Icc 2 (n - 1), (lBar F m + rBar F m) * t ^ ((2 * n - 2) - m) := by
      apply Finset.sum_congr rfl
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨_, hmn⟩
      have hexp : (n - 1 - m) + (n - 1) = (2 * n - 2) - m := by omega
      rw [← add_mul, mul_comm (t ^ (n - 1)), mul_assoc, ← pow_add, hexp]
    rw [hp1, hrest_eq]
    ring
  have htail_def : ∑ p ∈ S.filter (fun p => n + 1 ≤ p.1 + p.2), term p = polyTail F t := rfl
  have h2n2 : t ^ (n - 1) * t ^ (n - 1) = t ^ (n - 2) * (t ^ (n - 1) * t) := by
    simp only [← pow_add, ← pow_succ]; congr 1; omega
  have h2n3 : t ^ (2 * n - 3) = t ^ (n - 2) * t ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  calc
    (polyL F t - t ^ (n - 1)) * (polyR F t - t ^ (n - 1))
      = polyL F t * polyR F t - t ^ (n - 1) * (polyL F t + polyR F t) +
          t ^ (n - 1) * t ^ (n - 1) := by ring
    _ = (polyTail F t + (MBar F * t ^ (n - 2) +
          (t ^ (n - 1) * (polyL F t + polyR F t) - t ^ (2 * n - 3)))) -
          t ^ (n - 1) * (polyL F t + polyR F t) + t ^ (n - 2) * (t ^ (n - 1) * t) := by
        rw [hprod, hsplit1, hsplit2, htail_def, h_eq_n, h_lt_n, hlin_sum, h2n2]
    _ = t ^ (n - 2) * (t ^ (n - 1) * (t - 1) + MBar F) + polyTail F t := by
        rw [h2n3]; ring

/-- Existence of Chee's polynomial root `t ∈ [l̄_1, 1)` for any profile with `F.size > 0`. -/
lemma exists_chee_root {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) (F : FeasibleProfile q n)
    (hpos : 0 < F.size) :
    ∃ t : ℝ, lBar F 1 ≤ t ∧ t < 1 ∧ polyL F t = t ^ (n - 1) := by
  have hM_pos : 0 < MBar F := by unfold MBar; positivity
  have hl1_pos : 0 < lBar F 1 := by
    unfold lBar; have := F.l1_pos; positivity
  have hl1_lt1 : lBar F 1 < 1 := by
    have hr1_pos : 0 < rBar F 1 := by unfold rBar; have := F.r1_pos; positivity
    have hsum := lBar_add_rBar_one hq F
    linarith
  let g : ℝ → ℝ := fun t => polyL F t - t ^ (n - 1)
  have hg_cont : Continuous g := by
    unfold g polyL
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_pow _)).sub (continuous_pow _)
  have hg_l1 : 0 ≤ g (lBar F 1) := by
    dsimp [g]
    unfold polyL
    have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hfirst, Finset.sum_insert (by simp)]
    have h1 : lBar F 1 * (lBar F 1) ^ (n - 1 - 1) = (lBar F 1) ^ (n - 1) := by
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    have hrest : 0 ≤ ∑ x ∈ Finset.Icc 2 (n - 1), lBar F x * (lBar F 1) ^ (n - 1 - x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (lBar_nonneg F x) (pow_nonneg (le_of_lt hl1_pos) _)
    linarith
  have htail_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ polyTail F x := fun x hx =>
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (lBar_nonneg F p.1) (rBar_nonneg F p.2)) (pow_nonneg hx _)
  have hg_ne_gt1 : ∀ x : ℝ, 1 < x → g x ≠ 0 := by
    intro x hx hzero
    have hid := polyL_sub_mul_polyR_sub hq hn F x
    change g x * (polyR F x - x ^ (n - 1)) = _ at hid
    rw [hzero, zero_mul] at hid
    have hpos_rhs : 0 < x ^ (n - 2) * (x ^ (n - 1) * (x - 1) + MBar F) + polyTail F x := by
      have h1 : 0 < x ^ (n - 2) := pow_pos (by linarith) _
      have h2 : 0 < x ^ (n - 1) * (x - 1) + MBar F :=
        add_pos (mul_pos (pow_pos (by linarith) _) (by linarith)) hM_pos
      exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (htail_nn x (by linarith))
    linarith
  have hg_1_lt : g 1 < 0 := by
    let Ssum : ℝ := ∑ i ∈ Finset.Icc 1 (n - 1), lBar F i
    have hS_pos : 0 < Ssum := by
      have hmem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      exact lt_of_lt_of_le hl1_pos
        (Finset.single_le_sum (fun i _ => lBar_nonneg F i) hmem)
    let tBig : ℝ := 1 + Ssum
    have htBig_gt1 : 1 < tBig := by dsimp [tBig]; linarith
    have hg_big : g tBig < 0 := by
      dsimp [g]
      have hle : polyL F tBig ≤ Ssum * tBig ^ (n - 2) := by
        unfold polyL
        dsimp [Ssum]
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
        apply mul_le_mul_of_nonneg_left _ (lBar_nonneg F i)
        exact pow_le_pow_right₀ (le_of_lt htBig_gt1) (by omega)
      have hpow_big : tBig ^ (n - 1) = (1 + Ssum) * tBig ^ (n - 2) := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, pow_succ]; dsimp [tBig]; ring
      have htBig_pow_pos : 0 < tBig ^ (n - 2) := pow_pos (by linarith) _
      nlinarith
    have hg_1_le : g 1 ≤ 0 := by
      by_contra hgt'
      have hgt : 0 < g 1 := lt_of_not_ge hgt'
      have hmem0 : (0 : ℝ) ∈ Set.Icc (g tBig) (g 1) := ⟨le_of_lt hg_big, le_of_lt hgt⟩
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        intermediate_value_Icc' (le_of_lt htBig_gt1) hg_cont.continuousOn hmem0
      rcases eq_or_lt_of_le hc_mem.1 with rfl | hc_gt1
      · linarith
      · exact hg_ne_gt1 c hc_gt1 hc_eq
    have hg_1_ne : g 1 ≠ 0 := by
      intro h0
      have hid := polyL_sub_mul_polyR_sub hq hn F 1
      change g 1 * (polyR F 1 - 1 ^ (n - 1)) = _ at hid
      rw [h0, zero_mul] at hid
      simp only [one_pow, sub_self, mul_zero, zero_add, one_mul] at hid
      have := htail_nn 1 (by norm_num)
      linarith
    exact lt_of_le_of_ne hg_1_le hg_1_ne
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 1) (g (lBar F 1)) := ⟨le_of_lt hg_1_lt, hg_l1⟩
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hl1_lt1) hg_cont.continuousOn hmem0
  have ht_ne1 : t ≠ 1 := by
    intro h1; subst h1; linarith
  exact ⟨t, ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne1, sub_eq_zero.mp ht_eq⟩

/-! ### Overlap-free endpoint + interior tail inequality for Deep-Moderate profiles -/

/-- Overlap-free combined multiplicity `≤ 1` bound in the Deep-Moderate regime (`n ≥ 6`):
whenever both `l̄_1 ≤ (n - 3)/(n - 2)` and `r̄_1 ≤ (n - 3)/(n - 2)` and `F.size > 0`, there exists
`t ∈ (0, 1)` such that `M ≤ t^{n-1}(1 - t)` and, whenever `t ≥ (n - 3)/(n - 2)`,
`M * (1 + (1/2) * min (t - (n - 3)/(n - 2)) ((n - 3) / (4 * (n - 2)^2 * t))) ≤ t^{n-1}(1 - t)`. -/
theorem deep_moderate_overlap_free_bound {q n : ℕ} (hq : 2 ≤ q) (hn : 6 ≤ n)
    (F : FeasibleProfile q n) (hpos : 0 < F.size)
    (hl_mod : lBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ))
    (hr_mod : rBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MBar F ≤ t ^ (n - 1) * (1 - t) ∧
      (((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ t →
        MBar F * (1 + (1 / 2 : ℝ) *
          min (t - ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ))
            (((n - 3 : ℕ) : ℝ) / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 * t))) ≤
          t ^ (n - 1) * (1 - t)) := by
  -- Choose orientation `G ∈ {F, F.symm}` so that `rBar G (n - 1) ≥ MBar G - FintBar G`:
  have h_orient : ∃ G : FeasibleProfile q n,
      MBar G = MBar F ∧ 0 < G.size ∧
      lBar G 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) ∧
      rBar G 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) ∧
      MBar G - FintBar G ≤ rBar G (n - 1) := by
    have hM_decomp : ∀ H : FeasibleProfile q n,
        MBar H - FintBar H = lBar H 1 * rBar H (n - 1) + lBar H (n - 1) * rBar H 1 := by
      intro H
      rw [MBar_eq_sum H]
      unfold FintBar
      have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 2 (n - 1) = insert (n - 1) (Finset.Icc 2 (n - 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp; omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub]; ring
    by_cases hcmp : lBar F (n - 1) ≤ rBar F (n - 1)
    · refine ⟨F, rfl, hpos, hl_mod, hr_mod, ?_⟩
      rw [hM_decomp F]
      have hsum1 := lBar_add_rBar_one hq F
      have hr1_nn := rBar_nonneg F 1
      have hmul : lBar F (n - 1) * rBar F 1 ≤ rBar F (n - 1) * rBar F 1 :=
        mul_le_mul_of_nonneg_right hcmp hr1_nn
      calc
        lBar F 1 * rBar F (n - 1) + lBar F (n - 1) * rBar F 1
          ≤ lBar F 1 * rBar F (n - 1) + rBar F (n - 1) * rBar F 1 := by linarith
        _ = (lBar F 1 + rBar F 1) * rBar F (n - 1) := by ring
        _ = rBar F (n - 1) := by rw [hsum1, one_mul]
    · refine ⟨F.symm, ?_, ?_, ?_, ?_, ?_⟩
      · unfold MBar; rw [F.size_symm]
      · rw [F.size_symm]; exact hpos
      · simpa [lBar, rBar, FeasibleProfile.symm] using hr_mod
      · simpa [lBar, rBar, FeasibleProfile.symm] using hl_mod
      · rw [hM_decomp F.symm]
        have hsum1 := lBar_add_rBar_one hq F.symm
        have hr1_nn := rBar_nonneg F.symm 1
        have hcmp' : lBar F.symm (n - 1) ≤ rBar F.symm (n - 1) := by
          change rBar F (n - 1) ≤ lBar F (n - 1)
          exact le_of_not_ge hcmp
        have hmul : lBar F.symm (n - 1) * rBar F.symm 1 ≤ rBar F.symm (n - 1) * rBar F.symm 1 :=
          mul_le_mul_of_nonneg_right hcmp' hr1_nn
        calc
          lBar F.symm 1 * rBar F.symm (n - 1) + lBar F.symm (n - 1) * rBar F.symm 1
            ≤ lBar F.symm 1 * rBar F.symm (n - 1) + rBar F.symm (n - 1) * rBar F.symm 1 := by linarith
          _ = (lBar F.symm 1 + rBar F.symm 1) * rBar F.symm (n - 1) := by ring
          _ = rBar F.symm (n - 1) := by rw [hsum1, one_mul]
  rcases h_orient with ⟨G, hMG, hGpos, hlG, hrG, hr_end⟩
  rw [← hMG]
  obtain ⟨t, ht_ge_l1, ht_lt1, ht_root⟩ := exists_chee_root hq (by omega) G hGpos
  have hl1_pos : 0 < lBar G 1 := by unfold lBar; have := G.l1_pos; positivity
  have ht_pos : 0 < t := lt_of_lt_of_le hl1_pos ht_ge_l1
  have hid := polyL_sub_mul_polyR_sub hq (by omega) G t
  rw [ht_root, sub_self, zero_mul] at hid
  have hroot_eq : t ^ (n - 2) * MBar G + polyTail G t = t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by
    linarith
  let w : ℕ × ℕ → ℝ := fun p => lBar G p.1 * rBar G p.2 * t ^ ((2 * n - 2) - (p.1 + p.2))
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (mul_nonneg (lBar_nonneg G p.1) (rBar_nonneg G p.2)) (pow_nonneg (le_of_lt ht_pos) _)
  have htail_nn : 0 ≤ polyTail G t := Finset.sum_nonneg fun p _ => hw_nn p
  have hM_le_beta : MBar G ≤ t ^ (n - 1) * (1 - t) := by
    have : t ^ (n - 2) * MBar G ≤ t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by linarith [htail_nn]
    exact le_of_mul_le_mul_left this (pow_pos ht_pos _)
  refine ⟨t, ht_pos, ht_lt1, hM_le_beta, ?_⟩
  intro ht_ge_lam
  set lam : ℝ := ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)
  set kap : ℝ := ((n - 3 : ℕ) : ℝ) / (4 * ((n - 2 : ℕ) : ℝ) ^ 2)
  -- Endpoint subset E = {(i, n - 1) : 2 ≤ i ≤ n - 1}
  let Eset : Finset (ℕ × ℕ) := (Finset.Icc 2 (n - 1)).image (fun i => (i, n - 1))
  have hE_sub : Eset ⊆ tailIndexSet n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin1⟩
    simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hE_sum : ∑ p ∈ Eset, w p = rBar G (n - 1) * t ^ (n - 2) * (t - lBar G 1) := by
    have hinj : Set.InjOn (fun i : ℕ => (i, n - 1)) (Finset.Icc 2 (n - 1)) :=
      fun i1 _ i2 _ h => (Prod.mk.inj h).1
    rw [Finset.sum_image hinj]
    have hpoly : polyL G t = lBar G 1 * t ^ (n - 2) +
        ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) := by
      unfold polyL
      have hfirst : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hfirst, Finset.sum_insert (by simp)]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
    have hsum_i : ∑ i ∈ Finset.Icc 2 (n - 1), w (i, n - 1) =
        rBar G (n - 1) * ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨_, hin1⟩
      dsimp [w]
      have : (2 * n - 2) - (i + (n - 1)) = n - 1 - i := by omega
      rw [this]; ring
    rw [hsum_i]
    have hdiff_L : ∑ i ∈ Finset.Icc 2 (n - 1), lBar G i * t ^ (n - 1 - i) =
        t ^ (n - 2) * (t - lBar G 1) := by
      have hp : t ^ (n - 1) = t ^ (n - 2) * t := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, pow_succ]
      linarith [ht_root]
    rw [hdiff_L]; ring
  -- Interior witness map φ : Icc 2 (n - 2) → tailIndexSet n
  let Iset := Finset.Icc 2 (n - 2)
  let phi : ℕ → ℕ × ℕ := fun i =>
    if rBar G 1 * lBar G i / 2 ≤ lBar G (i + 1) then (i + 1, n - i)
    else if lBar G 1 * rBar G (n - i) / 2 ≤ rBar G (n - i + 1) then (i, n - i + 1)
    else (n - i + 1, i + 1)
  have hphi_maps : ∀ i ∈ Iset, phi i ∈ tailIndexSet n := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    dsimp [phi]
    split_ifs <;>
      (simp only [tailIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega)
  have hl1r1_lb : kap ≤ lBar G 1 * rBar G 1 / 4 := by
    have hsum1 := lBar_add_rBar_one hq G
    have hl_ge : (1 : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ lBar G 1 := by
      have h1 : 1 - lam = (1 : ℝ) / ((n - 2 : ℕ) : ℝ) := by
        dsimp [lam]
        have hne : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
          have : 4 ≤ n - 2 := by omega
          positivity
        rw [one_sub_div hne]
        congr 1
        have : (n - 2 : ℕ) = (n - 3) + 1 := by omega
        push_cast [this]; ring
      linarith
    have hconc : (lBar G 1 - (1 : ℝ) / ((n - 2 : ℕ) : ℝ)) * (lam - lBar G 1) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    have hr_eq : rBar G 1 = 1 - lBar G 1 := by linarith
    have hkap_eq : kap = ((1 : ℝ) / ((n - 2 : ℕ) : ℝ)) * (1 - (1 : ℝ) / ((n - 2 : ℕ) : ℝ)) / 4 := by
      dsimp [kap]
      have hne : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
        have : 4 ≤ n - 2 := by omega
        positivity
      field_simp
      have : (n - 2 : ℕ) = (n - 3) + 1 := by omega
      push_cast [this]; ring
    have hlam_sum : (1 : ℝ) / ((n - 2 : ℕ) : ℝ) + lam = 1 := by
      dsimp [lam]
      have hne : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
        have : 4 ≤ n - 2 := by omega
        positivity
      rw [← add_div, div_eq_one_iff_eq hne]
      have : (n - 2 : ℕ) = (n - 3) + 1 := by omega
      push_cast [this]; ring
    rw [hr_eq, hkap_eq]
    nlinarith
  have hphi_weight : ∀ i ∈ Iset,
      (kap / t) * (lBar G i * rBar G (n - i)) * t ^ (n - 2) ≤ w (phi i) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin2⟩
    have hpow_split : (kap / t) * (lBar G i * rBar G (n - i)) * t ^ (n - 2) =
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3) := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, pow_succ]
      field_simp [ne_of_gt ht_pos]
    rw [hpow_split]
    have hl1_le1 : lBar G 1 ≤ 1 := by have := lBar_add_rBar_one hq G; linarith [rBar_nonneg G 1]
    have hr1_le1 : rBar G 1 ≤ 1 := by have := lBar_add_rBar_one hq G; linarith [lBar_nonneg G 1]
    dsimp [phi]
    split_ifs with hc1 hc2
    · dsimp [w]
      have hexp : (2 * n - 2) - ((i + 1) + (n - i)) = n - 3 := by omega
      rw [hexp]
      have hkap_r1 : kap ≤ rBar G 1 / 2 := by
        refine hl1r1_lb.trans ?_
        have : lBar G 1 * rBar G 1 ≤ 1 * rBar G 1 :=
          mul_le_mul_of_nonneg_right hl1_le1 (rBar_nonneg G 1)
        linarith [rBar_nonneg G 1]
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (rBar G 1 / 2) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hkap_r1
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ = (rBar G 1 * lBar G i / 2) * rBar G (n - i) * t ^ (n - 3) := by ring
        _ ≤ lBar G (i + 1) * rBar G (n - i) * t ^ (n - 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1 (rBar_nonneg G (n - i)))
              (pow_nonneg (le_of_lt ht_pos) _)
    · dsimp [w]
      have hexp : (2 * n - 2) - (i + (n - i + 1)) = n - 3 := by omega
      rw [hexp]
      have hkap_l1 : kap ≤ lBar G 1 / 2 := by
        refine hl1r1_lb.trans ?_
        have : lBar G 1 * rBar G 1 ≤ lBar G 1 * 1 :=
          mul_le_mul_of_nonneg_left hr1_le1 (lBar_nonneg G 1)
        linarith [lBar_nonneg G 1]
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (lBar G 1 / 2) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hkap_l1
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ = lBar G i * (lBar G 1 * rBar G (n - i) / 2) * t ^ (n - 3) := by ring
        _ ≤ lBar G i * rBar G (n - i + 1) * t ^ (n - 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc2 (lBar_nonneg G i))
              (pow_nonneg (le_of_lt ht_pos) _)
    · replace hc1 := lt_of_not_ge hc1
      replace hc2 := lt_of_not_ge hc2
      dsimp [w]
      have hexp : (2 * n - 2) - ((n - i + 1) + (i + 1)) = n - 4 := by omega
      rw [hexp]
      have hstep_i : lBar G i * rBar G 1 ≤ lBar G (i + 1) + rBar G (i + 1) := by
        rw [lBar_add_rBar_step hq G (by omega) (by omega)]
        have hmem : i ∈ Finset.Icc 1 (i + 1 - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsub : i + 1 - i = 1 := by omega
        simpa [hsub] using Finset.single_le_sum
          (fun k _ => mul_nonneg (lBar_nonneg G k) (rBar_nonneg G (i + 1 - k))) hmem
      have hstep_j : lBar G 1 * rBar G (n - i) ≤ lBar G (n - i + 1) + rBar G (n - i + 1) := by
        rw [lBar_add_rBar_step hq G (by omega) (by omega)]
        have hmem : 1 ∈ Finset.Icc 1 (n - i + 1 - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
        have hsub : n - i + 1 - 1 = n - i := by omega
        simpa [hsub] using Finset.single_le_sum
          (fun k _ => mul_nonneg (lBar_nonneg G k) (rBar_nonneg G (n - i + 1 - k))) hmem
      have hr_lb : rBar G 1 * lBar G i / 2 ≤ rBar G (i + 1) := by linarith
      have hl_lb : lBar G 1 * rBar G (n - i) / 2 ≤ lBar G (n - i + 1) := by linarith
      have hpow_ge : t ^ (n - 3) ≤ t ^ (n - 4) :=
        pow_le_pow_of_le_one (le_of_lt ht_pos) (le_of_lt ht_lt1) (by omega)
      have hprod_lb : (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i)) ≤
          lBar G (n - i + 1) * rBar G (i + 1) := by
        calc
          (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i))
            = (lBar G 1 * rBar G (n - i) / 2) * (rBar G 1 * lBar G i / 2) := by ring
          _ ≤ lBar G (n - i + 1) * rBar G (i + 1) :=
              mul_le_mul hl_lb hr_lb
                (div_nonneg (mul_nonneg (rBar_nonneg G 1) (lBar_nonneg G i)) (by norm_num))
                (lBar_nonneg G (n - i + 1))
      calc
        kap * (lBar G i * rBar G (n - i)) * t ^ (n - 3)
          ≤ (lBar G 1 * rBar G 1 / 4) * (lBar G i * rBar G (n - i)) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hl1r1_lb
                  (mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))))
                (pow_nonneg (le_of_lt ht_pos) _)
        _ ≤ lBar G (n - i + 1) * rBar G (i + 1) * t ^ (n - 3) :=
              mul_le_mul_of_nonneg_right hprod_lb (pow_nonneg (le_of_lt ht_pos) _)
        _ ≤ lBar G (n - i + 1) * rBar G (i + 1) * t ^ (n - 4) :=
              mul_le_mul_of_nonneg_left hpow_ge
                (mul_nonneg (lBar_nonneg G (n - i + 1)) (rBar_nonneg G (i + 1)))
  -- Combined multiplicity ≤ 1 under weights (1/2, 1/2):
  have hmult_bound : (1 / 2 : ℝ) * (∑ p ∈ Eset, w p) + (1 / 2 : ℝ) * (∑ i ∈ Iset, w (phi i)) ≤
      polyTail G t := by
    have hE_rewrite : ∑ p ∈ Eset, w p =
        ∑ p ∈ tailIndexSet n, (if p ∈ Eset then (1 : ℝ) else 0) * w p := by
      have hfilt : Eset = (tailIndexSet n).filter (fun p => p ∈ Eset) := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hE_sub h, h⟩, fun h => h.2⟩
      conv_lhs => rw [hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hI_rewrite : ∑ i ∈ Iset, w (phi i) =
        ∑ p ∈ tailIndexSet n, ((Iset.filter (fun i => phi i = p)).card : ℝ) * w p := by
      rw [← Finset.sum_fiberwise_of_maps_to hphi_maps]
      apply Finset.sum_congr rfl
      intro p _
      calc
        ∑ i ∈ Iset.filter (fun i => phi i = p), w (phi i)
          = ∑ _i ∈ Iset.filter (fun i => phi i = p), w p :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((Iset.filter (fun i => phi i = p)).card : ℝ) * w p := by
              rw [Finset.sum_const, nsmul_eq_mul]
    unfold polyTail
    change (1 / 2 : ℝ) * (∑ p ∈ Eset, w p) + (1 / 2 : ℝ) * (∑ i ∈ Iset, w (phi i)) ≤
      ∑ p ∈ tailIndexSet n, w p
    rw [hE_rewrite, hI_rewrite, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    suffices hcoef : (1 / 2 : ℝ) * (if p ∈ Eset then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * ((Iset.filter (fun i => phi i = p)).card : ℝ) ≤ 1 by
      calc
        (1 / 2 : ℝ) * ((if p ∈ Eset then (1 : ℝ) else 0) * w p) +
            (1 / 2 : ℝ) * (((Iset.filter (fun i => phi i = p)).card : ℝ) * w p)
          = ((1 / 2 : ℝ) * (if p ∈ Eset then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * ((Iset.filter (fun i => phi i = p)).card : ℝ)) * w p := by ring
        _ ≤ 1 * w p := mul_le_mul_of_nonneg_right hcoef (hw_nn p)
        _ = w p := one_mul _
    by_cases hpE : p ∈ Eset
    · simp only [hpE, ↓reduceIte]
      rcases Finset.mem_image.mp hpE with ⟨u0, _, rfl⟩
      have hcard1 : (Iset.filter (fun i => phi i = (u0, n - 1))).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i1 hi1 i2 hi2
        rcases Finset.mem_filter.mp hi1 with ⟨hi1_I, hphi1⟩
        rcases Finset.mem_filter.mp hi2 with ⟨hi2_I, hphi2⟩
        rcases Finset.mem_Icc.mp hi1_I with ⟨_, _⟩
        rcases Finset.mem_Icc.mp hi2_I with ⟨_, _⟩
        dsimp [phi] at hphi1 hphi2
        split_ifs at hphi1 <;> split_ifs at hphi2 <;>
          (rcases Prod.mk.inj hphi1 with ⟨_, _⟩; rcases Prod.mk.inj hphi2 with ⟨_, _⟩; omega)
      have hcardR : ((Iset.filter (fun i => phi i = (u0, n - 1))).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard1
      linarith
    · simp only [hpE, ↓reduceIte]
      have hcard2 : (Iset.filter (fun i => phi i = p)).card ≤ 2 := by
        by_cases hdeg : p.1 + p.2 = n + 1
        · have hsub : Iset.filter (fun i => phi i = p) ⊆ {p.1 - 1, p.1} := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_I, hphi_eq⟩
            rcases Finset.mem_Icc.mp hi_I with ⟨_, _⟩
            rw [Finset.mem_insert, Finset.mem_singleton]
            dsimp [phi] at hphi_eq
            split_ifs at hphi_eq
            · left; have := (Prod.mk.inj hphi_eq).1; omega
            · right; have := (Prod.mk.inj hphi_eq).1; omega
            · exfalso
              have h1 := (Prod.mk.inj hphi_eq).1
              have h2 := (Prod.mk.inj hphi_eq).2
              omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        · have hsub : Iset.filter (fun i => phi i = p) ⊆ {p.2 - 1} := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_I, hphi_eq⟩
            rcases Finset.mem_Icc.mp hi_I with ⟨_, _⟩
            rw [Finset.mem_singleton]
            dsimp [phi] at hphi_eq
            split_ifs at hphi_eq
            · exfalso
              have h1 := (Prod.mk.inj hphi_eq).1
              have h2 := (Prod.mk.inj hphi_eq).2
              omega
            · exfalso
              have h1 := (Prod.mk.inj hphi_eq).1
              have h2 := (Prod.mk.inj hphi_eq).2
              omega
            · have := (Prod.mk.inj hphi_eq).2; omega
          exact (Finset.card_le_card hsub).trans (by simp)
      have hcardR : ((Iset.filter (fun i => phi i = p)).card : ℝ) ≤ 2 := by
        exact_mod_cast hcard2
      linarith
  -- Assemble the tail lower bound:
  have hI_sum_lb : (kap / t) * FintBar G * t ^ (n - 2) ≤ ∑ i ∈ Iset, w (phi i) := by
    unfold FintBar
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hphi_weight
  have ht_sub_l1 : t - lam ≤ t - lBar G 1 := by linarith
  have hMF_nn : 0 ≤ MBar G - FintBar G := by
    rw [MBar_eq_sum G]
    unfold FintBar
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, _⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ _; exact mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))
  have hF_nn : 0 ≤ FintBar G :=
    Finset.sum_nonneg fun i _ => mul_nonneg (lBar_nonneg G i) (rBar_nonneg G (n - i))
  have hE_lb : (MBar G - FintBar G) * (t - lam) * t ^ (n - 2) ≤ ∑ p ∈ Eset, w p := by
    rw [hE_sum]
    have h1 : (MBar G - FintBar G) * (t - lam) ≤ rBar G (n - 1) * (t - lBar G 1) :=
      mul_le_mul hr_end ht_sub_l1 (by linarith) (rBar_nonneg G (n - 1))
    calc
      (MBar G - FintBar G) * (t - lam) * t ^ (n - 2)
        ≤ (rBar G (n - 1) * (t - lBar G 1)) * t ^ (n - 2) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt ht_pos) _)
      _ = rBar G (n - 1) * t ^ (n - 2) * (t - lBar G 1) := by ring
  set gMin : ℝ := min (t - lam) (kap / t)
  have hg1 : gMin ≤ t - lam := min_le_left _ _
  have hg2 : gMin ≤ kap / t := min_le_right _ _
  have hcomb_tail : (1 / 2 : ℝ) * gMin * MBar G * t ^ (n - 2) ≤ polyTail G t := by
    have h1 : gMin * (MBar G - FintBar G) ≤ (MBar G - FintBar G) * (t - lam) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg1 hMF_nn
    have h2 : gMin * FintBar G ≤ (kap / t) * FintBar G :=
      mul_le_mul_of_nonneg_right hg2 hF_nn
    have h3 : ((1 / 2 : ℝ) * gMin * MBar G) * t ^ (n - 2) ≤
        (1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam) * t ^ (n - 2)) +
          (1 / 2 : ℝ) * ((kap / t) * FintBar G * t ^ (n - 2)) := by
      have hp_nn : 0 ≤ t ^ (n - 2) := pow_nonneg (le_of_lt ht_pos) _
      have hlin : (1 / 2 : ℝ) * gMin * MBar G ≤
          (1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam)) +
            (1 / 2 : ℝ) * ((kap / t) * FintBar G) := by linarith
      calc
        ((1 / 2 : ℝ) * gMin * MBar G) * t ^ (n - 2)
          ≤ ((1 / 2 : ℝ) * ((MBar G - FintBar G) * (t - lam)) +
              (1 / 2 : ℝ) * ((kap / t) * FintBar G)) * t ^ (n - 2) :=
              mul_le_mul_of_nonneg_right hlin hp_nn
        _ = _ := by ring
    exact h3.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hE_lb (by norm_num))
      (mul_le_mul_of_nonneg_left hI_sum_lb (by norm_num))).trans hmult_bound)
  have hmul_pow : t ^ (n - 2) * (MBar G * (1 + (1 / 2 : ℝ) * gMin)) ≤
      t ^ (n - 2) * (t ^ (n - 1) * (1 - t)) := by
    linarith [hroot_eq, hcomb_tail]
  have hfinal := le_of_mul_le_mul_left hmul_pow (pow_pos ht_pos _)
  have hkap_div : kap / t = ((n - 3 : ℕ) : ℝ) / (4 * ((n - 2 : ℕ) : ℝ) ^ 2 * t) := by
    dsimp [kap]; rw [div_div]
  simpa [gMin, lam, hkap_div] using hfinal


/-! ### Derivative-free telescoping inequalities and concave quadratic envelope -/

private lemma telescoping_sub_pow (m : ℕ) (w : ℝ) :
    1 - (1 - w) ^ m * (1 + (m : ℝ) * w) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    push_cast
    ring

private lemma telescoping_add_pow (m : ℕ) (w : ℝ) :
    1 - (1 + w) ^ m * (1 - (m : ℝ) * w) =
      ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    push_cast
    ring

private lemma one_sub_pow_ge_one_sub_mul (k : ℕ) {w : ℝ} (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    1 - (k : ℝ) * w ≤ (1 - w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * w) * (1 - w) ≤ (1 - w) ^ k * (1 - w) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * w ≤ (1 - (k : ℝ) * w) * (1 - w) := by
      push_cast
      have : 0 ≤ (k : ℝ) * w ^ 2 := by positivity
      linarith
    exact h2.trans h1

private lemma one_sub_mul_mul_one_add_pow_le_one (k : ℕ) {v : ℝ} (hv0 : 0 ≤ v)
    (hkv : (k : ℝ) * v ≤ 1) :
    (1 - (k : ℝ) * v) * (1 + v) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkv' : (k : ℝ) * v ≤ 1 := by
      have : (k : ℝ) * v ≤ ((k + 1 : ℕ) : ℝ) * v := by
        push_cast; linarith
      exact this.trans hkv
    rw [pow_succ]
    have hstep : (1 - ((k + 1 : ℕ) : ℝ) * v) * ((1 + v) ^ k * (1 + v)) =
        ((1 - ((k + 1 : ℕ) : ℝ) * v) * (1 + v)) * (1 + v) ^ k := by ring
    rw [hstep]
    have h1 : (1 - ((k + 1 : ℕ) : ℝ) * v) * (1 + v) ≤ 1 - (k : ℝ) * v := by
      push_cast
      have : 0 ≤ ((k : ℝ) + 1) * v ^ 2 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (ih hkv')

private lemma sum_range_succ_cast (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_mul_succ_cast (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Continuous Blackburn peak value `((n - 1)/n)^{n - 1} * (1/n)`. -/
noncomputable def betaPeak (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) / (n : ℝ)) ^ (n - 1) * (1 / (n : ℝ))

private lemma betaPeak_pos {n : ℕ} (hn : 2 ≤ n) : 0 < betaPeak n := by
  unfold betaPeak
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  positivity

private lemma beta_eq_left {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let c := ((n : ℝ) - 1) / (n : ℝ)
    let w := (c - t) / c
    t ^ (n - 1) * (1 - t) =
      betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w)) := by
  intro c w
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_ne : c ≠ 0 := div_ne_zero hn1_ne hn_ne
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : t = c * (1 - w) := by
    dsimp [w]; field_simp [hc_ne]; ring
  have h1t : 1 - t = (1 / (n : ℝ)) * (1 + ((n - 1 : ℕ) : ℝ) * w) := by
    rw [hcast]; dsimp [w, c]; field_simp [hn_ne, hn1_ne]; ring
  have hboth : t ^ (n - 1) * (1 - t) =
      (c * (1 - w)) ^ (n - 1) * ((1 / (n : ℝ)) * (1 + ((n - 1 : ℕ) : ℝ) * w)) := by
    rw [h1t]; congr 1; rw [ht]
  rw [hboth, mul_pow]
  unfold betaPeak
  dsimp [c]
  ring

private lemma beta_eq_right {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    let c := ((n : ℝ) - 1) / (n : ℝ)
    let w := (t - c) / c
    t ^ (n - 1) * (1 - t) =
      betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w)) := by
  intro c w
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc_ne : c ≠ 0 := div_ne_zero hn1_ne hn_ne
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht : t = c * (1 + w) := by
    dsimp [w]; field_simp [hc_ne]; ring
  have h1t : 1 - t = (1 / (n : ℝ)) * (1 - ((n - 1 : ℕ) : ℝ) * w) := by
    rw [hcast]; dsimp [w, c]; field_simp [hn_ne, hn1_ne]; ring
  have hboth : t ^ (n - 1) * (1 - t) =
      (c * (1 + w)) ^ (n - 1) * ((1 / (n : ℝ)) * (1 - ((n - 1 : ℕ) : ℝ) * w)) := by
    rw [h1t]; congr 1; rw [ht]
  rw [hboth, mul_pow]
  unfold betaPeak
  dsimp [c]
  ring

private lemma beta_le_betaPeak {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    t ^ (n - 1) * (1 - t) ≤ betaPeak n := by
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hc_pos : 0 < c := by
    dsimp [c]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hbp_pos : 0 < betaPeak n := betaPeak_pos hn
  by_cases htc : t ≤ c
  · rw [beta_eq_left hn t]
    set w : ℝ := (c - t) / c
    have hw1 : w ≤ 1 := by
      dsimp [w]; rw [div_le_one hc_pos]; linarith
    have htel := telescoping_sub_pow (n - 1) w
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg w)) (pow_nonneg (by linarith) _)
    have hfac : (1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w) ≤ 1 := by linarith
    calc
      betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w))
        ≤ betaPeak n * 1 := mul_le_mul_of_nonneg_left hfac (le_of_lt hbp_pos)
      _ = betaPeak n := mul_one _
  · have hct : c ≤ t := le_of_not_ge htc
    rw [beta_eq_right hn t]
    set w : ℝ := (t - c) / c
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have htel := telescoping_add_pow (n - 1) w
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    have hfac : (1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w) ≤ 1 := by linarith
    calc
      betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w))
        ≤ betaPeak n * 1 := mul_le_mul_of_nonneg_left hfac (le_of_lt hbp_pos)
      _ = betaPeak n := mul_one _

noncomputable def deepModA (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 * (3 * (n : ℝ) - 7) / (6 * ((n : ℝ) - 1) ^ 2)

noncomputable def deepModD0 (n : ℕ) : ℝ :=
  2 / ((n : ℝ) * ((n : ℝ) - 2))

/-- Explicit rational ceiling `R_n < 1` bounding `MBar F / betaPeak n` across all Deep-Moderate roots. -/
noncomputable def deepModCeiling (n : ℕ) : ℝ :=
  if n ≤ 8 then
    (4 * ((n : ℝ) - 2) ^ 2 * (2 * (n : ℝ) - 1)) /
      (8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16)
  else
    (((n : ℝ) - 2) * (24 * (n : ℝ) ^ 4 - 56 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 3)) /
      (8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * (3 * (n : ℝ) - 7))

private lemma beta_right_quad_bound {n : ℕ} (hn : 6 ≤ n) {t : ℝ}
    (hct : ((n : ℝ) - 1) / (n : ℝ) ≤ t) :
    t ^ (n - 1) * (1 - t) ≤
      (1 - (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) * betaPeak n := by
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  rw [beta_eq_right (by omega) t]
  set w : ℝ := (t - c) / c
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
  have htel := telescoping_add_pow (n - 1) w
  have hsum_lb : ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 ≤
      ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
    have h1 : ∀ k ∈ Finset.range (n - 1),
        ((k + 1 : ℕ) : ℝ) * w ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k := by
      intro k _
      have hpow : (1 : ℝ) ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
      calc
        ((k + 1 : ℕ) : ℝ) * w ^ 2 = ((k + 1 : ℕ) : ℝ) * w ^ 2 * 1 := (mul_one _).symm
        _ ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [← Finset.sum_mul, sum_range_succ_cast (n - 1)]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have heq : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * w ^ 2 =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 := by ring
    rw [heq]
  have hw_sq : ((n : ℝ) * ((n : ℝ) - 1) / 2) * w ^ 2 =
      (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by
    dsimp [w, c]
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn_ne, hn1_ne]
  have hfac : (1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w) ≤
      1 - (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - c) ^ 2 := by
    linarith
  calc
    betaPeak n * ((1 + w) ^ (n - 1) * (1 - ((n - 1 : ℕ) : ℝ) * w))
      ≤ betaPeak n * (1 - (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - c) ^ 2) :=
        mul_le_mul_of_nonneg_left hfac (le_of_lt (betaPeak_pos (by omega)))
    _ = (1 - (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - c) ^ 2) * betaPeak n := mul_comm _ _

private lemma beta_quad_envelope {n : ℕ} (hn : 6 ≤ n) {t : ℝ}
    (hlam : ((n : ℝ) - 3) / ((n : ℝ) - 2) ≤ t) :
    t ^ (n - 1) * (1 - t) ≤
      (1 - deepModA n * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) * betaPeak n := by
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbp_pos : 0 < betaPeak n := betaPeak_pos (by omega)
  by_cases htc : t ≤ c
  · rw [beta_eq_left (by omega) t]
    set w : ℝ := (c - t) / c
    have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have hw_ub : w ≤ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      dsimp [w, c]
      have h1 : ((n : ℝ) - 1) / (n : ℝ) - t ≤
          ((n : ℝ) - 1) / (n : ℝ) - ((n : ℝ) - 3) / ((n : ℝ) - 2) := by linarith
      have h2 : (((n : ℝ) - 1) / (n : ℝ) - ((n : ℝ) - 3) / ((n : ℝ) - 2)) /
          (((n : ℝ) - 1) / (n : ℝ)) = 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        field_simp [show (n : ℝ) ≠ 0 by linarith,
          show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
        ring
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hc_pos)
    have hw1 : w ≤ 1 := by
      refine hw_ub.trans ?_
      rw [div_le_one (by nlinarith)]
      nlinarith
    have htel := telescoping_sub_pow (n - 1) w
    have hsum_lb : w ^ 2 * (∑ k ∈ Finset.range (n - 1), (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w)) ≤
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hbern := one_sub_pow_ge_one_sub_mul k hw0 hw1
      calc
        w ^ 2 * (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w)
          = ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - (k : ℝ) * w) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k :=
            mul_le_mul_of_nonneg_left hbern (by positivity)
    have hsum_eval : ∑ k ∈ Finset.range (n - 1), (((k + 1 : ℕ) : ℝ) - (k : ℝ) * ((k + 1 : ℕ) : ℝ) * w) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (1 - 2 * ((n : ℝ) - 2) / 3 * w) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_succ_cast (n - 1),
        sum_range_mul_succ_cast (n - 1)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; ring
    have halpha : (3 * (n : ℝ) - 7) / (3 * ((n : ℝ) - 1)) ≤ 1 - 2 * ((n : ℝ) - 2) / 3 * w := by
      have hmul : 2 * ((n : ℝ) - 2) / 3 * w ≤
          (2 * ((n : ℝ) - 2) / 3) * (2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) :=
        mul_le_mul_of_nonneg_left hw_ub (by linarith)
      have hsimp : 1 - (2 * ((n : ℝ) - 2) / 3) * (2 / (((n : ℝ) - 1) * ((n : ℝ) - 2))) =
          (3 * (n : ℝ) - 7) / (3 * ((n : ℝ) - 1)) := by
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
        ring
      linarith
    have hA_eq : w ^ 2 * (((n : ℝ) * ((n : ℝ) - 1) / 2) * ((3 * (n : ℝ) - 7) / (3 * ((n : ℝ) - 1)))) =
        deepModA n * (t - c) ^ 2 := by
      unfold deepModA
      dsimp [w, c]
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      ring
    have hA_lb : deepModA n * (t - c) ^ 2 ≤
        ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k := by
      rw [← hA_eq]
      refine le_trans ?_ hsum_lb
      rw [hsum_eval]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left halpha (by nlinarith)) (sq_nonneg w)
    have hfac : (1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w) ≤ 1 - deepModA n * (t - c) ^ 2 := by
      linarith
    calc
      betaPeak n * ((1 - w) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * w))
        ≤ betaPeak n * (1 - deepModA n * (t - c) ^ 2) :=
          mul_le_mul_of_nonneg_left hfac (le_of_lt hbp_pos)
      _ = (1 - deepModA n * (t - c) ^ 2) * betaPeak n := mul_comm _ _
  · have hct : c ≤ t := le_of_not_ge htc
    refine (beta_right_quad_bound hn hct).trans ?_
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hbp_pos)
    have hA_le : deepModA n ≤ (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) := by
      unfold deepModA
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    have := mul_le_mul_of_nonneg_right hA_le (sq_nonneg (t - c))
    linarith

private lemma beta_le_at_lam {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lam : t ≤ ((n : ℝ) - 3) / ((n : ℝ) - 2)) :
    t ^ (n - 1) * (1 - t) ≤ (1 - deepModA n * (deepModD0 n) ^ 2) * betaPeak n := by
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  set lam : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 2)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam_lt_c : lam < c := by
    dsimp [lam, c]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  suffices hmono : t ^ (n - 1) * (1 - t) ≤ lam ^ (n - 1) * (1 - lam) by
    refine hmono.trans ?_
    have henv := beta_quad_envelope hn (le_refl lam)
    have hd0_sq : (lam - c) ^ 2 = (deepModD0 n) ^ 2 := by
      have : c - lam = deepModD0 n := by
        unfold deepModD0; dsimp [lam, c]
        field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
        ring
      rw [← this]; ring
    simpa [c, hd0_sq] using henv
  rw [beta_eq_left (by omega) t, beta_eq_left (by omega) lam]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (betaPeak_pos (by omega)))
  set w : ℝ := (c - t) / c
  set w0 : ℝ := (c - lam) / c
  have hw0_nn : 0 ≤ w0 := div_nonneg (by linarith) (le_of_lt hc_pos)
  have hw0_lt1 : w0 < 1 := by
    dsimp [w0]; rw [div_lt_one hc_pos]; linarith
  have hw0_le_w : w0 ≤ w := div_le_div_of_nonneg_right (by linarith) (le_of_lt hc_pos)
  have hw_le1 : w ≤ 1 := by
    dsimp [w]; rw [div_le_one hc_pos]; linarith
  set z : ℝ := (w - w0) / (1 - w0)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z ≤ 1 := by
    dsimp [z]; rw [div_le_one (by linarith)]; linarith
  have h1w : 1 - w = (1 - w0) * (1 - z) := by
    dsimp [z]; field_simp [show 1 - w0 ≠ 0 by linarith]; ring
  have hw_eq : w = w0 + z * (1 - w0) := by linarith
  set m : ℕ := n - 1
  have hlin_le : 1 + (m : ℝ) * w ≤ (1 + (m : ℝ) * w0) * (1 + (m : ℝ) * z) := by
    rw [hw_eq]
    have : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * w0 * z := by positivity
    linarith
  have hz_tel : (1 - z) ^ m * (1 + (m : ℝ) * z) ≤ 1 := by
    have htel := telescoping_sub_pow m z
    have hnn : 0 ≤ ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * z ^ 2 * (1 - z) ^ k :=
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg (by linarith) _)
    linarith
  calc
    (1 - w) ^ m * (1 + (m : ℝ) * w)
      = (1 - w0) ^ m * (1 - z) ^ m * (1 + (m : ℝ) * w) := by rw [h1w, mul_pow]
    _ ≤ (1 - w0) ^ m * (1 - z) ^ m * ((1 + (m : ℝ) * w0) * (1 + (m : ℝ) * z)) :=
        mul_le_mul_of_nonneg_left hlin_le
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = ((1 - w0) ^ m * (1 + (m : ℝ) * w0)) * ((1 - z) ^ m * (1 + (m : ℝ) * z)) := by ring
    _ ≤ ((1 - w0) ^ m * (1 + (m : ℝ) * w0)) * 1 :=
        mul_le_mul_of_nonneg_left hz_tel
          (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
    _ = (1 - w0) ^ m * (1 + (m : ℝ) * w0) := mul_one _

/-! ### Algebraic properties of the Deep-Moderate rational ceiling `deepModCeiling n` -/

private lemma R1_le_deepModCeiling {n : ℕ} (hn : 6 ≤ n) :
    let kap := ((n : ℝ) - 3) / (4 * ((n : ℝ) - 2) ^ 2)
    let kapp := (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * kap
    1 / (1 + kapp / 2) ≤ deepModCeiling n := by
  intro kap kapp
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1_eq : 1 / (1 + kapp / 2) =
      (4 * ((n : ℝ) - 2) ^ 2 * (2 * (n : ℝ) - 1)) /
        (8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16) := by
    have h1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h1k : 1 + kapp / 2 =
        (8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16) /
          (4 * ((n : ℝ) - 2) ^ 2 * (2 * (n : ℝ) - 1)) := by
      dsimp [kapp, kap]
      field_simp
      ring
    rw [h1k, one_div_div]
  rw [hr1_eq]
  unfold deepModCeiling
  split_ifs with hle8
  · exact le_rfl
  · have hn9 : 9 ≤ n := by omega
    set u : ℝ := (n : ℝ) - 9
    have hu : 0 ≤ u := by
      dsimp [u]
      have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
      linarith
    have hnr : (n : ℝ) = 9 + u := by dsimp [u]; ring
    have hd1 : 0 < 8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16 := by
      rw [hnr]
      have : 8 * (9 + u) ^ 3 - 35 * (9 + u) ^ 2 + 45 * (9 + u) - 16 =
          (3386 : ℝ) + u * ((1359 : ℝ) + u * ((181 : ℝ) + u * (8 : ℝ))) := by ring
      rw [this]; positivity
    have hd2 : 0 < 8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * (3 * (n : ℝ) - 7) := by
      rw [hnr]
      have : 8 * (9 + u) ^ 2 * ((9 + u) - 1) ^ 2 * (3 * (9 + u) - 7) =
          8 * (9 + u) ^ 2 * (8 + u) ^ 2 * (20 + 3 * u) := by ring
      rw [this]; positivity
    rw [div_le_div_iff₀ hd1 hd2]
    suffices hdiff : 0 ≤ (((n : ℝ) - 2) * (24 * (n : ℝ) ^ 4 - 56 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 3)) *
        (8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16) -
        (4 * ((n : ℝ) - 2) ^ 2 * (2 * (n : ℝ) - 1)) *
        (8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * (3 * (n : ℝ) - 7)) by
      linarith
    have hid : (((n : ℝ) - 2) * (24 * (n : ℝ) ^ 4 - 56 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 3)) *
        (8 * (n : ℝ) ^ 3 - 35 * (n : ℝ) ^ 2 + 45 * (n : ℝ) - 16) -
        (4 * ((n : ℝ) - 2) ^ 2 * (2 * (n : ℝ) - 1)) *
        (8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * (3 * (n : ℝ) - 7)) =
        (5457984 : ℝ) + u * ((9978384 : ℝ) + u * ((5772970 : ℝ) + u * ((1639137 : ℝ) + u * ((260646 : ℝ) + u * ((23783 : ℝ) + u * ((1168 : ℝ) + u * ((24 : ℝ)))))))) := by
      rw [hnr]; ring
    rw [hid]; positivity

private lemma disc_deepModCeiling_nonneg {n : ℕ} (hn : 6 ≤ n) :
    0 ≤ 4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2) -
      (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n) ^ 2 := by
  by_cases hle8 : n ≤ 8
  · interval_cases n <;>
      (dsimp [deepModA, deepModCeiling, deepModD0]; norm_num)
  · have hn9 : 9 ≤ n := by omega
    set nr : ℝ := (n : ℝ)
    set u : ℝ := nr - 9
    have hu : 0 ≤ u := by
      dsimp [u, nr]
      have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
      linarith
    have hnr : nr = 9 + u := by dsimp [u]; ring
    have hR_def : deepModCeiling n =
        ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) /
          (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) := by
      unfold deepModCeiling; simp [hle8, nr]
    set Rnum : ℝ := (nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)
    set Rden : ℝ := 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)
    set Anum : ℝ := nr ^ 3 * (3 * nr - 7)
    set D : ℝ := 6 * (nr - 2) * Rden
    have hRden_pos : 0 < Rden := by
      dsimp [Rden]; rw [hnr]
      have : 8 * (9 + u) ^ 2 * ((9 + u) - 1) ^ 2 * (3 * (9 + u) - 7) =
          8 * (9 + u) ^ 2 * (8 + u) ^ 2 * (20 + 3 * u) := by ring
      rw [this]; positivity
    have hD_pos : 0 < D := by
      dsimp [D]
      have : 6 * (nr - 2) = 42 + 6 * u := by rw [hnr]; ring
      rw [this]; exact mul_pos (by positivity) hRden_pos
    have hR : deepModCeiling n * Rden = Rnum := by
      rw [hR_def]; exact div_mul_cancel₀ Rnum (ne_of_gt hRden_pos)
    have hA : deepModA n * (6 * (nr - 1) ^ 2) = Anum := by
      unfold deepModA
      change (Anum / (6 * (nr - 1) ^ 2)) * (6 * (nr - 1) ^ 2) = Anum
      apply div_mul_cancel₀
      have : 6 * (nr - 1) ^ 2 = 6 * (8 + u) ^ 2 := by rw [hnr]; ring
      rw [this]; positivity
    have hd0 : deepModD0 n * (nr * (nr - 2)) = 2 := by
      unfold deepModD0
      change (2 / (nr * (nr - 2))) * (nr * (nr - 2)) = 2
      apply div_mul_cancel₀
      have : nr * (nr - 2) = (9 + u) * (7 + u) := by rw [hnr]; ring
      rw [this]; positivity
    suffices hD2 : 0 ≤ D ^ 2 * (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2) -
        (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n) ^ 2) by
      exact nonneg_of_mul_nonneg_right hD2 (pow_pos hD_pos 2)
    have ht1 : D * (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n) =
        3 * (nr - 2) * Rnum - 32 * nr * (3 * nr - 7) * Anum := by
      calc
        D * (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n)
          = 3 * (nr - 2) * (deepModCeiling n * Rden) -
              16 * nr * (3 * nr - 7) * (deepModA n * (6 * (nr - 1) ^ 2)) *
                (deepModD0 n * (nr * (nr - 2))) := by
              dsimp [D, Rden]; ring
        _ = 3 * (nr - 2) * Rnum - 32 * nr * (3 * nr - 7) * Anum := by
              rw [hR, hA, hd0]; ring
    have ht2 : D ^ 2 * (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2)) =
        4 * (8 * nr ^ 2 * (nr - 2) * (3 * nr - 7) * Anum) * (6 * (nr - 2) * (Rnum - Rden)) +
          1024 * nr ^ 2 * (3 * nr - 7) ^ 2 * Anum ^ 2 := by
      calc
        D ^ 2 * (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2))
          = 4 * (8 * nr ^ 2 * (nr - 2) * (3 * nr - 7) * (deepModA n * (6 * (nr - 1) ^ 2))) *
              (6 * (nr - 2) * ((deepModCeiling n * Rden) - Rden)) +
            256 * nr ^ 2 * (3 * nr - 7) ^ 2 * (deepModA n * (6 * (nr - 1) ^ 2)) ^ 2 *
              (deepModD0 n * (nr * (nr - 2))) ^ 2 := by
              dsimp [D, Rden]; ring
        _ = 4 * (8 * nr ^ 2 * (nr - 2) * (3 * nr - 7) * Anum) * (6 * (nr - 2) * (Rnum - Rden)) +
              1024 * nr ^ 2 * (3 * nr - 7) ^ 2 * Anum ^ 2 := by
              rw [hR, hA, hd0]; ring
    have hcomb : D ^ 2 * (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2) -
        (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n) ^ 2) =
        D ^ 2 * (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2)) -
          (D * (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n)) ^ 2 := by ring
    rw [hcomb, ht2, ht1]
    have hid : 4 * (8 * nr ^ 2 * (nr - 2) * (3 * nr - 7) * Anum) * (6 * (nr - 2) * (Rnum - Rden)) +
        1024 * nr ^ 2 * (3 * nr - 7) ^ 2 * Anum ^ 2 -
        (3 * (nr - 2) * Rnum - 32 * nr * (3 * nr - 7) * Anum) ^ 2 =
        (8438366813184 : ℝ) + u * ((10797320507904 : ℝ) + u * ((6204678537600 : ℝ) + u * ((2108671624080 : ℝ) + u * ((469349309151 : ℝ) + u * ((71491447188 : ℝ) + u * ((7547052618 : ℝ) + u * ((545221908 : ℝ) + u * ((25797087 : ℝ) + u * ((721872 : ℝ) + u * ((9072 : ℝ))))))))))) := by
      dsimp [Rnum, Rden, Anum]; rw [hnr]; ring
    rw [hid]; positivity

private lemma quad_secant_le_deepModCeiling {n : ℕ} (hn : 6 ≤ n) (t : ℝ) :
    1 - deepModA n * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤
      deepModCeiling n * (1 + (t - ((n : ℝ) - 3) / ((n : ℝ) - 2)) / 2) := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hA_pos : 0 < deepModA n := by
    unfold deepModA
    exact div_pos (mul_pos (pow_pos hnpos 3) (by linarith)) (pow_pos (by linarith) 2 |> mul_pos (by norm_num))
  set y : ℝ := t - ((n : ℝ) - 3) / ((n : ℝ) - 2)
  have htc : t - ((n : ℝ) - 1) / (n : ℝ) = y - deepModD0 n := by
    dsimp [y]; unfold deepModD0
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [htc]
  suffices hsq : 0 ≤ 4 * deepModA n *
      (deepModCeiling n * (1 + y / 2) - (1 - deepModA n * (y - deepModD0 n) ^ 2)) by
    have := nonneg_of_mul_nonneg_right hsq (by linarith : 0 < 4 * deepModA n)
    linarith
  have hid : 4 * deepModA n *
      (deepModCeiling n * (1 + y / 2) - (1 - deepModA n * (y - deepModD0 n) ^ 2)) =
      (2 * deepModA n * y + (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n)) ^ 2 +
        (4 * deepModA n * (deepModCeiling n - 1 + deepModA n * (deepModD0 n) ^ 2) -
          (deepModCeiling n / 2 - 2 * deepModA n * deepModD0 n) ^ 2) := by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (disc_deepModCeiling_nonneg hn)

private lemma right_tail_le_deepModCeiling {n : ℕ} (hn : 6 ≤ n) :
    1 - (n : ℝ) / (8 * ((n : ℝ) - 1)) ≤ deepModCeiling n := by
  by_cases hle8 : n ≤ 8
  · interval_cases n <;> (dsimp [deepModCeiling]; norm_num)
  · have hn9 : 9 ≤ n := by omega
    set nr : ℝ := (n : ℝ)
    set u : ℝ := nr - 9
    have hu : 0 ≤ u := by
      dsimp [u, nr]
      have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
      linarith
    have hnr : nr = 9 + u := by dsimp [u]; ring
    unfold deepModCeiling
    simp only [hle8, ↓reduceIte]
    change 1 - nr / (8 * (nr - 1)) ≤
      ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) /
        (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7))
    have hd1 : 0 < 8 * (nr - 1) := by rw [hnr]; linarith
    have hd2 : 0 < 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) := by
      rw [hnr]
      have : 8 * (9 + u) ^ 2 * ((9 + u) - 1) ^ 2 * (3 * (9 + u) - 7) =
          8 * (9 + u) ^ 2 * (8 + u) ^ 2 * (20 + 3 * u) := by ring
      rw [this]; positivity
    rw [one_sub_div (ne_of_gt hd1), div_le_div_iff₀ hd1 hd2]
    suffices hdiff : 0 ≤ ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) * (8 * (nr - 1)) -
        (8 * (nr - 1) - nr) * (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) by
      linarith
    have hid : ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) * (8 * (nr - 1)) -
        (8 * (nr - 1) - nr) * (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) =
        (6721536 : ℝ) + u * ((5106432 : ℝ) + u * ((1600544 : ℝ) + u * ((264992 : ℝ) + u * ((24448 : ℝ) + u * ((1192 : ℝ) + u * ((24 : ℝ))))))) := by
      rw [hnr]; ring
    rw [hid]; positivity

/-- Four-interval combination: every Deep-Moderate profile (`n ≥ 6`) satisfies
`MBar F ≤ deepModCeiling n * betaPeak n`. -/
theorem deep_moderate_MBar_le_ceiling {q n : ℕ} (hq : 2 ≤ q) (hn : 6 ≤ n)
    (F : FeasibleProfile q n)
    (hl_mod : lBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ))
    (hr_mod : rBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) :
    MBar F ≤ deepModCeiling n * betaPeak n := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbp_pos : 0 < betaPeak n := betaPeak_pos (by omega)
  by_cases hpos : 0 < F.size
  · obtain ⟨t, ht0, ht1, hM_beta, hM_tail⟩ :=
      deep_moderate_overlap_free_bound hq hn F hpos hl_mod hr_mod
    have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    set lam : ℝ := ((n : ℝ) - 3) / ((n : ℝ) - 2)
    set kap : ℝ := ((n : ℝ) - 3) / (4 * ((n : ℝ) - 2) ^ 2)
    set kapp : ℝ := (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * kap
    by_cases h_int1 : t ≤ lam
    · have h1 := beta_le_at_lam hn (le_of_lt ht0) h_int1
      have hsec0 := quad_secant_le_deepModCeiling hn lam
      have hd0_sq : (lam - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 = (deepModD0 n) ^ 2 := by
        unfold deepModD0; dsimp [lam]
        have : ((n : ℝ) - 3) / ((n : ℝ) - 2) - ((n : ℝ) - 1) / (n : ℝ) =
            -(2 / ((n : ℝ) * ((n : ℝ) - 2))) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
          ring
        rw [this]; ring
      have hR_ge : 1 - deepModA n * (deepModD0 n) ^ 2 ≤ deepModCeiling n := by
        simpa [lam, hd0_sq] using hsec0
      exact hM_beta.trans (h1.trans (mul_le_mul_of_nonneg_right hR_ge (le_of_lt hbp_pos)))
    · have hlam_le_t : lam ≤ t := le_of_not_ge h_int1
      by_cases h_int4 : (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) ≤ t
      · have hct : ((n : ℝ) - 1) / (n : ℝ) ≤ t := by
          refine le_trans ?_ h_int4
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        have h1 := beta_right_quad_bound hn hct
        have hdiff_ge : 1 / (2 * (n : ℝ)) ≤ t - ((n : ℝ) - 1) / (n : ℝ) := by
          have : (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) - ((n : ℝ) - 1) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by
            field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
          linarith
        have hsq_ge : (1 / (2 * (n : ℝ))) ^ 2 ≤ (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff_ge 2
        have htail_val : (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (1 / (2 * (n : ℝ))) ^ 2 =
            (n : ℝ) / (8 * ((n : ℝ) - 1)) := by
          field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring
        have h2 : 1 - (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤
            1 - (n : ℝ) / (8 * ((n : ℝ) - 1)) := by
          rw [← htail_val]
          have hcoef_nn : 0 ≤ (n : ℝ) ^ 3 / (2 * ((n : ℝ) - 1)) :=
            div_nonneg (by positivity) (by linarith)
          have := mul_le_mul_of_nonneg_left hsq_ge hcoef_nn
          linarith
        exact hM_beta.trans (h1.trans
          (mul_le_mul_of_nonneg_right (h2.trans (right_tail_le_deepModCeiling hn)) (le_of_lt hbp_pos)))
      · have ht_le_cut : t ≤ (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := le_of_not_ge h_int4
        have htail_t : MBar F * (1 + (1 / 2 : ℝ) * min (t - lam) (kap / t)) ≤ t ^ (n - 1) * (1 - t) := by
          rw [hcast3, hcast2] at hM_tail
          have hraw := hM_tail hlam_le_t
          have hkap_eq : ((n : ℝ) - 3) / (4 * ((n : ℝ) - 2) ^ 2 * t) = kap / t := by
            dsimp [kap]; rw [div_div]
          rw [hkap_eq] at hraw
          exact hraw
        have hkapp_le : kapp ≤ kap / t := by
          dsimp [kapp]
          have hkap_nn : 0 ≤ kap := by
            dsimp [kap]; exact div_nonneg (by linarith) (by positivity)
          have hinv : (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) ≤ 1 / t := by
            rw [div_le_div_iff₀ (by linarith) ht0]
            have : t * (2 * (n : ℝ)) ≤ 2 * (n : ℝ) - 1 := by
              rwa [le_div_iff₀ (by linarith)] at ht_le_cut
            linarith
          calc
            (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * kap ≤ (1 / t) * kap :=
              mul_le_mul_of_nonneg_right hinv hkap_nn
            _ = kap / t := one_div_mul_eq_div t kap
        by_cases h_int2 : t - lam ≤ kapp
        · have hmin_eq : min (t - lam) (kap / t) = t - lam :=
            min_eq_left (h_int2.trans hkapp_le)
          rw [hmin_eq] at htail_t
          have henv := beta_quad_envelope hn hlam_le_t
          have hsec := quad_secant_le_deepModCeiling hn t
          have hfac_pos : 0 < 1 + (t - lam) / 2 := by linarith
          have hprod : MBar F * (1 + (t - lam) / 2) ≤
              (deepModCeiling n * betaPeak n) * (1 + (t - lam) / 2) := by
            calc
              MBar F * (1 + (t - lam) / 2)
                = MBar F * (1 + (1 / 2 : ℝ) * (t - lam)) := by ring
              _ ≤ t ^ (n - 1) * (1 - t) := htail_t
              _ ≤ (1 - deepModA n * (t - ((n : ℝ) - 1) / (n : ℝ)) ^ 2) * betaPeak n := henv
              _ ≤ (deepModCeiling n * (1 + (t - lam) / 2)) * betaPeak n :=
                  mul_le_mul_of_nonneg_right hsec (le_of_lt hbp_pos)
              _ = (deepModCeiling n * betaPeak n) * (1 + (t - lam) / 2) := by ring
          exact le_of_mul_le_mul_right hprod hfac_pos
        · have hkapp_lt : kapp ≤ t - lam := le_of_not_ge h_int2
          have hmin_ge : kapp ≤ min (t - lam) (kap / t) := le_min hkapp_lt hkapp_le
          have hkapp_pos : 0 ≤ kapp := by
            dsimp [kapp, kap]
            exact mul_nonneg (div_nonneg (by linarith) (by linarith))
              (div_nonneg (by linarith) (by positivity))
          have h1 : MBar F * (1 + kapp / 2) ≤ betaPeak n := by
            calc
              MBar F * (1 + kapp / 2)
                ≤ MBar F * (1 + (1 / 2 : ℝ) * min (t - lam) (kap / t)) := by
                  apply mul_le_mul_of_nonneg_left _ (by unfold MBar; positivity)
                  linarith
              _ ≤ t ^ (n - 1) * (1 - t) := htail_t
              _ ≤ betaPeak n := beta_le_betaPeak (by omega) (le_of_lt ht0) (le_of_lt ht1)
          have hR1 := R1_le_deepModCeiling hn
          dsimp only at hR1
          have hfac_pos : 0 < 1 + kapp / 2 := by linarith
          have hdiv : MBar F ≤ (1 / (1 + kapp / 2)) * betaPeak n := by
            rw [one_div_mul_eq_div, le_div_iff₀ hfac_pos]
            exact h1
          exact hdiv.trans (mul_le_mul_of_nonneg_right hR1 (le_of_lt hbp_pos))
  · have h0 : F.size = 0 := by omega
    have hM0 : MBar F = 0 := by unfold MBar; simp [h0]
    rw [hM0]
    have hR1_pos : 0 < deepModCeiling n := by
      refine lt_of_lt_of_le ?_ (R1_le_deepModCeiling hn)
      have h1 : 0 ≤ ((n : ℝ) - 3) / (4 * ((n : ℝ) - 2) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (((n : ℝ) - 3) / (4 * ((n : ℝ) - 2) ^ 2)) :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) h1
      exact div_pos (by norm_num) (by linarith)
    exact mul_nonneg (le_of_lt hR1_pos) (le_of_lt hbp_pos)

/-! ### Discrete integer split lower bound and closure of `q ≥ q_0(n)` -/

private lemma split_lb_of_ge_six {n q : ℕ} (hn : 6 ≤ n) (hq : n + 4 ≤ q) :
    let s := (2 * q * (n - 1) + (n - 1)) / (2 * n)
    (1 - (n : ℝ) ^ 3 / (4 * (q : ℝ) * (2 * ((n : ℝ) - 1) * (q : ℝ) - (n : ℝ) * ((n : ℝ) - 2)))) *
      betaPeak n ≤ ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) := by
  intro s
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_ge : (n : ℝ) + 4 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  have hdiv_le : 2 * n * s ≤ 2 * q * (n - 1) + (n - 1) := Nat.mul_div_le _ _
  have hdiv_gt : 2 * q * (n - 1) + (n - 1) < 2 * n * s + 2 * n := by
    dsimp [s]
    have hmod := Nat.div_add_mod (2 * q * (n - 1) + (n - 1)) (2 * n)
    have hlt := Nat.mod_lt (2 * q * (n - 1) + (n - 1)) (show 0 < 2 * n by omega)
    omega
  have hs_hi : (s : ℝ) / (q : ℝ) - c ≤ 1 / (2 * (q : ℝ)) := by
    dsimp [c]
    have h1 : 2 * (n : ℝ) * (s : ℝ) ≤ 2 * (q : ℝ) * ((n : ℝ) - 1) + (n : ℝ) := by
      have hcast : (2 : ℝ) * (n : ℝ) * (s : ℝ) ≤
          2 * (q : ℝ) * ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv_le
      have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1] at hcast; linarith
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
    linarith
  have hs_lo : -(1 / (2 * (q : ℝ))) ≤ (s : ℝ) / (q : ℝ) - c := by
    dsimp [c]
    have h1 : 2 * (q : ℝ) * ((n : ℝ) - 1) - (n : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) := by
      have hnat2 : 2 * q * (n - 1) + n ≤ 2 * n * s + 2 * n := by omega
      have hcast2 : (2 : ℝ) * (q : ℝ) * ((n - 1 : ℕ) : ℝ) + (n : ℝ) ≤
          2 * (n : ℝ) * (s : ℝ) + 2 * (n : ℝ) := by exact_mod_cast hnat2
      have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1] at hcast2; linarith
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]
    linarith
  set vq : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1) * (q : ℝ))
  have hvq_pos : 0 < vq := by
    dsimp [vq]; exact div_pos (by linarith) (mul_pos (by linarith) hq_pos)
  have hnvq_lt1 : ((n : ℝ) - 2) * vq < 1 := by
    dsimp [vq]
    rw [mul_div_assoc', div_lt_one (mul_pos (by linarith) hq_pos)]
    nlinarith
  have hform_eq : ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 / (1 - ((n : ℝ) - 2) * vq) =
      (n : ℝ) ^ 3 / (4 * (q : ℝ) * (2 * ((n : ℝ) - 1) * (q : ℝ) - (n : ℝ) * ((n : ℝ) - 2))) := by
    dsimp [vq]
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (q : ℝ) ≠ 0 := by linarith
    have h3 : 2 * ((n : ℝ) - 1) * (q : ℝ) - (n : ℝ) * ((n : ℝ) - 2) ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rw [← hform_eq]
  have hbp_pos : 0 < betaPeak n := betaPeak_pos (by omega)
  have hn_half_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  by_cases hsc : (s : ℝ) / (q : ℝ) ≤ c
  · rw [beta_eq_left (by omega) ((s : ℝ) / (q : ℝ)), mul_comm _ (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    set w : ℝ := (c - (s : ℝ) / (q : ℝ)) / c
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have hw_le_vq : w ≤ vq := by
      dsimp [w, vq, c]
      have h1 : ((n : ℝ) - 1) / (n : ℝ) - (s : ℝ) / (q : ℝ) ≤ 1 / (2 * (q : ℝ)) := by
        dsimp [c] at hs_lo; linarith
      have h2 : (1 / (2 * (q : ℝ))) / (((n : ℝ) - 1) / (n : ℝ)) =
          (n : ℝ) / (2 * ((n : ℝ) - 1) * (q : ℝ)) := by
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith,
          show (n : ℝ) - 1 ≠ 0 by linarith]
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hc_pos)
    have hw1 : w ≤ 1 := by
      refine hw_le_vq.trans ?_
      have : 1 ≤ (n : ℝ) - 2 := by linarith
      nlinarith
    have htel := telescoping_sub_pow (n - 1) w
    have hsum_ub : ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 / (1 - ((n : ℝ) - 2) * vq) := by
      have h1 : ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k ≤
          ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        have hpow : (1 - w) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        calc
          ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 - w) ^ k
            ≤ ((k + 1 : ℕ) : ℝ) * w ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * w ^ 2 := mul_one _
      refine h1.trans ?_
      rw [← Finset.sum_mul, sum_range_succ_cast (n - 1)]
      have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1]
      have h2 : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * w ^ 2 ≤
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 := by
        have hsq : w ^ 2 ≤ vq ^ 2 := pow_le_pow_left₀ hw0 hw_le_vq 2
        have heq : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsq hn_half_nn
      refine h2.trans ?_
      rw [le_div_iff₀ (by linarith)]
      have hnn : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 := mul_nonneg hn_half_nn (sq_nonneg vq)
      have hle1 : 1 - ((n : ℝ) - 2) * vq ≤ 1 := by nlinarith
      calc
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 * (1 - ((n : ℝ) - 2) * vq)
          ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 hnn
        _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 := mul_one _
    linarith
  · have hcs : c ≤ (s : ℝ) / (q : ℝ) := le_of_not_ge hsc
    rw [beta_eq_right (by omega) ((s : ℝ) / (q : ℝ)), mul_comm _ (betaPeak n)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hbp_pos)
    set w : ℝ := ((s : ℝ) / (q : ℝ) - c) / c
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hc_pos)
    have hw_le_vq : w ≤ vq := by
      dsimp [w, vq, c]
      have h2 : (1 / (2 * (q : ℝ))) / (((n : ℝ) - 1) / (n : ℝ)) =
          (n : ℝ) / (2 * ((n : ℝ) - 1) * (q : ℝ)) := by
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith,
          show (n : ℝ) - 1 ≠ 0 by linarith]
      rw [← h2]
      exact div_le_div_of_nonneg_right hs_hi (le_of_lt hc_pos)
    have htel := telescoping_add_pow (n - 1) w
    have hsum_ub : ∑ k ∈ Finset.range (n - 1), ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k ≤
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 / (1 - ((n : ℝ) - 2) * vq) := by
      have hterm : ∀ k ∈ Finset.range (n - 1),
          ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k ≤
            ((k + 1 : ℕ) : ℝ) * (vq ^ 2 / (1 - ((n : ℝ) - 2) * vq)) := by
        intro k hk
        have hk_lt : k < n - 1 := Finset.mem_range.mp hk
        have hk_le : (k : ℝ) ≤ (n : ℝ) - 2 := by
          have : k ≤ n - 2 := by omega
          have hcast : (k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
          have hc2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
          linarith
        have hkv : (k : ℝ) * vq ≤ 1 := by
          have : (k : ℝ) * vq ≤ ((n : ℝ) - 2) * vq :=
            mul_le_mul_of_nonneg_right hk_le (le_of_lt hvq_pos)
          linarith
        have hpow_ub : (1 + w) ^ k ≤ 1 / (1 - ((n : ℝ) - 2) * vq) := by
          have h1 : (1 + w) ^ k ≤ (1 + vq) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          refine h1.trans ?_
          rw [le_div_iff₀ (by linarith)]
          have h2 : (1 + vq) ^ k * (1 - ((n : ℝ) - 2) * vq) ≤ (1 + vq) ^ k * (1 - (k : ℝ) * vq) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_right hk_le (le_of_lt hvq_pos)
            linarith
          refine h2.trans ?_
          rw [mul_comm]
          exact one_sub_mul_mul_one_add_pow_le_one k (le_of_lt hvq_pos) hkv
        have hsq : w ^ 2 ≤ vq ^ 2 := pow_le_pow_left₀ hw0 hw_le_vq 2
        calc
          ((k + 1 : ℕ) : ℝ) * w ^ 2 * (1 + w) ^ k
            = ((k + 1 : ℕ) : ℝ) * (w ^ 2 * (1 + w) ^ k) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (vq ^ 2 * (1 / (1 - ((n : ℝ) - 2) * vq))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hsq hpow_ub (pow_nonneg (by linarith) k) (sq_nonneg vq))
                (by positivity)
          _ = ((k + 1 : ℕ) : ℝ) * (vq ^ 2 / (1 - ((n : ℝ) - 2) * vq)) := by rw [mul_one_div]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, sum_range_succ_cast (n - 1)]
      have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1]
      have : ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2 * (vq ^ 2 / (1 - ((n : ℝ) - 2) * vq)) =
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * vq ^ 2 / (1 - ((n : ℝ) - 2) * vq) := by ring
      rw [this]
    linarith

private lemma split_gt_ceiling_even_ge_16 {n q : ℕ} (hn : 16 ≤ n) (hev : Even n)
    (hq : blackburnThreshold n ≤ q) :
    let s := (2 * q * (n - 1) + (n - 1)) / (2 * n)
    deepModCeiling n * betaPeak n <
      ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) := by
  intro s
  rcases hev with ⟨k, rfl⟩
  have hk8 : 8 ≤ k := by omega
  have hq0_eq : blackburnThreshold (k + k) = (k + k) * (k - 2) + k + 1 := by
    rw [blackburnThreshold_of_ge_five (by omega)]
    have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]
  have hq_n4 : (k + k) + 4 ≤ q := by
    have : k + k ≤ (k + k) * (k - 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine lt_of_lt_of_le ?_ (split_lb_of_ge_six (by omega) hq_n4)
  apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by omega))
  have hnot8 : ¬(k + k ≤ 8) := by omega
  unfold deepModCeiling
  simp only [hnot8, ↓reduceIte]
  set u : ℝ := ((k - 8 : ℕ) : ℝ)
  have hu : 0 ≤ u := by positivity
  set dq : ℝ := ((q - blackburnThreshold (k + k) : ℕ) : ℝ)
  have hdq : 0 ≤ dq := by positivity
  set nr : ℝ := ((k + k : ℕ) : ℝ)
  have hnr : nr = 16 + 2 * u := by
    dsimp [nr, u]; rw [Nat.cast_sub hk8]; push_cast; ring
  have hqr : (q : ℝ) = (16 + 2 * u) * (6 + u) + 9 + u + dq := by
    dsimp [dq, u]
    rw [Nat.cast_sub hq, hq0_eq]
    have hk2 : 2 ≤ k := by omega
    push_cast [Nat.cast_sub hk8, Nat.cast_sub hk2]
    ring
  have hd1 : 0 < 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) := by
    have : 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) =
        8 * (16 + 2 * u) ^ 2 * (15 + 2 * u) ^ 2 * (41 + 6 * u) := by rw [hnr]; ring
    rw [this]; positivity
  have hd2 : 0 < 4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) := by
    have : 4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) =
        4 * ((16 + 2 * u) * (6 + u) + 9 + u + dq) *
          ((2926 : ℝ) + (30 : ℝ) * dq + (4 : ℝ) * u * dq +
            u * ((1230 : ℝ) + u * ((172 : ℝ) + u * (8 : ℝ)))) := by
      rw [hnr, hqr]; ring
    rw [this]; positivity
  rw [one_sub_div (ne_of_gt hd2), div_lt_div_iff₀ hd1 hd2]
  suffices hdiff : 0 < (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) - nr ^ 3) *
      (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
      ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) *
      (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2))) by
    linarith
  have hid : (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) - nr ^ 3) *
      (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
      ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) *
      (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2))) =
      ((14191751760 : ℝ) + dq * ((1811085472 : ℝ) + dq * ((8942160 : ℝ)))) + u * (((19604973008 : ℝ) + dq * ((1465922080 : ℝ) + dq * ((4721488 : ℝ)))) + u * (((11211476592 : ℝ) + dq * ((493898080 : ℝ) + dq * ((933280 : ℝ)))) + u * (((3533040560 : ℝ) + dq * ((88659424 : ℝ) + dq * ((81856 : ℝ)))) + u * (((678152448 : ℝ) + dq * ((8943232 : ℝ) + dq * ((2688 : ℝ)))) + u * (((81717568 : ℝ) + dq * ((480640 : ℝ))) + u * (((6062720 : ℝ) + dq * ((10752 : ℝ))) + u * (((253952 : ℝ)) + u * ((4608 : ℝ))))))))) := by
    rw [hnr, hqr]; ring
  rw [hid]; positivity

private lemma split_gt_ceiling_odd_ge_17 {n q : ℕ} (hn : 16 ≤ n) (hod : Odd n)
    (hq : blackburnThreshold n ≤ q) :
    let s := (2 * q * (n - 1) + (n - 1)) / (2 * n)
    deepModCeiling n * betaPeak n <
      ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) := by
  intro s
  rcases hod with ⟨k, rfl⟩
  have hk8 : 8 ≤ k := by omega
  have hq0_eq : blackburnThreshold (2 * k + 1) = (2 * k + 1) * (k - 2) + (k + 1) + 1 := by
    rw [blackburnThreshold_of_ge_five (by omega)]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
  have hq_n4 : (2 * k + 1) + 4 ≤ q := by
    have : 2 * k + 1 ≤ (2 * k + 1) * (k - 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine lt_of_lt_of_le ?_ (split_lb_of_ge_six (by omega) hq_n4)
  apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by omega))
  have hnot8 : ¬(2 * k + 1 ≤ 8) := by omega
  unfold deepModCeiling
  simp only [hnot8, ↓reduceIte]
  set u : ℝ := ((k - 8 : ℕ) : ℝ)
  have hu : 0 ≤ u := by positivity
  set dq : ℝ := ((q - blackburnThreshold (2 * k + 1) : ℕ) : ℝ)
  have hdq : 0 ≤ dq := by positivity
  set nr : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hnr : nr = 17 + 2 * u := by
    dsimp [nr, u]; rw [Nat.cast_sub hk8]; push_cast; ring
  have hqr : (q : ℝ) = (17 + 2 * u) * (6 + u) + 10 + u + dq := by
    dsimp [dq, u]
    rw [Nat.cast_sub hq, hq0_eq]
    have hk2 : 2 ≤ k := by omega
    push_cast [Nat.cast_sub hk8, Nat.cast_sub hk2]
    ring
  have hd1 : 0 < 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) := by
    have : 8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7) =
        8 * (17 + 2 * u) ^ 2 * (16 + 2 * u) ^ 2 * (44 + 6 * u) := by rw [hnr]; ring
    rw [this]; positivity
  have hd2 : 0 < 4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) := by
    have : 4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) =
        4 * ((17 + 2 * u) * (6 + u) + 10 + u + dq) *
          ((3329 : ℝ) + (32 : ℝ) * dq + (4 : ℝ) * u * dq +
            u * ((1344 : ℝ) + u * ((180 : ℝ) + u * (8 : ℝ)))) := by
      rw [hnr, hqr]; ring
    rw [this]; positivity
  rw [one_sub_div (ne_of_gt hd2), div_lt_div_iff₀ hd1 hd2]
  suffices hdiff : 0 < (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) - nr ^ 3) *
      (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
      ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) *
      (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2))) by
    linarith
  have hid : (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2)) - nr ^ 3) *
      (8 * nr ^ 2 * (nr - 1) ^ 2 * (3 * nr - 7)) -
      ((nr - 2) * (24 * nr ^ 4 - 56 * nr ^ 3 + 3 * nr ^ 2 - 6 * nr + 3)) *
      (4 * (q : ℝ) * (2 * (nr - 1) * (q : ℝ) - nr * (nr - 2))) =
      ((6589335552 : ℝ) + dq * ((2494431616 : ℝ) + dq * ((11546624 : ℝ)))) + u * (((15455987968 : ℝ) + dq * ((1916365248 : ℝ) + dq * ((5717504 : ℝ)))) + u * (((10648896256 : ℝ) + dq * ((612516400 : ℝ) + dq * ((1060096 : ℝ)))) + u * (((3634513760 : ℝ) + dq * ((104258464 : ℝ) + dq * ((87232 : ℝ)))) + u * (((719685024 : ℝ) + dq * ((9967680 : ℝ) + dq * ((2688 : ℝ)))) + u * (((87113152 : ℝ) + dq * ((507520 : ℝ))) + u * (((6387584 : ℝ) + dq * ((10752 : ℝ))) + u * (((261632 : ℝ)) + u * ((4608 : ℝ))))))))) := by
    rw [hnr, hqr]; ring
  rw [hid]; positivity

private lemma split_gt_ceiling_6 {q : ℕ} (hq : blackburnThreshold 6 ≤ q) :
    deepModCeiling 6 * betaPeak 6 <
      ((((2 * q * (6 - 1) + (6 - 1)) / (2 * 6) : ℕ) : ℝ) / (q : ℝ)) ^ (6 - 1) *
        (1 - (((2 * q * (6 - 1) + (6 - 1)) / (2 * 6) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 16 ≤ q
  · have hstep := split_lb_of_ge_six (n := 6) (q := q) (by norm_num) (by
      have hq0 : 10 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 6 = (704 : ℝ) / (722 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (16 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (16 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (16 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((6 : ℝ) - 1) * (q : ℝ) - (6 : ℝ) * ((6 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((6 : ℝ) - 1) * (q : ℝ) - (6 : ℝ) * ((6 : ℝ) - 2)) - (6 : ℝ) ^ 3) * (722 : ℝ) -
        (704 : ℝ) * (4 * (q : ℝ) * (2 * ((6 : ℝ) - 1) * (q : ℝ) - (6 : ℝ) * ((6 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((6 : ℝ) - 1) * (q : ℝ) - (6 : ℝ) * ((6 : ℝ) - 2)) - (6 : ℝ) ^ 3) * (722 : ℝ) -
        (704 : ℝ) * (4 * (q : ℝ) * (2 * ((6 : ℝ) - 1) * (q : ℝ) - (6 : ℝ) * ((6 : ℝ) - 2))) =
        (720 : ℝ) + dq * ((21312 : ℝ) + dq * ((720 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 10 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 16 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_7 {q : ℕ} (hq : blackburnThreshold 7 ≤ q) :
    deepModCeiling 7 * betaPeak 7 <
      ((((2 * q * (7 - 1) + (7 - 1)) / (2 * 7) : ℕ) : ℝ) / (q : ℝ)) ^ (7 - 1) *
        (1 - (((2 * q * (7 - 1) + (7 - 1)) / (2 * 7) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 20 ≤ q
  · have hstep := split_lb_of_ge_six (n := 7) (q := q) (by norm_num) (by
      have hq0 : 12 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 7 = (1300 : ℝ) / (1328 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (20 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (20 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (20 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((7 : ℝ) - 1) * (q : ℝ) - (7 : ℝ) * ((7 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((7 : ℝ) - 1) * (q : ℝ) - (7 : ℝ) * ((7 : ℝ) - 2)) - (7 : ℝ) ^ 3) * (1328 : ℝ) -
        (1300 : ℝ) * (4 * (q : ℝ) * (2 * ((7 : ℝ) - 1) * (q : ℝ) - (7 : ℝ) * ((7 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((7 : ℝ) - 1) * (q : ℝ) - (7 : ℝ) * ((7 : ℝ) - 2)) - (7 : ℝ) ^ 3) * (1328 : ℝ) -
        (1300 : ℝ) * (4 * (q : ℝ) * (2 * ((7 : ℝ) - 1) * (q : ℝ) - (7 : ℝ) * ((7 : ℝ) - 2))) =
        (3696 : ℝ) + dq * ((49840 : ℝ) + dq * ((1344 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 12 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 20 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_8 {q : ℕ} (hq : blackburnThreshold 8 ≤ q) :
    deepModCeiling 8 * betaPeak 8 <
      ((((2 * q * (8 - 1) + (8 - 1)) / (2 * 8) : ℕ) : ℝ) / (q : ℝ)) ^ (8 - 1) *
        (1 - (((2 * q * (8 - 1) + (8 - 1)) / (2 * 8) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 25 ≤ q
  · have hstep := split_lb_of_ge_six (n := 8) (q := q) (by norm_num) (by
      have hq0 : 21 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 8 = (2160 : ℝ) / (2200 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (25 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (25 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (25 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((8 : ℝ) - 1) * (q : ℝ) - (8 : ℝ) * ((8 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((8 : ℝ) - 1) * (q : ℝ) - (8 : ℝ) * ((8 : ℝ) - 2)) - (8 : ℝ) ^ 3) * (2200 : ℝ) -
        (2160 : ℝ) * (4 * (q : ℝ) * (2 * ((8 : ℝ) - 1) * (q : ℝ) - (8 : ℝ) * ((8 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((8 : ℝ) - 1) * (q : ℝ) - (8 : ℝ) * ((8 : ℝ) - 2)) - (8 : ℝ) ^ 3) * (2200 : ℝ) -
        (2160 : ℝ) * (4 * (q : ℝ) * (2 * ((8 : ℝ) - 1) * (q : ℝ) - (8 : ℝ) * ((8 : ℝ) - 2))) =
        (81600 : ℝ) + dq * ((104320 : ℝ) + dq * ((2240 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 21 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 25 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_9 {q : ℕ} (hq : blackburnThreshold 9 ≤ q) :
    deepModCeiling 9 * betaPeak 9 <
      ((((2 * q * (9 - 1) + (9 - 1)) / (2 * 9) : ℕ) : ℝ) / (q : ℝ)) ^ (9 - 1) *
        (1 - (((2 * q * (9 - 1) + (9 - 1)) / (2 * 9) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 31 ≤ q
  · have hstep := split_lb_of_ge_six (n := 9) (q := q) (by norm_num) (by
      have hq0 : 24 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 9 = (817824 : ℝ) / (829440 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (31 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (31 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (31 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((9 : ℝ) - 1) * (q : ℝ) - (9 : ℝ) * ((9 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((9 : ℝ) - 1) * (q : ℝ) - (9 : ℝ) * ((9 : ℝ) - 2)) - (9 : ℝ) ^ 3) * (829440 : ℝ) -
        (817824 : ℝ) * (4 * (q : ℝ) * (2 * ((9 : ℝ) - 1) * (q : ℝ) - (9 : ℝ) * ((9 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((9 : ℝ) - 1) * (q : ℝ) - (9 : ℝ) * ((9 : ℝ) - 2)) - (9 : ℝ) ^ 3) * (829440 : ℝ) -
        (817824 : ℝ) * (4 * (q : ℝ) * (2 * ((9 : ℝ) - 1) * (q : ℝ) - (9 : ℝ) * ((9 : ℝ) - 2))) =
        (19024512 : ℝ) + dq * ((43165056 : ℝ) + dq * ((743424 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 24 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 31 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_10 {q : ℕ} (hq : blackburnThreshold 10 ≤ q) :
    deepModCeiling 10 * betaPeak 10 <
      ((((2 * q * (10 - 1) + (10 - 1)) / (2 * 10) : ℕ) : ℝ) / (q : ℝ)) ^ (10 - 1) *
        (1 - (((2 * q * (10 - 1) + (10 - 1)) / (2 * 10) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 38 ≤ q
  · have hstep := split_lb_of_ge_six (n := 10) (q := q) (by norm_num) (by
      have hq0 : 36 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 10 = (1473944 : ℝ) / (1490400 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (38 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (38 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (38 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((10 : ℝ) - 1) * (q : ℝ) - (10 : ℝ) * ((10 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((10 : ℝ) - 1) * (q : ℝ) - (10 : ℝ) * ((10 : ℝ) - 2)) - (10 : ℝ) ^ 3) * (1490400 : ℝ) -
        (1473944 : ℝ) * (4 * (q : ℝ) * (2 * ((10 : ℝ) - 1) * (q : ℝ) - (10 : ℝ) * ((10 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((10 : ℝ) - 1) * (q : ℝ) - (10 : ℝ) * ((10 : ℝ) - 2)) - (10 : ℝ) ^ 3) * (1490400 : ℝ) -
        (1473944 : ℝ) * (4 * (q : ℝ) * (2 * ((10 : ℝ) - 1) * (q : ℝ) - (10 : ℝ) * ((10 : ℝ) - 2))) =
        (20392448 : ℝ) + dq * ((84781312 : ℝ) + dq * ((1184832 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 36 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 38 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_11 {q : ℕ} (hq : blackburnThreshold 11 ≤ q) :
    deepModCeiling 11 * betaPeak 11 <
      ((((2 * q * (11 - 1) + (11 - 1)) / (2 * 11) : ℕ) : ℝ) / (q : ℝ)) ^ (11 - 1) *
        (1 - (((2 * q * (11 - 1) + (11 - 1)) / (2 * 11) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 46 ≤ q
  · have hstep := split_lb_of_ge_six (n := 11) (q := q) (by norm_num) (by
      have hq0 : 40 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 11 = (2494332 : ℝ) / (2516800 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (46 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (46 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (46 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((11 : ℝ) - 1) * (q : ℝ) - (11 : ℝ) * ((11 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((11 : ℝ) - 1) * (q : ℝ) - (11 : ℝ) * ((11 : ℝ) - 2)) - (11 : ℝ) ^ 3) * (2516800 : ℝ) -
        (2494332 : ℝ) * (4 * (q : ℝ) * (2 * ((11 : ℝ) - 1) * (q : ℝ) - (11 : ℝ) * ((11 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((11 : ℝ) - 1) * (q : ℝ) - (11 : ℝ) * ((11 : ℝ) - 2)) - (11 : ℝ) ^ 3) * (2516800 : ℝ) -
        (2494332 : ℝ) * (4 * (q : ℝ) * (2 * ((11 : ℝ) - 1) * (q : ℝ) - (11 : ℝ) * ((11 : ℝ) - 2))) =
        (44245152 : ℝ) + dq * ((156467152 : ℝ) + dq * ((1797440 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 40 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 46 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_12 {q : ℕ} (hq : blackburnThreshold 12 ≤ q) :
    deepModCeiling 12 * betaPeak 12 <
      ((((2 * q * (12 - 1) + (12 - 1)) / (2 * 12) : ℕ) : ℝ) / (q : ℝ)) ^ (12 - 1) *
        (1 - (((2 * q * (12 - 1) + (12 - 1)) / (2 * 12) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 55 ≤ q
  · have hstep := split_lb_of_ge_six (n := 12) (q := q) (by norm_num) (by
      have hq0 : 55 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 12 = (4012590 : ℝ) / (4042368 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (55 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (55 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (55 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((12 : ℝ) - 1) * (q : ℝ) - (12 : ℝ) * ((12 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((12 : ℝ) - 1) * (q : ℝ) - (12 : ℝ) * ((12 : ℝ) - 2)) - (12 : ℝ) ^ 3) * (4042368 : ℝ) -
        (4012590 : ℝ) * (4 * (q : ℝ) * (2 * ((12 : ℝ) - 1) * (q : ℝ) - (12 : ℝ) * ((12 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((12 : ℝ) - 1) * (q : ℝ) - (12 : ℝ) * ((12 : ℝ) - 2)) - (12 : ℝ) ^ 3) * (4042368 : ℝ) -
        (4012590 : ℝ) * (4 * (q : ℝ) * (2 * ((12 : ℝ) - 1) * (q : ℝ) - (12 : ℝ) * ((12 : ℝ) - 2))) =
        (155552496 : ℝ) + dq * ((273957600 : ℝ) + dq * ((2620464 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · exfalso
    have hq0 : 55 ≤ q := by simpa [blackburnThreshold] using hq
    omega

private lemma split_gt_ceiling_13 {q : ℕ} (hq : blackburnThreshold 13 ≤ q) :
    deepModCeiling 13 * betaPeak 13 <
      ((((2 * q * (13 - 1) + (13 - 1)) / (2 * 13) : ℕ) : ℝ) / (q : ℝ)) ^ (13 - 1) *
        (1 - (((2 * q * (13 - 1) + (13 - 1)) / (2 * 13) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 64 ≤ q
  · have hstep := split_lb_of_ge_six (n := 13) (q := q) (by norm_num) (by
      have hq0 : 60 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 13 = (6191504 : ℝ) / (6230016 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (64 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (64 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (64 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((13 : ℝ) - 1) * (q : ℝ) - (13 : ℝ) * ((13 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((13 : ℝ) - 1) * (q : ℝ) - (13 : ℝ) * ((13 : ℝ) - 2)) - (13 : ℝ) ^ 3) * (6230016 : ℝ) -
        (6191504 : ℝ) * (4 * (q : ℝ) * (2 * ((13 : ℝ) - 1) * (q : ℝ) - (13 : ℝ) * ((13 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((13 : ℝ) - 1) * (q : ℝ) - (13 : ℝ) * ((13 : ℝ) - 2)) - (13 : ℝ) ^ 3) * (6230016 : ℝ) -
        (6191504 : ℝ) * (4 * (q : ℝ) * (2 * ((13 : ℝ) - 1) * (q : ℝ) - (13 : ℝ) * ((13 : ℝ) - 2))) =
        (46342144 : ℝ) + dq * ((451206592 : ℝ) + dq * ((3697152 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 60 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 64 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma split_gt_ceiling_14 {q : ℕ} (hq : blackburnThreshold 14 ≤ q) :
    deepModCeiling 14 * betaPeak 14 <
      ((((2 * q * (14 - 1) + (14 - 1)) / (2 * 14) : ℕ) : ℝ) / (q : ℝ)) ^ (14 - 1) *
        (1 - (((2 * q * (14 - 1) + (14 - 1)) / (2 * 14) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 78 ≤ q
  · have hstep := split_lb_of_ge_six (n := 14) (q := q) (by norm_num) (by
      have hq0 : 78 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 14 = (9225924 : ℝ) / (9274720 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (78 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (78 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (78 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((14 : ℝ) - 1) * (q : ℝ) - (14 : ℝ) * ((14 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((14 : ℝ) - 1) * (q : ℝ) - (14 : ℝ) * ((14 : ℝ) - 2)) - (14 : ℝ) ^ 3) * (9274720 : ℝ) -
        (9225924 : ℝ) * (4 * (q : ℝ) * (2 * ((14 : ℝ) - 1) * (q : ℝ) - (14 : ℝ) * ((14 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((14 : ℝ) - 1) * (q : ℝ) - (14 : ℝ) * ((14 : ℝ) - 2)) - (14 : ℝ) ^ 3) * (9274720 : ℝ) -
        (9225924 : ℝ) * (4 * (q : ℝ) * (2 * ((14 : ℝ) - 1) * (q : ℝ) - (14 : ℝ) * ((14 : ℝ) - 2))) =
        (2867463040 : ℝ) + dq * ((758875392 : ℝ) + dq * ((5074784 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · exfalso
    have hq0 : 78 ≤ q := by simpa [blackburnThreshold] using hq
    omega

private lemma split_gt_ceiling_15 {q : ℕ} (hq : blackburnThreshold 15 ≤ q) :
    deepModCeiling 15 * betaPeak 15 <
      ((((2 * q * (15 - 1) + (15 - 1)) / (2 * 15) : ℕ) : ℝ) / (q : ℝ)) ^ (15 - 1) *
        (1 - (((2 * q * (15 - 1) + (15 - 1)) / (2 * 15) : ℕ) : ℝ) / (q : ℝ)) := by
  by_cases hqc : 86 ≤ q
  · have hstep := split_lb_of_ge_six (n := 15) (q := q) (by norm_num) (by
      have hq0 : 84 ≤ q := by simpa [blackburnThreshold] using hq
      omega)
    dsimp only at hstep
    refine lt_of_lt_of_le ?_ hstep
    apply mul_lt_mul_of_pos_right _ (betaPeak_pos (by norm_num))
    have hR : deepModCeiling 15 = (13345644 : ℝ) / (13406400 : ℝ) := by
      unfold deepModCeiling; norm_num
    rw [hR]
    push_cast
    set dq : ℝ := (q : ℝ) - (86 : ℝ)
    have hdq : 0 ≤ dq := by
      dsimp [dq]
      have : (86 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqc
      linarith
    have hq_eq : (q : ℝ) = (86 : ℝ) + dq := by dsimp [dq]; ring
    have hden_pos : 0 < 4 * (q : ℝ) * (2 * ((15 : ℝ) - 1) * (q : ℝ) - (15 : ℝ) * ((15 : ℝ) - 2)) := by
      rw [hq_eq]; nlinarith
    rw [one_sub_div (ne_of_gt hden_pos), div_lt_div_iff₀ (by norm_num) hden_pos]
    suffices hdiff : 0 < (4 * (q : ℝ) * (2 * ((15 : ℝ) - 1) * (q : ℝ) - (15 : ℝ) * ((15 : ℝ) - 2)) - (15 : ℝ) ^ 3) * (13406400 : ℝ) -
        (13345644 : ℝ) * (4 * (q : ℝ) * (2 * ((15 : ℝ) - 1) * (q : ℝ) - (15 : ℝ) * ((15 : ℝ) - 2))) by
      linarith
    have hid : (4 * (q : ℝ) * (2 * ((15 : ℝ) - 1) * (q : ℝ) - (15 : ℝ) * ((15 : ℝ) - 2)) - (15 : ℝ) ^ 3) * (13406400 : ℝ) -
        (13345644 : ℝ) * (4 * (q : ℝ) * (2 * ((15 : ℝ) - 1) * (q : ℝ) - (15 : ℝ) * ((15 : ℝ) - 2))) =
        (1005241632 : ℝ) + dq * ((1123013904 : ℝ) + dq * ((6804672 : ℝ))) := by
      rw [hq_eq]; ring
    rw [hid]; positivity
  · have hq0 : 84 ≤ q := by
      simpa [blackburnThreshold] using hq
    have hq_lt : q < 86 := lt_of_not_ge hqc
    interval_cases q <;>
      (dsimp [deepModCeiling, betaPeak]; norm_num)

private lemma deepModCeiling_mul_betaPeak_lt_split {n q : ℕ} (hn : 6 ≤ n)
    (hq : blackburnThreshold n ≤ q) :
    let s := (2 * q * (n - 1) + (n - 1)) / (2 * n)
    deepModCeiling n * betaPeak n <
      ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) := by
  by_cases hn16 : 16 ≤ n
  · rcases Nat.even_or_odd n with hev | hod
    · exact split_gt_ceiling_even_ge_16 hn16 hev hq
    · exact split_gt_ceiling_odd_ge_17 hn16 hod hq
  · have hn_le15 : n ≤ 15 := by omega
    dsimp only
    interval_cases n
    · exact split_gt_ceiling_6 hq
    · exact split_gt_ceiling_7 hq
    · exact split_gt_ceiling_8 hq
    · exact split_gt_ceiling_9 hq
    · exact split_gt_ceiling_10 hq
    · exact split_gt_ceiling_11 hq
    · exact split_gt_ceiling_12 hq
    · exact split_gt_ceiling_13 hq
    · exact split_gt_ceiling_14 hq
    · exact split_gt_ceiling_15 hq

/-- Every Deep-Moderate profile (`n ≥ 6`, `q ≥ blackburnThreshold n`) satisfies
`F.size ≤ blackburnBound n q`. -/
theorem profile_size_le_blackburnBound_of_deep_moderate {q n : ℕ} (hn : 6 ≤ n)
    (hq : blackburnThreshold n ≤ q) (F : FeasibleProfile q n)
    (hl_mod : lBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ))
    (hr_mod : rBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)) :
    F.size ≤ blackburnBound n q := by
  have hq0_ge : n + 4 ≤ blackburnThreshold n := by
    rw [blackburnThreshold_of_ge_five (by omega)]
    have : 3 ≤ n / 2 := by omega
    have : n * 1 ≤ n * (n / 2 - 2) := Nat.mul_le_mul_left n (by omega)
    omega
  have hq_n4 : n + 4 ≤ q := hq0_ge.trans hq
  have hq2 : 2 ≤ q := by omega
  set s : ℕ := (2 * q * (n - 1) + (n - 1)) / (2 * n)
  have hs1 : 1 ≤ s := by
    dsimp [s]
    apply Nat.div_pos _ (by omega)
    have hn1_ge5 : 5 ≤ n - 1 := by omega
    have h1 : 2 * n ≤ 2 * (n + 4) * (n - 1) := by nlinarith
    have h2 : 2 * (n + 4) * (n - 1) ≤ 2 * q * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (Nat.mul_le_mul_left 2 hq_n4)
    omega
  have hsq : s < q := by
    dsimp [s]
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h1 : 2 * q * (n - 1) + 2 * q = q * (2 * n) := by
      have : n - 1 + 1 = n := by omega
      calc
        2 * q * (n - 1) + 2 * q = 2 * q * ((n - 1) + 1) := by ring
        _ = 2 * q * n := by rw [this]
        _ = q * (2 * n) := by ring
    omega
  have hceil := deep_moderate_MBar_le_ceiling hq2 hn F hl_mod hr_mod
  have hsplit := deepModCeiling_mul_betaPeak_lt_split hn hq
  dsimp only at hsplit
  change deepModCeiling n * betaPeak n <
    ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) at hsplit
  have hM_lt : MBar F < ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) :=
    lt_of_le_of_lt hceil hsplit
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hq_pos n
  have hsplit_eq : ((s : ℝ) / (q : ℝ)) ^ (n - 1) * (1 - (s : ℝ) / (q : ℝ)) * (q : ℝ) ^ n =
      ((s ^ (n - 1) * (q - s) : ℕ) : ℝ) := by
    have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [div_pow, one_sub_div (ne_of_gt hq_pos), hqn_split]
    have h1 : (s : ℝ) ^ (n - 1) / (q : ℝ) ^ (n - 1) * (((q : ℝ) - (s : ℝ)) / (q : ℝ)) *
        ((q : ℝ) ^ (n - 1) * (q : ℝ)) = (s : ℝ) ^ (n - 1) * ((q : ℝ) - (s : ℝ)) := by
      field_simp [ne_of_gt hq_pos]
    rw [h1]
    push_cast [Nat.cast_sub (le_of_lt hsq)]
    ring
  have hF_lt : (F.size : ℝ) < ((s ^ (n - 1) * (q - s) : ℕ) : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hM_lt hqn_pos
    unfold MBar at hm
    rw [div_mul_cancel₀ _ (ne_of_gt hqn_pos), hsplit_eq] at hm
    exact hm
  have hnat_lt : F.size < s ^ (n - 1) * (q - s) := by exact_mod_cast hF_lt
  exact (le_of_lt hnat_lt).trans (le_blackburnBound n q s hs1 hsq)

/-! ### Main Theorems: Exact Alphabet Threshold `q_0(n)` for Blackburn's Conjecture -/

/-- **Exact Closed-Form Alphabet Threshold (Upper Direction)**:
For every block length `n ≥ 2` and every alphabet size `q ≥ blackburnThreshold n`, the maximum
size of a non-overlapping `(q, n)`-code equals Blackburn's bound:
`maxNonOverlappingCard q n = blackburnBound n q`. -/
theorem exact_blackburn_threshold {q n : ℕ} (hn : 2 ≤ n) (hq : blackburnThreshold n ≤ q) :
    maxNonOverlappingCard q n = blackburnBound n q := by
  by_cases hn4 : n ≤ 4
  · have hq2 : 2 ≤ q := by
      have := blackburnThreshold_of_le_four hn4
      omega
    exact maxNonOverlappingCard_eq_blackburnBound_of_le_four hq2 hn hn4
  · by_cases hn5 : n = 5
    · subst hn5
      have hq4 : 4 ≤ q := by
        simpa [blackburnThreshold] using hq
      exact maxNonOverlappingCard_five_eq_blackburnBound hq4
    · have hn6 : 6 ≤ n := by omega
      have hq2 : 2 ≤ q := by
        have := blackburnThreshold_of_ge_five (by omega : 5 ≤ n)
        omega
      refine le_antisymm ?_ (blackburnBound_le_maxNonOverlappingCard hn)
      apply maxNonOverlappingCard_le_of_profile_bound hq2 hn
      intro F hrl
      by_cases hskew : (n - 2) * F.r 1 ≤ F.l 1
      · exact profile_size_le_blackburnBound_of_skewed (by omega) F hskew
      · by_cases hnear : (n - 3) * F.r 1 ≤ F.l 1
        · exact profile_size_le_blackburnBound_of_near_skewed (by omega) hq F hrl hnear (by omega)
        · have hlt : F.l 1 < (n - 3) * F.r 1 := by omega
          have hl_nat : F.l 1 * (n - 2) ≤ (n - 3) * q := by
            have hsum := F.level1_sum
            have hn2 : n - 2 = (n - 3) + 1 := by omega
            calc
              F.l 1 * (n - 2) = (n - 3) * F.l 1 + F.l 1 := by rw [hn2]; ring
              _ ≤ (n - 3) * F.l 1 + (n - 3) * F.r 1 := Nat.add_le_add_left (le_of_lt hlt) _
              _ = (n - 3) * (F.l 1 + F.r 1) := by ring
              _ = (n - 3) * q := by rw [hsum]
          have hl_mod : lBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
            unfold lBar
            simp only [pow_one]
            rw [div_le_div_iff₀ (by positivity) (by
              have : 1 ≤ n - 2 := by omega
              positivity)]
            exact_mod_cast hl_nat
          have hr_mod : rBar F 1 ≤ ((n - 3 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
            refine le_trans ?_ hl_mod
            unfold rBar lBar
            simp only [pow_one]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hrl) (by positivity)
          exact profile_size_le_blackburnBound_of_deep_moderate hn6 hq F hl_mod hr_mod

/-- Sharpness at `q_0(n) - 1` for every `n ≥ 5`: `S_n(q_0(n) - 1) ≠ B_n(q_0(n) - 1)`. -/
theorem maxNonOverlappingCard_ne_blackburnBound_of_pred_threshold {n : ℕ} (hn : 5 ≤ n) :
    maxNonOverlappingCard (blackburnThreshold n - 1) n ≠
      blackburnBound n (blackburnThreshold n - 1) :=
  ne_of_gt (maxNonOverlappingCard_gt_blackburnBound_at_pred_threshold hn)

/-- **Resolution of Chee's Open Problem 1 (`arXiv:2611.28776`, Section IV)**:
For every block length `n ≥ 2`, `blackburnThreshold n` is the exact least alphabet threshold
`q₀ ≥ 2` above which Blackburn's bound `S_n(q) = B_n(q)` holds for all `q ≥ q₀`. -/
theorem isLeast_blackburnThreshold {n : ℕ} (hn : 2 ≤ n) :
    IsLeast {q₀ : ℕ | 2 ≤ q₀ ∧ ∀ q ≥ q₀, maxNonOverlappingCard q n = blackburnBound n q}
      (blackburnThreshold n) := by
  refine ⟨⟨?_, fun q hq => exact_blackburn_threshold hn hq⟩, ?_⟩
  · by_cases hn4 : n ≤ 4
    · rw [blackburnThreshold_of_le_four hn4]
    · rw [blackburnThreshold_of_ge_five (by omega)]
      omega
  · intro q₀ hq₀
    rcases hq₀ with ⟨hq₀_ge2, hq₀_all⟩
    by_cases hn4 : n ≤ 4
    · rw [blackburnThreshold_of_le_four hn4]; exact hq₀_ge2
    · by_contra hlt
      have hpred_ge : q₀ ≤ blackburnThreshold n - 1 := by omega
      have heq := hq₀_all (blackburnThreshold n - 1) hpred_ge
      exact maxNonOverlappingCard_ne_blackburnBound_of_pred_threshold (by omega) heq

end TruthMines.NonOverlappingCodes
