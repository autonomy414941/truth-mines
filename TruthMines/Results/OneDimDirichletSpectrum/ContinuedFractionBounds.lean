module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import TruthMines.Results.OneDimDirichletSpectrum.Definitions
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Continued-Fraction Bounds, Tail-Digit Reduction, and Rational Outer Envelopes

Establishes the analytic continued-fraction estimates needed to reduce any irrational
`α` with `d(α) < 6049 / 1000` to finite admissible words over `{1, 2, 3, 4}`:

1. **Elementary `gaussIter` and `cfBack` Bounds**:
   `a_n < [a_n; a_{n+1}, ...] < a_n + 1` and `a_n ≤ [a_n; ..., a_1] ≤ a_n + 1`.
2. **Tail-Digit Bound (`eventually_cfDigit_le_four`)**:
   If `d(α) < 6049 / 1000`, then `cfDigit α n ≤ 4` for all sufficiently large `n`.
3. **Adjacency Classification (`eventually_admissiblePair`)**:
   If `d(α) < 6049 / 1000`, then every sufficiently far pair `(a_n, a_{n+1})` satisfies
   `AdmissiblePair a_n a_{n+1}`.
4. **Continuant Stability & Self-Consistent Rational Outer Bounds**:
   Any sufficiently long admissible prefix (`≥ 30` digits) maps `[1, 5]` into the rational outer
   envelope `[mRat d, MRat d]`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

/-! ## Section 1: Elementary Bounds on `gaussIter` and `cfBack` -/

lemma cfDigit_cast_lt_gaussIter_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (cfDigit α (n + 1) : ℝ) < gaussIter α (n + 1) := by
  rw [gaussIter_succ_eq hα n]
  have h1 : (1 : ℝ) < gaussIter α (n + 2) := one_lt_gaussIter_succ hα (n + 1)
  have hinv : 0 < (gaussIter α (n + 2))⁻¹ := inv_pos.mpr (by linarith)
  linarith

lemma gaussIter_succ_lt_cfDigit_add_one {α : ℝ} (hα : Irrational α) (n : ℕ) :
    gaussIter α (n + 1) < (cfDigit α (n + 1) : ℝ) + 1 := by
  rw [gaussIter_succ_eq hα n]
  have h1 : (1 : ℝ) < gaussIter α (n + 2) := one_lt_gaussIter_succ hα (n + 1)
  have hinv : (gaussIter α (n + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

lemma cfDigit_le_evalFinCF {u : List ℕ} (hu : u ≠ []) (hpos : ∀ a ∈ u, 1 ≤ a) :
    (1 : ℚ) ≤ evalFinCF u := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [evalFinCF]
      exact_mod_cast hpos a (by simp)
    | cons b s =>
      rw [evalFinCF_cons_ne_nil a (List.cons_ne_nil b s)]
      have h1 : (1 : ℚ) ≤ evalFinCF (b :: s) :=
        ih (List.cons_ne_nil b s) (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have ha : (1 : ℚ) ≤ a := by exact_mod_cast hpos a (by simp)
      have hinv : 0 ≤ (evalFinCF (b :: s))⁻¹ := inv_nonneg.mpr (by linarith)
      linarith

lemma evalFinCF_bounds {a : ℕ} {u : List ℕ} (_ha : 1 ≤ a) (hpos : ∀ x ∈ u, 1 ≤ x) :
    (a : ℚ) ≤ evalFinCF (a :: u) ∧ evalFinCF (a :: u) ≤ (a : ℚ) + 1 := by
  cases u with
  | nil =>
    simp only [evalFinCF]
    constructor <;> linarith
  | cons b s =>
    rw [evalFinCF_cons_ne_nil a (List.cons_ne_nil b s)]
    have h1 : (1 : ℚ) ≤ evalFinCF (b :: s) :=
      cfDigit_le_evalFinCF (List.cons_ne_nil b s) hpos
    have hinv_pos : 0 ≤ (evalFinCF (b :: s))⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv_le : (evalFinCF (b :: s))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    constructor <;> linarith

lemma cfBack_succ_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cfBack α (n + 1) = (cfDigit α (n + 1) : ℚ) + (cfBack α n)⁻¹ := by
  simp only [cfBack, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  apply evalFinCF_cons_ne_nil
  simp only [ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff, List.range_eq_nil]
  omega

lemma cfBack_bounds {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (cfDigit α n : ℚ) ≤ cfBack α n ∧ cfBack α n ≤ (cfDigit α n : ℚ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [cfBack, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  apply evalFinCF_bounds (one_le_cfDigit_succ hα m)
  intro x hx
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨k, _, rfl⟩ := hx
  exact one_le_cfDigit_succ hα k

lemma one_le_cfBack {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℚ) ≤ cfBack α n := by
  have hb := (cfBack_bounds hα hn).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : (1 : ℚ) ≤ cfDigit α (m + 1) := by exact_mod_cast one_le_cfDigit_succ hα m
  linarith

lemma dirichletTerm_gt_digit_mul {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    (cfDigit α n : ℝ) * (cfDigit α (n + 1) : ℝ) < dirichletTerm α n := by
  have hb : (cfDigit α n : ℝ) ≤ (cfBack α n : ℝ) := by
    exact_mod_cast (cfBack_bounds hα hn).1
  have ht : (cfDigit α (n + 1) : ℝ) < gaussIter α (n + 1) :=
    cfDigit_cast_lt_gaussIter_succ hα n
  have hpos : (0 : ℝ) < (cfDigit α n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_cfDigit_succ hα m)
  calc (cfDigit α n : ℝ) * (cfDigit α (n + 1) : ℝ)
      < (cfDigit α n : ℝ) * gaussIter α (n + 1) := mul_lt_mul_of_pos_left ht hpos
    _ ≤ (cfBack α n : ℝ) * gaussIter α (n + 1) :=
        mul_le_mul_of_nonneg_right hb (by linarith)

/-! ## Section 2: Tail-Digit Bound (`a_n ≤ 4`) and Adjacency Rule -/

lemma eventually_lt_of_dirichletValue_eq {α : ℝ} {d R : ℝ}
    (hd : dirichletValue α = (d : EReal)) (hR : d < R) :
    ∀ᶠ n in Filter.atTop, dirichletTerm α n < R := by
  have hlt : Filter.limsup (fun n => (dirichletTerm α n : EReal)) Filter.atTop < (R : EReal) := by
    change dirichletValue α < (R : EReal)
    rw [hd]
    exact EReal.coe_lt_coe_iff.mpr hR
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  exact hev.mono fun n hn => EReal.coe_lt_coe_iff.mp hn

lemma eventually_cfDigit_le_four {α : ℝ} (hα : Irrational α)
    (hev : ∀ᶠ n in Filter.atTop, dirichletTerm α n < 6049 / 1000) :
    ∀ᶠ n in Filter.atTop, cfDigit α n ≤ 4 := by
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N₀, hN₀⟩ := hev
  -- Step 1: for all n ≥ N₀ + 2, cfDigit α n ≤ 6
  have hle6 : ∀ n, N₀ + 2 ≤ n → cfDigit α n ≤ 6 := by
    intro n hn
    by_contra hgt
    have h7 : 7 ≤ cfDigit α n := by omega
    have hN0_le : N₀ ≤ n - 1 := by omega
    have hterm := hN₀ (n - 1) hN0_le
    have h1 : 1 ≤ n - 1 := by omega
    have hback : (1 : ℝ) ≤ (cfBack α (n - 1) : ℝ) := by exact_mod_cast one_le_cfBack hα h1
    have htail : (7 : ℝ) < gaussIter α ((n - 1) + 1) := by
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc]
      have hcast : (7 : ℝ) ≤ (cfDigit α n : ℝ) := by exact_mod_cast h7
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm, Nat.succ_eq_add_one] at hcast ⊢
      exact lt_of_le_of_lt hcast (cfDigit_cast_lt_gaussIter_succ hα m)
    have hprod : (7 : ℝ) < dirichletTerm α (n - 1) := by
      change (7 : ℝ) < (cfBack α (n - 1) : ℝ) * gaussIter α ((n - 1) + 1)
      nlinarith
    linarith
  -- Step 2: for all n ≥ N₀ + 2, cfDigit α n ≤ 5
  have hle5 : ∀ n, N₀ + 2 ≤ n → cfDigit α n ≤ 5 := by
    intro n hn
    by_contra hgt
    have h6 : cfDigit α n = 6 := by have := hle6 n hn; omega
    have hN0_le : N₀ ≤ n := by omega
    have hterm := hN₀ n hN0_le
    have hn1 : 1 ≤ n := by omega
    have hback : (6 : ℝ) ≤ (cfBack α n : ℝ) := by
      have := (cfBack_bounds hα hn1).1
      rw [h6] at this
      exact_mod_cast this
    have hnext_le : cfDigit α (n + 1) ≤ 1 := by
      by_contra h2
      have h2' : 2 ≤ cfDigit α (n + 1) := by omega
      have hmul := dirichletTerm_gt_digit_mul hα hn1
      have h62 : (12 : ℝ) ≤ (cfDigit α n : ℝ) * (cfDigit α (n + 1) : ℝ) := by
        have ha : (cfDigit α n : ℝ) = 6 := by exact_mod_cast h6
        have hb : (2 : ℝ) ≤ (cfDigit α (n + 1) : ℝ) := by exact_mod_cast h2'
        nlinarith
      linarith
    have hnext1 : cfDigit α (n + 1) = 1 := by
      have := one_le_cfDigit_succ hα n
      omega
    have htail2 : gaussIter α (n + 2) < 7 := by
      have hlt := gaussIter_succ_lt_cfDigit_add_one hα (n + 1)
      have hle : (cfDigit α (n + 2) : ℝ) ≤ 6 := by exact_mod_cast hle6 (n + 2) (by omega)
      linarith
    have htail1 : (8 / 7 : ℝ) < gaussIter α (n + 1) := by
      rw [gaussIter_succ_eq hα n, hnext1]
      have hpos : (0 : ℝ) < gaussIter α (n + 2) := by linarith [one_lt_gaussIter_succ hα (n + 1)]
      have hinv : (7 : ℝ)⁻¹ < (gaussIter α (n + 2))⁻¹ :=
        inv_strictAnti₀ hpos htail2
      norm_num at hinv ⊢
      linarith
    have hprod : (48 / 7 : ℝ) < dirichletTerm α n := by
      change (48 / 7 : ℝ) < (cfBack α n : ℝ) * gaussIter α (n + 1)
      nlinarith
    linarith
  -- Step 3: for all n ≥ N₀ + 3, cfDigit α n ≤ 4
  refine ⟨N₀ + 3, fun n hn => ?_⟩
  by_contra hgt
  have h5 : cfDigit α n = 5 := by have := hle5 n (by omega); omega
  have hterm := hN₀ n (by omega)
  have hterm_prev := hN₀ (n - 1) (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn_prev : 1 ≤ n - 1 := by omega
  have hnext1 : cfDigit α (n + 1) = 1 := by
    have h1 := one_le_cfDigit_succ hα n
    by_contra hne
    have h2 : 2 ≤ cfDigit α (n + 1) := by omega
    have hmul := dirichletTerm_gt_digit_mul hα hn1
    have h52 : (10 : ℝ) ≤ (cfDigit α n : ℝ) * (cfDigit α (n + 1) : ℝ) := by
      have ha : (cfDigit α n : ℝ) = 5 := by exact_mod_cast h5
      have hb : (2 : ℝ) ≤ (cfDigit α (n + 1) : ℝ) := by exact_mod_cast h2
      nlinarith
    linarith
  have hprev1 : cfDigit α (n - 1) = 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have h1 := one_le_cfDigit_succ hα m
    rw [← Nat.succ_eq_add_one, ← hm] at h1
    by_contra hne
    have h2 : 2 ≤ cfDigit α (n - 1) := by omega
    have hmul := dirichletTerm_gt_digit_mul hα hn_prev
    have h25 : (10 : ℝ) ≤ (cfDigit α (n - 1) : ℝ) * (cfDigit α ((n - 1) + 1) : ℝ) := by
      have ha : (2 : ℝ) ≤ (cfDigit α (n - 1) : ℝ) := by exact_mod_cast h2
      have hb : (cfDigit α ((n - 1) + 1) : ℝ) = 5 := by
        have hsucc : (n - 1) + 1 = n := by omega
        rw [hsucc]; exact_mod_cast h5
      nlinarith
    linarith
  have hback_prev : (cfBack α (n - 1) : ℝ) ≤ 2 := by
    have := (cfBack_bounds hα hn_prev).2
    rw [hprev1] at this
    exact_mod_cast this
  have hback : (11 / 2 : ℝ) ≤ (cfBack α n : ℝ) := by
    have heq : cfBack α n = (cfDigit α n : ℚ) + (cfBack α (n - 1))⁻¹ := by
      have := cfBack_succ_eq α hn_prev
      have hsucc : (n - 1) + 1 = n := by omega
      rwa [hsucc] at this
    have hpos : (0 : ℝ) < (cfBack α (n - 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (one_le_cfBack hα hn_prev)
    have hinv : (2 : ℝ)⁻¹ ≤ ((cfBack α (n - 1) : ℝ))⁻¹ :=
      inv_anti₀ hpos hback_prev
    have heqR : (cfBack α n : ℝ) = (cfDigit α n : ℝ) + ((cfBack α (n - 1) : ℝ))⁻¹ := by
      exact_mod_cast heq
    rw [heqR, h5]
    norm_num at hinv ⊢
    linarith
  have htail2 : gaussIter α (n + 2) < 6 := by
    have hlt := gaussIter_succ_lt_cfDigit_add_one hα (n + 1)
    have hle : (cfDigit α (n + 2) : ℝ) ≤ 5 := by exact_mod_cast hle5 (n + 2) (by omega)
    linarith
  have htail1 : (7 / 6 : ℝ) < gaussIter α (n + 1) := by
    rw [gaussIter_succ_eq hα n, hnext1]
    have hpos : (0 : ℝ) < gaussIter α (n + 2) := by linarith [one_lt_gaussIter_succ hα (n + 1)]
    have hinv : (6 : ℝ)⁻¹ < (gaussIter α (n + 2))⁻¹ :=
      inv_strictAnti₀ hpos htail2
    norm_num at hinv ⊢
    linarith
  have hprod : (77 / 12 : ℝ) < dirichletTerm α n := by
    change (77 / 12 : ℝ) < (cfBack α n : ℝ) * gaussIter α (n + 1)
    nlinarith
  linarith

/-- Admissible adjacent pairs `(a, b)` in `{1, 2, 3, 4}` when `d(α) < 6049 / 1000`. -/
def AdmissiblePair (a b : ℕ) : Prop :=
  (a = 1 ∧ 1 ≤ b ∧ b ≤ 4) ∨ (a = 2 ∧ (b = 1 ∨ b = 2)) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1)

instance (a b : ℕ) : Decidable (AdmissiblePair a b) := by
  unfold AdmissiblePair
  infer_instance

/-- Adjacent-pair chain predicate on `List ℕ`. -/
def AdjChain : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => AdmissiblePair a b ∧ AdjChain (b :: t)

lemma admissiblePair_of_bounds {α : ℝ} (hα : Irrational α) {N₀ n : ℕ}
    (hN₀ : ∀ k, N₀ ≤ k → cfDigit α k ≤ 4 ∧ dirichletTerm α k < 6049 / 1000)
    (hn : N₀ + 2 ≤ n) :
    AdmissiblePair (cfDigit α n) (cfDigit α (n + 1)) := by
  have ha_ge : 1 ≤ cfDigit α n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hm, Nat.succ_eq_add_one]; exact one_le_cfDigit_succ hα m
  have hb_ge : 1 ≤ cfDigit α (n + 1) := one_le_cfDigit_succ hα n
  have ha_le : cfDigit α n ≤ 4 := (hN₀ n (by omega)).1
  have hb_le : cfDigit α (n + 1) ≤ 4 := (hN₀ (n + 1) (by omega)).1
  have hterm := (hN₀ n (by omega)).2
  by_contra hnot
  have hcases : (2 ≤ cfDigit α n ∧ 3 ≤ cfDigit α (n + 1)) ∨
      (3 ≤ cfDigit α n ∧ 2 ≤ cfDigit α (n + 1)) := by
    unfold AdmissiblePair at hnot
    omega
  have hn_prev : 1 ≤ n - 1 := by omega
  have hback_prev : (cfBack α (n - 1) : ℝ) ≤ 5 := by
    have hle := (cfBack_bounds hα hn_prev).2
    have hd := (hN₀ (n - 1) (by omega)).1
    have hdR : (cfDigit α (n - 1) : ℝ) ≤ 4 := by exact_mod_cast hd
    have hleR : (cfBack α (n - 1) : ℝ) ≤ (cfDigit α (n - 1) : ℝ) + 1 := by exact_mod_cast hle
    linarith
  have hback : (cfDigit α n : ℝ) + 1 / 5 ≤ (cfBack α n : ℝ) := by
    have heq : cfBack α n = (cfDigit α n : ℚ) + (cfBack α (n - 1))⁻¹ := by
      have := cfBack_succ_eq α hn_prev
      have hsucc : (n - 1) + 1 = n := by omega
      rwa [hsucc] at this
    have hpos : (0 : ℝ) < (cfBack α (n - 1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (one_le_cfBack hα hn_prev)
    have hinv : (5 : ℝ)⁻¹ ≤ ((cfBack α (n - 1) : ℝ))⁻¹ :=
      inv_anti₀ hpos hback_prev
    have heqR : (cfBack α n : ℝ) = (cfDigit α n : ℝ) + ((cfBack α (n - 1) : ℝ))⁻¹ := by
      exact_mod_cast heq
    rw [heqR]
    norm_num at hinv ⊢
    linarith
  have htail2 : gaussIter α (n + 2) < 5 := by
    have hlt := gaussIter_succ_lt_cfDigit_add_one hα (n + 1)
    have hle : (cfDigit α (n + 2) : ℝ) ≤ 4 := by exact_mod_cast (hN₀ (n + 2) (by omega)).1
    linarith
  have htail : (cfDigit α (n + 1) : ℝ) + 1 / 5 < gaussIter α (n + 1) := by
    rw [gaussIter_succ_eq hα n]
    have hpos : (0 : ℝ) < gaussIter α (n + 2) := by linarith [one_lt_gaussIter_succ hα (n + 1)]
    have hinv : (5 : ℝ)⁻¹ < (gaussIter α (n + 2))⁻¹ :=
      inv_strictAnti₀ hpos htail2
    norm_num at hinv ⊢
    linarith
  rcases hcases with ⟨ha2, hb3⟩ | ⟨ha3, hb2⟩
  · have haR : (2 : ℝ) ≤ (cfDigit α n : ℝ) := by exact_mod_cast ha2
    have hbR : (3 : ℝ) ≤ (cfDigit α (n + 1) : ℝ) := by exact_mod_cast hb3
    have hprod : (176 / 25 : ℝ) < dirichletTerm α n := by
      change (176 / 25 : ℝ) < (cfBack α n : ℝ) * gaussIter α (n + 1)
      nlinarith
    linarith
  · have haR : (3 : ℝ) ≤ (cfDigit α n : ℝ) := by exact_mod_cast ha3
    have hbR : (2 : ℝ) ≤ (cfDigit α (n + 1) : ℝ) := by exact_mod_cast hb2
    have hprod : (176 / 25 : ℝ) < dirichletTerm α n := by
      change (176 / 25 : ℝ) < (cfBack α n : ℝ) * gaussIter α (n + 1)
      nlinarith
    linarith

/-! ## Section 3: Continuant Stability and Rational Outer Envelopes -/

/-- Real continued fraction evaluation `[u₀; u₁, ..., u_{k-1}, t]` with tail `t : ℝ`. -/
noncomputable def evalCFWithTail : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: u, t => (a : ℝ) + (evalCFWithTail u t)⁻¹

lemma evalCFWithTail_append (u v : List ℕ) (t : ℝ) :
    evalCFWithTail (u ++ v) t = evalCFWithTail u (evalCFWithTail v t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [evalCFWithTail, ih]

lemma evalCFWithTail_ge_one (u : List ℕ) (hpos : ∀ a ∈ u, 1 ≤ a) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ evalCFWithTail u t := by
  induction u with
  | nil => exact ht
  | cons a u ih =>
    simp only [evalCFWithTail]
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hpos a (by simp)
    have hu : 1 ≤ evalCFWithTail u t := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    have hinv : 0 ≤ (evalCFWithTail u t)⁻¹ := inv_nonneg.mpr (by linarith)
    linarith

lemma evalCFWithTail_two_step_contraction (a b : ℕ) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |evalCFWithTail [a, b] x - evalCFWithTail [a, b] y| ≤ |x - y| / 4 := by
  simp only [evalCFWithTail]
  have hbx : (2 : ℝ) ≤ (b : ℝ) * x + 1 := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hby : (2 : ℝ) ≤ (b : ℝ) * y + 1 := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hx0 : x ≠ 0 := by linarith
  have hy0 : y ≠ 0 := by linarith
  have hden1 : (b : ℝ) + x⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hden2 : (b : ℝ) + y⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hid : ((a : ℝ) + ((b : ℝ) + x⁻¹)⁻¹) - ((a : ℝ) + ((b : ℝ) + y⁻¹)⁻¹) =
      (x - y) / (((b : ℝ) * x + 1) * ((b : ℝ) * y + 1)) := by
    field_simp
    ring
  have hdenpos : 0 < ((b : ℝ) * x + 1) * ((b : ℝ) * y + 1) := by positivity
  rw [hid, abs_div, abs_of_pos hdenpos]
  have h4 : (4 : ℝ) ≤ ((b : ℝ) * x + 1) * ((b : ℝ) * y + 1) := by nlinarith
  exact div_le_div_of_nonneg_left (abs_nonneg (x - y)) (by norm_num) h4

lemma evalCFWithTail_contraction_even (k : ℕ) (u : List ℕ) (hlen : u.length = 2 * k)
    (hpos : ∀ a ∈ u, 1 ≤ a) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |evalCFWithTail u x - evalCFWithTail u y| ≤ |x - y| / (4 : ℝ) ^ k := by
  induction k generalizing u x y with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [evalCFWithTail]
  | succ k ih =>
    rcases u with _ | ⟨a, _ | ⟨b, u'⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hlen' : u'.length = 2 * k := by simp at hlen; omega
      have hpos' : ∀ z ∈ u', 1 ≤ z := fun z hz => hpos z (by simp [hz])
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      have hx' : 1 ≤ evalCFWithTail u' x := evalCFWithTail_ge_one u' hpos' hx
      have hy' : 1 ≤ evalCFWithTail u' y := evalCFWithTail_ge_one u' hpos' hy
      have h1 : evalCFWithTail (a :: b :: u') x = evalCFWithTail [a, b] (evalCFWithTail u' x) := rfl
      have h2 : evalCFWithTail (a :: b :: u') y = evalCFWithTail [a, b] (evalCFWithTail u' y) := rfl
      rw [h1, h2]
      have hc2 := evalCFWithTail_two_step_contraction a b ha hb hx' hy'
      have ihk := ih u' hlen' hpos' hx hy
      calc |evalCFWithTail [a, b] (evalCFWithTail u' x) - evalCFWithTail [a, b] (evalCFWithTail u' y)|
          ≤ |evalCFWithTail u' x - evalCFWithTail u' y| / 4 := hc2
        _ ≤ (|x - y| / (4 : ℝ) ^ k) / 4 := div_le_div_of_nonneg_right ihk (by norm_num)
        _ = |x - y| / (4 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]

lemma evalFinCF_append_eq_evalCFWithTail (u : List ℕ) {v : List ℕ} (hv : v ≠ []) :
    (evalFinCF (u ++ v) : ℝ) = evalCFWithTail u (evalFinCF v : ℝ) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have huv : u ++ v ≠ [] := List.append_ne_nil_of_right_ne_nil u hv
    rw [List.cons_append, evalFinCF_cons_ne_nil a huv]
    push_cast
    rw [ih]
    rfl

/-- Rational outer lower bound `mRat d` for `[d; a₁, a₂, ...]` (`d ∈ {1, 2, 3, 4}`) under
`AdmissiblePair` (`1` followed by `{1, 2, 3, 4}`, `2` followed by `{1, 2}`, and `3, 4` followed
only by `1`).

The rational constants `[mRat d, MRat d]` are chosen as strict rational outer approximations
(with `10⁻⁷` self-consistency margin in `mRat_strict_margin`) to the exact extremal periodic
admissible continued fractions:
- `d = 1`: min `[1; 4, 1, 4, ...] = (1 + √2) / 2 ≈ 1.20710678...`,
  max `[1; 1, 4, 1, 4, ...] = 2√2 - 1 ≈ 1.82842712...`;
- `d = 2`: min `[2; 2, 1, 4, 1, 4, ...] = 2 + √2 / 4 ≈ 2.35355339...`,
  max `[2; 1, 4, 1, 4, ...] = 2√2 ≈ 2.82842712...`;
- `d ∈ {3, 4}`: min `[d; 1, 1, 4, 1, 4, ...] = d + (2√2 + 1) / 7 ≈ d + 0.54691816...`,
  max `[d; 1, 4, 1, 4, ...] = (d - 2) + 2√2 ≈ (d - 1) + 0.82842712...`.
These tight `10⁻⁶`-scale envelopes allow `GapCertificate.checkNoSurvivors` to eliminate all
admissible centered windows intersecting `(6.008, 6.011)` within `9` outward expansion steps. -/
def mRat : ℕ → ℚ
  | 1 => 1207106 / 1000000
  | 2 => 2353553 / 1000000
  | 3 => 3546917 / 1000000
  | 4 => 4546917 / 1000000
  | _ => 1

/-- Rational outer upper bound `MRat d` for `[d; a₁, a₂, ...]` (`d ∈ {1, 2, 3, 4}`). -/
def MRat : ℕ → ℚ
  | 1 => 1828429 / 1000000
  | 2 => 2828429 / 1000000
  | 3 => 3828429 / 1000000
  | 4 => 4828429 / 1000000
  | _ => 5

/-- Outer interval `[lo, hi]` for the tail after digit `d` (`1 ≤ d ≤ 4`). -/
def minTailRat (d : ℕ) : ℚ × ℚ :=
  match d with
  | 1 => (mRat 1, MRat 4)
  | 2 => (mRat 1, MRat 2)
  | 3 => (mRat 1, MRat 1)
  | 4 => (mRat 1, MRat 1)
  | _ => (1, 5)

lemma mRat_self_consistent (a b : ℕ) (_ha : 1 ≤ a) (_ha4 : a ≤ 4) (hadm : AdmissiblePair a b) :
    mRat a ≤ (a : ℚ) + (MRat b)⁻¹ ∧ (a : ℚ) + (mRat b)⁻¹ ≤ MRat a := by
  rcases hadm with ⟨rfl, hb1, hb4⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases b <;> norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]

lemma mRat_strict_margin (a b : ℕ) (_ha : 1 ≤ a) (_ha4 : a ≤ 4) (hadm : AdmissiblePair a b) :
    mRat a + 1 / 10000000 ≤ (a : ℚ) + (MRat b)⁻¹ ∧
    (a : ℚ) + (mRat b)⁻¹ ≤ MRat a - 1 / 10000000 := by
  rcases hadm with ⟨rfl, hb1, hb4⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases b <;> norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]
  · norm_num [mRat, MRat]

lemma mRat_le_MRat (d : ℕ) : mRat d ≤ MRat d := by
  rcases Nat.lt_trichotomy d 1 with h0 | h1 | hgt
  · have : d = 0 := by omega
    subst this; norm_num [mRat, MRat]
  · subst h1; norm_num [mRat, MRat]
  · rcases le_or_gt d 4 with hle4 | hgt4
    · interval_cases d <;> norm_num [mRat, MRat]
    · simp only [mRat, MRat]
      rcases d with _ | _ | _ | _ | _ | k <;> try omega
      norm_num

lemma one_le_mRat (d : ℕ) : (1 : ℚ) ≤ mRat d := by
  rcases Nat.lt_trichotomy d 1 with h0 | h1 | hgt
  · have : d = 0 := by omega
    subst this; norm_num [mRat]
  · subst h1; norm_num [mRat]
  · rcases le_or_gt d 4 with hle4 | hgt4
    · interval_cases d <;> norm_num [mRat]
    · simp only [mRat]
      rcases d with _ | _ | _ | _ | _ | k <;> try omega
      norm_num

lemma MRat_le_five (d : ℕ) (hd4 : d ≤ 4) : MRat d ≤ 5 := by
  interval_cases d <;> norm_num [MRat]

lemma evalCFWithTail_mem_mRat_MRat_chain {d : ℕ} {u : List ℕ}
    (hu_pos : ∀ x ∈ d :: u, 1 ≤ x ∧ x ≤ 4)
    (hu_adm : AdjChain (d :: u))
    {t : ℝ} (ht_lo : (mRat 1 : ℝ) ≤ t)
    (ht_hi : t ≤ (MRat 1 : ℝ)) :
    (mRat d : ℝ) ≤ evalCFWithTail (d :: u) t ∧
    evalCFWithTail (d :: u) t ≤ (MRat d : ℝ) := by
  induction u generalizing d with
  | nil =>
    have hd_pos := hu_pos d (by simp)
    have hadm : AdmissiblePair d 1 := by
      rcases hd_pos with ⟨hd1, hd4⟩
      interval_cases d <;> simp [AdmissiblePair]
    have hmsc := mRat_self_consistent d 1 hd_pos.1 hd_pos.2 hadm
    have hm1 : (0 : ℝ) < (mRat 1 : ℝ) := by norm_num [mRat]
    have hM1 : (0 : ℝ) < (MRat 1 : ℝ) := by norm_num [MRat]
    have hmscR1 : (mRat d : ℝ) ≤ (d : ℝ) + ((MRat 1 : ℝ))⁻¹ := by exact_mod_cast hmsc.1
    have hmscR2 : (d : ℝ) + ((mRat 1 : ℝ))⁻¹ ≤ (MRat d : ℝ) := by exact_mod_cast hmsc.2
    have hinv1 : ((MRat 1 : ℝ))⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) ht_hi
    have hinv2 : t⁻¹ ≤ ((mRat 1 : ℝ))⁻¹ := inv_anti₀ hm1 ht_lo
    change (mRat d : ℝ) ≤ (d : ℝ) + t⁻¹ ∧ (d : ℝ) + t⁻¹ ≤ (MRat d : ℝ)
    constructor <;> linarith
  | cons b v ih =>
    have hb_pos : ∀ x ∈ b :: v, 1 ≤ x ∧ x ≤ 4 :=
      fun x hx => hu_pos x (List.mem_cons_of_mem d hx)
    simp only [AdjChain] at hu_adm
    have ih' := ih hb_pos hu_adm.2
    have hm1 : (0 : ℝ) < (mRat b : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num) (one_le_mRat b)
    have hd_pos := hu_pos d (by simp)
    have hmsc := mRat_self_consistent d b hd_pos.1 hd_pos.2 hu_adm.1
    have hmscR1 : (mRat d : ℝ) ≤ (d : ℝ) + ((MRat b : ℝ))⁻¹ := by exact_mod_cast hmsc.1
    have hmscR2 : (d : ℝ) + ((mRat b : ℝ))⁻¹ ≤ (MRat d : ℝ) := by exact_mod_cast hmsc.2
    have hinv1 : ((MRat b : ℝ))⁻¹ ≤ (evalCFWithTail (b :: v) t)⁻¹ :=
      inv_anti₀ (by linarith) ih'.2
    have hinv2 : (evalCFWithTail (b :: v) t)⁻¹ ≤ ((mRat b : ℝ))⁻¹ :=
      inv_anti₀ hm1 ih'.1
    change (mRat d : ℝ) ≤ (d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹ ∧
      (d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹ ≤ (MRat d : ℝ)
    constructor <;> linarith

lemma evalCFWithTail_mem_mRat_MRat_margin {d b : ℕ} {v : List ℕ}
    (hu_pos : ∀ x ∈ d :: b :: v, 1 ≤ x ∧ x ≤ 4)
    (hu_adm : AdjChain (d :: b :: v))
    {t : ℝ} (ht_lo : (mRat 1 : ℝ) ≤ t) (ht_hi : t ≤ (MRat 1 : ℝ)) :
    (mRat d : ℝ) + 1 / 10000000 ≤ evalCFWithTail (d :: b :: v) t ∧
    evalCFWithTail (d :: b :: v) t ≤ (MRat d : ℝ) - 1 / 10000000 := by
  have hb_pos : ∀ x ∈ b :: v, 1 ≤ x ∧ x ≤ 4 :=
    fun x hx => hu_pos x (List.mem_cons_of_mem d hx)
  simp only [AdjChain] at hu_adm
  have ih' := evalCFWithTail_mem_mRat_MRat_chain hb_pos hu_adm.2 ht_lo ht_hi
  have hm1 : (0 : ℝ) < (mRat b : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (one_le_mRat b)
  have hd_pos := hu_pos d (by simp)
  have hmsc := mRat_strict_margin d b hd_pos.1 hd_pos.2 hu_adm.1
  have hmscR1 : (mRat d : ℝ) + 1 / 10000000 ≤ (d : ℝ) + ((MRat b : ℝ))⁻¹ := by
    have h := (show ((mRat d + 1 / 10000000 : ℚ) : ℝ) ≤ (((d : ℚ) + (MRat b)⁻¹ : ℚ) : ℝ) from
      by exact_mod_cast hmsc.1)
    push_cast at h
    exact h
  have hmscR2 : (d : ℝ) + ((mRat b : ℝ))⁻¹ ≤ (MRat d : ℝ) - 1 / 10000000 := by
    have h := (show (((d : ℚ) + (mRat b)⁻¹ : ℚ) : ℝ) ≤ ((MRat d - 1 / 10000000 : ℚ) : ℝ) from
      by exact_mod_cast hmsc.2)
    push_cast at h
    exact h
  have hinv1 : ((MRat b : ℝ))⁻¹ ≤ (evalCFWithTail (b :: v) t)⁻¹ :=
    inv_anti₀ (by linarith) ih'.2
  have hinv2 : (evalCFWithTail (b :: v) t)⁻¹ ≤ ((mRat b : ℝ))⁻¹ :=
    inv_anti₀ hm1 ih'.1
  change (mRat d : ℝ) + 1 / 10000000 ≤ (d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹ ∧
    (d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹ ≤ (MRat d : ℝ) - 1 / 10000000
  constructor <;> linarith

lemma evalCFWithTail_mem_mRat_MRat_of_prefix30 {d : ℕ} {u : List ℕ} (hlen : u.length = 30)
    (hu_pos : ∀ x ∈ d :: u, 1 ≤ x ∧ x ≤ 4)
    (hu_adm : AdjChain (d :: u))
    {t : ℝ} (ht1 : 1 ≤ t) (ht5 : t ≤ 5) :
    (mRat d : ℝ) ≤ evalCFWithTail (d :: u) t ∧
    evalCFWithTail (d :: u) t ≤ (MRat d : ℝ) := by
  rcases u with _ | ⟨b, v⟩
  · simp at hlen
  · have ht₀_lo : (mRat 1 : ℝ) ≤ (mRat 1 : ℝ) := le_rfl
    have ht₀_hi : (mRat 1 : ℝ) ≤ (MRat 1 : ℝ) := by exact_mod_cast mRat_le_MRat 1
    have hmargin := evalCFWithTail_mem_mRat_MRat_margin hu_pos hu_adm ht₀_lo ht₀_hi
    have ht₀1 : (1 : ℝ) ≤ (mRat 1 : ℝ) := by exact_mod_cast one_le_mRat 1
    have ht₀5 : (mRat 1 : ℝ) ≤ 5 := by norm_num [mRat]
    have hcontr := evalCFWithTail_contraction_even 15 (b :: v) (by simp at hlen ⊢; exact hlen)
      (fun x hx => (hu_pos x (List.mem_cons_of_mem d hx)).1) ht1 ht₀1
    have hbv1 : 1 ≤ evalCFWithTail (b :: v) t :=
      evalCFWithTail_ge_one (b :: v) (fun x hx => (hu_pos x (List.mem_cons_of_mem d hx)).1) ht1
    have hbv0 : 1 ≤ evalCFWithTail (b :: v) (mRat 1 : ℝ) :=
      evalCFWithTail_ge_one (b :: v) (fun x hx => (hu_pos x (List.mem_cons_of_mem d hx)).1) ht₀1
    have hstep : |evalCFWithTail (d :: b :: v) t - evalCFWithTail (d :: b :: v) (mRat 1 : ℝ)| ≤
        |evalCFWithTail (b :: v) t - evalCFWithTail (b :: v) (mRat 1 : ℝ)| := by
      have h1 : evalCFWithTail (d :: b :: v) t = (d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹ := rfl
      have h2 : evalCFWithTail (d :: b :: v) (mRat 1 : ℝ) =
          (d : ℝ) + (evalCFWithTail (b :: v) (mRat 1 : ℝ))⁻¹ := rfl
      rw [h1, h2]
      have hsub : ((d : ℝ) + (evalCFWithTail (b :: v) t)⁻¹) -
          ((d : ℝ) + (evalCFWithTail (b :: v) (mRat 1 : ℝ))⁻¹) =
          (evalCFWithTail (b :: v) (mRat 1 : ℝ) - evalCFWithTail (b :: v) t) /
          (evalCFWithTail (b :: v) t * evalCFWithTail (b :: v) (mRat 1 : ℝ)) := by
        field_simp
        ring
      have hden : 0 < evalCFWithTail (b :: v) t * evalCFWithTail (b :: v) (mRat 1 : ℝ) := by
        nlinarith
      have hden1 : (1 : ℝ) ≤ evalCFWithTail (b :: v) t * evalCFWithTail (b :: v) (mRat 1 : ℝ) := by
        nlinarith
      rw [hsub, abs_div, abs_sub_comm, abs_of_pos hden]
      exact div_le_self (abs_nonneg _) hden1
    have hdiff : |t - (mRat 1 : ℝ)| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith
    have hpow : (4 : ℝ) / (4 : ℝ) ^ 15 ≤ 1 / 10000000 := by norm_num
    have herr : |evalCFWithTail (d :: b :: v) t - evalCFWithTail (d :: b :: v) (mRat 1 : ℝ)| ≤
        1 / 10000000 := by
      calc |evalCFWithTail (d :: b :: v) t - evalCFWithTail (d :: b :: v) (mRat 1 : ℝ)|
          ≤ |evalCFWithTail (b :: v) t - evalCFWithTail (b :: v) (mRat 1 : ℝ)| := hstep
        _ ≤ |t - (mRat 1 : ℝ)| / (4 : ℝ) ^ 15 := hcontr
        _ ≤ 4 / (4 : ℝ) ^ 15 := div_le_div_of_nonneg_right hdiff (by positivity)
        _ ≤ 1 / 10000000 := hpow
    rw [abs_le] at herr
    constructor <;> linarith

/-- Rational interval evaluator for a finite admissible word `u` (`evalWordRat u = (lo, hi)`). -/
def evalWordRat : List ℕ → ℚ × ℚ
  | [] => (1, 5)
  | [d] =>
    let p := minTailRat d
    ((d : ℚ) + p.2⁻¹, (d : ℚ) + p.1⁻¹)
  | a :: b :: t =>
    let p := evalWordRat (b :: t)
    ((a : ℚ) + p.2⁻¹, (a : ℚ) + p.1⁻¹)

lemma evalWordRat_pos {u : List ℕ} (hu : u ≠ []) (hpos : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 4) :
    (1 : ℚ) ≤ (evalWordRat u).1 ∧ (evalWordRat u).1 ≤ (evalWordRat u).2 := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      have ha := hpos a (by simp)
      rcases ha with ⟨ha1, ha4⟩
      interval_cases a <;> norm_num [evalWordRat, minTailRat, mRat, MRat]
    | cons b s =>
      have ih' := ih (List.cons_ne_nil b s) (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast (hpos a (by simp)).1
      simp only [evalWordRat]
      have hpos1 : (0 : ℚ) < (evalWordRat (b :: s)).1 := lt_of_lt_of_le (by norm_num) ih'.1
      have hpos2 : (0 : ℚ) < (evalWordRat (b :: s)).2 := lt_of_lt_of_le hpos1 ih'.2
      have hinv1 : 0 ≤ ((evalWordRat (b :: s)).2)⁻¹ := inv_nonneg.mpr (le_of_lt hpos2)
      have hinv2 : ((evalWordRat (b :: s)).2)⁻¹ ≤ ((evalWordRat (b :: s)).1)⁻¹ :=
        inv_anti₀ hpos1 ih'.2
      constructor <;> linarith

lemma minTailRat_mem_of_admissible {a b : ℕ} (_ha1 : 1 ≤ a) (_ha4 : a ≤ 4)
    (hadm : AdmissiblePair a b) :
    (minTailRat a).1 ≤ mRat b ∧ MRat b ≤ (minTailRat a).2 := by
  rcases hadm with ⟨rfl, hb1, hb4⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · interval_cases b <;> norm_num [minTailRat, mRat, MRat]
  · norm_num [minTailRat, mRat, MRat]
  · norm_num [minTailRat, mRat, MRat]
  · norm_num [minTailRat, mRat, MRat]
  · norm_num [minTailRat, mRat, MRat]

lemma evalCFWithTail_mem_evalWordRat {u : List ℕ} (hu : u ≠ [])
    (hpos : ∀ x ∈ u, 1 ≤ x ∧ x ≤ 4)
    {t : ℝ}
    (ht_lo : ((minTailRat (u.getLast hu)).1 : ℝ) ≤ t)
    (ht_hi : t ≤ ((minTailRat (u.getLast hu)).2 : ℝ)) :
    ((evalWordRat u).1 : ℝ) ≤ evalCFWithTail u t ∧
    evalCFWithTail u t ≤ ((evalWordRat u).2 : ℝ) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a v ih =>
    cases v with
    | nil =>
      simp only [List.getLast_singleton] at ht_lo ht_hi
      have ha := hpos a (by simp)
      have hp_pos : (0 : ℝ) < ((minTailRat a).1 : ℝ) := by
        rcases ha with ⟨ha1, ha4⟩
        interval_cases a <;> norm_num [minTailRat, mRat]
      have hp_le : ((minTailRat a).1 : ℝ) ≤ ((minTailRat a).2 : ℝ) := by
        rcases ha with ⟨ha1, ha4⟩
        interval_cases a <;> norm_num [minTailRat, mRat, MRat]
      simp only [evalWordRat, evalCFWithTail]
      push_cast
      have hinv1 : (((minTailRat a).2 : ℝ))⁻¹ ≤ t⁻¹ := inv_anti₀ (by linarith) ht_hi
      have hinv2 : t⁻¹ ≤ (((minTailRat a).1 : ℝ))⁻¹ := inv_anti₀ hp_pos ht_lo
      constructor <;> linarith
    | cons b s =>
      have hbs : b :: s ≠ [] := List.cons_ne_nil b s
      have hlast : (a :: b :: s).getLast hu = (b :: s).getLast hbs := List.getLast_cons hbs
      rw [hlast] at ht_lo ht_hi
      have ih' := ih hbs (fun x hx => hpos x (List.mem_cons_of_mem a hx)) ht_lo ht_hi
      have hwr := evalWordRat_pos hbs (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have h1 : (0 : ℝ) < ((evalWordRat (b :: s)).1 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num) hwr.1
      have h_eval : evalCFWithTail (a :: b :: s) t = (a : ℝ) + (evalCFWithTail (b :: s) t)⁻¹ := rfl
      have h_wr1 : ((evalWordRat (a :: b :: s)).1 : ℝ) =
          (a : ℝ) + (((evalWordRat (b :: s)).2 : ℝ))⁻¹ := by
        simp only [evalWordRat]; push_cast; rfl
      have h_wr2 : ((evalWordRat (a :: b :: s)).2 : ℝ) =
          (a : ℝ) + (((evalWordRat (b :: s)).1 : ℝ))⁻¹ := by
        simp only [evalWordRat]; push_cast; rfl
      rw [h_eval, h_wr1, h_wr2]
      have hinv1 : (((evalWordRat (b :: s)).2 : ℝ))⁻¹ ≤ (evalCFWithTail (b :: s) t)⁻¹ :=
        inv_anti₀ (by linarith) ih'.2
      have hinv2 : (evalCFWithTail (b :: s) t)⁻¹ ≤ (((evalWordRat (b :: s)).1 : ℝ))⁻¹ :=
        inv_anti₀ h1 ih'.1
      constructor <;> linarith

end TruthMines.Results.OneDimDirichletSpectrum
