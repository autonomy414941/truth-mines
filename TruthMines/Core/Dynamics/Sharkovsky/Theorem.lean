/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import TruthMines.Core.Dynamics.Sharkovsky.Order
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import TruthMines.Core.Dynamics.Sharkovsky.OddPeriod
import TruthMines.Core.Dynamics.Sharkovsky.OrbitGraph

/-!
# Sharkovsky's Theorem

This module proves the **Sharkovsky forcing theorem** (Sharkovsky 1964; Katok–Hasselblatt 1995,
Theorem 15.3.1; Burns–Hasselblatt 2011) for continuous self-maps of `ℝ` and of compact real
intervals `[a, b]` (the period-forcing direction; the realization converse that every upper set is a
period set, Burns–Hasselblatt Theorems 1.1–1.2, is not included here):

* `sharkovsky`: if `f : ℝ → ℝ` is continuous, `x : ℝ` has `Function.minimalPeriod f x = m`,
  and `sharkovskyLE m n`, then there exists `y : ℝ` with `Function.minimalPeriod f y = n`.
* `sharkovsky_order`: the same statement formulated using the `LinearOrder` instance on
  `SharkovskyOrder`.
* `sharkovsky_nat`: convenience formulation for positive natural numbers `m, n : ℕ`.
* `sharkovsky_Icc`: Sharkovsky's theorem for a continuous map `f : ℝ → ℝ` mapping a
  nonempty compact interval `Set.Icc a b` into itself.
* `period_three_implies_all_periods_Icc`: the periodic-point half of the Li–Yorke Period-3 Theorem on `Set.Icc a b`.

## Proof Outline

Combining `exists_minimalPeriod_of_odd` (from `OddPeriod`), `exists_minimalPeriod_two_of_four`
and `exists_minimalPeriod_one_of_ge_two` (from `OrbitGraph`), and Mathlib's
`Function.minimalPeriod_iterate_eq_div_gcd`:

1. **Iterate lifting:** If `minimalPeriod (f^[2 ^ k]) y = r` with `0 < r`, then
   `minimalPeriod f y = 2 ^ j * r` for some `j ≤ k`, and if `Even r` then `j = k`.
2. **Powers-of-2 descent (`exists_minimalPeriod_two_pow_of_ge`):** If `minimalPeriod f x = 2 ^ k`
   and `l ≤ k`, downward induction reduces `2 ^ k → 2 ^ (k - 1)` by applying period-4-implies-2
   to `f^[2 ^ (k - 2)]` (and period-2-implies-1 at `k = 1`).
3. **General case (`sharkovsky`):** Factor `m = 2 ^ k * q`, `n = 2 ^ l * s` with `q, s` odd.
   Apply `exists_minimalPeriod_of_odd` to `f^[2 ^ k]` (which has odd minimal period `q ≥ 3`
   when `q ≠ 1`), lift periods back to `f`, and use powers-of-2 descent when `s = 1`.
4. **Compact interval (`sharkovsky_Icc`):** Extend `f` to `g z = f (max a (min b z))` on `ℝ`;
   every periodic point of `g` lies in `Icc a b`, where iterates of `g` coincide with `f`.
-/

set_option autoImplicit false

open Function Set

namespace TruthMines.Core.Dynamics.Sharkovsky

@[expose] public section

section IterateLifting

/-- If `x` has minimal period `2 ^ k * q` under `f`, then `x` has minimal period `q` under
`f^[2 ^ k]`. -/
lemma minimalPeriod_iterate_two_pow {α : Type*} {f : α → α} {x : α} {k q : ℕ}
    (hper : minimalPeriod f x = 2 ^ k * q) :
    minimalPeriod (f^[2 ^ k]) x = q := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [minimalPeriod_iterate_eq_div_gcd (Nat.ne_of_gt hpos), hper,
    Nat.gcd_eq_right (dvd_mul_right (2 ^ k) q), Nat.mul_div_cancel_left q hpos]

/-- If `y` has minimal period `r` under `f^[2 ^ k]`, then its minimal period under `f`
has the form `2 ^ j * r` for some `j ≤ k`. -/
lemma minimalPeriod_of_iterate_two_pow {α : Type*} {f : α → α} {y : α} {k r : ℕ}
    (hper : minimalPeriod (f^[2 ^ k]) y = r) :
    ∃ j ≤ k, minimalPeriod f y = 2 ^ j * r := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : minimalPeriod f y / Nat.gcd (minimalPeriod f y) (2 ^ k) = r := by
    rw [← minimalPeriod_iterate_eq_div_gcd (Nat.ne_of_gt hpos), hper]
  have hmul : Nat.gcd (minimalPeriod f y) (2 ^ k) * r = minimalPeriod f y := by
    rw [← hdiv, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right (minimalPeriod f y) (2 ^ k))
  exact ⟨j, hjk, by rw [← hmul, hj]⟩

/-- If `y` has **even** minimal period `r` under `f^[2 ^ k]`, then its minimal period
under `f` is exactly `2 ^ k * r`. -/
lemma minimalPeriod_of_iterate_two_pow_even {α : Type*} {f : α → α} {y : α} {k r : ℕ}
    (heven : Even r) (hper : minimalPeriod (f^[2 ^ k]) y = r) :
    minimalPeriod f y = 2 ^ k * r := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : minimalPeriod f y / Nat.gcd (minimalPeriod f y) (2 ^ k) = r := by
    rw [← minimalPeriod_iterate_eq_div_gcd (Nat.ne_of_gt hpos), hper]
  have hmul : Nat.gcd (minimalPeriod f y) (2 ^ k) * r = minimalPeriod f y := by
    rw [← hdiv, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  obtain ⟨j, hjk, hj⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right (minimalPeriod f y) (2 ^ k))
  have hjk_eq : j = k := by
    by_contra hne
    have hj_lt : j + 1 ≤ k := by omega
    obtain ⟨t, ht⟩ := heven
    have hdvd_d : 2 ^ (j + 1) ∣ minimalPeriod f y := by
      refine ⟨t, ?_⟩
      rw [← hmul, hj, pow_succ, ht]
      ring
    have hdvd_k : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj_lt
    have hdvd_g : 2 ^ (j + 1) ∣ 2 ^ j := hj ▸ Nat.dvd_gcd hdvd_d hdvd_k
    have hle : 2 ^ (j + 1) ≤ 2 ^ j := Nat.le_of_dvd (Nat.two_pow_pos j) hdvd_g
    have hgt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
    omega
  rw [← hmul, hj, hjk_eq]

/-- Powers-of-2 descent: if a continuous map `f : ℝ → ℝ` has a point of minimal period `2 ^ k`,
then `f` has a point of minimal period `2 ^ l` for every `l ≤ k`. -/
theorem exists_minimalPeriod_two_pow_of_ge {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ k : ℕ, ∀ {x : ℝ}, minimalPeriod f x = 2 ^ k →
      ∀ l ≤ k, ∃ y, minimalPeriod f y = 2 ^ l := by
  intro k
  induction k with
  | zero =>
      intro x hx l hl
      have hl0 : l = 0 := by omega
      subst hl0
      exact ⟨x, hx⟩
  | succ k ih =>
      intro x hx l hl
      by_cases hlk : l = k + 1
      · subst hlk; exact ⟨x, hx⟩
      · have hle : l ≤ k := by omega
        cases k with
        | zero =>
            have hl0 : l = 0 := by omega
            subst hl0
            exact exists_minimalPeriod_one_of_ge_two hf (by simp) hx
        | succ k' =>
            let g := f^[2 ^ k']
            have hg : Continuous g := hf.iterate (2 ^ k')
            have hgx : minimalPeriod g x = 4 := by
              apply minimalPeriod_iterate_two_pow
              rw [hx]
              ring
            obtain ⟨y, hgy⟩ := exists_minimalPeriod_two_of_four hg hgx
            have hfy : minimalPeriod f y = 2 ^ (k' + 1) := by
              have := minimalPeriod_of_iterate_two_pow_even ⟨1, rfl⟩ hgy
              rw [this, pow_succ]
            exact ih hfy l hle

/-- Lifting helper: if `f` has minimal period `2 ^ j * s` with odd `s ≥ 3`, then for every
`l > j`, `f` has a point of minimal period `2 ^ l * s`. -/
private lemma exists_minimalPeriod_mul_two_pow_of_lt {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} {j l s : ℕ} (hs3 : 3 ≤ s) (hsodd : Odd s) (hjl : j < l)
    (hper : minimalPeriod f x = 2 ^ j * s) :
    ∃ y, minimalPeriod f y = 2 ^ l * s := by
  let g := f^[2 ^ j]
  have hg : Continuous g := hf.iterate (2 ^ j)
  have hgx : minimalPeriod g x = s := minimalPeriod_iterate_two_pow hper
  let r := 2 ^ (l - j) * s
  have hlj_pos : 1 ≤ l - j := by omega
  have hr_even : Even r := by
    refine ⟨2 ^ (l - j - 1) * s, ?_⟩
    have hpow : 2 ^ (l - j) = 2 * 2 ^ (l - j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hlj_pos]
    dsimp only [r]
    rw [hpow]
    ring
  have hr_ge2 : 2 ≤ r := by
    have h1 : 2 ≤ 2 ^ (l - j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (l - j) := Nat.pow_le_pow_right (by omega) hlj_pos
    have h2 : 1 ≤ s := by omega
    dsimp only [r]
    nlinarith
  obtain ⟨y, hgy⟩ := exists_minimalPeriod_of_odd hg hs3 hsodd hgx r (Or.inr (Or.inl ⟨hr_ge2, hr_even⟩))
  refine ⟨y, ?_⟩
  have hfy := minimalPeriod_of_iterate_two_pow_even hr_even hgy
  rw [hfy]
  dsimp only [r]
  rw [← mul_assoc, ← pow_add]
  have hsum : j + (l - j) = l := by omega
  rw [hsum]

end IterateLifting

section MainTheorem

/-- **Sharkovsky's Forcing Theorem** (Sharkovsky 1964; Katok–Hasselblatt 1995, Theorem 15.3.1;
Burns–Hasselblatt 2011): if a continuous map `f : ℝ → ℝ` has a periodic point of minimal
period `m : ℕ+`, and `m ≼ n` in the Sharkovsky order (`sharkovskyLE m n`), then `f` has a
periodic point of minimal period `n`. -/
theorem sharkovsky {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {m n : ℕ+}
    (hper : minimalPeriod f x = (m : ℕ)) (hle : sharkovskyLE m n) :
    ∃ y : ℝ, minimalPeriod f y = (n : ℕ) := by
  set k := (m : ℕ).factorization 2
  set q := ordCompl[2] (m : ℕ)
  set l := (n : ℕ).factorization 2
  set s := ordCompl[2] (n : ℕ)
  have hm_eq : (m : ℕ) = 2 ^ k * q := (Nat.ordProj_mul_ordCompl_eq_self (m : ℕ) 2).symm
  have hn_eq : (n : ℕ) = 2 ^ l * s := (Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2).symm
  have hq_odd : Odd q := odd_ordCompl_two m
  have hs_odd : Odd s := odd_ordCompl_two n
  have hper' : minimalPeriod f x = 2 ^ k * q := hper.trans hm_eq
  rw [hn_eq]
  have hle' : (q = 1 ∧ s = 1 ∧ l ≤ k) ∨ (q ≠ 1 ∧ s = 1) ∨
      (q ≠ 1 ∧ s ≠ 1 ∧ (k < l ∨ (k = l ∧ q ≤ s))) := hle
  rcases hle' with ⟨hq1, hs1, hlk⟩ | ⟨hq1, hs1⟩ | ⟨hq1, hs1, hkl | ⟨hkeq, hqs⟩⟩
  · -- Case 1: `q = 1`, `s = 1`, `l ≤ k` (powers of 2).
    rw [hq1, mul_one] at hper'
    rw [hs1, mul_one]
    exact exists_minimalPeriod_two_pow_of_ge hf k hper' l hlk
  · -- Case 2: `q ≥ 3`, `s = 1` (so `n = 2 ^ l`).
    have hq3 : 3 ≤ q := three_le_ordCompl_two_of_ne_one hq1
    rw [hs1, mul_one]
    let g := f^[2 ^ k]
    have hg : Continuous g := hf.iterate (2 ^ k)
    have hgx : minimalPeriod g x = q := minimalPeriod_iterate_two_pow hper'
    have h2l_even : Even (2 ^ (l + 1)) := ⟨2 ^ l, by rw [pow_succ]; ring⟩
    have h2l_ge2 : 2 ≤ 2 ^ (l + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨y, hgy⟩ := exists_minimalPeriod_of_odd hg hq3 hq_odd hgx (2 ^ (l + 1))
      (Or.inr (Or.inl ⟨h2l_ge2, h2l_even⟩))
    have hfy : minimalPeriod f y = 2 ^ (k + (l + 1)) := by
      have := minimalPeriod_of_iterate_two_pow_even h2l_even hgy
      rw [this, ← pow_add]
    exact exists_minimalPeriod_two_pow_of_ge hf (k + (l + 1)) hfy l (by omega)
  · -- Case 3a: `q ≥ 3`, `s ≥ 3`, `k < l`.
    have hq3 : 3 ≤ q := three_le_ordCompl_two_of_ne_one hq1
    have hs3 : 3 ≤ s := three_le_ordCompl_two_of_ne_one hs1
    let g := f^[2 ^ k]
    have hg : Continuous g := hf.iterate (2 ^ k)
    have hgx : minimalPeriod g x = q := minimalPeriod_iterate_two_pow hper'
    let r := 2 ^ (l - k) * s
    have hlk_pos : 1 ≤ l - k := by omega
    have hr_even : Even r := by
      refine ⟨2 ^ (l - k - 1) * s, ?_⟩
      have hpow : 2 ^ (l - k) = 2 * 2 ^ (l - k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hlk_pos]
      dsimp only [r]
      rw [hpow]
      ring
    have hr_ge2 : 2 ≤ r := by
      have h1 : 2 ≤ 2 ^ (l - k) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (l - k) := Nat.pow_le_pow_right (by omega) hlk_pos
      dsimp only [r]
      nlinarith
    obtain ⟨y, hgy⟩ := exists_minimalPeriod_of_odd hg hq3 hq_odd hgx r (Or.inr (Or.inl ⟨hr_ge2, hr_even⟩))
    refine ⟨y, ?_⟩
    have hfy := minimalPeriod_of_iterate_two_pow_even hr_even hgy
    rw [hfy]
    dsimp only [r]
    rw [← mul_assoc, ← pow_add]
    have hsum : k + (l - k) = l := by omega
    rw [hsum]
  · -- Case 3b: `q ≥ 3`, `s ≥ 3`, `k = l`, `q ≤ s`.
    have hq3 : 3 ≤ q := three_le_ordCompl_two_of_ne_one hq1
    have hs3 : 3 ≤ s := three_le_ordCompl_two_of_ne_one hs1
    let g := f^[2 ^ k]
    have hg : Continuous g := hf.iterate (2 ^ k)
    have hgx : minimalPeriod g x = q := minimalPeriod_iterate_two_pow hper'
    obtain ⟨y, hgy⟩ := exists_minimalPeriod_of_odd hg hq3 hq_odd hgx s (Or.inr (Or.inr ⟨hqs, hs_odd⟩))
    obtain ⟨j, hjk, hfy⟩ := minimalPeriod_of_iterate_two_pow hgy
    by_cases hjeq : j = k
    · exact ⟨y, by rw [hfy, hjeq, hkeq]⟩
    · exact exists_minimalPeriod_mul_two_pow_of_lt hf hs3 hs_odd (by omega) hfy

/-- Sharkovsky's Theorem phrased using the `LinearOrder` on `SharkovskyOrder`. -/
theorem sharkovsky_order {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {a b : SharkovskyOrder}
    (hper : minimalPeriod f x = (a.val : ℕ)) (hle : a ≤ b) :
    ∃ y : ℝ, minimalPeriod f y = (b.val : ℕ) :=
  sharkovsky hf hper hle

/-- Sharkovsky's Theorem phrased directly for positive natural numbers `m, n : ℕ`. -/
theorem sharkovsky_nat {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hper : minimalPeriod f x = m)
    (hle : sharkovskyLE ⟨m, hm⟩ ⟨n, hn⟩) :
    ∃ y : ℝ, minimalPeriod f y = n :=
  sharkovsky hf (m := ⟨m, hm⟩) (n := ⟨n, hn⟩) hper hle

end MainTheorem

section CompactInterval

/-- **Sharkovsky's Theorem on a compact interval** `Set.Icc a b`: if `a ≤ b`,
`f : ℝ → ℝ` is continuous on `Icc a b` and maps `Icc a b` into itself, `x ∈ Icc a b` has
minimal period `m`, and `sharkovskyLE m n`, then there exists `y ∈ Icc a b` with minimal
period `n`. -/
theorem sharkovsky_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) {m n : ℕ+}
    (hper : minimalPeriod f x = (m : ℕ)) (hle : sharkovskyLE m n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = (n : ℕ) := by
  let clamp : ℝ → ℝ := fun z => max a (min b z)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ z : ℝ, clamp z ∈ Icc a b := fun z =>
    ⟨le_max_left a _, max_le hab (min_le_left b z)⟩
  have hclamp_eq : ∀ z ∈ Icc a b, clamp z = z := fun z hz => by
    dsimp only [clamp]
    rw [min_eq_right hz.2, max_eq_right hz.1]
  let g : ℝ → ℝ := fun z => f (clamp z)
  have hg : Continuous g := hf.comp_continuous hclamp_cont hclamp_mem
  have hg_iter : ∀ k : ℕ, ∀ z ∈ Icc a b, g^[k] z = f^[k] z := by
    intro k
    induction k with
    | zero => intro z _; rfl
    | succ k ih =>
        intro z hz
        rw [iterate_succ_apply', iterate_succ_apply', ih z hz]
        have hfk : f^[k] z ∈ Icc a b := hmaps.iterate k hz
        exact congrArg f (hclamp_eq (f^[k] z) hfk)
  have hmp_eq : ∀ z ∈ Icc a b, minimalPeriod g z = minimalPeriod f z := by
    intro z hz
    have hper_iff : ∀ k, IsPeriodicPt g k z ↔ IsPeriodicPt f k z := fun k => by
      simp only [IsPeriodicPt, IsFixedPt, hg_iter k z hz]
    exact minimalPeriod_eq_minimalPeriod_iff.mpr hper_iff
  have hgx : minimalPeriod g x = (m : ℕ) := (hmp_eq x hx).trans hper
  obtain ⟨y, hgy⟩ := sharkovsky hg hgx hle
  have hy_mem : y ∈ Icc a b := by
    have hper_y : IsPeriodicPt g (n : ℕ) y := hgy ▸ isPeriodicPt_minimalPeriod g y
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
    have hy_eq : g (g^[n'] y) = y := by
      rw [← iterate_succ_apply' g n' y, ← hn']
      exact hper_y
    rw [← hy_eq]
    exact hmaps (hclamp_mem (g^[n'] y))
  exact ⟨y, hy_mem, (hmp_eq y hy_mem).symm.trans hgy⟩

/-- **Li–Yorke Period-3 Theorem (periodic-point half) on a compact interval** `Set.Icc a b`:
if `a ≤ b`, `f : ℝ → ℝ` is continuous on `Icc a b` and maps `Icc a b` into itself, and
`x ∈ Icc a b` has minimal period `3`, then for every `n ≥ 1` there exists `y ∈ Icc a b` with
minimal period `n`. (Periodic-point half only, not the uncountable scrambled-set conclusion.) -/
theorem period_three_implies_all_periods_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) (hper : minimalPeriod f x = 3)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n :=
  sharkovsky_Icc hab hf hmaps hx (m := ⟨3, by omega⟩) (n := ⟨n, hn⟩) hper
    (three_sharkovskyLE ⟨n, hn⟩)

end CompactInterval

end

end TruthMines.Core.Dynamics.Sharkovsky
