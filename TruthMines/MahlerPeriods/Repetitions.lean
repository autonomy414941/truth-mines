module

public import TruthMines.MahlerPeriods.DigitSeparation
public import TruthMines.MahlerPeriods.WordCount

/-!
# The first repetition in a curve period

A shift between two equal, possibly overlapping, blocks can be
iterated until half-length blocks with disjoint supports agree.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence Filter

variable {b n i j t : ℕ} {x : ℝ}

theorem spread {α : Type} {d : ℕ → α} (h : block d t i = block d t j)
    (hij : i < j) (ht : 2 * n ≤ t) :
    ∃ k : ℕ, i + n ≤ k ∧ k ≤ j + n ∧ block d n i = block d n k := by
  let a := j - i
  have ha : i + a = j := by unfold a; omega
  have hp : 0 < a := by omega
  have he (m : ℕ) (hm : m * a ≤ n) : block d n i = block d n (j + m * a) := by
    induction m with
    | zero =>
      simp only [zero_mul, add_zero]
      exact funext fun r => congrFun h ⟨r.val, by omega⟩
    | succ m ih =>
      rw [Nat.succ_mul] at hm ⊢
      rw [ih (by omega)]
      funext r
      have hh := congrFun h ⟨m * a + a + r.val, by omega⟩
      change d (i + (m * a + a + r.val)) = d (j + (m * a + a + r.val)) at hh
      unfold block
      convert hh using 2 <;> omega
  have h₁ := Nat.div_mul_le_self n a
  have h₂ := Nat.lt_div_mul_add (a := n) hp
  exact ⟨_, by show i + n ≤ j + n / a * a; omega, by omega, he _ h₁⟩

/-- The first repeated block of length n begins at an index growing
faster than any constant times n. This includes overlapping occurrences. -/
theorem first_repetition (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i < j → j ≤ C * n →
      block (digit b x) n i ≠ block (digit b x) n j := by
  have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    omega
  filter_upwards [ht.eventually (separated hb hx hp (C * 3 + 1)), eventually_ge_atTop 2]
    with n hn hn' i j hij hj h
  obtain ⟨k, hk, hk', hh⟩ := spread (n := n / 2) h hij (by omega)
  apply hn i k hk _ hh
  rw [add_mul, one_mul, mul_assoc]
  exact hk'.trans (Nat.add_le_add_right
    (hj.trans (Nat.mul_le_mul_left C (by omega))) _)

theorem complexity_of_first_repetition {d : ℕ → ℤ} (hd : (Set.range d).Finite)
    (hr : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ i j : ℕ, i < j → j ≤ C * n →
      block d n i ≠ block d n j) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨C, hC⟩ := exists_nat_gt r
  filter_upwards [hr C, eventually_gt_atTop 0] with n hn hn'
  let f (i : Fin (C * n + 1)) := block d n i.val
  have hi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with h' | h' | h'
    · exact (hn _ _ h' (by omega) h).elim
    · exact Fin.ext h'
    · exact (hn _ _ h' (by omega) h.symm).elim
  have hf := finite_blocks hd n
  have hle : (Set.range f).ncard ≤ words d n := by
    apply Set.ncard_le_ncard _ hf
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hle
  apply hC.le.trans
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show C * n ≤ words d n by omega)

theorem complexity_growth (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) :
    Tendsto (fun n : ℕ => (complexity b x n : ℝ) / n) atTop atTop :=
  complexity_of_first_repetition (finite_digits hb x) (first_repetition hb hx hp)

end TruthMines.MahlerPeriods.Digits
