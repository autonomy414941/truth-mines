module

public import TruthMines.Results.AnalyticSpread.Stability
public import TruthMines.Core.Combinatorics.StanleyDecomposition
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Stanley spaces from tight and slack coordinates

Keep each tight coordinate fixed. On each slack coordinate take the
least nonnegative integer for which the strict inequality still holds.
Every exponent in this space gives the same optimum and the same space.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AnalyticSpread

open Finset Core.Combinatorics
open scoped Classical

variable {W : Type} [Fintype W]

def firstAbove (t : ℝ) : ℕ := Nat.find (exists_nat_gt t)

private theorem firstAbove_le {t : ℝ} {n : ℕ} : firstAbove t ≤ n ↔ t < n := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_nat_gt t)).trans_le (Nat.cast_le.mpr h)
  exact Nat.find_min' (exists_nat_gt t)

def slack (δ : W → ℝ) (p : Pair W) (x : W → ℕ) :=
  univ.filter (fun i => p.2 i < (point x i + δ i) + p.1)

def fiber (δ : W → ℝ) (p : Pair W) (x : W → ℕ) : Space W :=
  ⟨fun i => if i ∈ slack δ p x then firstAbove (p.2 i - p.1 - δ i) else x i, slack δ p x⟩

variable {δ : W → ℝ} {p q : Pair W} {x y : W → ℕ} {G : Finset (W → ℕ)} {i : W}

theorem mem_slack : i ∈ slack δ p x ↔ p.2 i < point x i + δ i + p.1 := by
  simp [slack]

theorem tight (hp : Best G (point x + δ) p) (h : i ∉ slack δ p x) :
    p.2 i = point x i + δ i + p.1 :=
  le_antisymm (hp.mem.2.2 i) (not_lt.mp (mt mem_slack.mpr h))

theorem fiber_iff :
    (fiber δ p x).contains y ↔
      ∀ i, (i ∈ slack δ p x → p.2 i < point y i + δ i + p.1) ∧
        (i ∉ slack δ p x → y i = x i) := by
  unfold Space.contains
  apply forall_congr'
  intro i
  by_cases h : i ∈ slack δ p x
  · simp [fiber, h, firstAbove_le, point]
    constructor <;> intro hl <;> linarith
  simp [fiber, h]
  exact fun he => he.ge

theorem fiber_self (δ : W → ℝ) (p : Pair W) (x : W → ℕ) :
    (fiber δ p x).contains x :=
  fiber_iff.mpr fun _ => ⟨mem_slack.mp, fun _ => rfl⟩

theorem fiber_bound (hd : Perturbation G δ) (hp : Best G (point x + δ) p) (i : W) :
    (fiber δ p x).base i ≤ cap G := by
  have hm : p.2 i ≤ (cap G : ℝ) := (hull_box G hp.mem.2.1).2 i
  have ha := hp.mem.1.1
  simp only [fiber]
  split
  · rw [firstAbove_le]
    linarith [hd.positive i]
  next h =>
    have he := tight hp h
    unfold point at he
    exact (Nat.cast_le (α := ℝ)).mp (by linarith [hd.positive i])

theorem fiber_same (hp : Best G (point x + δ) p) (hq : Best G (point y + δ) q)
    (hy : (fiber δ p x).contains y) :
    p = q ∧ fiber δ p x = fiber δ q y := by
  have hh := fiber_iff.mp hy
  have ht (i) (hi : i ∉ slack δ p x) : point y i + δ i = point x i + δ i := by
    simp [point, (hh i).2 hi]
  have he : p = q := by
    refine hp.stable hq ⟨hp.mem.1, hp.mem.2.1, fun i => ?_⟩ ?_
    · by_cases hi : i ∈ slack δ p x
      · exact ((hh i).1 hi).le
      change p.2 i ≤ point y i + δ i + p.1
      rw [ht i hi, tight hp hi]
    exact fun i hi => ht i fun h => (mem_slack.mp h).ne hi
  subst q
  have hsl : slack δ p y = slack δ p x := by
    ext i
    refine ⟨fun h => ?_, fun h => mem_slack.mpr ((hh i).1 h)⟩
    by_contra hn
    have hl := mem_slack.mp h
    rw [ht i hn, tight hp hn] at hl
    exact (lt_irrefl _ hl)
  refine ⟨rfl, ?_⟩
  unfold fiber
  rw [hsl]
  congr 1
  funext i
  split
  · rfl
  next hi => exact ((hh i).2 hi).symm

end TruthMines.Results.AnalyticSpread
