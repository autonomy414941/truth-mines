module

public import TruthMines.Results.PairedTrees.Propagation
import Mathlib.Tactic.LinearCombination

/-! Square summability makes every pair of incoming ports completable.
The argument also works when the two sides have different path laws. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

private theorem cross_bound (r w z v : ℝ) :
    r * w * (z * v) ≤ r ^ 2 * v ^ 2 + w ^ 2 * z ^ 2 := by
  have hn := add_nonneg (sq_nonneg (r * v - w * z))
    (add_nonneg (sq_nonneg (r * v)) (sq_nonneg (w * z)))
  linear_combination hn / 2

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
variable {M : Type} [AddCommMonoid M]
variable (a : Model A P) (b : Model B S) (f : A → B → M)

theorem missing_initial (s : Letter T) (r : P s.2 → ℝ) (z : S s.2 → ℝ) :
    missing a b f s r z ≤ a.cost 0 s r + b.cost 0 s z := by
  rw [a.cost_zero, b.cost_zero]
  let w := a.width s.2
  let v := b.width s.2
  calc
    _ ≤ ∑ i, ∑ j, (r i ^ 2 * v j ^ 2 + w i ^ 2 * z j ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold gap
      split
      · rw [mul_zero]
        exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [mul_one]
        exact cross_bound ..
    _ = (∑ i, r i ^ 2) * (∑ j, v j ^ 2) + (∑ i, w i ^ 2) * (∑ j, z j ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) (b.width_bound s))
      (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (a.width_bound s))

theorem missing_bound (n : ℕ) (s : Letter T) (r : P s.2 → ℝ) (z : S s.2 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hz : ∀ j, 0 ≤ z j) :
    missing a b f s r z ≤ a.cost n s r + b.cost n s z := by
  induction n generalizing s with
  | zero => exact missing_initial ..
  | succ n ih =>
    rw [a.cost_succ, b.cost_succ, ← Finset.sum_add_distrib]
    refine le_trans (propagate_mass a b f s r z hr hz) (sum_le_sum fun u _ => ?_)
    exact ih u _ _ (a.advance_nonneg _ _ hr) (b.advance_nonneg _ _ hz)

/-- No postulated existence of finite components is needed. -/
theorem complete_ports (ha : Decay a.incidence) (hb : Decay b.incidence)
    (s : Letter T) (i : P s.2) (j : S s.2) : ∃ z, Branch a b f s i j z := by
  let r : P s.2 → ℝ := fun k => if k = i then 1 else 0
  let z : S s.2 → ℝ := fun l => if l = j then 1 else 0
  have hr : ∀ k, 0 ≤ r k := by intro k; unfold r; split <;> simp
  have hz : ∀ l, 0 ≤ z l := by intro l; unfold z; split <;> simp
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((a.cost_vanish ha s r).add (b.cost_vanish hb s z)) (fun n => missing_bound a b f n s r z hr hz)
  by_contra hn
  have he : missing a b f s r z = a.width s.2 i * b.width s.2 j := by
    unfold missing averagePair
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [r, z, gap, hn]
      · intro l _ hl
        simp [z, hl]
      · simp
    · intro k _ hk
      simp [r, hk]
    · simp
  rw [he, zero_add] at h
  exact (mul_pos (a.wide s.2 i) (b.wide s.2 j)).not_ge h

end TruthMines.Results.PairedTrees
