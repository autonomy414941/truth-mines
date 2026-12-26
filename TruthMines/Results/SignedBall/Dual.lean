module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite separation argument for face weights

If positivity on a finite list of sums implies positivity on a target,
the target is a nonnegative linear combination of the sums. Here every
sum is positive on the same test vector. Remove inequalities one at a
time by taking the largest admissible multiplier.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset

variable {α β : Type} [Fintype β]

noncomputable def score (b w : β → ℝ) : ℝ := ∑ j, b j * w j

private theorem score_mix (b w v : β → ℝ) (s t : ℝ) :
    score b (fun j => s * w j - t * v j) = s * score b w - t * score b v := by
  simp only [score, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem score_residual (b a w : β → ℝ) (t : ℝ) :
    score (fun j => b j - t * a j) w = score b w - t * score a w := by
  simp only [score, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

theorem multipliers (I : Finset α) (a : α → β → ℝ) (b : β → ℝ)
    (e : β → ℝ) (strict : ∀ i, 0 < score (a i) e)
    (pos : ∀ w, (∀ i ∈ I, 0 ≤ score (a i) w) → 0 ≤ score b w) :
    ∃ c : α → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ j, (∑ i ∈ I, c i * a i j) = b j := by
  classical
  induction I using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun j => ?_⟩
    have hp := pos (fun k => if j = k then 1 else 0) (by simp)
    have hn := pos (fun k => if j = k then -1 else 0) (by simp)
    simp only [score, mul_ite, mul_one, mul_neg, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      at hp hn
    rw [sum_empty]
    exact le_antisymm hp (neg_nonneg.mp hn)
  | @insert i I hi ih =>
    let ok (w : β → ℝ) := ∀ k ∈ I, 0 ≤ score (a k) w
    let B : Set ℝ := {r | ∃ v, ok v ∧ 0 < score (a i) v ∧ score b v / score (a i) v = r}
    have ne : B.Nonempty := ⟨_, e, fun k _ => (strict k).le, strict i, rfl⟩
    have apply_pos (w) (h : ok w) (hw : 0 ≤ score (a i) w) : 0 ≤ score b w := by
      exact pos w fun k hk => (mem_insert.mp hk).elim (fun ek => ek.symm ▸ hw) (h k)
    have lo (r) (hr : r ∈ B) : 0 ≤ r := by
      obtain ⟨v, hv, hp, rfl⟩ := hr
      exact div_nonneg (apply_pos _ hv hp.le) hp.le
    let t := sInf B
    have ht : 0 ≤ t := le_csInf ne lo
    have lower (w) (hw : ok w) : t * score (a i) w ≤ score b w := by
      rcases lt_trichotomy (score (a i) w) 0 with hn | hz | hp
      · rw [← div_le_iff_of_neg hn]
        apply le_csInf ne
        rintro _ ⟨v, hv, hp, rfl⟩
        have h := apply_pos (fun j => score (a i) v * w j - score (a i) w * v j)
          (fun k hk => by
            rw [score_mix]
            exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hn.le (hv k hk)).trans
              (mul_nonneg hp.le (hw k hk)))) (by rw [score_mix, mul_comm, sub_self])
        rw [score_mix] at h
        rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff_of_neg hn]
        linarith
      · simpa only [hz, mul_zero] using apply_pos _ hw hz.ge
      · exact (le_div_iff₀ hp).mp (csInf_le ⟨0,lo⟩ (show _ ∈ B from ⟨w, hw, hp, rfl⟩))
    obtain ⟨c, hc, he⟩ := ih (fun j => b j - t * a i j)
      (fun w hw => by rw [score_residual]; exact sub_nonneg.mpr (lower w hw))
    refine ⟨fun k => if k = i then t else c k, fun k => by dsimp only; split <;> [exact ht; exact hc k],
      fun j => ?_⟩
    simp only [sum_insert hi, ↓reduceIte]
    have eq : ∑ k ∈ I, (if k = i then t else c k) * a k j = b j - t * a i j :=
      (sum_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_of_not_mem hk hi)]).trans (he j)
    rw [eq, add_sub_cancel]

end TruthMines.Results.SignedBall
