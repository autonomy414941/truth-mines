module

public import TruthMines.Results.HadamardCeiling.AllSizes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
From a length diagram to two trivalent branches. Doubling the time
axis turns a permutation into a matching. Of many repeated sections,
choose a cheapest one and then a hub in its first layer. A second
branch pays for travel along the first.
-/

namespace Length

variable {I X : Type} [Fintype I] [MetricSpace X]

private def evenLayer (g : ℕ → I → X) (t : ℕ) := g (2*t)

private def unitCost (P : Layers I) (g : ℕ → I → X) (t : ℕ) :=
  motion (g (2*t)) (g (2*t+1)) + motion (g (2*t)) (g (2*t+1) ∘ P t)
    + motion (g (2*t+1)) (g (2*t+2))

private theorem branch_sum (P : Layers I) (L : ℕ) (r : I → X) (g : ℕ → I → X) :
    branchCost L P r g = motion r (g 0) + ∑ t ∈ range L, unitCost P g t := by
  simp only [branchCost, motion, unitCost, expect_add_distrib, Function.comp_apply]

private theorem unit_nn (P : Layers I) (g : ℕ → I → X) (t : ℕ) :
    0 ≤ unitCost P g t :=
  add_nonneg (add_nonneg (motion_nn _ _) (motion_nn _ _)) (motion_nn _ _)

private theorem double_row (P : Layers I) (g : ℕ → I → X) (t : ℕ) :
    row P (evenLayer g) t ≤ 2 * unitCost P g t := by
  have hp := motion_triangle (g (2*t)) (g (2*t+1) ∘ P t) (g (2*t) ∘ P t)
  have he : motion (g (2*t+1) ∘ P t) (g (2*t) ∘ P t) = motion (g (2*t)) (g (2*t+1)) := by
    unfold motion
    rw [← change_mean (P t) (fun x => dist (g (2*t) x) (g (2*t+1) x))]
    exact mean_eq _ _ fun _ => dist_comm _ _
  rw [he] at hp
  unfold row evenLayer unitCost
  rw [Nat.mul_succ]
  linarith [motion_triangle (g (2*t)) (g (2*t+1)) (g (2*t+2)),
    motion_nn (g (2*t)) (g (2*t+1) ∘ P t), motion_nn (g (2*t+1)) (g (2*t+2))]

private theorem double_energy (P : Layers I) (L : ℕ) (r : I → X) (g : ℕ → I → X) :
    energy P L (evenLayer g) ≤ 2 * branchCost L P r g := by
  have h := sum_le_sum (s := range L) fun t _ => double_row P g t
  rw [← mul_sum] at h
  rw [branch_sum]
  unfold energy
  linarith [motion_nn r (g 0)]

private theorem reach (P : Layers I) {L i : ℕ} (hi : i ≤ L)
    (r : I → X) (g : ℕ → I → X) :
    motion r (evenLayer g i) ≤ branchCost L P r g := by
  have h := mean_le fun x => dist_le_range_sum_dist (fun t => evenLayer g t x) i
  rw [expect_sum_comm] at h
  have ht : motion (evenLayer g 0) (evenLayer g i) ≤ ∑ t ∈ range L, unitCost P g t := by
    refine h.trans ((sum_le_sum (g := unitCost P g) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => unit_nn _ _ _)))
    intro t _
    change motion (g (2*t)) (g (2*(t+1))) ≤ _
    rw [Nat.mul_succ]
    unfold unitCost
    linarith [motion_triangle (g (2*t)) (g (2*t+1)) (g (2*t+2)),
      motion_nn (g (2*t)) (g (2*t+1) ∘ P t)]
  rw [branch_sum]
  exact (motion_triangle _ (evenLayer g 0) _).trans (add_le_add le_rfl ht)


variable [Nonempty I] [CompleteSpace X] {p : Layers I} {s R : ℕ} {C : ℝ}

private theorem branch_hub (hp : Controls p s C) (hC : 1 ≤ C) (hR : 2*C ≤ R)
    (hX : CN X) (r : I → X) (g : ℕ → I → X) :
    ∃ t : ℕ, ∃ y, t ≤ 2*(R*s) ∧
      (𝔼 x, dist (r x) (g t y)) ≤ 2 * branchCost (R*s) (tile s p) r g := by
  have hR' : 0 < R := by exact_mod_cast (by linarith : 0 < (R:ℝ))
  let P := tile s p
  let d := fun j => energy p s (offset (evenLayer g) (j*s))
  obtain ⟨j,hj,he⟩ := cheapest hR' d
  have hjs : j*s ≤ R*s := Nat.mul_le_mul_right _ (mem_range.mp hj).le
  have he' : d j * R ≤ 2 * branchCost (R*s) P r g := by
    unfold d at he
    rw [← tile_cost] at he
    exact he.trans (double_energy _ _ _ _)
  let F := evenLayer g (j*s)
  have hx : spread F ≤ C * d j := hp X hX (offset (evenLayer g) (j*s))
  have hd : 0 ≤ d j := energy_nonneg _ _ _
  have hspread : spread F ≤ branchCost (R*s) P r g := by
    linarith [mul_le_mul_of_nonneg_left hR hd]
  obtain ⟨y,hy⟩ := avg_witness fun y => 𝔼 x, dist (F x) (F y)
  rw [expect_comm (f := fun y x => dist (F x) (F y))] at hy
  have hv : (𝔼 x, dist (F x) (F y)) ≤ branchCost (R*s) P r g := hy.trans hspread
  have hu : motion r F ≤ branchCost (R*s) P r g := reach P hjs r g
  refine ⟨2*(j*s), y, Nat.mul_le_mul_left _ hjs, ?_⟩
  have h := mean_le fun x => dist_triangle (r x) (F x) (F y)
  rw [expect_add_distrib] at h
  exact h.trans ((add_le_add hu hv).trans_eq (two_mul _).symm)

theorem trivalent (hp : Controls p s C) (hC : 1 ≤ C) (hR : 2*C ≤ R)
    (S : Finset I) (hX : CN X) (f r : I → X) (g : Bool → ℕ → I → X) :
    ∃ (b : Bool) (t : ℕ) (y : I), t ≤ 2*(R*s) ∧
      (∑ x ∈ S, dist (f x) (g b t y)) ≤ (∑ x ∈ S, dist (f x) (r x)) +
        Fintype.card I * (branchCost (R*s) (tile s p) r (g false) +
          branchCost (R*s) (tile s p) r (g true)) := by
  let D := fun b => branchCost (R*s) (tile s p) r (g b)
  obtain ⟨b,hb⟩ : ∃ b, 2*D b ≤ D false + D true := by
    rcases le_total (D false) (D true) with h|h
    · exact ⟨false, by linarith⟩
    · exact ⟨true, by linarith⟩
  obtain ⟨t,y,ht,hy⟩ := branch_hub hp hC hR hX r (g b)
  refine ⟨b,t,y,ht,?_⟩
  have hv := sum_le_sum (s := S) fun x _ => dist_triangle (f x) (r x) (g b t y)
  rw [sum_add_distrib] at hv
  refine hv.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => dist_nonneg)).trans ?_
  rw [← card_smul_expect, nsmul_eq_mul, card_univ]
  exact mul_le_mul_of_nonneg_left (hy.trans hb) (by positivity)

end Length
end TruthMines.Results.HadamardCeiling
