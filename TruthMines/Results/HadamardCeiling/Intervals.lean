module

public import TruthMines.Results.HadamardCeiling.Construction
public import TruthMines.Results.HadamardCeiling.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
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
Use the same time intervals as for the squared comparisons.
Here the path inequality is linear, so the drift loses no factor of
the path length. This is what allows independent choice of the
degree conversion at the last level.
-/

namespace Length

variable {I A B X : Type} [Fintype I] [Fintype A] [Fintype B] [MetricSpace X]

def row (p : Layers I) (f : ℕ → I → X) (t : ℕ) : ℝ :=
  motion (f t) (f t ∘ p t) + motion (f t) (f (t+1))

def energy (p : Layers I) (s : ℕ) (f : ℕ → I → X) : ℝ :=
  ∑ t ∈ range s, row p f t

theorem energy_nonneg (p : Layers I) (s : ℕ) (f : ℕ → I → X) : 0 ≤ energy p s f :=
  sum_nonneg fun _ _ => add_nonneg (motion_nn _ _) (motion_nn _ _)

def Controls (p : Layers I) (s : ℕ) (C : ℝ) : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X], CN X →
    ∀ f : ℕ → I → X, spread (f 0) ≤ C * energy p s f

private theorem mean_band (e : B × A ≃ I) (g : I → ℝ) :
    (𝔼 b, 𝔼 a, g (e (b,a))) = 𝔼 x, g x := by
  rw [← change_mean e g, mean_prod]

private theorem lift_energy (e : B × A ≃ I) (p : Layers A) (s : ℕ) (f : ℕ → I → X) :
    (𝔼 b, energy p s (fun t a => f t (e (b,a)))) = energy (liftLayers e p) s f := by
  unfold energy
  rw [expect_sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold row motion
  rw [expect_add_distrib]
  refine congrArg₂ (· + ·) ?_ (mean_band e (fun i => dist (f t i) (f (t+1) i)))
  rw [← mean_band e (fun i => dist (f t i) ((f t ∘ liftLayers e p t) i))]
  simp only [Function.comp_apply, liftLayers, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rfl

private theorem band_layer [CompleteSpace X] {p : Layers A} {s : ℕ} {C : ℝ}
    (hc : Controls p s C) (hX : CN X) (e : B × A ≃ I) (f : ℕ → I → X) :
    band e (f 0) ≤ C * energy (liftLayers e p) s f := by
  rw [← lift_energy, mul_expect]
  exact mean_le fun b => hc X hX fun t a => f t (e (b,a))


theorem path_bound {i s : ℕ} (hi : i ≤ s) (p : Layers I) (f : ℕ → I → X) :
    motion (f 0) (f i) ≤ energy p s f := by
  have h := mean_le fun x => dist_le_range_sum_dist (fun t => f t x) i
  rw [expect_sum_comm] at h
  refine h.trans ?_
  refine (sum_le_sum (g := row p f) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun _ _ _ => add_nonneg (motion_nn _ _) (motion_nn _ _)))
  exact fun t _ => le_add_of_nonneg_left (motion_nn _ _)

theorem tile_cost (p : Layers I) (r s : ℕ) (f : ℕ → I → X) :
    energy (tile s p) (r*s) f =
      ∑ j ∈ range r, energy p s (offset f (j*s)) := by
  induction r with
  | zero => simp [energy]
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_succ]
    unfold energy at ih ⊢
    rw [sum_range_add, ih]
    refine congrArg (_+·) (sum_congr rfl ?_)
    intro t ht
    have ht' := mem_range.mp ht
    have hmod : (r*s+t)%s = t := by
      rw [Nat.mul_comm r s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
    simp only [row, tile, offset, hmod, Nat.add_assoc]

theorem stack_cost (p q : Layers I) (r s t : ℕ) (f : ℕ → I → X) :
    energy (stack p q r s) (r*s+t) f =
      (∑ j ∈ range r, energy p s (offset f (j*s))) + energy q t (offset f (r*s)) := by
  rw [← tile_cost]
  unfold energy
  rw [sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    simp only [row, stack, ite_eq_left (mem_range.mp hi)]
  · intro i _
    simp only [row, stack, offset, Nat.add_assoc, ite_eq_right (show ¬r*s+i < r*s by omega),
      Nat.add_sub_cancel_left]

theorem cheapest {r : ℕ} (hr : 0 < r) (d : ℕ → ℝ) :
    ∃ j ∈ range r, d j * r ≤ ∑ i ∈ range r, d i := by
  obtain ⟨j,hj,h⟩ := exists_min_image (range r) d (nonempty_range_iff.mpr hr.ne')
  refine ⟨j,hj,?_⟩
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm (d j)] using sum_le_sum h

theorem via_intervals [CompleteSpace X] [Nonempty A] {p : Layers A} {s : ℕ} {C : ℝ}
    (hc : Controls p s C) (hX : CN X) (e : B × A ≃ I)
    (P : Layers I) (f : ℕ → I → X) (start : ℕ → ℕ) (hC : 0 ≤ C)
    {r w : ℕ} (hr : 0 < r) (hw : ∀ i ∈ range r, start i ≤ w)
    (hd : ∑ i ∈ range r, energy (liftLayers e p) s (offset f (start i)) ≤ energy P w f) :
    band e (f 0) ≤ (C/r+2) * energy P w f := by
  obtain ⟨i, hi, hh⟩ := cheapest hr (fun i => energy (liftLayers e p) s (offset f (start i)))
  have hchild := band_layer hc hX e (offset f (start i))
  have ha := band_move e (f 0) (f (start i))
  have hp : 0 < (r:ℝ) := by positivity
  have hx : band e (f (start i)) ≤ (C/r) * energy P w f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hchild hp.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.trans hd) hC)
  linarith [path_bound (hw i hi) P f]

end Length
end TruthMines.Results.HadamardCeiling
