module

public import TruthMines.Results.HadamardCeiling.Intervals
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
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
Join intervals on a large and a small coordinate, with variable
numbers of bits retained in the matrix. A single long cycle suffices
on any bounded range of small lengths.
-/

namespace Length

def Diagram (k s : ℕ) (C : ℝ) : Prop := ∃ p : Layers (Word k), Controls p s C

private theorem motion_equiv {I J X : Type} [Fintype I] [Fintype J] [MetricSpace X]
    (e : I ≃ J) (f g : J → X) : motion (f ∘ e) (g ∘ e) = motion f g :=
  change_mean e (fun x => dist (f x) (g x))

private theorem change_spread {I J X : Type} [Fintype I] [Fintype J] [MetricSpace X]
    (e : I ≃ J) (f : J → X) : spread (f ∘ e) = spread f := by
  unfold spread
  rw [← change_mean e (fun i => 𝔼 j, dist (f i) (f j))]
  refine mean_eq _ _ fun i => ?_
  exact change_mean e (fun j => dist (f (e i)) (f j))

private theorem relabel {I J : Type} [Fintype I] [Fintype J]
    {s : ℕ} {C : ℝ} (e : I ≃ J) {p : Layers I} (hc : Controls p s C) :
    ∃ P : Layers J, Controls P s C := by
  let P : Layers J := fun t => e.symm.trans ((p t).trans e)
  refine ⟨P, ?_⟩
  intro X _ _ hX f
  have h := hc X hX (fun t => f t ∘ e)
  have hg : energy p s (fun t => f t ∘ e) = energy P s f := by
    refine sum_congr rfl fun t _ => ?_
    have he : (f t ∘ e) ∘ p t = (f t ∘ P t) ∘ e := by
      funext i
      simp [P]
    unfold row
    simp only [he, motion_equiv]
  rw [hg, change_spread] at h
  exact h


private theorem cycle_path {X : Type} [MetricSpace X] {a : ℕ}
    (f : Fin (a+1) → X) (i : Fin (a+1)) :
    dist (f 0) (f i) ≤ ∑ j, dist (f j) (f (finRotate (a+1) j)) := by
  let g (t : ℕ) := f ⟨t%(a+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have h : dist (f 0) (f i) ≤ ∑ t ∈ range i.val, dist (g t) (g (t+1)) := by
    simpa only [g, Nat.zero_mod, Nat.mod_eq_of_lt i.isLt, Fin.mk_zero, Fin.eta] using
      dist_le_range_sum_dist g i.val
  refine h.trans ?_
  let d (t : ℕ) := dist (g t) (f (finRotate (a+1) ⟨t%(a+1), Nat.mod_lt _ (Nat.succ_pos _)⟩))
  have he : (∑ j, dist (f j) (f (finRotate (a+1) j))) = ∑ t ∈ range (a+1), d t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [d, g, Nat.mod_eq_of_lt j.isLt, Fin.eta]
  rw [he]
  refine (sum_le_sum (g := d) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono i.isLt.le) (fun _ _ _ => dist_nonneg))
  intro t ht
  have hi := mem_range.mp ht
  have hta : t < a := by omega
  have ht1 : t+1 < a+1 := by omega
  simp only [d, g, Nat.mod_eq_of_lt (show t < a+1 by omega),
    Nat.mod_eq_of_lt ht1, finRotate_of_lt hta, le_refl]

theorem single_cycle (k : ℕ) : Diagram k 1 (2*(2:ℝ)^k) := by
  obtain ⟨a, ha⟩ : ∃ a, 2^k = a+1 := ⟨2^k-1, (Nat.sub_add_cancel (show 1 ≤ 2^k from Nat.one_le_pow _ _ (by decide))).symm⟩
  let e : Fin (a+1) ≃ Word k := Fintype.equivOfCardEq (by rw [word_card, Fintype.card_fin, ha])
  unfold Diagram
  apply relabel (p := fun _ => finRotate (a+1)) e
  intro X _ _ _ f
  let d := fun j => dist (f 0 j) (f 0 (finRotate (a+1) j))
  have h : spread (f 0) ≤ 2*∑ j, d j := by
    refine expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ => ?_
    have hi : dist (f 0 0) (f 0 i) ≤ ∑ j, d j := cycle_path _ _
    have hj : dist (f 0 0) (f 0 j) ≤ ∑ j, d j := cycle_path _ _
    linarith [dist_triangle (f 0 i) (f 0 0) (f 0 j), dist_comm (f 0 i) (f 0 0)]
  have he : (∑ j, d j) = 2^k * motion (f 0) (f 0 ∘ finRotate (a+1)) := by
    rw [← card_smul_expect, nsmul_eq_mul, card_univ, Fintype.card_fin,
      show ((a+1:ℕ):ℝ) = 2^k by exact_mod_cast ha.symm]
    rfl
  rw [he, ← mul_assoc] at h
  simp only [energy, sum_range_one, row]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (motion_nn _ _))
      (by positivity))

def joinCost (b r C D : ℝ) := b*(D/r+2) + (2+2*b)*(C+2)

theorem join_diagram {m n l k r s t a : ℕ} {C D : ℝ}
    (hk : k = n+l+m) (hl : l ≤ m*n) (ha : 256*((m:ℝ)+1)^2 ≤ 2^a)
    (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Diagram m t C) (hd : Diagram n s D) :
    Diagram k (r*s+t) (joinCost (rate m a) r C D) := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨q,hq⟩ := hc
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l) ≤ Fintype.card (Fin m × Fin n) by simpa)
  let large := liftLayers (high (pieces E)) p
  let small := liftLayers (low m n l) q
  let P := stack large small r s
  let e : Tags m n l ≃ Word k := Fintype.equivOfCardEq (by
    rw [hk]
    simp only [Tags, Cut, Fintype.card_prod, word_card, pow_add])
  unfold Diagram
  apply relabel (p := P) e
  intro X _ _ hX f
  have h := split_first (pieces E) hX (pieces_onto _) (f 0) ha
  have he : energy P (r*s+t) f =
      (∑ j ∈ range r, energy large s (offset f (j*s))) +
        energy small t (offset f (r*s)) := stack_cost _ _ _ _ _ _
  have h1 := via_intervals hp hX (high (pieces E)) P f
    (fun i => i*s) hD hr (w := r*s+t)
    (fun i hi => (Nat.mul_le_mul_right _ (Nat.le_of_lt (mem_range.mp hi))).trans
      (Nat.le_add_right _ _))
    (by rw [he]; exact le_add_of_nonneg_right (energy_nonneg _ _ _))
  have h2 := via_intervals hq hX (low m n l) P f
    (fun _ => r*s) hC (Nat.succ_pos 0) (w := r*s+t)
    (fun _ _ => Nat.le_add_right _ _)
    (by
      rw [he, sum_range_one]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => energy_nonneg _ _ _))
  simp only [Nat.cast_one, div_one] at h2
  have h0 : 0 ≤ rate m a := by linarith [rate_one m a]
  unfold joinCost
  rw [add_mul, mul_assoc (rate _ _), mul_assoc (2 + 2*rate _ _)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 h0)
    (mul_le_mul_of_nonneg_left h2 (by positivity)))

end Length
end TruthMines.Results.HadamardCeiling
