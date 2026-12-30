module

public import TruthMines.Results.HadamardCeiling.Paths
import Mathlib.Tactic.GCongr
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
Iterate the two time intervals. A translated direction always has a
nonzero first coordinate, so there is a genuine permutation layer on
each coset, with no exceptional fibres.
-/

def Diagram (k s : ℕ) (C : ℝ) : Prop := ∃ p : Layers (Word k), Controls p s C

theorem word_card (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simp [Word, ZMod.card]

theorem label_card (m n : ℕ) :
    Fintype.card (Label m n) = 2^((m+1)*n+m) := by
  simp only [Label, Board, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

private theorem change_pair {I J X : Type} [Fintype I] [Fintype J] [PseudoMetricSpace X]
    (e : I ≃ J) (f : J → X) : pair (f ∘ e) = pair f := by
  unfold pair
  rw [← change_mean e (fun i => 𝔼 j, dist (f i) (f j)^2)]
  refine mean_eq _ _ fun i => ?_
  exact change_mean e (fun j => dist (f (e i)) (f j)^2)

private theorem relabel {I J : Type} [Fintype I] [Fintype J]
    {s : ℕ} {C : ℝ} (e : I ≃ J) {p : Layers I} (hc : Controls p s C) :
    ∃ P : Layers J, Controls P s C := by
  let P : Layers J := fun t => e.symm.trans ((p t).trans e)
  refine ⟨P, ?_⟩
  intro X _ hX f
  have h := hc X hX (fun t => f t ∘ e)
  have hg : energy p s (fun t => f t ∘ e) = energy P s f := by
    refine sum_congr rfl fun t _ => ?_
    have he : (f t ∘ e) ∘ p t = (f t ∘ P t) ∘ e := by
      funext i
      simp [P]
    unfold row
    simp only [he, drift_equiv]
  rw [hg, change_pair] at h
  exact h

theorem single_bit : Diagram 1 1 1 := by
  let p : Layers (Word 1) := fun _ => Equiv.addRight (1 : Word 1)
  refine ⟨p, ?_⟩
  intro X _ _ f
  have h : pair (f 0) ≤ drift (f 0) (f 0 ∘ p 0) := by
    unfold pair drift
    refine mean_le fun i => expect_le univ_nonempty fun j _ => ?_
    have he : j = i ∨ j = p 0 i := by
      change j = i ∨ j = i+1
      have he' : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
      rcases he' (i 0) (j 0) with h|h
      · exact Or.inl (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
      · exact Or.inr (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
    rcases he with rfl|rfl
    · rw [dist_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    · exact le_rfl
  simpa only [one_mul, energy, sum_range_one, row] using
    h.trans (le_add_of_nonneg_right (drift_nonneg (f 0) (f 1)))

def joinCost (m q w C D : ℝ) :=
  bigK m q * through q w D q + smallK m q * through q w C 1

theorem join_diagram {m n r s t : ℕ} {C D : ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Diagram m t C) (hd : Diagram n s D) :
    Diagram ((m+1)*n+m) (r*s+t) (joinCost m r (r*(s:ℝ)+t) C D) := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨q,hq⟩ := hc
  let large := liftLayers (largeFibre m n) p
  let small := liftLayers (smallFibre m n) q
  let P := stack large small r s
  let e : Label m n ≃ Word ((m+1)*n+m) :=
    Fintype.equivOfCardEq (by rw [label_card, word_card])
  unfold Diagram
  apply relabel (p := P) e
  intro X _ hX f
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h := split_bound hX (m := m) (n := n) (f 0) hr'
  have he : energy P (r*s+t) f =
      (∑ j ∈ range r, energy large s (offset f (j*s))) +
        energy small t (offset f (r*s)) := stack_cost _ _ _ _ _ _
  have h1 := via_intervals hp hX (largeFibre m n) P f
    (fun i => i*s) hr' hD hr (w := r*s+t)
    (fun i hi => (Nat.mul_le_mul_right _ (Nat.le_of_lt (mem_range.mp hi))).trans
      (Nat.le_add_right _ _))
    (by rw [he]; exact le_add_of_nonneg_right (energy_nonneg _ _ _))
  have h2 := via_intervals hq hX (smallFibre m n) P f
    (fun _ => r*s) hr' hC (Nat.succ_pos 0) (w := r*s+t)
    (fun _ _ => Nat.le_add_right _ _)
    (by
      rw [he, sum_range_one]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => energy_nonneg _ _ _))
  push_cast at h1 h2
  unfold joinCost
  rw [add_mul, mul_assoc (bigK _ _), mul_assoc (smallK _ _)]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by unfold bigK; positivity))
    (mul_le_mul_of_nonneg_left h2 (by unfold smallK; positivity)))

end TruthMines.Results.HadamardCeiling
