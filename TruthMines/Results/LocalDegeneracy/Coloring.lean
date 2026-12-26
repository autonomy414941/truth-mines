module

public import TruthMines.Results.LocalDegeneracy.Progress

/-!
# A coloring from positive initial polynomials
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

namespace Scale

variable {P : Scale} {w : V → K → ℚ} {L : V → Finset K} {W : Finset V}

variable [Fintype V] {Z : Zone V} {f : V → K}

private theorem finish {W : Finset V} {w : V → K → ℚ} {f : V → K}
    (tri : Sparse A) (cover : ∀ x, Z.Together (affects A x))
    (h : P.Valid A Z L W w f) :
    ∃ g : V → K, (∀ y, g y ∈ L y) ∧ ∀ y, ∀ z ∈ A.pred y, g y ≠ g z := by
  by_cases hn : (univ \ W).Nonempty
  · obtain ⟨x, hx, first⟩ := (univ \ W).exists_min_image A.time hn
    have nx := (mem_sdiff.mp hx).2
    have ready : A.pred x ⊆ W := by
      intro z hz
      by_contra hm
      exact (first z (mem_sdiff.mpr ⟨mem_univ _, hm⟩)).not_gt (A.earlier hz)
    have ok := allowed h.bound h.pay (h.safe.lt_one x)
    obtain ⟨i, hi, pos, safe⟩ := ok.decide h.bound tri (cover x) h.safe
    exact finish tri cover (h.extend nx ready ok hi pos safe)
  have full (y : V) : y ∈ W := by
    by_contra h'
    exact hn ⟨y, mem_sdiff.mpr ⟨mem_univ _, h'⟩⟩
  refine ⟨f, fun y => (h.colored y (full y)).1, ?_⟩
  intro y z hz eq
  have act := (h.colored y (full y)).2
  rw [eq] at act
  exact (h.blocked y z (full z) hz).elim act.1.ne' act.2.not_gt
termination_by Fintype.card V - W.card
decreasing_by
  have le : #(insert x W) ≤ Fintype.card V := card_le_univ _
  rw [card_insert_of_notMem nx] at le ⊢
  omega

theorem color (tri : Sparse A) (cover : ∀ x, Z.Together (affects A x))
    (lists : ∀ x, (L x).Nonempty) (start : Z.Safe (P.penalty A L (fun _ _ => P.a))) :
    ∃ g : V → K, (∀ y, g y ∈ L y) ∧ ∀ y, ∀ z ∈ A.pred y, g y ≠ g z := by
  choose f _ using lists
  apply finish (P := P) (W := ∅) (w := fun _ _ => P.a) (f := f) tri cover
  exact ⟨by simp [Prefix], by simp [Paid],
    fun _ _ => ⟨P.pos.le, by linarith [P.start_le, P.cap_pos]⟩, start, by simp, by simp⟩

end Scale

end TruthMines.Results.LocalDegeneracy
