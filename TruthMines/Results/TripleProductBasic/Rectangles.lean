/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Capping
import Mathlib.Tactic.FinCases

/-!
# The equality case in the saving

If the available saving vanishes, all three partitions are rectangles
without any auxiliary letters. Lower a single share by one. The
strict support inequality and the three balance conditions survive.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

variable (r : Raw)

@[expose] public def cost := 2 * r.1.n + size r.1.k + size r.1.l

@[expose] public def exception : Prop := size r.capped = r.cost

@[expose] public def reduced : Orders := fun i => if i = 0 then r.capped i - 1 else r.capped i

public lemma rectangles (ho : r.ordered) (hf : r.fits) (he : r.early) (hx : r.exception) :
    ∃ d : ℕ, 0 < d ∧ r.1.n = 3 * d ∧ ∀ i,
      r.1.k i = 0 ∧ r.1.l i = 0 ∧ r.capped i = 2 * d ∧ r.u i = d := by
  have hs := r.capped_safe ho hf
  have h₁ := r.capped_total ho hf
  have h₂ := r.capped_large hf he
  unfold exception cost at hx
  have k0 (i : B) : r.1.k i = 0 := by have := le_size r.1.k i; omega
  have l0 (i : B) : r.1.l i = 0 := by have := le_size r.1.l i; omega
  have h₃ : size r.capped = 2 * r.1.n := by omega
  have h₄ (i : B) : 3 * r.capped i ≤ 2 * r.1.n := by
    have h := r.tail_bound ho i
    rw [k0,l0] at h
    have := hs.limit i
    omega
  have h₅ (i : B) : 3 * r.capped i = 2 * r.1.n := by
    rw [size_three] at h₃
    have := h₄ 0
    have := h₄ 1
    have := h₄ 2
    fin_cases i
    · change 3 * r.capped 0 = _
      omega
    · change 3 * r.capped 1 = _
      omega
    · change 3 * r.capped 2 = _
      omega
  have h₆ (i : B) : r.1.n = 3 * r.u i := by
    have hl := r.lower_of_ordered ho
    have hv := r.v_le hl i
    have ht := r.tail_add hl i
    have hr := r.row_sum ho i
    have := hs.limit i
    have := h₅ i
    have := k0 i
    have := l0 i
    omega
  refine ⟨r.u 0,by have := h₆ 0; omega,h₆ 0,?_⟩
  intro i
  have := h₆ 0
  have := h₆ i
  have := h₅ i
  exact ⟨k0 i,l0 i,by omega,by omega⟩

public lemma reduced_properties (ho : r.ordered) (hf : r.fits) (he : r.early)
    (hx : r.exception) :
    r.Safe r.reduced ∧ r.1.n < size r.reduced ∧ size r.reduced + 1 = size r.capped := by
  obtain ⟨d,hd,hn,h⟩ := r.rectangles ho hf he hx
  have heq : size r.reduced = 6*d - 1 := by
    simp only [size_three,reduced,(h _).2.2.1]
    norm_num
    omega
  refine ⟨⟨?_,?_,?_⟩,by omega,?_⟩
  · intro i
    rw [(h i).2.2.2,reduced,(h i).2.2.1]
    split <;> omega
  · intro i
    refine le_trans ?_ ((r.capped_safe ho hf).limit i)
    unfold reduced
    split <;> omega
  · intro i
    rw [reduced,(h i).2.2.1]
    split <;> omega
  · rw [size_three r.capped,(h 0).2.2.1,(h 1).2.2.1,(h 2).2.2.1]
    omega

end Raw

end TruthMines.Results.TripleProductBasic
