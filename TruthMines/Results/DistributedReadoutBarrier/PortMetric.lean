module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Clipped distances to the positive columns in the full and punctured coordinates. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {β : Type} {A : SignedPorts β}


namespace SignedPorts

@[expose] public def distances (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) : Finset ℕ :=
  insert (A.d - F.card) (A.plus.image fun y => ((A.changed x y) \ F).card)

@[expose] public def distTo (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) : ℕ :=
  (A.distances F x).min' (by exact insert_nonempty _ _)

private theorem le_dist (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) (z : ℕ) :
    z ≤ A.distTo F x ↔ z ≤ A.d - F.card ∧
      ∀ y ∈ A.plus, z ≤ ((A.changed x y) \ F).card := by
  rw [distTo, le_min'_iff]
  simp [distances]

public theorem upper (A : SignedPorts β) (F : Finset (Fin A.count)) (x : β) :
    A.distTo F x ≤ A.d - F.card := ((le_dist A F x _).mp le_rfl).1

public theorem pos_zero (A : SignedPorts β) (F : Finset (Fin A.count)) {x : β}
    (hx : x ∈ A.plus) : A.distTo F x = 0 := by
  have he := ((le_dist A F x _).mp le_rfl).2 x hx
  simpa [changed] using he

public theorem neg_full (ha : A.valid) (F : Finset (Fin A.count)) {x : β}
    (hx : x ∈ A.minus) : A.distTo F x = A.d - F.card := by
  refine le_antisymm (upper A F x) ((le_dist A F x _).mpr ⟨le_rfl,?_⟩)
  intro y hy
  exact Nat.sub_le_iff_le_add.mpr ((ha.2 x hx y hy).trans card_le_card_sdiff_add_card)

public theorem local_dist (A : SignedPorts β) (F : Finset (Fin A.count)) {x y : β}
    (h : ∀ i ∉ F, A.label x i = A.label y i) : A.distTo F x = A.distTo F y := by
  have he (z : β) : A.changed x z \ F = A.changed y z \ F := by
    ext i
    by_cases hi : i ∈ F
    · simp [hi]
    · simp [changed,hi,h i hi]
  have hd : A.distances F x = A.distances F y := by simp only [distances,he]
  unfold distTo
  simp only [hd]

public theorem dist_limits (A : SignedPorts β) (F : Finset (Fin A.count))
    (x : β) : A.distTo F x ≤ A.distTo ∅ x ∧ A.distTo ∅ x ≤ A.distTo F x + F.card := by
  have hl := (le_dist A F x _).mp le_rfl
  have hh := (le_dist A ∅ x _).mp le_rfl
  simp only [card_empty, tsub_zero, sdiff_empty] at hh
  constructor
  · rw [le_dist]
    simp only [card_empty, tsub_zero, sdiff_empty]
    exact ⟨hl.1.trans (Nat.sub_le _ _),
      fun y hy => (hl.2 y hy).trans (card_le_card sdiff_subset)⟩
  · rw [← Nat.sub_le_iff_le_add, le_dist]
    exact ⟨Nat.sub_le_sub_right hh.1 _,
      fun y hy => Nat.sub_le_iff_le_add.mpr ((hh.2 y hy).trans card_le_card_sdiff_add_card)⟩

end SignedPorts

end
end TruthMines.Results.DistributedReadoutBarrier
