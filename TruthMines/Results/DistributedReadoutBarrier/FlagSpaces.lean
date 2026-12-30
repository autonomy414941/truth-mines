module
public import TruthMines.Results.DistributedReadoutBarrier.SpaceProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Spaces reached by at most j ports, allowing the ports in F as well. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {C : Hidden β} {F : Finset (Fin C.ports)}

/-- A sequence of nested subspaces, with F available for free. -/
@[expose] public def level (C : Hidden β) (F : Finset (Fin C.ports)) (j : ℕ) : ColSpace β :=
  ⨆ A : {A : Finset (Fin C.ports) // A.card ≤ j}, C.enlarged (F ∪ A.1)

omit [Fintype β] [DecidableEq β] in
public theorem grows (C : Hidden β) (F : Finset (Fin C.ports)) : Monotone (level C F) := by
  intro i j hij
  unfold level
  apply iSup_le
  intro A
  exact le_iSup_of_le (⟨A.1,A.2.trans hij⟩ : {A : Finset (Fin C.ports) // A.card ≤ j}) le_rfl

omit [DecidableEq β] in
public theorem lower (h : C.valid) (F : Finset (Fin C.ports)) (j : ℕ) :
    level C ∅ j ≤ level C F j := by
  unfold level
  apply iSup_mono
  intro A
  exact h.2.1 (union_subset_union (empty_subset _) (Subset.refl _))

omit [DecidableEq β] [Fintype β] in
public theorem upper (hF : F.card ≤ 1) (j : ℕ) :
    level C F j ≤ level C ∅ (j+1) := by
  unfold level
  apply iSup_le
  intro A
  have hc := (card_union_le F A.1).trans (Nat.add_le_add hF A.2)
  have hs : (F ∪ A.1).card ≤ j+1 := by omega
  exact le_iSup_of_le (⟨F ∪ A.1,hs⟩ : {A : Finset (Fin C.ports) // A.card ≤ j+1})
    (by simp)

omit [DecidableEq β] in
public theorem start (h : C.valid) (F : Finset (Fin C.ports)) :
    C.enlarged ∅ ≤ level C F 0 := by
  unfold level
  exact le_iSup_of_le (⟨∅,by simp⟩ : {A : Finset (Fin C.ports) // A.card ≤ 0})
    (h.2.1 (empty_subset _))

public theorem orthogonal (h : C.valid) {j : ℕ} (hj : F.card + j ≤ C.q)
    {x : β → ℂ} (hx : x ∈ C.positive) : proj (level C F j) *ᵥ x = 0 := by
  apply kills
  intro y hy
  refine Submodule.iSup_induction (motive := fun v => star x ⬝ᵥ v = 0) _ hy ?_ (by simp) ?_
  · intro A y hA
    exact h.2.2 _ ((card_union_le F A.1).trans ((Nat.add_le_add_left A.2 _).trans hj)) x hx y hA
  · intro u v hu hv
    rw [dotProduct_add, hu, hv, add_zero]

public theorem stable {j : ℕ} (hj : F.card + j ≤ C.q) {A : Op β} (ha : C.access F A) :
    A * proj (level C F j) = proj (level C F j) * A := by
  apply commutes ha.1
  intro x hx
  refine Submodule.iSup_induction (motive := fun v => A *ᵥ v ∈ level C F j) _ hx ?_ (by simp) ?_
  · intro S y hS
    have hb := (card_union_le F S.1).trans ((Nat.add_le_add_left S.2 _).trans hj)
    exact (le_iSup (fun T : {T : Finset (Fin C.ports) // T.card ≤ j} =>
      C.enlarged (F ∪ T.1)) S) (ha.2 _ subset_union_left hb y hS)
  · intro x y hx hy
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
