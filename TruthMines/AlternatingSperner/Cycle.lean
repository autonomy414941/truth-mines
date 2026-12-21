module

public import TruthMines.AlternatingSperner.Clique
public import TruthMines.AlternatingSperner.Skeleton
public import Mathlib.Data.Fintype.Option
import Mathlib.Order.WithBot

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.AlternatingSperner


/-- The r levels of two vertices and the apex. -/
abbrev Vertex (r : ℕ) := Option (Fin 2 × Fin r)

/-- The directed generalized Mycielskian Mᵣ(T₂) of Definition 12.
The two arcs incident to the apex point away from it. -/
def mycielski (r : ℕ) : Vertex r → Vertex r → Prop
  | none, some (_,j) => j.val + 1 = r
  | some (u,i), some (v,j) => u < v ∧
      ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | _, none => False

theorem loopless (r : ℕ) : ∀ x, ¬ mycielski r x x := by
  rintro (_ | ⟨u,i⟩) <;> simp [mycielski]

variable {r d : ℕ}

/-- Enumerate the path from one top vertex down to level zero,
across the bottom edge and back up to the other top vertex. -/
private def atPosition (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 2*r) : Vertex r :=
  some (if x % 2 = 1 then 0 else 1,
    ⟨if x ≤ r then r-x else x-(r+1), by split <;> omega⟩)

private theorem edge {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ 2*r) (hy : 1 ≤ y ∧ y ≤ 2*r)
    (h : Arc x y) : mycielski r (atPosition x hx) (atPosition y hy) := by
  unfold Arc at h
  have he : y % 2 ≠ 1 := by omega
  simp only [atPosition, mycielski, h.1, he, ↓reduceIte]
  refine ⟨by decide, ?_⟩
  split_ifs <;> omega

private theorem top {x : ℕ} (hx : 1 ≤ x ∧ x ≤ 2*r) (h : x = 1 ∨ x = 2*r) :
    mycielski r none (atPosition x hx) := by
  simp only [atPosition, mycielski]
  split_ifs <;> omega

theorem Skeleton.clique (S : Skeleton r d) : TransitiveCode (mycielski r) d (2^d+1) := by
  let f (i : S.I) (j : Fin d) : Vertex r := atPosition (S.word i j) (S.bounds i j)
  let w : WithBot S.I → Fin d → Vertex r :=
    WithBot.recBotCoe (fun _ => none) f
  let : Fintype (WithBot S.I) := inferInstanceAs (Fintype (Option S.I))
  refine ⟨WithBot S.I, inferInstance, inferInstance, w, ?_, ?_⟩
  · change Fintype.card (Option S.I) = _
    rw [Fintype.card_option, S.count]
  · intro i j h
    induction j using WithBot.recBotCoe with
    | bot => exact (not_lt_bot h).elim
    | coe j =>
      induction i using WithBot.recBotCoe with
      | bot =>
        obtain ⟨t,ht⟩ := S.boundary j
        exact ⟨t, top (S.bounds j t) ht⟩
      | coe i =>
        obtain ⟨t,ht⟩ := S.ordered i j (WithBot.coe_lt_coe.mp h)
        exact ⟨t, edge (S.bounds i t) (S.bounds j t) ht⟩

/-- At r=s+2 levels the length is 2·3^s. -/
theorem finite_bound (s : ℕ) :
    2 ^ (2*3^s) + 1 ≤ transitiveNumber (mycielski (s+2)) (2*3^s) := by
  obtain ⟨S⟩ := skeleton s
  exact S.clique.le (loopless _)

end TruthMines.AlternatingSperner
