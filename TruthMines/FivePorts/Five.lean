module

public import TruthMines.FivePorts.Task
public import TruthMines.FivePorts.Normalize
public import TruthMines.FivePorts.Incompatible

/-!
# Every deterministic three-set agreement object on at least five ports yields (3,2)
-/

@[expose] public noncomputable section

namespace TruthMines.FivePorts

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

variable {P V D : Type} {s : Setup P V} {w y : W s D} {i j : Actor}


variable {f : Table P V}

/-- Relabeling preserves the physical operations, including their
proposal values. Relabel the reply by the same permutation. -/
theorem linked (hf : DLSA f 3) (a : Name ↪ P) (b : Name ↪ V)
    (e : Name ≃ Name) (i j : Name) :
    e (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b) [i,j]) =
      rule f a b [e i,e j] := by
  let c := e.toEmbedding.trans b
  have g : ∀ x, e (invFun c (c x)) = invFun b (c x) := fun x => by
    rw [leftInverse_invFun c.injective x]
    exact (leftInverse_invFun b.injective (e x)).symm
  let op := call a b
  change e (invFun c (f [op (e j)] (op (e i)))) =
    invFun b (f [op (e j)] (op (e i)))
  rcases hf.valid [op (e j)] (op (e i)) with h|⟨z,hz,h⟩
  · rw [h]; exact g i
  · rw [List.mem_singleton] at hz
    rw [h,hz]; exact g j

theorem extract (hf : DLSA f 3) (a : Name ↪ P) (b : Name ↪ V) :
    ∃ (e : Name ≃ Name) (t : Plan),
      Blocks (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b)) t := by
  by_contra no
  have all (e : Name ≃ Name) :
      Resistant (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b)) := by
    intro t
    by_contra g
    exact no ⟨e,t,g⟩
  have R : Resistant (rule f a b) := all (.refl _)
  obtain ⟨e,h⟩ := normalize (bounded f a b hf) R
  exact incompatible (bounded _ _ _ hf) (all e) (Regular.of_circle e (linked hf a b e) h)

/-- Fix any five ports and five distinct labels. On one initialized
instance of the given table, three processes can solve (3,2) agreement,
over any input alphabet. The scripts use only the selected operations. -/
theorem five (hf : DLSA f 3) (a : Fin 5 ↪ P) (b : Fin 5 ↪ V) :
    ∃ (e : Name ≃ Name) (t : Plan), ∀ D : Type,
      Solves ⟨f,e.toEmbedding.trans a,e.toEmbedding.trans b,t⟩ D := by
  obtain ⟨e,t,h⟩ := extract hf a b
  exact ⟨e,t,fun D => solves h D⟩

end TruthMines.FivePorts
