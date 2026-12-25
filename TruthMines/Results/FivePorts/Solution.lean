module

public import TruthMines.Results.FivePorts.Statement
import TruthMines.Results.FivePorts.Task
import TruthMines.Results.FivePorts.Normalize
import TruthMines.Results.FivePorts.Incompatible

/-!
# Proofs for Five-Port Three-Set Agreement Extraction
-/

namespace TruthMines.Results.FivePorts

open scoped Classical
open Finset Function
open Core.Distributed.LinearizableObjects Core.Distributed.SharedMemory
open Core.Distributed.WaitFreeSystems

private theorem linked {P V : Type} {f : Table P V} (hf : DLSA f 3) (a : Name ↪ P) (b : Name ↪ V)
    (e : Name ≃ Name) (i j : Name) :
    e (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b) [i, j]) =
      rule f a b [e i, e j] := by
  let c := e.toEmbedding.trans b
  have g : ∀ x, e (invFun c (c x)) = invFun b (c x) := fun x => by
    rw [leftInverse_invFun c.injective x]
    exact (leftInverse_invFun b.injective (e x)).symm
  let op := call a b
  change e (invFun c (f [op (e j)] (op (e i)))) =
    invFun b (f [op (e j)] (op (e i)))
  rcases hf.valid [op (e j)] (op (e i)) with h | ⟨z, hz, h⟩
  · rw [h]; exact g i
  · rw [List.mem_singleton] at hz
    rw [h, hz]; exact g j

private theorem extract {P V : Type} {f : Table P V} (hf : DLSA f 3) (a : Name ↪ P) (b : Name ↪ V) :
    ∃ (e : Name ≃ Name) (t : Plan),
      Blocks (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b)) t := by
  by_contra no
  have all (e : Name ≃ Name) :
      Resistant (rule f (e.toEmbedding.trans a) (e.toEmbedding.trans b)) := by
    intro t
    by_contra g
    exact no ⟨e, t, g⟩
  have R : Resistant (rule f a b) := all (.refl _)
  obtain ⟨e, h⟩ := normalize (bounded f a b hf) R
  exact incompatible (bounded _ _ _ hf) (all e) (Regular.of_circle e (linked hf a b e) h)

public theorem five : Claim.five := by
  intro P V f hf a b
  obtain ⟨e, t, h⟩ := extract hf a b
  exact ⟨e, t, fun D => solves h D⟩

end TruthMines.Results.FivePorts
