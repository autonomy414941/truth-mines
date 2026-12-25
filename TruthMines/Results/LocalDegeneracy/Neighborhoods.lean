module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import TruthMines.Results.LocalDegeneracy.Start

/-!
# Influence of a color and the fourth power of the graph
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics SimpleGraph

namespace Zone

def square (Z : Zone V) : Zone V where
  near x := (Z.near x).biUnion Z.near
  self x := mem_biUnion.mpr ⟨x, Z.self x, Z.self x⟩
  symm := by
    intro x y he
    obtain ⟨z, h, h'⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨z, Z.symm h', Z.symm h⟩

theorem reach {Z : Zone V} {x y z : V} (h : y ∈ Z.near x) (h' : z ∈ Z.near y) :
    z ∈ Z.square.near x := mem_biUnion.mpr ⟨y, h, h'⟩

theorem square_bound {Z : Zone V} {d : ℕ} (limit : ∀ x, #(Z.near x) ≤ d)
    (x : V) : #(Z.square.near x) ≤ d^2 := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_card_nsmul (Z.near x) (fun y => #(Z.near y)) d (fun y _ => limit y)
  rw [sq]
  exact h.trans (by simpa using Nat.mul_le_mul_right d (limit x))

theorem square_cover {Z : Zone V} {A : OrderData V}
    (loc : ∀ {y x}, x ∈ A.pred y → x ∈ Z.near y)
    (x : V) : Z.square.square.Together (Scale.affects A x) := by
  have two {y} (h : Scale.affects A x y) : x ∈ Z.square.near y := by
    rcases h with e | ⟨z, hy, hx⟩
    · exact reach (loc e) (Z.self _)
    · exact reach (loc hy) (loc hx)
  exact fun _ _ h h' => reach (two h) (Z.square.symm (two h'))

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ofGraph : Zone V where
  near x := insert x (G.neighborFinset x)
  self x := mem_insert_self _ _
  symm := by
    intro x y e
    rcases mem_insert.mp e with eq | e
    · exact mem_insert.mpr (Or.inl eq.symm)
    exact mem_insert_of_mem ((G.mem_neighborFinset y x).mpr
      ((G.mem_neighborFinset x y).mp e).symm)

theorem graph_bound {n : ℕ} (delta : G.maxDegree ≤ 2^n) (x : V) :
    #((ofGraph G).square.square.near x) ≤ (2^n+1)^4 := by
  have one (y) : #((ofGraph G).near y) ≤ 2^n+1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree y).trans delta
  simpa only [← pow_mul] using square_bound (square_bound one) x

end Zone

end TruthMines.Results.LocalDegeneracy
