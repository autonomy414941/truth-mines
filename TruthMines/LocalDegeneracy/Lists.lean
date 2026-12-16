module

public import TruthMines.LocalDegeneracy.Neighborhoods

/-!
# List coloring with a maximum degree bound
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.LocalDegeneracy

variable {V : Type*}

open HighGirthDegeneracy

variable {K : Type*} {A : OrderData V} {x y : V}

open SimpleGraph

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d n m r : ℕ}

private theorem from_order (L : V → Finset K) (hn : 0 < n) (hr : 0 < r)
    (large : 4*2^(8*r) ≤ m) (deg : Degenerate G (n*m*r))
    (tri : G.CliqueFree 3) (delta : G.maxDegree ≤ 2^n)
    (size : ∀ x, 32*n*m ≤ #(L x)) :
    ∃ c : G.Coloring K, ∀ x, c x ∈ L x := by
  obtain ⟨f, strict, bound⟩ := deg.rank univ
  let B : OrderData V := {
    time := f
    pred := fun y => univ.filter fun z => G.Adj y z ∧ f z < f y
    earlier := fun {_ _} he => (mem_filter.mp he).2.2 }
  have adj {y z} (e : z ∈ B.pred y) : G.Adj y z := (mem_filter.mp e).2.1
  have loc {y z} (e : z ∈ B.pred y) : z ∈ (Zone.ofGraph G).near y :=
    mem_insert_of_mem ((G.mem_neighborFinset y z).mpr (adj e))
  have sparse : Scale.Sparse B := by
    intro x y z hx hz he
    exact G.isIndepSet_neighborSet_of_triangleFree tri y
      ((G.mem_neighborSet y z).mpr (adj hz)) ((G.mem_neighborSet y x).mpr (adj hx))
      (adj he).ne (adj he)
  have limit (y) : #(B.pred y) ≤ n*m*r := by
    refine le_trans (card_le_card ?_) (bound y (mem_univ _))
    intro z hz
    simpa [B] using hz
  obtain ⟨g, lists, proper⟩ := Scale.list_color sparse hn hr large
    limit size (Zone.square_cover loc) (Zone.graph_bound G delta)
  refine ⟨Coloring.mk g ?_, lists⟩
  intro u v e
  rcases lt_or_gt_of_ne (strict u (mem_univ _) v (mem_univ _) e) with h | h
  · exact (proper v u (mem_filter.mpr ⟨mem_univ _, e.symm, h⟩)).symm
  exact proper u v (mem_filter.mpr ⟨mem_univ _, e, h⟩)

/-- At maximum degree at most 2^n we may save a factor proportional to r
in every list, as soon as d is at least n times 2^(11r). -/
theorem list_coloring (L : V → Finset K) (hn : 0 < n) (hr : 0 < r)
    (large : n * 2^(11*r) ≤ d) (deg : Degenerate G d)
    (tri : G.CliqueFree 3) (delta : G.maxDegree ≤ 2^n)
    (size : ∀ x, (64*d)/r ≤ #(L x)) :
    ∃ c : G.Coloring K, ∀ x, c x ∈ L x := by
  let m := d/(n*r)+1
  have pos : 0 < n*r := by positivity
  have big : 4*2^(8*r)*(n*r) ≤ d := by
    refine le_trans ?_ large
    calc
      _ = n*(4*2^(8*r)*r) := by ring
      _ ≤ n*(4*2^(8*r)*2^r) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ ≤ _ := by
        rw [show 4 = 2^2 by decide, ← pow_add, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have enough : 4*2^(8*r) ≤ m :=
    ((Nat.le_div_iff_mul_le pos).mpr big).trans (Nat.le_succ _)
  have bound : d ≤ n*m*r :=
    (Nat.lt_mul_div_succ d pos).le.trans_eq (show n*r*m = n*m*r by ring)
  have le : n*r ≤ d := (Nat.le_mul_of_pos_left _ (by positivity)).trans big
  have cost : 32*n*m ≤ (64*d)/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    unfold m
    nlinarith only [le, Nat.div_mul_le_self d (n*r)]
  exact from_order L hn hr enough (deg.mono bound) tri delta (fun x => cost.trans (size x))

end TruthMines.LocalDegeneracy
