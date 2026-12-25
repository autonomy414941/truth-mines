module

public import TruthMines.Results.HighGirthDegeneracy.Hits
public import TruthMines.Results.HighGirthDegeneracy.Estimates

/-!
# A coloring recurrence for a bounded set of predecessors
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

open TruthMines.Results.HighGirthDegeneracy

variable {V : Type*} {A : OrderData V} {s k q d m t b : ℕ} {W : Finset V}

/-- Restrict predecessor sets to the subgraph induced by W. -/
def restrict (A : OrderData V) (W : Finset V) : OrderData V where
  time := A.time
  pred x := if x ∈ W then A.pred x ∩ W else ∅
  earlier := by
    intro x y he
    split at he
    · exact A.earlier (mem_inter.mp he).1
    · simp at he

theorem mem_restrict {x y : V} :
    y ∈ (A.restrict W).pred x ↔ x ∈ W ∧ y ∈ A.pred x ∧ y ∈ W := by
  by_cases e : x ∈ W <;> simp [restrict, e]

theorem layer_restrict (i : ℕ) (x : V) :
    (A.restrict W).layer i x ⊆ A.layer i x := by
  induction i generalizing x with
  | zero => exact Subset.refl _
  | succ i ih =>
    intro z hz
    obtain ⟨y, hy, hz⟩ := (A.restrict W).mem_step.mp hz
    exact A.mem_step.mpr ⟨y, (mem_restrict.mp hy).2.1, ih y hz⟩

theorem Branches.restrict (tree : A.Branches k) (W) : (A.restrict W).Branches k := by
  intro x y y' z hy hy' i j hi hj hz hz'
  exact tree (mem_restrict.mp hy).2.1 (mem_restrict.mp hy').2.1 hi hj
    (layer_restrict i y hz) (layer_restrict j y' hz')

theorem Limit.restrict (limit : A.Limit W d) (x) : #((A.restrict W).pred x) ≤ d := by
  by_cases e : x ∈ W
  · simpa only [OrderData.restrict, ite_eq_left e] using limit x e
  · simp [OrderData.restrict, e]

theorem paint_of_restrict {X : Finset V} (sub : X ⊆ W)
    (col : (A.restrict W).Paint X q) : A.Paint X q := by
  obtain ⟨c, bound, good⟩ := col
  exact ⟨c, bound, fun x hx y hy he => good x hx y hy
    (mem_restrict.mpr ⟨sub hx, he, sub hy⟩)⟩

variable [Fintype V]

/-- Cover all the witnesses with independent sets and then use k palettes on the
vertices left over. The cost of coloring each part is a parameter for iteration. -/
theorem reduction (tree : A.Branches (k+2)) (limit : A.Limit W d)
    (large : 4*2^t ≤ m) (bound : d ≤ m*t) (hd : 0 < d)
    (size : Fintype.card V ≤ 2^(d^k)) (stride : d ≤ b*s)
    (cost : ∀ X ⊆ W, (∀ x ∈ X, #(A.pred x ∩ X) < s) → A.Paint X q) :
    A.Paint W (48*m*b^k + k*q) := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) large
  have p := parameters hm
  obtain ⟨X, col, thin⟩ := hit_all limit.restrict (tree.restrict W) p.pos.le p.small
    (p.budget large bound) (p.enough hd size stride)
  have col1 := paint_of_restrict (inter_subset_left (s₁ := W) (s₂ := X))
    (col.mono inter_subset_right le_rfl)
  have thin' (x : V) : #((A.restrict W).layer k x ∩ (W \ X)) < s^k := by
    refine lt_of_le_of_lt (card_le_card ?_) (thin x)
    exact fun y hy => mem_sdiff.mpr ⟨(mem_inter.mp hy).1, (mem_sdiff.mp (mem_inter.mp hy).2).2⟩
  have sub : W \ X ⊆ W := sdiff_subset
  have col2 : A.Paint (W \ X) (k*q) := by
    apply paint_of_restrict sub
    apply paint_residual (tree.restrict W) thin'
    intro Y hy deg
    have hs := hy.trans sub
    have rel (x : V) (hx : x ∈ Y) : A.pred x ∩ Y ⊆ (A.restrict W).pred x ∩ Y := by
      intro z hz
      obtain ⟨hp, hz⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨mem_restrict.mpr ⟨hs hx, hp, hs hz⟩, hz⟩
    obtain ⟨c, bound', good⟩ := cost Y hs
      (fun x hx => lt_of_le_of_lt (card_le_card (rel x hx)) (deg x hx))
    exact ⟨c, bound', fun x hx y hy he => good x hx y hy (mem_restrict.mp he).2.1⟩
  refine (col1.union col2).mono ?_ le_rfl
  intro z hz
  by_cases ht : z ∈ X
  · exact mem_union_left _ (mem_inter.mpr ⟨hz, ht⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, ht⟩)

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData
  (restrict mem_restrict layer_restrict paint_of_restrict reduction)
namespace Branches
export TruthMines.Core.Combinatorics.OrderData.Branches (restrict)
end Branches
namespace Limit
export TruthMines.Core.Combinatorics.OrderData.Limit (restrict)
end Limit
end OrderData

end TruthMines.Results.HighGirthDegeneracy
