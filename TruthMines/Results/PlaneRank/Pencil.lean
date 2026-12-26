module

public import TruthMines.Results.PlaneRank.Residual
public import TruthMines.Results.PlaneRank.Edges

/-! # A pencil and a line yield an entire edge matrix after the first pivot -/

@[expose] public section

open Configuration Configuration.ProjectivePlane Matrix
open scoped Classical

namespace TruthMines.Results.PlaneRank

variable (P L : Type*) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private theorem perspective :
    let I := Fin (order P L + 1)
    ∃ (H : L) (z : P) (x : I → P) (l : I → L), z ∉ H ∧
      (∀ i, x i ∈ H) ∧ (∀ i, z ∈ l i) ∧ Function.Injective x ∧ Function.Injective l ∧
      (∀ i j, x i ∈ l j ↔ i = j) := by
  obtain ⟨-, -, -, H, -⟩ := exists_config (P := P) (L := L)
  obtain ⟨z, hz⟩ := Configuration.Nondegenerate.exists_point (P := P) H
  let I := Fin (order P L + 1)
  have hc : Fintype.card {u : P // u ∈ H} = order P L + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact pointCount_eq P H
  let e := (Fintype.equivFinOfCardEq hc).symm
  let x : I → P := fun i => (e i).val
  have hx (i : I) : x i ∈ H := (e i).property
  have hinj : Function.Injective x := fun _ _ he => e.injective (Subtype.ext he)
  have hne (i : I) : z ≠ x i := fun he => hz (he.symm ▸ hx i)
  let l : I → L := fun i => mkLine (L := L) (hne i)
  have hl (i : I) : z ∈ l i := (mkLine_ax (hne i)).1
  have hi (i : I) : x i ∈ l i := (mkLine_ax (hne i)).2
  have cross (i j : I) : x i ∈ l j ↔ i = j := by
    refine ⟨fun h => hinj ?_, fun h => h ▸ hi i⟩
    exact (Configuration.Nondegenerate.eq_or_eq h (hi j) (hx i) (hx j)).resolve_right
      fun he => hz (he ▸ hl j)
  exact ⟨H,z,x,l,hz,hx,hl,hinj,fun i j he => (cross i j).mp (he ▸ hi i),cross⟩

variable {P L}

theorem pencil_rank (K : Type*) [Field K] (h : (order P L : K) = 0) :
    let a : Flag P L → P × L := Subtype.val
    let E := outside K P L
    ∃ b : Edge (order P L) → P × L,
      (wires E b b + wires E b a * wires E a b + 1).rank ≤ order P L := by
  obtain ⟨H,z,x,l,hz,hx,hl,hix,hil,hxl⟩ := perspective P L
  let n := order P L
  let b : Edge n → P × L := fun e => (x (Edge.left e), l (Edge.right e))
  let a : Flag P L → P × L := Subtype.val
  let E := outside K P L
  have ho (i j : Fin (n+1)) : E (x i) (l j) = 1 - Edge.delta K i j := by
    by_cases he : i = j <;> simp [E, outside, hxl, Edge.delta, he]
  have hd (i j : Fin (n+1)) : (if i = j then 0 else 1 : K) = 1 - Edge.delta K i j := by
    by_cases he : i = j <;> simp [Edge.delta, he]
  have he : wires E b b + wires E b a * wires E a b + 1 =
      Edge.boundary K n * (Edge.boundary K n)ᵀ := by
    ext e f
    rw [Matrix.add_apply, Matrix.add_apply]
    have hc := residual_entry K h b z H hz (fun i => hx (Edge.left i))
      (fun i => hl (Edge.right i)) e f
    rw [hc]
    simp only [wires, of_apply, b, hix.eq_iff, hil.eq_iff, ho, hd, neg_mul, ← sub_eq_add_neg]
    exact Edge.gram K e f
  refine ⟨b, ?_⟩
  rw [he]
  exact (rank_mul_le_left _ _).trans (Edge.rank_boundary K n)

end TruthMines.Results.PlaneRank
