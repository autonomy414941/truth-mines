import TruthMines.AlternatingRank.Difference
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Ordinary deterministic parity decision trees, including the cost of
resolving a coset by individual binary questions.
-/

open Module

namespace TruthMines.AlternatingRank

/-- Each internal node queries one binary linear functional. -/
inductive Tree (ι : Type*) where
  | leaf (a : Bit)
  | ask (q : Bits ι →ₗ[Bit] Bit) (children : Bit → Tree ι)

variable {ι : Type*}

def Tree.run : Tree ι → Bits ι → Bit
  | .leaf a, _ => a
  | .ask q t, x => (t (q x)).run x

def Tree.depth : Tree ι → ℕ
  | .leaf _ => 0
  | .ask _ t => max (t 0).depth (t 1).depth + 1

/-- A tree computing f everywhere with worst-case depth at most d. -/
def Computes (f : Bits ι → Bit) (d : ℕ) : Prop :=
  ∃ t : Tree ι, t.depth ≤ d ∧ ∀ x, t.run x = f x

theorem affine_tree (f : Bits ι → Bit) (h : Degree f 1) : Computes f 1 := by
  let L : Bits ι →ₗ[Bit] Bit :=
    { toFun := fun a => delta a f 0
      map_add' := affine_delta_add h 0
      map_smul' := fun t a => affine_delta_smul f 0 a t }
  refine ⟨.ask L (fun a => .leaf (a + f 0)), le_rfl, ?_⟩
  intro x
  change f (0+x) + f 0 + f 0 = _
  rw [zero_add, CharTwo.add_cancel_right]

private theorem read_list (r d : ℕ) (Q : Fin r → Bits ι →ₗ[Bit] Bit)
    (g : (Fin r → Bit) → Bits ι → Bit) (hg : ∀ a, Computes (g a) d) :
    Computes (fun x => g (fun i => Q i x) x) (r+d) := by
  induction r with
  | zero =>
    rw [zero_add]
    obtain ⟨t,ht,he⟩ := hg 0
    exact ⟨t, ht, fun x => (he x).trans (congrArg (fun a => g a x) (Subsingleton.elim _ _))⟩
  | succ r ih =>
    have branches (b : Bit) :
        Computes (fun x => g (Matrix.vecCons b (fun i => Q i.succ x)) x) (r+d) :=
      ih (fun i => Q i.succ) (fun u => g (Matrix.vecCons b u)) (fun _ => hg _)
    unfold Computes at branches
    choose t ht he using branches
    refine ⟨.ask (Q 0) t, ?_, ?_⟩
    · rw [Tree.depth, Nat.succ_add]
      exact Nat.succ_le_succ (max_le (ht 0) (ht 1))
    · intro x
      rw [Tree.run, he]
      have hq : Matrix.vecCons (Q 0 x) (fun i : Fin r => Q i.succ x) =
          fun i => Q i x := by
        funext i; cases i using Fin.cases <;> rfl
      exact congrArg (fun a => g a x) hq

theorem coset_tree [Fintype ι] (f : Bits ι → Bit) (U : Submodule Bit (Bits ι)) (r d : ℕ)
    (hr : Fintype.card ι ≤ finrank Bit U + r)
    (hg : ∀ P : Bits ι →ₗ[Bit] Bits ι, (∀ x, P x ∈ U) →
      ∀ a, Computes (fun x => f (P x + a)) d) : Computes f (r+d) := by
  obtain ⟨W,hw⟩ := U.exists_isCompl
  let P := U.projection W hw
  let e := (finBasis Bit W).equivFun
  let L := e.toLinearMap.comp (W.projectionOnto U hw.symm)
  let Q : Fin (finrank Bit W) → Bits ι →ₗ[Bit] Bit :=
    fun i => (LinearMap.proj i).comp L
  let g := fun a x => f (P x + (e.symm a).val)
  have he (x : Bits ι) : g (fun i => Q i x) x = f x := by
    change f (P x + (e.symm (e (W.projectionOnto U hw.symm x))).val) = _
    rw [e.symm_apply_apply, Submodule.coe_projectionOnto_apply,
      Submodule.projection_add_projection_eq_self]
  have hW := Submodule.finrank_add_eq_of_isCompl hw
  rw [Module.finrank_pi] at hW
  obtain ⟨t,ht,hx⟩ := read_list _ d Q g (fun a => hg P (Submodule.projection_apply_mem hw) _)
  exact ⟨t,by omega,fun x => (hx x).trans (he x)⟩

end TruthMines.AlternatingRank
