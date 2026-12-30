module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Source
public import TruthMines.Results.DistributedReadoutBarrier.InterlaceProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Low-port cross terms give a flag of accessible negative spaces. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Frame

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {E : PortTests β} {q : ℕ}


@[expose] public def hidden (M : Frame α β) (E : PortTests β) (q : ℕ) : Hidden β where
  ports := E.n
  q := q
  enlarged S := Submodule.span ℂ {x | ∃ (A : Op β), A ∈ E.seen S ∧
    ∃ y v, x = A *ᵥ ((M.minus y)ᴴ *ᵥ v)}
  positive := Submodule.span ℂ {x | ∃ y v, x = (M.plus y)ᴴ *ᵥ v}

omit [DecidableEq α] in
public theorem plus_mem (M : Frame α β) (E : PortTests β) (q : ℕ)
    (y : Fin M.symbols) (v : α → ℂ) : (M.plus y)ᴴ *ᵥ v ∈ (M.hidden E q).positive :=
  Submodule.subset_span (show ∃ y' v', (M.plus y)ᴴ *ᵥ v = (M.plus y')ᴴ *ᵥ v' from ⟨y,v,rfl⟩)

omit [DecidableEq α] in
public theorem minus_mem (M : Frame α β) (E : PortTests β) (q : ℕ)
    (y : Fin M.symbols) (v : α → ℂ) : (M.minus y)ᴴ *ᵥ v ∈ (M.hidden E q).enlarged ∅ := by
  apply Submodule.subset_span
  exact ⟨1,E.one ∅,y,v,(Matrix.one_mulVec _).symm⟩

omit [DecidableEq α] in
public theorem viewed {F : Finset (Fin E.n)} {A : Op β} (hA : A.IsHermitian)
    (ha : A ∈ E.seen F) : (M.hidden E q).access F A := by
  refine ⟨hA,?_⟩
  intro S hS _ x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B,hb,z,v,rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨A*B,E.mul S A (E.incl hS ha) B hb,z,v,Matrix.mulVec_mulVec _ _ _⟩
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hy

omit [DecidableEq α] in
private theorem vanishing (h : M.privateOn E q)
    (F : Finset (Fin E.n)) (hf : F.card ≤ q) (y : Fin M.symbols) {x : β → ℂ}
    (hx : x ∈ (M.hidden E q).enlarged F) : M.plus y *ᵥ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A,hA,z,v,rfl⟩ := hx
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.2 F hf A hA y z,Matrix.zero_mulVec]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add,hx,hy,add_zero]
  | smul a x _ hx => rw [Matrix.mulVec_smul,hx,smul_zero]

omit [DecidableEq α] in
public theorem erases (h : M.privateOn E q) (hq : 0 < q) : (M.hidden E q).valid := by
  refine ⟨hq,?_,?_⟩
  · intro S T hST
    apply Submodule.span_mono
    rintro x ⟨A,ha,y,v,hv⟩
    exact ⟨A,E.incl hST ha,y,v,hv⟩
  · intro F hf x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,v,rfl⟩ := hx
      rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
        vanishing h F hf z hy,dotProduct_zero]
    | zero => simp
    | add x z _ _ hx hz => rw [star_add,add_dotProduct,hx,hz,add_zero]
    | smul a x _ hx => rw [star_smul,smul_dotProduct,hx,smul_zero]

end Frame

end
end TruthMines.Results.DistributedReadoutBarrier
