module

public import TruthMines.Core.Distributed.ExecutionCells.PriorityCells

/-!
# Cone and augmentation of execution cells

The augmented simplex cone identity, the cell ring, and cancellation of its boundary. The square-zero hypothesis belongs to the actual cell complex and is supplied by consumers.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {D : Type} [DecidableEq D]

def cone (d : D) (z : Chain D) (O : Finset D) : ZMod 2 :=
  if d ∈ O then z (O.erase d) else 0

variable [Fintype D] in
theorem cone_boundary {z : Chain D} (d : D) (h : ∀ R, boundary z R = 0) :
    ∀ R, boundary (cone d z) R = z R := by
  intro R
  by_cases hd : d ∈ R
  · have hset : univ \ R.erase d = insert d (univ \ R) := by
      ext i
      by_cases e : i = d <;> simp [e]
    have he := h (R.erase d)
    rw [boundary, hset, sum_insert (by simp [hd]), insert_erase hd] at he
    refine Eq.trans ?_ (add_left_cancel (he.trans (CharTwo.add_self_eq_zero _).symm))
    refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ d := fun ep => (mem_sdiff.mp hi).2 (ep ▸ hd)
    simp [cone, hd, erase_insert_of_ne hn]
  · unfold boundary
    rw [sum_eq_single_of_mem d (mem_sdiff.mpr ⟨mem_univ _,hd⟩)]
    · simp [cone,hd]
    · intro i _ hi
      simp [cone, hd, Ne.symm hi]

section

variable {P A V S : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]

def ringChain (x : Disk P A V S) (f : Disk P A V S → Chain D) (R : Finset D) : ZMod 2 :=
  unitTerm (x.dim univ) R + ∑ a ∈ x.cuts univ, f (x.cut a) R

def aug (R : Finset D) (x : Disk P A V S) := unitTerm (x.dim univ) R

theorem aug_bd (R : Finset D) (x : Disk P A V S) : Disk.bd univ x (aug R) = 0 := by
  simp only [Disk.bd,sum_eval,pt,aug]
  exact Box.cuts_unit x.box R

theorem ring_sum_of_square (x : Disk P A V S)
    (h : bind (Disk.bd univ x) (Disk.bd univ) = 0)
    (f : Disk P A V S → Chain D) (R : Finset D) :
    (∑ a ∈ x.cuts univ, ringChain (x.cut a) f R) = 0 := by
  unfold ringChain
  have he : (∑ a ∈ x.cuts univ, unitTerm ((x.cut a).dim univ) R) = 0 :=
    Box.cuts_unit x.box R
  rw [sum_add_distrib,he,zero_add]
  have hs := congrFun h (fun y => f y R)
  simpa only [Disk.bd,sum_bind,pt_bind,sum_eval,pt,Pi.zero_apply] using hs

variable [Fintype D]

theorem ring_boundary_of_faces (x : Disk P A V S)
    (f : Disk P A V S → Chain D)
    (h : bind (Disk.bd univ x) (Disk.bd univ) = 0)
    (hf : ∀ a ∈ x.cuts univ, ∀ R, boundary (f (x.cut a)) R = ringChain (x.cut a) f R)
    (Q : Finset D) : boundary (ringChain x f) Q = 0 := by
  have e : (∑ i ∈ univ \ Q, unitTerm (x.dim univ) (insert i Q)) = 0 :=
    sum_eq_zero fun _ _ => by simp [unitTerm]
  unfold boundary ringChain
  rw [sum_add_distrib,e,zero_add,sum_comm]
  exact Eq.trans (sum_congr rfl fun a ha => hf a ha Q) (ring_sum_of_square x h f Q)

end

section

variable {X : Type} [Fintype D]

theorem On.boundary_eval {Q : X → Prop} {z : Ch X} (h : On Q z)
    (u : X → Chain D) (O : Finset D) :
    boundary (fun A => z (fun y => u y A)) O = z (fun y => boundary (u y) O) := by
  induction h with
  | zero => simp [boundary]
  | atom => rfl
  | add _ _ u v =>
    simp only [boundary,Pi.add_apply,sum_add_distrib] at *
    rw [u,v]

theorem On.decode_boundary {P : X → Prop} {z : Ch X} (h : On P z)
    (E : X → Ch X) (L A : X → Chain D)
    (hl : ∀ x, P x → ∀ R, boundary (L x) R = A x R + E x (fun y => L y R))
    (O : Finset D) :
    boundary (fun Q => z (fun y => L y Q)) O =
      z (fun y => A y O) + bind z E (fun y => L y O) := by
  rw [On.boundary_eval h]
  induction h with
  | zero => simp
  | atom hx => exact hl _ hx O
  | add _ _ u v => simp only [Pi.add_apply,add_bind,u,v,add_add_add_comm]

end

end TruthMines.Core.Distributed.ExecutionCells.Space
