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
    refine Eq.trans ?_ (add_left_cancel (he.trans (twice _).symm))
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

end

end TruthMines.Core.Distributed.ExecutionCells.Space
