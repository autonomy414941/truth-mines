module

public import TruthMines.Results.PrescribedBases.Kernel

/-! # The square system after prescribing the slot and the first positions -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

open Matrix

variable {V S : Type} {q b k : ℕ}

def scatter (x : Rect q k → ℤ) : Batch q k
  | i, none => if i = none then x none else 0
  | i, some (j,r) => x (some (j,r,i))

lemma scatter_inj {x : Rect q k → ℤ} (he : scatter x = 0) : x = 0 := by
  ext (_ | ⟨j,r,i⟩)
  · exact congrFun (congrFun he none) none
  · exact congrFun (congrFun he i) (some (j,r))

namespace Plan

variable [Fintype V] [NeZero q] (D : Plan V S q b k)

lemma total_add (s : ZMod q) (e : Fin b × S) (X Y : Batch q k) (a : Addr q k) :
    D.total s e (X+Y) a = D.total s e X a + D.total s e Y a := by
  simp [total, act, mul_add, sum_add_distrib]

noncomputable def entry (s : ZMod q) (e : Fin b × S) (r : Addr q k) : Rect q k → ℤ
  | none => D.coef (D.edge s e none) r none
  | some (j,a,i) => D.coef (D.edge s e i) r (some (j,a))

noncomputable def matrix (s : ZMod q) (e : Fin b × S) : Matrix (Rect q k) (Rect q k) ℤ :=
  of (fun a => D.entry s e (regular s a))

lemma scatter_total (s : ZMod q) (e : Fin b × S) (x : Rect q k → ℤ) (a : Rect q k) :
    D.total s e (scatter x) (regular s a) = (D.matrix s e *ᵥ x) a := by
  let c (i) (u) := D.coef (D.edge s e i) (regular s a) u
  change (∑ i, ∑ u, c i u * scatter x i u) = ∑ r, D.entry s e (regular s a) r * x r
  rw [sum_comm, Fintype.sum_option, Fintype.sum_option (f := fun r =>
    D.entry s e (regular s a) r * x r)]
  simp [Fintype.sum_prod_type, entry, scatter, mul_ite, c]

theorem nonsingular {s : ZMod q} (hs : D.good s) (e : Fin b × S) :
    (D.matrix s e).det ≠ 0 := by
  rw [ne_eq, ← exists_mulVec_eq_zero_iff, not_exists]
  rintro x ⟨hn, he⟩
  apply hn
  apply scatter_inj
  apply D.kernel hs e (by simp [scatter])
  intro a
  rw [D.scatter_total, he]
  rfl

end Plan

end TruthMines.Results.PrescribedBases
