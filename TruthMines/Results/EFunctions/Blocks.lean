module

public import TruthMines.Results.EFunctions.LocalFrame

/-! # Evaluation detects all sections of a direct sum of local modules -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions.LocalFrame

open Matrix Finset PowerSeries

variable {J : Type} [Fintype J] {g : Poly} (b : LocalFrame g J)
    (ι : Type) [Fintype ι] [DecidableEq ι]

def block : Matrix (ι × J) (ι × J) Poly :=
  Matrix.of fun i j => if i.1 = j.1 then b.mat i.2 j.2 else 0

def observation (i : ι) (j : ι × J) : ℚ := if i = j.1 then b.init j.2 else 0

variable {ι}

def sectionAt (p : ι × J → Poly) (i : ι) := b.realize (fun j => p (i,j))

omit [Fintype ι] [DecidableEq ι] in
lemma sectionAt_add (p q : ι × J → Poly) (i : ι) :
    b.sectionAt (p+q) i = b.sectionAt p i + b.sectionAt q i :=
  map_add b.realize (fun j => p (i,j)) (fun j => q (i,j))

omit [Fintype ι] [DecidableEq ι] in
lemma sectionAt_smul (q : Poly) (p : ι × J → Poly) (i : ι) :
    b.sectionAt (q • p) i = shift q * b.sectionAt p i :=
  b.realize_smul q (fun j => p (i,j))

lemma atOne_observation (p : ι × J → Poly) (i : ι) :
    atOne p ⬝ᵥ b.observation ι i = constantCoeff (b.sectionAt p i) := by
  simp [sectionAt, at_zero, dotProduct, Fintype.sum_prod_type, observation, mul_ite, atOne,
    sum_ite_irrel]

lemma sectionAt_op (p : ι × J → Poly) (i : ι) :
    b.sectionAt ((Connection.coordinates g (b.block ι)).op p) i =
      localDiff g (b.sectionAt p i) := by
  rw [sectionAt, sectionAt, ← realize_op]
  congr 1
  funext j
  simp [coordinates_op, block, Fintype.sum_prod_type, ite_mul, sum_ite_irrel]

lemma sectionAt_iter (p : ι × J → Poly) (i : ι) (k : ℕ) :
    b.sectionAt ((Connection.coordinates g (b.block ι)).op^[k] p) i =
      (localDiff g)^[k] (b.sectionAt p i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sectionAt_op, ih, Function.iterate_succ_apply']

theorem detects (hg : g.eval 1 ≠ 0) :
    Detects (Connection.coordinates g (b.block ι)) (b.observation ι) := by
  intro p hp
  by_contra! h
  apply hp
  funext ⟨i,j⟩
  have he : b.sectionAt p i = 0 := localDiff_detects hg _ fun k => by
    rw [← sectionAt_iter, ← atOne_observation, h]
  exact congrFun (b.injective (he.trans (map_zero b.realize).symm)) j

end TruthMines.EFunctions.LocalFrame
