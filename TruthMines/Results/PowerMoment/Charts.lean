module

public import TruthMines.Results.PowerMoment.Minors
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-! # Changing coordinates simultaneously in the diagonal fibers -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace PowerMoment

variable {E β : Type} [Field E] [CharZero E]
  {ℓ m d : ℕ} {b : β → E} {x : Fin m → J → E} {a : J → E}

abbrev Chart (m : ℕ) := Bool × (Fin m → J)

def adjust (useDiff : Bool) (x a : E) := if useDiff then x-a else x

def chartFn (d : ℕ) (b : β → E) (x : Fin m → J → E) (a : J → E)
    (c : Chart m) : Idx β m d → E :=
  Sum.elim b fun p => let k := pick (c.2 p.1) p.2
                      adjust c.1 (x p.1 k) (a k)

def jacVal {ι : Type} [Fintype ι] (f : ι → E) (w : Fin m → J → E) (c : Chart m) :=
  (∏ t, (f t)⁻¹) * ∏ i, w i (c.2 i)

namespace System

variable (s : System ℓ d b x a) (c : Chart m)

def tangentMatrix : Matrix (Idx β m d) (Idx β m d) E :=
  (kaehlerBasis s.tb).toMatrix (fun j => D ℚ E (chartFn d b x a c j))

lemma row_adjust (i : Fin m) (t : Fin d) (k : J) (z : E) (u) :
    s.row i t (D ℚ E (adjust u z (a k))) = s.row i t (D ℚ E z) := by
  cases u <;> simp [adjust,s.row_anchor]

lemma left (i : Idx β m d) (j : β) :
    s.tangentMatrix c i (.inl j) = if i = .inl j then 1 else 0 := by
  rw [tangentMatrix,Basis.toMatrix_apply]
  change (kaehlerBasis s.tb).repr (D ℚ E (columns d b x (.inl j))) i = _
  rw [← kaehlerBasis_apply s.tb,Basis.repr_self_apply]
  simp [eq_comm]

lemma blocks : s.tangentMatrix c = Matrix.fromBlocks 1
    ((s.tangentMatrix c).submatrix Sum.inl Sum.inr) 0
    (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (Matrix.blockDiagonal fun i => s.minor i (c.2 i))) := by
  ext j k
  rcases k with k|⟨k,u⟩
  · rw [s.left]
    cases j <;> simp [Matrix.one_apply]
  rcases j with j|⟨j,t⟩
  · rfl
  change s.row j t (D ℚ E (adjust c.1 (x k (pick (c.2 k) u)) (a (pick (c.2 k) u)))) =
    (Matrix.blockDiagonal fun i => s.minor i (c.2 i)) (t,j) (u,k)
  rw [s.row_adjust]
  by_cases h : j = k
  · subst k
    rw [Matrix.blockDiagonal_apply_eq]
    rfl
  rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
  exact s.off j k (Ne.symm h) t _

variable [Fintype β]

lemma ordinary : (s.tangentMatrix c).det = ∏ i, s.w i (c.2 i) := by
  rw [s.blocks,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_reindex_self,
    Matrix.det_blockDiagonal]
  rfl

include s in
lemma available (j) : chartFn d b x a c j ≠ 0 := by
  intro hj
  have hn := s.ordinary c
  have ht := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => s.w_ne i (c.2 i))
  refine ht (hn.symm.trans (Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_))
  simp [tangentMatrix,Basis.toMatrix_apply,hj]

lemma jacobian :
    jacVal (chartFn d b x a c) s.w c =
      (kaehlerBasis s.tb).det (fun j => dlog ℚ (chartFn d b x a c j)) := by
  let f := chartFn d b x a c
  rw [jacVal,← s.ordinary,← Matrix.det_mul_row]
  change _ = ((kaehlerBasis s.tb).toMatrix (fun j => dlog ℚ (f j))).det
  congr 1
  ext i j
  simp only [Matrix.of_apply,tangentMatrix,Basis.toMatrix_apply,dlog,map_smul,
    Finsupp.smul_apply,smul_eq_mul,f]

lemma jac_ne : jacVal (chartFn d b x a c) s.w c ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun t _ => inv_ne_zero (s.available c t))
    (prod_ne_zero_iff.mpr fun i _ => s.w_ne i (c.2 i))

end System

end PowerMoment
