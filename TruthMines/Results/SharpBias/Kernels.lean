module

public import TruthMines.Results.SharpBias.Geometry
public import TruthMines.Results.SharpBias.Planes
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The matrix of a contraction, and its kernel after taking a section
of the second space over an extension field. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Matrix Module
noncomputable section

variable {F K I J O Q M : Type} [Field F] [Field K] [Algebra F K]
  [Fintype I] [Fintype J] [Fintype O] [Fintype Q] [DecidableEq Q]

def contraction (T : O → I → J → F) (x : I → F) : Matrix O J F :=
  of fun o j => ∑ i, T o i j * x i

omit [Fintype O] in
theorem contraction_apply (T : O → I → J → F) (x : I → F) (y : J → F) (o : O) :
    (contraction T x *ᵥ y) o = pair (T o) x y := by
  simp only [contraction, of_apply, mulVec, dotProduct, sum_mul, pair, smul_eq_mul, mul_assoc]
  rw [sum_comm]

omit [Fintype O] [Fintype J] in
theorem map_contract (T : O → I → J → F) (x : I → F) :
    (contraction T x).map (algebraMap F K) =
      contraction (liftTensor K T) (algebraMap F K ∘ x) := by
  ext
  simp [contraction, liftTensor]

theorem rank_lift (A : Matrix O J F) : (A.map (algebraMap F K)).rank ≤ A.rank := by
  classical
  let V := Submodule.span F (Set.range A.col)
  let B := finBasis F V
  let L : Matrix O (Fin (finrank F V)) F := of fun o i => (B i).val o
  let R : Matrix (Fin (finrank F V)) J F := of fun i j =>
    B.repr (⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩ : V) i
  have he : A = L * R := by
    ext o j
    have hh := B.sum_repr (⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩ : V)
    simpa only [L, R, Matrix.mul_apply, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, mul_comm] using
      congrArg (fun u : V => u.val o) hh.symm
  calc
    _ = (L.map (algebraMap F K) * R.map (algebraMap F K)).rank := by
      rw [← Matrix.map_mul, ← he]
    _ ≤ (L.map (algebraMap F K)).rank := rank_mul_le_left _ _
    _ ≤ finrank F V := by simpa using (L.map (algebraMap F K)).rank_le_card_width
    _ = A.rank := A.rank_eq_finrank_span_cols.symm

def fiberMatrix (T : O → I → J → F) (f : J ≃ Q ⊕ M) (b : M → Q → K) (x : I → F) :
    Matrix O Q K :=
  (contraction T x).map (algebraMap F K) * of (frame f b)

def nullity (T : O → I → J → F) (f : J ≃ Q ⊕ M) (b : M → Q → K) (x : I → F) :=
  finrank K (LinearMap.ker (fiberMatrix T f b x).mulVecLin)

theorem nullity_bound (T : O → I → J → F) (f : J ≃ Q ⊕ M) (b : M → Q → K) (x : I → F) :
    Fintype.card Q ≤ (contraction T x).rank + nullity T f b x := by
  have h : (fiberMatrix T f b x).rank ≤ (contraction T x).rank :=
    (rank_mul_le_left _ _).trans (rank_lift _)
  have he := (fiberMatrix T f b x).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at he
  rw [← he]
  exact Nat.add_le_add_right h _

omit [Fintype O] in
theorem fiber_coordinates (T : O → I → J → F) (f : J ≃ Q ⊕ M) (b : M → Q → K) (x : I → F) :
    ∃ g : (Fin (nullity T f b x) → K) →ₗ[K] (Q → K), Function.Injective g ∧
      ∀ v o, pair (liftTensor K T o) (algebraMap F K ∘ x) (rise f b (g v)) = 0 := by
  let V := LinearMap.ker (fiberMatrix T f b x).mulVecLin
  let B := (finBasis K V).equivFun.symm
  refine ⟨V.subtype.comp B.toLinearMap, V.subtype_injective.comp B.injective, ?_⟩
  intro v o
  have hh : fiberMatrix T f b x *ᵥ (B v).val = 0 := (B v).property
  rw [fiberMatrix, map_contract, ← mulVec_mulVec] at hh
  rw [← contraction_apply]
  exact congrFun hh o

end
end TruthMines.Results.SharpBias
