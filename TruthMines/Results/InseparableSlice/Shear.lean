module

public import TruthMines.Results.InseparableSlice.Factors

/-! Over an extension containing a square root r of t, replace u by u+r.
Apply the tensor product of these involutions to each of the three legs. -/

open Matrix Finset TruthMines.Core.Algebra.TensorStrength

@[expose] public section

namespace TruthMines.Results.InseparableSlice

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

def shear (r : K) : Matrix Bool Bool K :=
  Matrix.of fun b a => if b = a then 1 else if b then 0 else r

def shift (r : Fin n → K) : Matrix (Word n) (Word n) K :=
  box fun i => shear (r i)

theorem shift_square [CharP K 2] (r : Fin n → K) : shift r * shift r = 1 := by
  have hh (t : K) : shear t * shear t = 1 := by
    ext a b
    cases a <;> cases b <;> simp [shear, mul_apply, one_apply, CharTwo.add_self_eq_zero]
  unfold shift
  rw [box_mul]
  simp_rw [hh]
  exact box_one

/-- Apply the change of variables to the first leg only. -/
def first (t r : K) (a : Bool) : Matrix Bool Bool K :=
  Matrix.of fun b c => ∑ j, shear r j a * localTable t j b c

theorem local_change [CharP K 2] (t r : K) (h : r ^ 2 = t) (a : Bool) :
    (shear r)ᵀ * first t r a * shear r = Matrix.of (localTable (0 : K) a) := by
  subst t
  ext i j
  cases a <;> cases i <;> cases j <;>
    simp [shear, first, localTable, mul_apply, pow_two, CharTwo.add_self_eq_zero]

theorem first_leg (t r : Fin n → K) (x : Word n → K) :
    contraction (tensor t) (shift r *ᵥ x) =
      ∑ a, x a • box (fun i => first (t i) (r i) (a i)) := by
  ext b c
  simp only [contraction, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    mulVec, dotProduct, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [box, first, of_apply, Fintype.prod_sum, mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun j _ => ?_
  change ((∏ i, shear (r i) (j i) (a i)) * x a) * _ = _
  unfold tensor
  rw [mul_comm _ (x a), mul_assoc]

theorem three_legs [CharP K 2] (t r : Fin n → K) (h : ∀ i, r i ^ 2 = t i)
    (x : Word n → K) :
    (shift r)ᵀ * contraction (tensor t) (shift r *ᵥ x) * shift r =
      contraction (tensor (0 : Fin n → K)) x := by
  rw [first_leg, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  have ht : (shift r)ᵀ = box (fun i => (shear (r i))ᵀ) := by
    ext
    rfl
  rw [ht, box_mul, shift, box_mul]
  simp_rw [fun i => local_change _ _ (h i) (a i)]
  rfl

theorem change_form [CharP K 2] (t r : Fin n → K) (h : ∀ i, r i ^ 2 = t i)
    (x y z : Word n → K) :
    form (tensor t) (shift r *ᵥ x) (shift r *ᵥ y) (shift r *ᵥ z) =
      form (tensor (0 : Fin n → K)) x y z := by
  unfold form
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, three_legs t r h]

end

end TruthMines.Results.InseparableSlice
