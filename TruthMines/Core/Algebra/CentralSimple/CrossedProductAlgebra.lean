/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCoordinates
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis

/-!
# The crossed-product algebra of a Galois factor set

The faithful regular matrices form a subalgebra over the ground field.
Its coordinates are genuinely the direct sum of copies of the Galois
field and its multiplication has the usual crossed-product table.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Module

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (z : FactorSet K L)

/-- Every regular matrix is the sum of its homogeneous components. -/
theorem sum_monoMatrix (x : Gal(L/K) → L) :
    (∑ g, monoMatrix z g (x g)) = matrixOf z x := by
  simp only [monoMatrix, ← map_sum]
  congr 1
  funext g
  rw [Finset.sum_apply,Finset.sum_eq_single g]
  · simp
  · intro h hh hne
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · simp

omit [FiniteDimensional K L] in
/-- The embedded Galois field acts by the diagonal of all inverse
conjugates of its element. -/
theorem monoMatrix_one (a : L) :
    monoMatrix z 1 (a / factor z 1 1) = Matrix.diagonal (fun i : Gal(L/K) => i⁻¹ a) := by
  ext i j
  rw [monoMatrix_apply,one_mul]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl,Matrix.diagonal_apply_eq,factor_one_left z j]
    rw [div_mul_cancel₀ _ (factor_ne_zero z 1 1)]
  · rw [ite_eq_right h,Matrix.diagonal_apply_ne _ h]

/-- The genuine crossed product, realized faithfully in a matrix
algebra. Its carrier consists of exactly the usual crossed-product
coordinate sums, not an ambient full matrix algebra. -/
def algebra : Subalgebra K (Matrix (Gal(L/K)) (Gal(L/K)) L) where
  carrier := Set.range (matrixOf z)
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨∑ g, ∑ h, Pi.single (g*h) (x g * g (y h) * factor z g h), ?_⟩
    simp only [map_sum]
    change (∑ g, ∑ h, monoMatrix z (g*h) (x g * g (y h) * factor z g h)) = _
    simp_rw [← monoMatrix_mul, ← Finset.mul_sum,sum_monoMatrix,← Finset.sum_mul,sum_monoMatrix]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  algebraMap_mem' a := by
    refine ⟨Pi.single 1 ((algebraMap K L a) / factor z 1 1),?_⟩
    rw [← monoMatrix,monoMatrix_one,Matrix.algebraMap_eq_diagonal]
    congr 1
    funext i
    exact AlgEquiv.commutes _ _

/-- The actual linear isomorphism from crossed-product coefficients. -/
def coordinates : (Gal(L/K) → L) ≃ₗ[K] algebra z :=
  LinearEquiv.ofBijective ((matrixOf z).codRestrict (algebra z).toSubmodule
    (fun x => ⟨x,rfl⟩))
    ⟨fun x y h => matrixOf_injective z (congrArg Subtype.val h),
      fun ⟨m,hm⟩ => by obtain ⟨x,hx⟩ := hm; exact ⟨x,Subtype.ext hx⟩⟩

@[simp] theorem coordinates_val (x : Gal(L/K) → L) :
    ((coordinates z x : algebra z) : Matrix (Gal(L/K)) (Gal(L/K)) L) = matrixOf z x := rfl

/-- The crossed product is finite-dimensional of degree [L:K]. -/
instance finiteDimensional : FiniteDimensional K (algebra z) :=
  FiniteDimensional.of_injective (coordinates z).symm.toLinearMap (coordinates z).symm.injective

theorem finrank_algebra [IsGalois K L] : Module.finrank K (algebra z) = Module.finrank K L ^ 2 := by
  rw [← (coordinates z).finrank_eq, Module.finrank_pi_fintype]
  simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L, pow_two]

/-- The canonical copy of the original field inside the crossed product. -/
def fieldEmbedding : L →ₐ[K] algebra z :=
  ((Matrix.diagonalAlgHom (R := K) (n := Gal(L/K)) (α := L)).comp
    (AlgHom.pi fun i : Gal(L/K) => (i⁻¹).toAlgHom)).codRestrict (algebra z) (fun a => by
      refine ⟨Pi.single 1 (a / factor z 1 1),?_⟩
      exact monoMatrix_one z a)

@[simp] theorem fieldEmbedding_val (a : L) :
    ((fieldEmbedding z a : algebra z) : Matrix (Gal(L/K)) (Gal(L/K)) L) =
      Matrix.diagonal (fun i => i⁻¹ a) := rfl

/-- The homogeneous element with coefficient a in degree g. -/
def mono (g : Gal(L/K)) (a : L) : algebra z := coordinates z (Pi.single g a)

@[simp] theorem mono_val (g : Gal(L/K)) (a : L) :
    ((mono z g a : algebra z) : Matrix (Gal(L/K)) (Gal(L/K)) L) = monoMatrix z g a := rfl

theorem mono_mul (g h : Gal(L/K)) (a b : L) :
    mono z g a * mono z h b = mono z (g*h) (a * g b * factor z g h) := by
  apply Subtype.ext
  exact monoMatrix_mul z g h a b

theorem fieldEmbedding_eq_mono (a : L) : fieldEmbedding z a = mono z 1 (a / factor z 1 1) := by
  apply Subtype.ext
  exact (monoMatrix_one z a).symm

/-- Left scalar multiplication on each homogeneous component is the
ordinary multiplication of its left field coefficient. -/
theorem fieldEmbedding_mul_mono (g : Gal(L/K)) (a b : L) :
    fieldEmbedding z a * mono z g b = mono z g (a*b) := by
  rw [fieldEmbedding_eq_mono,mono_mul,one_mul,AlgEquiv.one_apply,factor_one_left z g]
  congr 1
  field_simp [factor_ne_zero]

/-- Right multiplication by the field is the Galois-twisted action. -/
theorem mono_mul_fieldEmbedding (g : Gal(L/K)) (a b : L) :
    mono z g a * fieldEmbedding z b = mono z g (a*g b) := by
  rw [fieldEmbedding_eq_mono,mono_mul,mul_one,map_div₀,factor_one_right z g]
  congr 1
  have hn := (g.injective.ne (factor_ne_zero z 1 1))
  rw [map_zero] at hn
  field_simp

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
