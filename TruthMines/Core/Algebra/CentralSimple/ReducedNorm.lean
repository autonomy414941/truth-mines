/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.ReducedCharpoly
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Flat.Basic

/-!
# Reduced norm, trace and invertibility

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
first edition, §2.6 and Proposition 2.6.2. The genuine reduced
characteristic polynomial defines the multiplicative reduced norm
and the linear reduced trace, with exact determinant and trace
formulas in every splitting model. An element is a unit precisely
when its reduced norm is nonzero.
-/

@[expose] public noncomputable section
open scoped TensorProduct Polynomial
open TensorProduct

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The canonical reduced norm, the signed constant coefficient of
the actual reduced characteristic polynomial. -/
def reducedNorm (a : A) : K :=
  (-1)^centralSimpleDegree K A * (reducedCharpoly (K:=K) a).coeff 0

/-- The canonical reduced trace, the negative penultimate
coefficient of the actual reduced characteristic polynomial. -/
def reducedTrace (a : A) : K :=
  -(reducedCharpoly (K:=K) a).coeff (centralSimpleDegree K A - 1)

/-- The reduced norm is exactly the determinant in any actual
splitting matrix model. -/
theorem reducedNorm_map {E : Type u} [Field E] [Algebra K E] {n : ℕ} [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    algebraMap K E (reducedNorm a) = (splitMatrixHom e a).det := by
  rw [reducedNorm,map_mul,map_pow,map_neg,map_one,← Polynomial.coeff_map,
    reducedCharpoly_map e,centralSimpleDegree_eq_of_split e,
    Matrix.det_eq_sign_charpoly_coeff,Fintype.card_fin]

/-- The reduced trace is exactly the ordinary trace in any actual
splitting matrix model. -/
theorem reducedTrace_map {E : Type u} [Field E] [Algebra K E] {n : ℕ} [NeZero n]
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) (a : A) :
    algebraMap K E (reducedTrace a) = (splitMatrixHom e a).trace := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [reducedTrace,map_neg,← Polynomial.coeff_map,reducedCharpoly_map e,
    centralSimpleDegree_eq_of_split e,Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin]

theorem reducedNorm_mul (a b : A) :
    reducedNorm (K:=K) (a*b) = reducedNorm a * reducedNorm b := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply (algebraMap K E).injective
  rw [map_mul,reducedNorm_map e,reducedNorm_map e,reducedNorm_map e,map_mul,Matrix.det_mul]

@[simp] theorem reducedNorm_one : reducedNorm (K:=K) (1:A) = 1 := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply (algebraMap K E).injective
  rw [map_one,reducedNorm_map e,map_one,Matrix.det_one]

@[simp] theorem reducedNorm_zero : reducedNorm (K:=K) (0:A) = 0 := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  apply (algebraMap K E).injective
  rw [map_zero,reducedNorm_map e,map_zero,Matrix.det_zero]

theorem reducedTrace_add (a b : A) :
    reducedTrace (K:=K) (a+b) = reducedTrace a + reducedTrace b := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply (algebraMap K E).injective
  rw [map_add,reducedTrace_map e,reducedTrace_map e,reducedTrace_map e,map_add,Matrix.trace_add]

theorem reducedTrace_smul (k : K) (a : A) :
    reducedTrace (K:=K) (k • a) = k • reducedTrace a := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply (algebraMap K E).injective
  rw [smul_eq_mul,map_mul,reducedTrace_map e,reducedTrace_map e,map_smul,Matrix.trace_smul]
  exact Algebra.smul_def k _

/-- The actual multiplicative reduced norm monoid map. -/
def reducedNormMonoidHom : A →* K where
  toFun := reducedNorm
  map_one' := reducedNorm_one
  map_mul' := reducedNorm_mul

/-- The actual reduced trace is a linear map. -/
def reducedTraceLinearMap : A →ₗ[K] K where
  toFun := reducedTrace
  map_add' := reducedTrace_add
  map_smul' := reducedTrace_smul

omit [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] in
/-- The genuine split embedding is injective, since scalar
extension by a field is faithful. -/
theorem splitMatrixHom_injective {E : Type u} [Field E] [Algebra K E] {n : ℕ}
    (e : E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    Function.Injective (splitMatrixHom e) :=
  e.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective)

/-- Gille–Szamuely Proposition 2.6.2: a genuine central simple
algebra element is invertible if and only if its reduced norm is
nonzero. Descent uses injectivity of left multiplication followed
by finite-dimensional surjectivity over the original field. -/
theorem isUnit_iff_reducedNorm_ne_zero (a : A) :
    IsUnit a ↔ reducedNorm (K:=K) a ≠ 0 := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  have he : reducedNorm (K:=K) a ≠ 0 ↔ IsUnit ((splitMatrixHom e) a) := by
    rw [Matrix.isUnit_iff_isUnit_det,← reducedNorm_map e,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).symm
  rw [he]
  constructor
  · intro h
    exact h.map (splitMatrixHom e).toMonoidHom
  · intro h
    apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    have hi : Function.Injective (Algebra.lmul K A a) := by
      intro b c hbc
      apply splitMatrixHom_injective e
      apply h.mul_right_injective
      change splitMatrixHom e a * splitMatrixHom e b = splitMatrixHom e a * splitMatrixHom e c
      rw [← map_mul,← map_mul]
      exact congrArg (splitMatrixHom e) hbc
    exact ⟨hi,(Algebra.lmul K A a).surjective_of_injective hi⟩

/-- Reduced Cayley–Hamilton in the original central simple algebra,
not just after extending scalars. -/
theorem aeval_reducedCharpoly (a : A) :
    Polynomial.aeval a (reducedCharpoly (K:=K) a) = 0 := by
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K A
  let : NeZero n := ⟨hn⟩
  apply splitMatrixHom_injective e
  rw [map_zero,← Polynomial.aeval_algHom_apply]
  rw [Polynomial.aeval_eq_aeval_map
    (IsScalarTower.algebraMap_eq K E (Matrix (Fin n) (Fin n) E)).symm,reducedCharpoly_map e]
  exact Matrix.aeval_self_charpoly _

end TruthMines.Core.Algebra.CentralSimple
