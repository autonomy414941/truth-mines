module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EtaleDiagonal
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Balancing the diagonal across a change of algebras

For algebras over a fixed ground ring, the kernel of the map from the
new enveloping algebra to the relative tensor product is exactly the
extension of the old multiplication kernel. We use the existing linear
description of the tensor balancing relations.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Change both factors of the commutative enveloping algebra. -/
abbrev envelopeMap : Envelope R A →ₐ[R] Envelope R B :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (IsScalarTower.toAlgHom R A B)

@[simp] theorem envelopeMap_tmul (x y : A) :
    envelopeMap R A B (x ⊗ₜ[R] y) = algebraMap A B x ⊗ₜ[R] algebraMap A B y := rfl

/-- The multiplication ideal extends to the ideal of balancing relations. -/
theorem ker_balance :
    RingHom.ker (balance R A B).toRingHom =
      Ideal.map (envelopeMap R A B).toRingHom (KaehlerDifferential.ideal R A) := by
  let J := Ideal.map (envelopeMap R A B).toRingHom (KaehlerDifferential.ideal R A)
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span A
        {(a • b) ⊗ₜ[R] c - b ⊗ₜ[R] (a • c) | (a : A) (b : B) (c : B)} := by
      rw [← TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul]
      exact hx
    have hl : Submodule.span A
        {(a • b) ⊗ₜ[R] c - b ⊗ₜ[R] (a • c) | (a : A) (b : B) (c : B)} ≤
          J.restrictScalars A := by
      apply Submodule.span_le.2
      rintro _ ⟨a, b, c, rfl⟩
      change (a • b) ⊗ₜ[R] c - b ⊗ₜ[R] (a • c) ∈ J
      let g : Envelope R A := (a ⊗ₜ[R] 1) - (1 ⊗ₜ[R] a)
      have hg : g ∈ KaehlerDifferential.ideal R A := by
        change multiplication R A g = 0
        change Algebra.TensorProduct.lmul' R g = 0
        simp [g]
      have hJ : envelopeMap R A B g ∈ J :=
        Ideal.mem_map_of_mem (envelopeMap R A B).toRingHom hg
      have hmul : envelopeMap R A B g * (b ⊗ₜ[R] c) ∈ J :=
        Ideal.mul_mem_right (b ⊗ₜ[R] c) J hJ
      simpa [g, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def] using hmul
    exact hl hx'
  · rw [Ideal.map_le_iff_le_comap, ← KaehlerDifferential.span_range_eq_ideal]
    apply Ideal.span_le.2
    rintro _ ⟨a, rfl⟩
    change balance R A B (envelopeMap R A B ((1 ⊗ₜ[R] a) - (a ⊗ₜ[R] 1))) = 0
    simp only [map_sub, envelopeMap_tmul, map_one, balance,
      Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
    rw [sub_eq_zero]
    symm
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := A) a (1 : B) (1 : B))

/-- Regard the new enveloping algebra as an algebra over the old one. -/
abbrev envelopeExtension : Algebra (Envelope R A) (Envelope R B) :=
  (envelopeMap R A B).toRingHom.toAlgebra

/-- The original algebra over its enveloping algebra, through multiplication. -/
abbrev diagonalAlgebra (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Algebra (Envelope R A) A :=
  (multiplication R A).toAlgebra

/-- The balanced relative tensor as an algebra over the old ground tensor. -/
abbrev balanceAlgebra : Algebra (Envelope R B) (Envelope A B) :=
  (balance R A B).toRingHom.toAlgebra

/-- The scalar extension of the diagonal quotient is the balanced tensor.
This identifies the right coefficient module in the flat intermediate
Weibel–Geller comparison. -/
def extendDiagonalEquiv :
    letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
    letI : Algebra (Envelope R A) A := diagonalAlgebra R A
    letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
    (Envelope R B ⊗[Envelope R A] A) ≃ₐ[Envelope R B] Envelope A B := by
  letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  letI : Algebra (Envelope R A) A := diagonalAlgebra R A
  letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  let S := Envelope R A
  let T := Envelope R B
  let C := Envelope A B
  let J := KaehlerDifferential.ideal R A
  let m : S →ₐ[S] A := Algebra.ofId S A
  let q : T →ₐ[T] C := Algebra.ofId T C
  have hA : Function.Surjective m := multiplication_surjective R A
  have hC : Function.Surjective q := balance_surjective R A B
  let eA : (S ⧸ J) ≃ₐ[S] A := Ideal.quotientKerAlgEquivOfSurjective (f := m) hA
  let e₁ : T ⊗[S] A ≃ₐ[T] T ⊗[S] (S ⧸ J) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) eA.symm
  let e₂ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T J).symm
  have hk : RingHom.ker q.toRingHom = Ideal.map (algebraMap S T) J := ker_balance R A B
  let e₃ : (T ⧸ Ideal.map (algebraMap S T) J) ≃ₐ[T] C := by
    rw [← hk]
    exact Ideal.quotientKerAlgEquivOfSurjective (f := q) hC
  exact e₁.trans (e₂.trans e₃)

/-- The diagonal scalar-extension equivalence takes the structural copy of
the new enveloping algebra to its balancing quotient map. -/
@[simp] theorem extendDiagonalEquiv_tmul_one (z : Envelope R B) :
    letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
    letI : Algebra (Envelope R A) A := diagonalAlgebra R A
    letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
    extendDiagonalEquiv R A B (z ⊗ₜ[Envelope R A] (1 : A)) = balance R A B z := by
  let _ : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  let _ : Algebra (Envelope R A) A := diagonalAlgebra R A
  let _ : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  exact (extendDiagonalEquiv R A B).commutes z

/-- Evaluate the balanced identification on a tensor whose right factor
is represented by an old enveloping element. -/
theorem extendDiagonalEquiv_tmul_multiplication (z : Envelope R B) (s : Envelope R A) :
    letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
    letI : Algebra (Envelope R A) A := diagonalAlgebra R A
    letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
    extendDiagonalEquiv R A B (z ⊗ₜ[Envelope R A] multiplication R A s) =
      balance R A B (z * envelopeMap R A B s) := by
  let _ : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  let _ : Algebra (Envelope R A) A := diagonalAlgebra R A
  let _ : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  let S := Envelope R A
  have hr : multiplication R A s = s • (1 : A) := by
    change multiplication R A s = multiplication R A s * 1
    rw [mul_one]
  conv_lhs => rw [hr, ← TensorProduct.smul_tmul]
  change extendDiagonalEquiv R A B ((envelopeMap R A B s * z) ⊗ₜ[S] (1 : A)) = _
  rw [mul_comm (envelopeMap R A B s), extendDiagonalEquiv_tmul_one]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
