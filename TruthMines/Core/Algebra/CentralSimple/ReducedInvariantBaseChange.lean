/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.ReducedNorm

/-!
# Scalar extension of reduced invariants

The actual reduced characteristic polynomial, norm and trace are
insensitive to arbitrary field extension, with no algebraicity or
separability condition on the extension. The comparison uses a
genuine common splitting model of the scalar-extended algebra.
-/

@[expose] public noncomputable section
open scoped TensorProduct Polynomial
open TensorProduct
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K L A : Type u} [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

omit [Algebra.IsCentral K A] [IsSimpleRing A] in
theorem centralSimpleDegree_baseChange :
    centralSimpleDegree L (L ⊗[K] A) = centralSimpleDegree K A := by
  unfold centralSimpleDegree
  rw [Module.finrank_baseChange]

/-- Reduced characteristic polynomials commute with arbitrary
extension of the ground field on the actual central simple algebra. -/
theorem reducedCharpoly_baseChange (a : A) :
    letI : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
    letI : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
    reducedCharpoly (K:=L) ((1:L) ⊗ₜ[K] a) =
      (reducedCharpoly (K:=K) a).map (algebraMap K L) := by
  let : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
  let : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
  obtain ⟨N,hN,hG,n,hn,⟨e⟩⟩ :=
    centralSimple_exists_finiteGalois_splittingField L (L ⊗[K] A)
  let : NeZero n := ⟨hn⟩
  let e₀ : N ⊗[K] A ≃ₐ[N] Matrix (Fin n) (Fin n) N :=
    ((Algebra.TensorProduct.congr (Algebra.TensorProduct.rid L N N).symm
      (AlgEquiv.refl : A ≃ₐ[K] A)).trans
        (Algebra.TensorProduct.assoc K L N N L A)).trans e
  change reducedCharpoly (K:=L) ((1:L) ⊗ₜ[K] a : L ⊗[K] A) = _
  apply Polynomial.map_injective (algebraMap L N) (algebraMap L N).injective
  rw [reducedCharpoly_map e,Polynomial.map_map,← IsScalarTower.algebraMap_eq K L N,
    reducedCharpoly_map e₀]
  rfl

/-- The actual reduced norm is insensitive to scalar extension. -/
theorem reducedNorm_baseChange (a : A) :
    letI : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
    letI : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
    reducedNorm (K:=L) ((1:L) ⊗ₜ[K] a) = algebraMap K L (reducedNorm (K:=K) a) := by
  let : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
  let : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
  change reducedNorm (K:=L) ((1:L) ⊗ₜ[K] a) = _
  rw [reducedNorm,reducedCharpoly_baseChange,centralSimpleDegree_baseChange,
    Polynomial.coeff_map,reducedNorm,map_mul,map_pow,map_neg,map_one]

/-- The actual reduced trace is insensitive to scalar extension. -/
theorem reducedTrace_baseChange (a : A) :
    letI : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
    letI : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
    reducedTrace (K:=L) ((1:L) ⊗ₜ[K] a) = algebraMap K L (reducedTrace (K:=K) a) := by
  let : Algebra.IsCentral L (L ⊗[K] A) := (centralSimple_baseChange K L A).1
  let : IsSimpleRing (L ⊗[K] A) := (centralSimple_baseChange K L A).2.1
  change reducedTrace (K:=L) ((1:L) ⊗ₜ[K] a) = _
  rw [reducedTrace,reducedCharpoly_baseChange,centralSimpleDegree_baseChange,
    Polynomial.coeff_map,reducedTrace,map_neg]

end TruthMines.Core.Algebra.CentralSimple
