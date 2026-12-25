/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteQuotient

/-!
# Compatibility with the principal-congruence norm

The ordinary and twisted class maps of the general order construction
recover the principal norm when the finite order is a matrix algebra
over the base principal quotient.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Algebra IsLocalRing Matrix NumberField
open scoped TensorProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

section MatrixReduction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension of the finite matrix algebra followed by reduction
of the coefficient ring. -/
def matrixOrderScalarReduction (I : Ideal R) (n : ℕ) :
    Matrix (Fin n) (Fin n) (R ⧸ I) ⊗[R] S →ₐ[R]
      Matrix (Fin n) (Fin n) (S ⧸ I.map (algebraMap R S)) :=
  let T := S ⧸ I.map (algebraMap R S)
  Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom R (R ⧸ I) T).mapMatrix
    ((IsScalarTower.toAlgHom R T (Matrix (Fin n) (Fin n) T)).comp
      (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))))
    (fun a s => (Algebra.commutes (Ideal.Quotient.mk (I.map (algebraMap R S)) s)
      ((IsScalarTower.toAlgHom R (R ⧸ I) T).mapMatrix a)).symm)

private theorem matrixOrderScalarReduction_tmul (I : Ideal R) (n : ℕ)
    (a : Matrix (Fin n) (Fin n) (R ⧸ I)) (s : S) :
    let T := S ⧸ I.map (algebraMap R S)
    matrixOrderScalarReduction I n (a ⊗ₜ[R] s) =
      a.map (algebraMap (R ⧸ I) T) *
        algebraMap T (Matrix (Fin n) (Fin n) T) (Ideal.Quotient.mk (I.map (algebraMap R S)) s) := by
  rfl

private theorem matrixOrderScalarReduction_frob (I : Ideal R) (n : ℕ) (σ : S ≃ₐ[R] S)
    (a : Matrix (Fin n) (Fin n) (R ⧸ I) ⊗[R] S) :
    matrixOrderScalarReduction I n (tensorRightAut σ a) =
      (quotientFrob I σ).toRingHom.mapMatrix (matrixOrderScalarReduction I n a) := by
  induction a using TensorProduct.inductionOn with
  | tmul a s =>
    simp only [tensorRightAut_tmul, matrixOrderScalarReduction_tmul, map_mul]
    congr 1
    · ext i j
      exact ((quotientFrob I σ).commutes (a i j)).symm
    · ext i j
      by_cases hij : i = j <;>
        simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply, hij]
  | add x y hx hy => simp only [map_add, hx, hy]

end MatrixReduction

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

set_option maxHeartbeats 450000 in
/-- The general-order norm of the finite matrix algebra is the existing
principal-congruence norm under the canonical map on the relative classes.
This map itself is bijective, so the two class interfaces are interchangeable. -/
theorem finitePlaceOrderNorm_matches_principal
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) (hm : 0 < m) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let I := maximalIdeal R ^ m
    let A := Matrix (Fin n) (Fin n) (CongruenceRing v m)
    letI : Finite (CongruenceRing v m) := actual_finite_congruence_ring v m
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := A) σ
    let F' := principalCongruenceFrob hw hg n m
    let r : (A ⊗[R] S)ˣ →* GeneralLinearGroup (Fin n) (RelativeCongruenceRing hw m) :=
      Units.map (matrixOrderScalarReduction (S := S) I n).toRingHom.toMonoidHom
    ∃ hr : ∀ u, r (F u) = F' (r u),
      let t := twistedClassMap F F' r hr (w.relF (algebraMap K L))
      Function.Bijective t ∧
        ∀ x, principalCongruenceNorm hw he hg n m hm (t x) =
          finitePlaceOrderNorm (A := A) hw he hg x := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let I := maximalIdeal R ^ m
  let A := Matrix (Fin n) (Fin n) (CongruenceRing v m)
  let T := RelativeCongruenceRing hw m
  let d := w.relF (algebraMap K L)
  let : Finite (CongruenceRing v m) := actual_finite_congruence_ring v m
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let F := orderUnitFrob (A := A) σ
  let F' := principalCongruenceFrob hw hg n m
  let e := matrixOrderScalarReduction (S := S) I n
  let r : (A ⊗[R] S)ˣ →* GeneralLinearGroup (Fin n) T := Units.map e.toRingHom.toMonoidHom
  have hr (u : (A ⊗[R] S)ˣ) : r (F u) = F' (r u) := by
    apply Units.ext
    exact matrixOrderScalarReduction_frob I n σ u.val
  let i := Units.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := S)).toMonoidHom
  let i' := GeneralLinearGroup.map (n := Fin n) (algebraMap (CongruenceRing v m) T)
  have hi (y : Aˣ) : r (i y) = i' y := by
    apply Units.ext
    change e (y.val ⊗ₜ[R] (1 : S)) = (i' y).val
    simp only [e, matrixOrderScalarReduction_tmul, map_one, mul_one]
    rfl
  let t := twistedClassMap F F' r hr d
  let low := finitePlaceOrderNorm (A := A) hw he hg
  let high := principalCongruenceNorm hw he hg n m hm
  have tid (c : ConjClasses Aˣ) : ConjClasses.map (MonoidHom.id Aˣ) c = c := by
    obtain ⟨y, rfl⟩ := c.exists_rep
    rfl
  have ht (x : Quotient (twistedSetoid F d)) : high (t x) = low x := by
    have h := normClassMap_natural F F' r (MonoidHom.id Aˣ) hr d i i' hi low high
      (finitePlaceOrderNormClasses (A := A) hw he hg).choose_spec.1
      (principalCongruenceNorm_eq_mk_iff hw he hg n m hm) x
    exact h.trans (tid (low x))
  refine ⟨hr, ⟨?_, ?_⟩, ht⟩
  · intro x y h
    have heq : high (t x) = high (t y) := congrArg high (show t x = t y from h)
    exact low.injective ((ht x).symm.trans (heq.trans (ht y)))
  · intro y
    obtain ⟨x, hx⟩ := low.surjective (high y)
    exact ⟨x, high.injective ((ht x).trans hx)⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
