/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.CompactNorm

/-!
# Iwahori integral-order example

The general-order compact norm applies to ambient entrywise congruences
of the Iwahori order, rather than just the scalar congruence ideal in that order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section ActualIwahoriOrderNorm

/-! Regression: the integral norm on the genuine Iwahori matrix order,
at its ambient entrywise congruence subgroups. -/


open scoped TensorProduct
open Algebra Matrix IsLocalRing Module NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

/-- The actual integral order of matrices upper triangular modulo
the maximal ideal, using the existing block-triangular subalgebra. -/
def finitePlaceIwahoriOrder (v : FinPlace K) (n : ℕ) :
    Subalgebra (integers v.place.Completion) (Matrix (Fin n) (Fin n) (integers v.place.Completion)) :=
  let R := integers v.place.Completion
  (Matrix.blockTriangularSubalgebra R (CongruenceRing v 1) (id : Fin n → Fin n)).comap
    (IsScalarTower.toAlgHom R R (CongruenceRing v 1)).mapMatrix

theorem finitePlaceIwahoriOrder_mem_iff (v : FinPlace K) (n : ℕ)
    (x : Matrix (Fin n) (Fin n) (integers v.place.Completion)) :
    x ∈ finitePlaceIwahoriOrder v n ↔ ∀ i j, j < i → x i j ∈ maximalIdeal (integers v.place.Completion) := by
  change ((IsScalarTower.toAlgHom (integers v.place.Completion) (integers v.place.Completion)
    (CongruenceRing v 1)).mapMatrix x).BlockTriangular (id : Fin n → Fin n) ↔ _
  simp only [Matrix.BlockTriangular, id_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  change Ideal.Quotient.mk (maximalIdeal (integers v.place.Completion)^1) (x i j) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]

/-- Entrywise ambient matrix reduction: for Iwahori this need not
equal the purely scalar congruence ideal in the order. -/
def iwahoriAmbientReduction (v : FinPlace K) (n m : ℕ) :
    finitePlaceIwahoriOrder v n →ₐ[integers v.place.Completion] Matrix (Fin n) (Fin n) (CongruenceRing v m) :=
  let R := integers v.place.Completion
  (IsScalarTower.toAlgHom R R (CongruenceRing v m)).mapMatrix.comp (finitePlaceIwahoriOrder v n).val

abbrev iwahoriAmbientKernel (v : FinPlace K) (n m : ℕ) : Ideal (finitePlaceIwahoriOrder v n) :=
  RingHom.ker (iwahoriAmbientReduction v n m).toRingHom

instance (v : FinPlace K) (n m : ℕ) : Finite ((finitePlaceIwahoriOrder v n) ⧸ iwahoriAmbientKernel v n m) := by
  let : Finite (CongruenceRing v m) := actual_finite_congruence_ring v m
  exact Finite.of_injective _ (RingHom.kerLift_injective (iwahoriAmbientReduction v n m).toRingHom)

set_option maxHeartbeats 650000 in
/-- The actual integral Iwahori norm respects the ambient entrywise
congruence quotients, not only its scalar multiples. -/
theorem iwahoriCompactOrderNorm_atAmbientDepth
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)}
    (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) (n m : ℕ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let A := finitePlaceIwahoriOrder v n
    letI : Module.Finite R A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
    letI : IsTorsionFree R A := inferInstanceAs (IsTorsionFree R A.toSubmodule)
    letI : Module.Free R A := inferInstance
    let J := iwahoriAmbientKernel v n m
    let d := w.relF (algebraMap K L)
    let σ := actualIntegerFrobHom hw ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := A) σ
    ∀ x : Quotient (twistedSetoid F d),
      ConjClasses.map (baseOrderUnitReduction (R := R) J) (finitePlaceCompactOrderNorm hw he hg x) =
        finitePlaceOrderNorm (A := A ⧸ J) hw he hg
          (twistedClassMap F (orderUnitFrob σ) (rightOrderUnitReduction J)
            (rightOrderUnitReduction_frob J σ) d x) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let A := finitePlaceIwahoriOrder v n
  let : Module.Finite R A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  let : IsTorsionFree R A := inferInstanceAs (IsTorsionFree R A.toSubmodule)
  let : Module.Free R A := inferInstance
  exact finitePlaceCompactOrderNorm_allFiniteReductions hw he hg (iwahoriAmbientKernel v n m)

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualIwahoriOrderNorm
