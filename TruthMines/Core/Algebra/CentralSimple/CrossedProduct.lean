/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductSplitting
public import TruthMines.Core.Algebra.CentralSimple.ScalarDescent
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The classical crossed-product construction

For every factor set of a finite Galois extension, the regular
coordinate algebra is a finite central simple algebra of degree the
extension degree, with its actual embedded Galois field, a basis of
homogeneous units over that field, the twisted multiplication law,
and an actual splitting isomorphism. This is the crossed-product
construction of Knapp, *Advanced Algebra*, Proposition 3.12.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct Module

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (z : FactorSet K L)

/-- The native left vector-space structure induced by the embedded
Galois field. This is not an algebra structure, since the embedded
field need not lie in the center. -/
@[instance_reducible] def leftFieldModule : Module L (algebra z) := Module.compHom _ (fieldEmbedding z).toRingHom

attribute [local instance] leftFieldModule

theorem sum_mono (x : Gal(L/K) → L) : ∑ g, mono z g (x g) = coordinates z x := by
  apply Subtype.ext
  change ((algebra z).val _) = _
  rw [map_sum]
  simp only [Subalgebra.val_apply,mono_val,coordinates_val,sum_monoMatrix]

/-- The coordinate map is a genuine linear equivalence over the left
Galois field. -/
def leftFieldCoordinates : (Gal(L/K) → L) ≃ₗ[L] algebra z where
  toEquiv := (coordinates z).toEquiv
  map_add' := (coordinates z).map_add
  map_smul' a x := by
    change coordinates z (a • x) = fieldEmbedding z a * coordinates z x
    rw [← sum_mono z (a • x),← sum_mono z x,Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => (fieldEmbedding_mul_mono z g a (x g)).symm

/-- The genuine homogeneous basis, indexed by the Galois group. -/
def leftFieldBasis : Basis (Gal(L/K)) L (algebra z) :=
  (Pi.basisFun L (Gal(L/K))).map (leftFieldCoordinates z)

@[simp] theorem leftFieldBasis_apply (g : Gal(L/K)) : leftFieldBasis z g = mono z g 1 := by
  change leftFieldCoordinates z (Pi.basisFun L (Gal(L/K)) g) = _
  rw [Pi.basisFun_apply]
  rfl

theorem mono_one_inv_left (g : Gal(L/K)) :
    mono z g 1 * mono z g⁻¹ (g⁻¹ (1 / (factor z 1 1 * factor z g g⁻¹))) = 1 := by
  rw [mono_mul,mul_inv_cancel,one_mul,← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply]
  have hone : fieldEmbedding z 1 = 1 := map_one _
  rw [← hone,fieldEmbedding_eq_mono]
  congr 1
  field_simp [factor_ne_zero]

theorem mono_one_inv_right (g : Gal(L/K)) :
    mono z g⁻¹ (g⁻¹ (1 / (factor z 1 1 * factor z g g⁻¹))) * mono z g 1 = 1 := by
  rw [mono_mul,inv_mul_cancel,map_one,mul_one]
  have hone : fieldEmbedding z 1 = 1 := map_one _
  rw [← hone,fieldEmbedding_eq_mono]
  congr 1
  apply g.injective
  rw [map_mul,← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,map_div₀,map_one]
  have hc := factor_mul z g g⁻¹ g
  rw [mul_inv_cancel,inv_mul_cancel,factor_one_left z g,factor_one_right z g] at hc
  have hzero : g (factor z 1 1) ≠ 0 := (map_ne_zero g).2 (factor_ne_zero z 1 1)
  have hzero' : g (factor z g⁻¹ g) ≠ 0 := (map_ne_zero g).2 (factor_ne_zero z g⁻¹ g)
  calc
    1 / (factor z 1 1 * factor z g g⁻¹) * g (factor z g⁻¹ g) =
        g (factor z g⁻¹ g) / (factor z 1 1 * factor z g g⁻¹) := by ring
    _ = g (factor z g⁻¹ g) / (g (factor z g⁻¹ g) * g (factor z 1 1)) := by rw [mul_comm (factor z 1 1),hc]
    _ = 1 / g (factor z 1 1) := by field_simp

/-- Every homogeneous basis vector is an actual unit. -/
def basisUnit (g : Gal(L/K)) : (algebra z)ˣ where
  val := mono z g 1
  inv := mono z g⁻¹ (g⁻¹ (1 / (factor z 1 1 * factor z g g⁻¹)))
  val_inv := mono_one_inv_left z g
  inv_val := mono_one_inv_right z g

@[simp] theorem basisUnit_val (g : Gal(L/K)) : (basisUnit z g : algebra z) = mono z g 1 := rfl

/-- Conjugation by the basis unit implements exactly the Galois
automorphism of the embedded field. -/
theorem basisUnit_conjugates (g : Gal(L/K)) (a : L) :
    (basisUnit z g : algebra z) * fieldEmbedding z a * ((basisUnit z g)⁻¹ : (algebra z)ˣ).val =
      fieldEmbedding z (g a) := by
  have hh : (basisUnit z g : algebra z) * fieldEmbedding z a =
      fieldEmbedding z (g a) * (basisUnit z g : algebra z) := by
    rw [basisUnit_val,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]
  rw [hh,mul_assoc,Units.mul_inv,mul_one]

/-- The native factor set is the exact multiplicative defect of the
homogeneous units. -/
theorem basisUnit_mul (g h : Gal(L/K)) :
    (basisUnit z g : algebra z) * (basisUnit z h : algebra z) =
      fieldEmbedding z (factor z g h) * (basisUnit z (g*h) : algebra z) := by
  rw [basisUnit_val,basisUnit_val,basisUnit_val,mono_mul,fieldEmbedding_mul_mono,map_one,one_mul,mul_one,one_mul]

variable [IsGalois K L]

/-- The crossed product of a genuine finite Galois extension and a
native factor set is central simple over the ground field. The
splitting is the actual regular matrix isomorphism. -/
theorem centralSimple : Algebra.IsCentral K (algebra z) ∧ IsSimpleRing (algebra z) ∧
    FiniteDimensional K (algebra z) := by
  let : Algebra.IsCentral L (L ⊗[K] algebra z) := Algebra.IsCentral.of_algEquiv L _ _ (splittingEquiv z).symm
  let : IsSimpleRing (L ⊗[K] algebra z) := IsSimpleRing.of_ringEquiv (splittingEquiv z).symm.toRingEquiv inferInstance
  exact ⟨isCentral_of_baseChange K L _,isSimpleRing_of_baseChange K L _,inferInstance⟩

/-- Full classical construction, with finite central simple algebra,
correct square dimension, a Galois-field basis by units, and the
actual splitting equivalence. -/
theorem crossed_product_construction :
    Algebra.IsCentral K (algebra z) ∧ IsSimpleRing (algebra z) ∧
    FiniteDimensional K (algebra z) ∧
    Module.finrank K (algebra z) = Module.finrank K L ^ 2 ∧
    Function.Injective (fieldEmbedding z) ∧
    (∀ g : Gal(L/K), leftFieldBasis z g = (basisUnit z g : algebra z)) ∧
    (∀ (g : Gal(L/K)) (a : L), (basisUnit z g : algebra z) * fieldEmbedding z a *
      ((basisUnit z g)⁻¹ : (algebra z)ˣ).val = fieldEmbedding z (g a)) ∧
    (∀ g h : Gal(L/K), (basisUnit z g : algebra z) * (basisUnit z h : algebra z) =
      fieldEmbedding z (factor z g h) * (basisUnit z (g*h) : algebra z)) ∧
    Nonempty (L ⊗[K] algebra z ≃ₐ[L] Matrix (Gal(L/K)) (Gal(L/K)) L) := by
  exact ⟨(centralSimple z).1,(centralSimple z).2.1,(centralSimple z).2.2,finrank_algebra z,
    (fieldEmbedding z).injective, fun g => leftFieldBasis_apply z g,
    basisUnit_conjugates z,basisUnit_mul z,⟨splittingEquiv z⟩⟩

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
