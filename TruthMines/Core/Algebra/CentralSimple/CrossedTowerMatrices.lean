/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductInflation
public import TruthMines.Core.Algebra.CentralSimple.GaloisTowerCoordinates

/-!
# Inflated implementing matrices in a genuine matrix stabilization

For the finite tower, apply the field-embedding homomorphism to the
native multiplication matrices of the upper field. Twist the
semilinear matrices of its Galois automorphisms by the corresponding
actual crossed-product basis units. Their multiplication law has
exactly the inflated native factor set.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Matrix CategoryTheory groupCohomology
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [FiniteDimensional K L] [IsGalois K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : FactorSet K L) (b : Module.Basis ι L M)

/-- The true upper-field embedding in matrices over the old crossed
product: multiplication matrices followed entrywise by the field embedding. -/
def towerFieldEmbedding : M →ₐ[K] Matrix ι ι (algebra z) :=
  (fieldEmbedding z).mapMatrix.comp ((Algebra.leftMulMatrix b).restrictScalars K)

omit [IsGalois K L] in
@[simp] theorem towerFieldEmbedding_apply (a : M) (i j : ι) :
    towerFieldEmbedding z b a i j = fieldEmbedding z (Algebra.leftMulMatrix b a i j) := rfl

omit [IsGalois K L] in
theorem towerFieldEmbedding_algebraMap (a : L) :
    towerFieldEmbedding z b (algebraMap L M a) =
      Matrix.diagonal (fun _ : ι => fieldEmbedding z a) := by
  ext i j
  rw [towerFieldEmbedding_apply,(Algebra.leftMulMatrix b).commutes,
    Matrix.algebraMap_eq_diagonal]
  by_cases h : i=j
  · subst j; simp
  · simp [h]

/-- The homogeneous matrix of a fixed lower-field Galois degree. -/
def homogeneousMatrix (g : Gal(L/K)) (P : Matrix ι ι L) : Matrix ι ι (algebra z) :=
  Matrix.of fun i j => mono z g (P i j)

omit [IsGalois K L] [Fintype ι] [DecidableEq ι] in
@[simp] theorem homogeneousMatrix_apply (g : Gal(L/K)) (P : Matrix ι ι L) (i j : ι) :
    homogeneousMatrix z g P i j = mono z g (P i j) := rfl

omit [IsGalois K L] in
private theorem mono_as_field_mul (g : Gal(L/K)) (a : L) :
    mono z g a = fieldEmbedding z a * (basisUnit z g : algebra z) := by
  rw [basisUnit_val,fieldEmbedding_mul_mono,mul_one]

omit [IsGalois K L] in
private theorem mono_sum {J : Type*} (s : Finset J) (g : Gal(L/K)) (a : J → L) :
    (∑ j ∈ s, mono z g (a j)) = mono z g (∑ j ∈ s, a j) := by
  simp only [mono_as_field_mul,← Finset.sum_mul,← map_sum]

omit [IsGalois K L] [DecidableEq ι] in
theorem homogeneousMatrix_left (g : Gal(L/K)) (P Q : Matrix ι ι L) :
    P.map (fieldEmbedding z) * homogeneousMatrix z g Q =
      homogeneousMatrix z g (P*Q) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,homogeneousMatrix_apply,
    fieldEmbedding_mul_mono,mono_sum]

omit [IsGalois K L] [DecidableEq ι] in
theorem homogeneousMatrix_right (g : Gal(L/K)) (P Q : Matrix ι ι L) :
    homogeneousMatrix z g P * Q.map (fieldEmbedding z) =
      homogeneousMatrix z g (P * Q.map g) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,homogeneousMatrix_apply,
    mono_mul_fieldEmbedding,mono_sum]

omit [IsGalois K L] [DecidableEq ι] in
theorem homogeneousMatrix_mul (g h : Gal(L/K)) (P Q : Matrix ι ι L) :
    homogeneousMatrix z g P * homogeneousMatrix z h Q =
      homogeneousMatrix z (g*h) ((P*Q.map g).map (fun a => a * factor z g h)) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,homogeneousMatrix_apply,mono_mul,
    mono_sum,Finset.sum_mul]

/-- The actual implementing matrix obtained from the semilinear
upper-field Galois matrix and the lower crossed-product homogeneous unit. -/
def towerImplementer (g : Gal(M/K)) : Matrix ι ι (algebra z) :=
  homogeneousMatrix z (AlgEquiv.restrictNormalHom L g) (galoisSemilinearMatrix b g)

theorem towerImplementer_twists (g : Gal(M/K)) (a : M) :
    towerImplementer z b g * towerFieldEmbedding z b a =
      towerFieldEmbedding z b (g a) * towerImplementer z b g := by
  change homogeneousMatrix z _ _ * (Algebra.leftMulMatrix b a).map (fieldEmbedding z) =
    (Algebra.leftMulMatrix b (g a)).map (fieldEmbedding z) * homogeneousMatrix z _ _
  rw [homogeneousMatrix_right,homogeneousMatrix_left,galoisSemilinearMatrix_leftMul]

theorem towerImplementer_mul (g h : Gal(M/K)) :
    towerImplementer z b g * towerImplementer z b h =
      towerFieldEmbedding z b (factor (inflateFactorSet z) g h) * towerImplementer z b (g*h) := by
  let f := factor z (AlgEquiv.restrictNormalHom L g) (AlgEquiv.restrictNormalHom L h)
  rw [inflateFactorSet_factor]
  change homogeneousMatrix z _ _ * homogeneousMatrix z _ _ =
    towerFieldEmbedding z b (algebraMap L M f) *
      homogeneousMatrix z (AlgEquiv.restrictNormalHom L (g*h)) (galoisSemilinearMatrix b (g*h))
  rw [homogeneousMatrix_mul,← galoisSemilinearMatrix_mul,← map_mul]
  have he : towerFieldEmbedding z b (algebraMap L M f) =
      (Matrix.diagonal (fun _ : ι => f)).map (fieldEmbedding z) := by
    rw [towerFieldEmbedding_algebraMap]
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  rw [he,homogeneousMatrix_left]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul,mul_comm,f]

theorem towerImplementer_one :
    towerImplementer (K := K) z b (1 : Gal(M/K)) =
      towerFieldEmbedding z b (algebraMap L M (factor z 1 1)) := by
  rw [towerImplementer,map_one,galoisSemilinearMatrix_one,towerFieldEmbedding_algebraMap]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [homogeneousMatrix_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq]
    rw [fieldEmbedding_eq_mono,div_self (factor_ne_zero z 1 1)]
  · simp [h,mono,Pi.single_zero]

/-- The implementing matrix is a unit. Both products with the matrix
of the inverse automorphism are products of nonzero embedded field
elements; the resulting left and right inverses necessarily coincide. -/
theorem towerImplementer_isUnit (g : Gal(M/K)) : IsUnit (towerImplementer z b g) := by
  let T := towerImplementer z b
  have hR : IsUnit (T g * T g⁻¹) := by
    rw [show T g*T g⁻¹ = _ from towerImplementer_mul z b g g⁻¹]
    rw [mul_inv_cancel,towerImplementer_one]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr (factor_ne_zero (inflateFactorSet z) g g⁻¹)).map (towerFieldEmbedding z b)
    · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero (algebraMap L M)).2 (factor_ne_zero z 1 1))).map (towerFieldEmbedding z b)
  have hL : IsUnit (T g⁻¹ * T g) := by
    rw [show T g⁻¹*T g = _ from towerImplementer_mul z b g⁻¹ g]
    rw [inv_mul_cancel,towerImplementer_one]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr (factor_ne_zero (inflateFactorSet z) g⁻¹ g)).map (towerFieldEmbedding z b)
    · exact (isUnit_iff_ne_zero.mpr ((map_ne_zero (algebraMap L M)).2 (factor_ne_zero z 1 1))).map (towerFieldEmbedding z b)
  obtain ⟨u,hu⟩ := hR
  obtain ⟨v,hv⟩ := hL
  let r := T g⁻¹ * (u⁻¹ : (Matrix ι ι (algebra z))ˣ).val
  let l := (v⁻¹ : (Matrix ι ι (algebra z))ˣ).val * T g⁻¹
  have hr : T g * r = 1 := by
    dsimp only [r]
    rw [← mul_assoc,← hu,Units.mul_inv]
  have hl : l * T g = 1 := by
    dsimp only [l]
    rw [mul_assoc,← hv,Units.inv_mul]
  have hrl : l = r := by
    calc
      l = l * (T g*r) := by rw [hr,mul_one]
      _ = _ := by rw [← mul_assoc,hl,one_mul]
  exact ⟨⟨T g,r,hr,hrl ▸ hl⟩,rfl⟩

/-- The upper-field automorphism is implemented by a genuine unit in
the lower crossed product's matrix stabilization. -/
def towerBasisUnit (g : Gal(M/K)) : (Matrix ι ι (algebra z))ˣ :=
  (towerImplementer_isUnit z b g).unit

@[simp] theorem towerBasisUnit_val (g : Gal(M/K)) :
    (towerBasisUnit z b g : Matrix ι ι (algebra z)) = towerImplementer z b g :=
  (towerImplementer_isUnit z b g).unit_spec

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
