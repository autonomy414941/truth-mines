/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductAlgebra
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Splitting of the Galois crossed product

Scalar extension to the Galois field makes every diagonal available by
its genuine Galois tensor decomposition. The homogeneous invertible
monomial matrices then produce every matrix unit, proving a genuine
algebra isomorphism after scalar extension.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct Module

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (z : FactorSet K L)

/-- Base extension of the faithful regular matrix representation. -/
def splittingHom : L ⊗[K] algebra z →ₐ[L] Matrix (Gal(L/K)) (Gal(L/K)) L :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (algebra z).val
    (fun a b => Algebra.commutes a (b : Matrix (Gal(L/K)) (Gal(L/K)) L))

omit [IsGalois K L] in
@[simp] theorem splittingHom_tmul (a : L) (b : algebra z) :
    splittingHom z (a ⊗ₜ[K] b) = a • (b : Matrix (Gal(L/K)) (Gal(L/K)) L) := by
  change algebraMap L (Matrix (Gal(L/K)) (Gal(L/K)) L) a * (b : Matrix _ _ L) = _
  rw [Algebra.smul_def]

open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm

private theorem splittingHom_field (x : L ⊗[K] L) :
    splittingHom z (Algebra.TensorProduct.map (AlgHom.id L L) (fieldEmbedding z) x) =
      Matrix.diagonal (fun i : Gal(L/K) => splitEquiv K L L x i⁻¹) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy]
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul,splittingHom_tmul,AlgHom.id_apply,fieldEmbedding_val]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.smul_apply,splitEquiv,splitEvaluation]
    · simp [h,Matrix.smul_apply]

private theorem diag_in_range (d : Gal(L/K) → L) :
    Matrix.diagonal d ∈ LinearMap.range (splittingHom z).toLinearMap := by
  let x := (splitEquiv K L L).symm (fun i => d i⁻¹)
  refine ⟨Algebra.TensorProduct.map (AlgHom.id L L) (fieldEmbedding z) x, ?_⟩
  change splittingHom z _ = _
  rw [splittingHom_field]
  congr 1
  funext i
  change splitEquiv K L L ((splitEquiv K L L).symm _) i⁻¹ = d i
  rw [AlgEquiv.apply_symm_apply]
  simp

private theorem matrixUnit_in_range (i j : Gal(L/K)) :
    Matrix.single i j (1 : L) ∈ LinearMap.range (splittingHom z).toLinearMap := by
  obtain ⟨x,hx⟩ := diag_in_range z (Pi.single i 1)
  let g := i*j⁻¹
  let b := (factor z g j)⁻¹
  refine ⟨x * ((1 : L) ⊗ₜ[K] mono z g b),?_⟩
  change splittingHom z x = Matrix.diagonal (Pi.single i 1) at hx
  change splittingHom z _ = _
  rw [map_mul,hx,splittingHom_tmul,one_smul,mono_val]
  ext p q
  rw [Matrix.diagonal_mul,monoMatrix_apply]
  by_cases hp : p = i
  · subst p
    rw [Pi.single_eq_same,one_mul]
    by_cases hq : q = j
    · subst q
      have hg : i = g*j := by simp [g]
      rw [ite_eq_left hg,show b * factor z g j = 1 from inv_mul_cancel₀ (factor_ne_zero z g j),
        map_one,Matrix.single_apply_same]
    · have hg : i ≠ g*q := by
        intro he
        apply hq
        apply mul_left_cancel (a := g)
        simpa [g] using he.symm
      simp [hg,Ne.symm hq]
  · simp [hp,Ne.symm hp]

/-- The regular map is surjective after scalar extension: every matrix
unit is in its image and the image is a linear subspace. -/
theorem splittingHom_surjective : Function.Surjective (splittingHom z) := by
  intro m
  let P := LinearMap.range (splittingHom z).toLinearMap
  have hm : m ∈ P := by
    rw [Matrix.matrix_eq_sum_single m]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    have h := P.smul_mem (m i j) (matrixUnit_in_range z i j)
    simpa [Matrix.smul_single] using h
  exact hm

/-- The finite Galois field splits the crossed product, via its actual
left regular representation. -/
def splittingEquiv : L ⊗[K] algebra z ≃ₐ[L] Matrix (Gal(L/K)) (Gal(L/K)) L := by
  have hd : Module.finrank L (L ⊗[K] algebra z) =
      Module.finrank L (Matrix (Gal(L/K)) (Gal(L/K)) L) := by
    rw [Module.finrank_baseChange,finrank_algebra,Module.finrank_matrix,
      ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank K L,pow_two,Module.finrank_self,mul_one]
  exact AlgEquiv.ofBijective (splittingHom z)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (splittingHom z).toLinearMap) hd).2 (splittingHom_surjective z),
      splittingHom_surjective z⟩

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
