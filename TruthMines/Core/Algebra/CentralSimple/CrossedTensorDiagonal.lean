/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCohomology
public import TruthMines.Core.Algebra.CentralSimple.InnerAutomorphism

/-!
# Diagonal idempotents in the tensor product of crossed products

The split algebra of the two embedded Galois fields supplies a full
family of orthogonal idempotents. The implementing units permute
these idempotents by the two-sided Galois action.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
open TruthMines.Core.Algebra.CentralSimple

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _
variable (z t : FactorSet K L)

local notation "G" => Gal(L/K)
local notation "D" => (algebra z ⊗[K] algebra t)

def tensorField : L ⊗[K] L →ₐ[K] D :=
  Algebra.TensorProduct.map (fieldEmbedding z) (fieldEmbedding t)

def tensorIdempotent (i : G) : D :=
  tensorField z t ((splitEquiv K L L).symm (Pi.single i 1))

theorem tensorIdempotent_mul (i j : G) : tensorIdempotent z t i * tensorIdempotent z t j =
    if i=j then tensorIdempotent z t i else 0 := by
  rw [tensorIdempotent,tensorIdempotent,← map_mul,← map_mul]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    congr 2
    ext k
    by_cases hk : k=i <;> simp [hk,Pi.single_eq_of_ne]
  · rw [ite_eq_right h,← map_zero (tensorField z t),← map_zero (splitEquiv K L L).symm]
    congr 2
    ext k
    by_cases hk : k=i
    · subst k; simp [Pi.single_eq_of_ne h]
    · simp [hk,Pi.single_eq_of_ne]

theorem tensorIdempotent_sum : ∑ i : G, tensorIdempotent z t i = 1 := by
  simp only [tensorIdempotent,← map_sum]
  rw [show (∑ i : G, Pi.single i (1:L)) = 1 by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp
    · intro i hi hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · simp]
  simp

theorem tensorIdempotent_commute (i : G) (q : L ⊗[K] L) :
    Commute (tensorIdempotent z t i) (tensorField z t q) :=
  (Commute.all _ _).map (tensorField z t)

theorem tensorIdempotent_field_mul (a b : L) :
    tensorIdempotent z t 1 * tensorField z t (a ⊗ₜ[K] b) =
      tensorIdempotent z t 1 * tensorField z t ((a*b) ⊗ₜ[K] 1) := by
  rw [tensorIdempotent,← map_mul,← map_mul]
  congr 1
  apply (splitEquiv K L L).injective
  simp only [map_mul,AlgEquiv.apply_symm_apply]
  ext k
  change (Pi.single 1 (1:L) : G → L) k * (splitEquiv K L L (a ⊗ₜ[K] b) k) =
    (Pi.single 1 (1:L) : G → L) k * (splitEquiv K L L ((a*b) ⊗ₜ[K] 1) k)
  simp only [splitEquiv,splitEvaluation]
  by_cases hk : k=1
  · subst k; simp
  · simp [hk,Pi.single_eq_of_ne]

def tensorOfUnits (v : (algebra z)ˣ) (w : (algebra t)ˣ) : Dˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : algebra z →ₐ[K] D).toMonoidHom v *
    Units.map (Algebra.TensorProduct.includeRight : algebra t →ₐ[K] D).toMonoidHom w

omit [IsGalois K L] in
@[simp] theorem tensorOfUnits_val (v : (algebra z)ˣ) (w : (algebra t)ˣ) :
    (tensorOfUnits z t v w : D) = (v.val ⊗ₜ[K] w.val) := by
  change (v.val ⊗ₜ[K] (1 : algebra t)) * ((1 : algebra z) ⊗ₜ[K] w.val) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

omit [IsGalois K L] in
@[simp] theorem tensorOfUnits_inv_val (v : (algebra z)ˣ) (w : (algebra t)ˣ) :
    ((tensorOfUnits z t v w)⁻¹ : Dˣ).val = ((v⁻¹).val ⊗ₜ[K] (w⁻¹).val) := by
  change (((1 : algebra z) ⊗ₜ[K] (w⁻¹).val) * ((v⁻¹).val ⊗ₜ[K] (1 : algebra t))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

omit [IsGalois K L] in
theorem tensorUnit_conj_field (v : (algebra z)ˣ) (w : (algebra t)ˣ) (g h : G)
    (hv : ∀ a, v.val * fieldEmbedding z a * (v⁻¹).val = fieldEmbedding z (g a))
    (hw : ∀ a, w.val * fieldEmbedding t a * (w⁻¹).val = fieldEmbedding t (h a))
    (q : L ⊗[K] L) :
    unitConjugationHom K D (tensorOfUnits z t v w) (tensorField z t q) =
      tensorField z t (Algebra.TensorProduct.map g.toAlgHom h.toAlgHom q) := by
  induction q using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [unitConjugationHom_apply,tensorOfUnits_val,tensorOfUnits_inv_val]
    simp only [tensorField,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,AlgEquiv.toAlgHom_apply,hv,hw]

private theorem split_map_apply (g h k : G) (q : L ⊗[K] L) :
    splitEquiv K L L (Algebra.TensorProduct.map g.toAlgHom h.toAlgHom q) k =
      g (splitEquiv K L L q (g⁻¹*k*h)) := by
  induction q using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,Pi.add_apply,ha,hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul,AlgEquiv.toAlgHom_apply,splitEquiv,
      splitEvaluation]
    change g a * k (h b) = g (a * (g⁻¹*k*h) b)
    rw [map_mul]
    change g a*(k*h) b = g a*(g*(g⁻¹*k*h)) b
    have he : g*(g⁻¹*k*h) = k*h := by group
    rw [he]

theorem tensorUnit_conj_idempotent (v : (algebra z)ˣ) (w : (algebra t)ˣ) (g h : G)
    (hv : ∀ a, v.val * fieldEmbedding z a * (v⁻¹).val = fieldEmbedding z (g a))
    (hw : ∀ a, w.val * fieldEmbedding t a * (w⁻¹).val = fieldEmbedding t (h a))
    (i : G) : unitConjugationHom K D (tensorOfUnits z t v w) (tensorIdempotent z t i) =
      tensorIdempotent z t (g*i*h⁻¹) := by
  rw [tensorIdempotent,tensorUnit_conj_field z t v w g h hv hw,tensorIdempotent]
  congr 1
  apply (splitEquiv K L L).injective
  funext k
  rw [split_map_apply,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  have he : g⁻¹*k*h=i ↔ k=g*i*h⁻¹ := by
    constructor <;> intro hh
    · calc k = g*(g⁻¹*k*h)*h⁻¹ := by group
           _ = _ := by rw [hh]
    · rw [hh]; group
  by_cases hk : k=g*i*h⁻¹
  · rw [he.mpr hk]; simp [hk]
  · simp [Pi.single_eq_of_ne hk,Pi.single_eq_of_ne (he.not.mpr hk)]

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
