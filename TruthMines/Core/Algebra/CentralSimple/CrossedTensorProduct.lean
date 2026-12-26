/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedTensorCorner
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tensor multiplication of crossed products

Conjugates of the identity corner by the first Galois factor give
all diagonal idempotents. The resulting matrix-unit block map is
multiplicative, unital and an equivalence by the actual dimensions.
Thus tensor multiplication is matrix stabilization of the product
factor set, at the original ground field, not just after splitting.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct CategoryTheory groupCohomology Module

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _
variable (z t : FactorSet K L)
local notation "G" => Gal(L/K)
local notation "D" => (algebra z ⊗[K] algebra t)
local notation "C" => algebra (z+t)
local notation "p" => tensorIdempotent z t 1
local notation "W" => fun i : G => (tensorLeftUnit z t i : D)
local notation "V" => fun i : G => Units.val ((tensorLeftUnit z t i)⁻¹ : Dˣ)
local notation "c" => tensorCorner z t

private theorem interCorner (j k : G) : p * V j * W k * p =
    if j=k then p else 0 := by
  by_cases h : j=k
  · subst k
    rw [ite_eq_left rfl]
    calc
      _ = p * (V j * W j) * p := by simp only [mul_assoc]
      _ = _ := by simp [tensorIdempotent_mul]
  · rw [ite_eq_right h]
    calc
      _ = (V j * W j) * p * V j * W k * p * (V k * W k) := by simp
      _ = V j * ((W j*p*V j)*(W k*p*V k)) * W k := by noncomm_ring
      _ = _ := by
        rw [tensorLeftUnit_conj,tensorLeftUnit_conj,tensorIdempotent_mul,ite_eq_right h]
        simp

def tensorBlockLinear : Matrix G G C →ₗ[K] D where
  toFun M := ∑ i, ∑ j, W i * c (M i j) * V j
  map_add' M N := by simp only [Matrix.add_apply,map_add,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a M := by
    simp only [Matrix.smul_apply,map_smul,mul_smul_comm,smul_mul_assoc,
      ← Finset.smul_sum,RingHom.id_apply]

theorem tensorBlockLinear_single (i j : G) (a : C) :
    tensorBlockLinear z t (Matrix.single i j a) = W i * c a * V j := by
  change (∑ k, ∑ l, W k * c ((Matrix.single i j a) k l) * V l) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l hl hne; simp [Ne.symm hne]
    · simp
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro l hl
    simp [Ne.symm hne]
  · simp

theorem tensorBlockLinear_one : tensorBlockLinear z t 1 = 1 := by
  rw [← Matrix.sum_single_one,map_sum]
  simp only [tensorBlockLinear_single,tensorCorner_one,tensorLeftUnit_conj,tensorIdempotent_sum]

theorem tensorBlockLinear_mul (M N : Matrix G G C) :
    tensorBlockLinear z t (M*N) = tensorBlockLinear z t M * tensorBlockLinear z t N := by
  have hm (i j k l : G) (a b : C) :
      tensorBlockLinear z t (Matrix.single i j a * Matrix.single k l b) =
        tensorBlockLinear z t (Matrix.single i j a) * tensorBlockLinear z t (Matrix.single k l b) := by
    rw [tensorBlockLinear_single,tensorBlockLinear_single]
    have ha := (tensorCorner_fixed z t a).2
    have hb := (tensorCorner_fixed z t b).1
    have hf : (W i*c a*V j)*(W k*c b*V l) =
        W i * (c a * (p*V j*W k*p) * c b) * V l := by
      calc
        _ = (W i*(c a*p)*V j)*(W k*(p*c b)*V l) := by rw [ha,hb]
        _ = _ := by noncomm_ring
    rw [hf,interCorner]
    by_cases h : j=k
    · subst k
      rw [ite_eq_left rfl,Matrix.single_mul_single_same,tensorBlockLinear_single,
        tensorCorner_mul,ha]
    · rw [ite_eq_right h,Matrix.single_mul_single_of_ne (h := h),map_zero]
      simp
  rw [Matrix.matrix_eq_sum_single M,Matrix.matrix_eq_sum_single N]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,hm]

/-- Tensor product of two genuine crossed products is a matrix
algebra over the crossed product of the sum of the native cocycles.
This is the full ground-field algebra equivalence implementing the
classical product rule. -/
def tensorProductEquiv : Matrix G G C ≃ₐ[K] D := by
  let f : Matrix G G C →ₐ[K] D := AlgHom.ofLinearMap (tensorBlockLinear z t) (tensorBlockLinear_one z t) (tensorBlockLinear_mul z t)
  let : IsSimpleRing C := (centralSimple (z+t)).2.1
  have hi : Function.Injective f := f.toRingHom.injective
  have hd : Module.finrank K (Matrix G G C) = Module.finrank K D := by
    rw [Module.finrank_matrix, Module.finrank_tensorProduct,
      finrank_algebra,finrank_algebra,finrank_algebra]
    have hG : Fintype.card G = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
    rw [hG]
    ring
  have hs : Function.Surjective (tensorBlockLinear z t) := by
    exact (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank K (Matrix G G C)
      _ _ _ D _ _ _ _ hd (tensorBlockLinear z t)).mp hi
  exact AlgEquiv.ofBijective f ⟨hi,hs⟩

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
