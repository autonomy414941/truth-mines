/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedTensorDiagonal
public import Mathlib.Tactic.NoncommRing

/-!
# The product cocycle in the identity diagonal corner

In the tensor product of two crossed products, the two simultaneous
Galois implementing units preserve the identity idempotent. Their
multiplicative defect on that corner is the product of the two
original factor sets. This realizes the actual sum cocycle in its
canonical corner.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct CategoryTheory groupCohomology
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
local notation "p" => tensorIdempotent z t 1

def tensorLeftField : L →ₐ[K] D :=
  (Algebra.TensorProduct.includeLeft : algebra z →ₐ[K] D).comp (fieldEmbedding z)

omit [IsGalois K L] in
theorem tensorLeftField_eq (a : L) :
    tensorLeftField z t a = tensorField z t (a ⊗ₜ[K] 1) := by
  simp [tensorLeftField,tensorField,Algebra.TensorProduct.map_tmul]

def tensorLeftUnit (g : G) : Dˣ := tensorOfUnits z t (basisUnit z g) 1

def tensorDiagonalUnit (g : G) : Dˣ := tensorOfUnits z t (basisUnit z g) (basisUnit t g)

theorem tensorLeftUnit_conj (i : G) :
    (tensorLeftUnit z t i : D) * p * ((tensorLeftUnit z t i)⁻¹ : Dˣ).val =
      tensorIdempotent z t i := by
  change unitConjugationHom K D (tensorOfUnits z t (basisUnit z i) 1) p = _
  rw [tensorUnit_conj_idempotent z t _ _ i 1 (basisUnit_conjugates z i) (fun a => by simp)]
  simp

theorem tensorDiagonalUnit_commutes (g : G) : Commute p (tensorDiagonalUnit z t g : D) := by
  have he : unitConjugationHom K D (tensorDiagonalUnit z t g) p = p := by
    unfold tensorDiagonalUnit
    rw [tensorUnit_conj_idempotent z t _ _ g g (basisUnit_conjugates z g) (basisUnit_conjugates t g)]
    simp
  have hh := congrArg (fun x : D => x * (tensorDiagonalUnit z t g : D)) he
  change p * (tensorDiagonalUnit z t g : D) = (tensorDiagonalUnit z t g : D) * p
  simpa [unitConjugationHom_apply,mul_assoc] using hh.symm

omit [IsGalois K L] in
theorem tensorDiagonalUnit_twists (g : G) (a : L) :
    (tensorDiagonalUnit z t g : D) * tensorLeftField z t a =
      tensorLeftField z t (g a) * (tensorDiagonalUnit z t g : D) := by
  simp only [tensorDiagonalUnit,tensorOfUnits_val]
  change ((basisUnit z g : algebra z) ⊗ₜ[K] (basisUnit t g : algebra t)) *
    (fieldEmbedding z a ⊗ₜ[K] (1 : algebra t)) = _
  change ((basisUnit z g : algebra z) ⊗ₜ[K] (basisUnit t g : algebra t)) *
      (fieldEmbedding z a ⊗ₜ[K] (1 : algebra t)) =
    (fieldEmbedding z (g a) ⊗ₜ[K] (1 : algebra t)) *
      ((basisUnit z g : algebra z) ⊗ₜ[K] (basisUnit t g : algebra t))
  simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [basisUnit_val,mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]

omit [IsGalois K L] in
theorem tensorDiagonalUnit_mul (g h : G) :
    (tensorDiagonalUnit z t g : D) * (tensorDiagonalUnit z t h : D) =
      tensorField z t (factor z g h ⊗ₜ[K] factor t g h) *
        (tensorDiagonalUnit z t (g*h) : D) := by
  simp only [tensorDiagonalUnit,tensorOfUnits_val,Algebra.TensorProduct.tmul_mul_tmul,
    tensorField,Algebra.TensorProduct.map_tmul,basisUnit_mul]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem factor_add (g h : G) : factor (z+t) g h = factor z g h * factor t g h := rfl

omit [IsGalois K L] in
private theorem basisUnit_one_eq (s : FactorSet K L) :
    (basisUnit s 1 : algebra s) = fieldEmbedding s (factor s 1 1) := by
  rw [fieldEmbedding_eq_mono,div_self (factor_ne_zero s 1 1),basisUnit_val]

omit [IsGalois K L] in
theorem tensorDiagonalUnit_one :
    (tensorDiagonalUnit z t 1 : D) = tensorField z t (factor z 1 1 ⊗ₜ[K] factor t 1 1) := by
  simp only [tensorDiagonalUnit,tensorOfUnits_val,basisUnit_one_eq,tensorField,
    Algebra.TensorProduct.map_tmul]

/-- The genuine product-factor-set corner, as a ground-field linear map. -/
def tensorCorner : algebra (z+t) →ₗ[K] D where
  toFun x := p * ∑ g, tensorLeftField z t ((coordinates (z+t)).symm x g) *
      (tensorDiagonalUnit z t g : D)
  map_add' x y := by
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' k x := by
    simp only [map_smul,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,mul_smul_comm,RingHom.id_apply]

theorem tensorCorner_mono (g : G) (a : L) :
    tensorCorner z t (mono (z+t) g a) =
      p * (tensorLeftField z t a * (tensorDiagonalUnit z t g : D)) := by
  change p * (∑ h, tensorLeftField z t ((coordinates (z+t)).symm (coordinates (z+t) (Pi.single g a)) h) *
    (tensorDiagonalUnit z t h : D)) = _
  rw [LinearEquiv.symm_apply_apply,Finset.sum_eq_single g]
  · simp
  · intro h hh hne; simp [Pi.single_eq_of_ne hne]
  · simp

private theorem idem : p*p=p := by simpa using tensorIdempotent_mul z t 1 1

private theorem pcomm (g : G) (a : L) :
    Commute p (tensorLeftField z t a * (tensorDiagonalUnit z t g : D)) :=
  ((tensorLeftField_eq z t a).symm ▸ tensorIdempotent_commute z t 1 (a ⊗ₜ[K] 1)).mul_right
    (tensorDiagonalUnit_commutes z t g)

theorem tensorCorner_fixed (x : algebra (z+t)) :
    p * tensorCorner z t x = tensorCorner z t x ∧
      tensorCorner z t x * p = tensorCorner z t x := by
  obtain ⟨a,rfl⟩ := (coordinates (z+t)).surjective x
  rw [← sum_mono (z+t) a,map_sum,Finset.mul_sum,Finset.sum_mul]
  constructor <;> apply Finset.sum_congr rfl <;> intro g hg <;> rw [tensorCorner_mono]
  · rw [← mul_assoc,idem]
  · rw [mul_assoc,← (pcomm z t g (a g)).eq,← mul_assoc,idem]

theorem tensorCorner_mul (x y : algebra (z+t)) :
    tensorCorner z t (x*y) = tensorCorner z t x * tensorCorner z t y := by
  have hm (g h : G) (a b : L) :
      tensorCorner z t (mono (z+t) g a * mono (z+t) h b) =
      tensorCorner z t (mono (z+t) g a) * tensorCorner z t (mono (z+t) h b) := by
    rw [mono_mul,tensorCorner_mono,tensorCorner_mono,tensorCorner_mono]
    let j := tensorLeftField z t
    let Y (k : G) := (tensorDiagonalUnit z t k : D)
    change p * (j (a*g b*factor (z+t) g h) * Y (g*h)) =
      (p*(j a*Y g))*(p*(j b*Y h))
    have hw : Y g * j b = j (g b) * Y g := tensorDiagonalUnit_twists z t g b
    have hy : Y g * Y h =
        tensorField z t (factor z g h ⊗ₜ[K] factor t g h) * Y (g*h) :=
      tensorDiagonalUnit_mul z t g h
    have hf : p * tensorField z t (factor z g h ⊗ₜ[K] factor t g h) =
        p * j (factor (z+t) g h) := by
      rw [factor_add,tensorLeftField_eq,tensorIdempotent_field_mul]
    have hc : Commute p (j a*Y g) := pcomm z t g a
    have ha : Commute p (j a) := (tensorLeftField_eq z t a).symm ▸ tensorIdempotent_commute z t 1 (a ⊗ₜ[K] 1)
    have hb : Commute p (j (g b)) := (tensorLeftField_eq z t (g b)).symm ▸ tensorIdempotent_commute z t 1 (g b ⊗ₜ[K] 1)
    have hab := ha.mul_right hb
    calc
      _ = j a * j (g b) * (p * j (factor (z+t) g h)) * Y (g*h) := by
        rw [map_mul,map_mul]
        calc
          _ = (p*(j a*j (g b))) * j (factor (z+t) g h) * Y (g*h) := by noncomm_ring
          _ = _ := by rw [hab.eq]; simp only [mul_assoc]
      _ = j a * j (g b) * (p * tensorField z t (factor z g h ⊗ₜ[K] factor t g h)) * Y (g*h) := by rw [hf]
      _ = p * (j a * j (g b) * (Y g * Y h)) := by
        rw [hy]
        calc
          _ = ((j a*j (g b))*p)*tensorField z t (factor z g h ⊗ₜ[K] factor t g h)*Y (g*h) := by noncomm_ring
          _ = _ := by rw [← hab.eq]; simp only [mul_assoc]
      _ = p * ((j a*Y g)*(j b*Y h)) := by
        calc
          _ = p * (j a * (j (g b)*Y g) * Y h) := by noncomm_ring
          _ = _ := by rw [← hw]; noncomm_ring
      _ = _ := by
        calc
          _ = (p*p) * ((j a*Y g)*(j b*Y h)) := by rw [idem]
          _ = p * (p*(j a*Y g)) * (j b*Y h) := by noncomm_ring
          _ = p * ((j a*Y g)*p) * (j b*Y h) :=
            congrArg (fun v : D => p*v*(j b*Y h)) hc.eq
          _ = _ := by simp only [mul_assoc]
  obtain ⟨a,rfl⟩ := (coordinates (z+t)).surjective x
  obtain ⟨b,rfl⟩ := (coordinates (z+t)).surjective y
  rw [← sum_mono (z+t) a,← sum_mono (z+t) b]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,hm]

theorem tensorCorner_one : tensorCorner z t 1 = p := by
  have hh : fieldEmbedding (z+t) (1:L) = 1 := map_one _
  rw [← hh,fieldEmbedding_eq_mono,tensorCorner_mono,
    tensorDiagonalUnit_one,tensorLeftField_eq]
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [tensorIdempotent_field_mul]
  have he : (1 / factor (z+t) 1 1 * factor z 1 1) * factor t 1 1 = 1 := by
    rw [factor_add]
    field_simp [factor_ne_zero]
  rw [he]
  change p * tensorField z t 1 = p
  simp

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
