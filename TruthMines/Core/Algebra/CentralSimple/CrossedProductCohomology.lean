/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProduct

/-!
# Crossed products depend on the second cohomology class

A change in factor set by an actual coboundary is a change of basis by
field units. The resulting isomorphism preserves the ground field
embedding, and uses equality in the native Mathlib H², not a separately
defined cohomology quotient.
-/

@[expose] public noncomputable section

open scoped BigOperators
open CategoryTheory groupCohomology

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (z' z : FactorSet K L) (b : Gal(L/K) → Lˣ)

def scaleCoordinates : (Gal(L/K) → L) ≃ₗ[K] (Gal(L/K) → L) where
  toFun x g := x g * (b g : L)
  invFun x g := x g * ((b g)⁻¹ : Lˣ).val
  left_inv x := by funext g; simp
  right_inv x := by funext g; simp
  map_add' x y := by funext g; simp [add_mul]
  map_smul' a x := by funext g; simp

def basisChangeLinear : algebra z' ≃ₗ[K] algebra z :=
  (coordinates z').symm.trans ((scaleCoordinates b).trans (coordinates z))

theorem basisChangeLinear_mono (g : Gal(L/K)) (a : L) :
    basisChangeLinear z' z b (mono z' g a) = mono z g (a*b g) := by
  change coordinates z (scaleCoordinates b ((coordinates z').symm (coordinates z' (Pi.single g a)))) = _
  rw [LinearEquiv.symm_apply_apply]
  change coordinates z (scaleCoordinates b (Pi.single g a)) = coordinates z (Pi.single g (a*b g))
  congr 1
  funext h
  change (Pi.single g a : Gal(L/K) → L) h * (b h : L) = _
  by_cases he : h = g
  · subst h; simp
  · simp [Pi.single_eq_of_ne he]

variable (hb : ∀ g h : Gal(L/K), factor z' g h * b (g*h) =
    (b g : L) * g (b h : L) * factor z g h)

include hb in
theorem basisChangeLinear_mul (x y : algebra z') :
    basisChangeLinear z' z b (x*y) = basisChangeLinear z' z b x * basisChangeLinear z' z b y := by
  let f := basisChangeLinear z' z b
  have hm (g h : Gal(L/K)) (a c : L) :
      f (mono z' g a * mono z' h c) = f (mono z' g a) * f (mono z' h c) := by
    dsimp only [f]
    rw [mono_mul,basisChangeLinear_mono,basisChangeLinear_mono,basisChangeLinear_mono,mono_mul]
    congr 1
    rw [map_mul, mul_assoc (a * g c), hb]
    ring
  obtain ⟨a,rfl⟩ := (coordinates z').surjective x
  obtain ⟨c,rfl⟩ := (coordinates z').surjective y
  rw [← sum_mono z' a,← sum_mono z' c]
  change f _ = _
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,hm]
  rfl

include hb in
theorem basisChangeLinear_field (a : L) :
    basisChangeLinear z' z b (fieldEmbedding z' a) = fieldEmbedding z a := by
  have hf : factor z' 1 1 = (b 1 : L) * factor z 1 1 := by
    have hh := hb 1 1
    rw [one_mul,AlgEquiv.one_apply] at hh
    apply mul_right_cancel₀ (Units.ne_zero (b 1))
    calc factor z' 1 1 * b 1 = _ := hh
         _ = _ := by ring
  rw [fieldEmbedding_eq_mono,basisChangeLinear_mono,fieldEmbedding_eq_mono,hf]
  congr 1
  field_simp [factor_ne_zero,Units.ne_zero (b 1)]

/-- A unit-valued change of basis inducing the standard coboundary
relation yields an actual algebra isomorphism of crossed products. -/
def basisChange : algebra z' ≃ₐ[K] algebra z :=
  AlgEquiv.ofLinearEquiv (basisChangeLinear z' z b)
    (by have h := basisChangeLinear_field z' z b hb 1; simpa only [map_one] using h)
    (basisChangeLinear_mul z' z b hb)

@[simp] theorem basisChange_field (a : L) :
    basisChange z' z b hb (fieldEmbedding z' a) = fieldEmbedding z a :=
  basisChangeLinear_field z' z b hb a

/-- Equality of the genuine group cohomology classes produces an
isomorphism that identifies the canonical embeddings of the Galois
field. -/
theorem exists_algEquiv_of_H2_eq (h : H2π (factorRep K L) z' = H2π (factorRep K L) z) :
    ∃ e : algebra z' ≃ₐ[K] algebra z, ∀ a : L, e (fieldEmbedding z' a) = fieldEmbedding z a := by
  obtain ⟨c,hc⟩ := (H2π_eq_iff z' z).1 h
  let b : Gal(L/K) → Lˣ := fun g => (c g : Additive Lˣ).toMul
  have hb (g h : Gal(L/K)) : factor z' g h * b (g*h) =
      (b g : L) * g (b h : L) * factor z g h := by
    have h₀ := congrArg (fun f : Gal(L/K) × Gal(L/K) → factorRep K L => f (g,h)) hc
    rw [d₁₂_hom_apply] at h₀
    let u : Lˣ := (show Additive Lˣ from z' (g,h)).toMul
    let v : Lˣ := (show Additive Lˣ from z (g,h)).toMul
    have h₁ := congrArg (fun a : Additive Lˣ => a.toMul) h₀
    change (g • b h) * (b (g*h))⁻¹ * b g = u * v⁻¹ at h₁
    have h₂ : u * b (g*h) = b g * (g • b h) * v := by
      calc
        u * b (g*h) = (u * v⁻¹) * b (g*h) * v := by
          simp [mul_comm,mul_left_comm]
        _ = _ := by
          rw [← h₁]
          simp [mul_assoc,mul_comm,mul_left_comm]
    exact congrArg Units.val h₂

  exact ⟨basisChange z' z b hb,basisChange_field z' z b hb⟩

private theorem coordinates_mul_field (x : Gal(L/K) → L) (a : L) :
    coordinates z x * fieldEmbedding z a = coordinates z (fun g => x g * g a) := by
  rw [← sum_mono z x,Finset.sum_mul,← sum_mono z (fun g => x g * g a)]
  exact Finset.sum_congr rfl fun g _ => mono_mul_fieldEmbedding z g (x g) a

private theorem field_mul_coordinates (x : Gal(L/K) → L) (a : L) :
    fieldEmbedding z a * coordinates z x = coordinates z (fun g => a * x g) := by
  rw [← sum_mono z x,Finset.mul_sum,← sum_mono z (fun g => a * x g)]
  exact Finset.sum_congr rfl fun g _ => fieldEmbedding_mul_mono z g a (x g)

/-- The subspace on which right multiplication by the embedded field
is twisted by g is exactly the g-homogeneous line. -/
theorem exists_mono_of_twisted (g : Gal(L/K)) (y : algebra z)
    (hy : ∀ a : L, y * fieldEmbedding z a = fieldEmbedding z (g a) * y) :
    ∃ r : L, y = mono z g r := by
  obtain ⟨x,rfl⟩ := (coordinates z).surjective y
  refine ⟨x g,?_⟩
  change coordinates z x = coordinates z (Pi.single g (x g))
  congr 1
  funext k
  by_cases hk : k = g
  · subst k; simp
  · have hzero : x k = 0 := by
      by_contra hne
      apply hk
      ext a
      have h := hy a
      rw [coordinates_mul_field,field_mul_coordinates] at h
      have he := congrFun ((coordinates z).injective h) k
      change x k * k a = g a * x k at he
      exact mul_left_cancel₀ hne (he.trans (mul_comm _ _))
    simp [Pi.single_eq_of_ne hk,hzero]

private theorem mono_injective (g : Gal(L/K)) : Function.Injective (mono z g) := by
  intro a c h
  have he := (coordinates z).injective h
  have hh := congrFun he g
  simpa using hh

/-- Conversely, an algebra isomorphism preserving the embedded Galois
field must carry each homogeneous unit to a field-unit multiple of
its counterpart. Hence the cocycles represent the same native class. -/
theorem H2_eq_of_algEquiv (e : algebra z' ≃ₐ[K] algebra z)
    (he : ∀ a : L, e (fieldEmbedding z' a) = fieldEmbedding z a) :
    H2π (factorRep K L) z' = H2π (factorRep K L) z := by
  have hB (g : Gal(L/K)) : ∃ a : L, a ≠ 0 ∧ e (mono z' g 1) = mono z g a := by
    obtain ⟨a,ha⟩ := exists_mono_of_twisted z g (e (mono z' g 1)) (fun c => by
      have hh : mono z' g 1 * fieldEmbedding z' c = fieldEmbedding z' (g c) * mono z' g 1 := by
        rw [mono_mul_fieldEmbedding,fieldEmbedding_mul_mono,one_mul,mul_one]
      simpa only [map_mul,he] using congrArg e hh)
    refine ⟨a,?_,ha⟩
    intro hzero
    have hz : e (mono z' g 1) = 0 := by
      simp [hzero,mono,Pi.single_zero,map_zero] at ha
    have hn : (mono z' g 1 : algebra z') ≠ 0 := Units.ne_zero (basisUnit z' g)
    exact hn (e.injective (hz.trans (map_zero e).symm))
  choose a hne ha using hB
  let b : Gal(L/K) → Lˣ := fun g => Units.mk0 (a g) (hne g)
  have hf (g h : Gal(L/K)) : factor z' g h * (b (g*h) : L) =
      (b g : L) * g (b h : L) * factor z g h := by
    have hh : mono z' g 1 * mono z' h 1 = fieldEmbedding z' (factor z' g h) * mono z' (g*h) 1 :=
      basisUnit_mul z' g h
    have hh' := congrArg e hh
    rw [map_mul,map_mul,he,ha,ha,ha,mono_mul,fieldEmbedding_mul_mono] at hh'
    exact (mono_injective z (g*h) hh').symm
  apply (H2π_eq_iff z' z).2
  refine ⟨fun g => (Additive.ofMul (b g) : Additive Lˣ),?_⟩
  funext p
  obtain ⟨g,h⟩ := p
  let u : Lˣ := (show Additive Lˣ from z' (g,h)).toMul
  let v : Lˣ := (show Additive Lˣ from z (g,h)).toMul
  have hU : u * b (g*h) = b g * (g • b h) * v := Units.ext (hf g h)
  have hU' : (g • b h) * (b (g*h))⁻¹ * b g = u * v⁻¹ := by
    calc
      (g • b h) * (b (g*h))⁻¹ * b g =
          (b g * (g • b h) * v) * (b (g*h))⁻¹ * v⁻¹ := by
        simp [mul_assoc,mul_comm,mul_left_comm]
      _ = _ := by rw [← hU]; simp [mul_assoc]
  change Additive.ofMul ((g • b h) * (b (g*h))⁻¹ * b g) = Additive.ofMul (u * v⁻¹)
  exact congrArg Additive.ofMul hU'

/-- Classification of the constructed crossed products with their
marked Galois field: actual native H² equality is precisely existence
of an algebra isomorphism identifying the marked copies of that field. -/
theorem H2_eq_iff_algEquiv :
    H2π (factorRep K L) z' = H2π (factorRep K L) z ↔
    ∃ e : algebra z' ≃ₐ[K] algebra z, ∀ a : L, e (fieldEmbedding z' a) = fieldEmbedding z a :=
  ⟨exists_algEquiv_of_H2_eq z' z, fun ⟨e,he⟩ => H2_eq_of_algEquiv z' z e he⟩

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
