/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteTypeDimension
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # Dimension of every component of a product over a field

Separate Noether normalizations provide one polynomial ring in the combined
variables. We do not assume the factors are flat over their normalizations:
instead, embedding the tensor product in the tensor product of their fraction
fields makes every nonzero normalization polynomial a nonzerodivisor. This
works equally for inseparable extensions and reducible tensor products.
-/

@[expose] public noncomputable section
open Function Algebra MvPolynomial
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable (k : Type u) [Field k]

private theorem flat_injection_into_field {A L : Type u} [CommRing A] [IsDomain A] [Field L]
    (f : A →+* L) (hf : Injective f) : f.Flat := by
  let l : FractionRing A →+* L := IsFractionRing.lift hf
  have h : l.comp (algebraMap A (FractionRing A)) = f :=
    RingHom.ext (IsFractionRing.lift_algebraMap hf)
  rw [← h]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors A)))
    (RingHom.Flat.of_isField (Field.toIsField _) l)

private theorem flat_map_regular {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T)
    (hf : f.Flat) {a : R} (ha : a ∈ nonZeroDivisors R) : f a ∈ nonZeroDivisors T := by
  let := f.toAlgebra
  have : Module.Flat R T := hf
  apply mem_nonZeroDivisors_iff_left.mpr
  intro b hb
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) ha (by change a • b = a • (0 : T); rw [smul_zero]; exact hb)

omit [Field k] in
private theorem tensor_map_comp {k P Q A B C D : Type u} [CommRing k]
    [CommRing P] [CommRing Q] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra k P] [Algebra k Q] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : P →ₐ[k] A) (g : Q →ₐ[k] B) (a : A →ₐ[k] C) (b : B →ₐ[k] D) :
    (Algebra.TensorProduct.map a b).comp (Algebra.TensorProduct.map f g) =
      Algebra.TensorProduct.map (a.comp f) (b.comp g) := by ext <;> simp

/-- Combined normalization polynomials stay regular in the product, even
when it is not a domain, and hence survive on each irreducible component. -/
theorem tensor_normalization_regular {P Q A B : Type u}
    [CommRing P] [IsDomain P] [CommRing Q] [IsDomain Q]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra k P] [Algebra k Q] [Algebra k A] [Algebra k B]
    (f : P →ₐ[k] A) (g : Q →ₐ[k] B) (hf : Injective f) (hg : Injective g)
    {z : P ⊗[k] Q} (hz : z ∈ nonZeroDivisors _) :
    Algebra.TensorProduct.map f g z ∈ nonZeroDivisors (A ⊗[k] B) := by
  let a := IsScalarTower.toAlgHom k A (FractionRing A)
  let b := IsScalarTower.toAlgHom k B (FractionRing B)
  have ha : Injective a := IsFractionRing.injective A _
  have hb : Injective b := IsFractionRing.injective B _
  let j := Algebra.TensorProduct.map a b
  have hj : Injective j :=
    TensorProduct.map_injective_of_flat_flat a.toLinearMap b.toLinearMap ha hb
  have hflat := RingHom.Flat.tensorProductMap
    (flat_injection_into_field (a.comp f).toRingHom (ha.comp hf))
    (flat_injection_into_field (b.comp g).toRingHom (hb.comp hg))
  have hreg := flat_map_regular _ hflat hz
  rw [← tensor_map_comp f g a b] at hreg
  apply mem_nonZeroDivisors_iff_left.mpr
  intro c hc
  apply hj
  rw [map_zero]
  apply mem_nonZeroDivisors_iff_left.mp hreg
  change j (Algebra.TensorProduct.map f g z) * j c = 0
  rw [← map_mul, hc,map_zero]

/-- Every minimal component of the tensor product of two finite-type integral
algebras over an arbitrary field has the sum of their transcendence degrees.
No separability, geometric integrality, or primary decomposition is supplied. -/
theorem trdeg_minimal_component_tensor (A B : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (p : Ideal (A ⊗[k] B)) (hp : p ∈ minimalPrimes _) :
    trdeg k ((A ⊗[k] B) ⧸ p) = trdeg k A + trdeg k B := by
  let : p.IsPrime := hp.isPrime
  obtain ⟨m,f,hf,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨n,g,hg,hgin⟩ := exists_finite_inj_algHom_of_fg k B
  let P := MvPolynomial (Fin m) k
  let Q := MvPolynomial (Fin n) k
  let e : P ⊗[k] Q ≃ₐ[k] MvPolynomial (Fin m ⊕ Fin n) k := MvPolynomial.tensorEquivSum k _ _ k
  let : IsDomain (P ⊗[k] Q) := e.toRingEquiv.toMulEquiv.isDomain
  let F := Algebra.TensorProduct.map f g
  let G := (Ideal.Quotient.mkₐ k p).comp F
  have hG : Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro z hz
    by_contra hn
    have H := tensor_normalization_regular k f g hf hg (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp hz) hp H
  have hGfin : G.Finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (RingHom.Finite.tensorProductMap hfin hgin)
  rw [trdeg_eq_of_integral_injection k G hG (RingHom.Finite.to_isIntegral hGfin), e.trdeg_eq,
    trdeg_eq_of_integral_injection k f hf (RingHom.Finite.to_isIntegral hfin),
    trdeg_eq_of_integral_injection k g hg (RingHom.Finite.to_isIntegral hgin)]
  simp [MvPolynomial.trdeg_of_isDomain]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
