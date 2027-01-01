/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProductComponentDimension
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Components after extending the ground field -/

@[expose] public noncomputable section
open Function Algebra
open scoped TensorProduct Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u

/-- Every component of the scalar extension of a finite-type integral
algebra has the original transcendence degree over the new ground field.
The extension can be arbitrary; in particular it need not itself be of
finite type as an algebra, nor algebraic, perfect or separable. -/
theorem trdeg_component_of_fieldExtension (k L A : Type u) [Field k] [Field L]
    [Algebra k L] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (p : Ideal (L ⊗[k] A)) (hp : p ∈ minimalPrimes _) :
    trdeg L ((L ⊗[k] A) ⧸ p) = trdeg k A := by
  let : p.IsPrime := hp.isPrime
  obtain ⟨n,f,hf,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let e : L ⊗[k] P ≃ₐ[L] MvPolynomial (Fin n) L :=
    MvPolynomial.algebraTensorAlgEquiv k L
  let : IsDomain (L ⊗[k] P) := e.toRingEquiv.toMulEquiv.isDomain
  let i := AlgHom.id k L
  let F : L ⊗[k] P →ₐ[L] L ⊗[k] A :=
    { (Algebra.TensorProduct.map i f).toRingHom with
      commutes' := fun a ↦ by
        change Algebra.TensorProduct.map i f (a ⊗ₜ[k] (1 : P)) = a ⊗ₜ[k] (1 : A)
        simp [i] }
  let G := (Ideal.Quotient.mkₐ L p).comp F
  have hinj : Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro z hz
    by_contra hn
    have H := tensor_normalization_regular k i f (fun _ _ h ↦ h) hf
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
      (Ideal.Quotient.eq_zero_iff_mem.mp hz) hp H
  have hi : i.Finite := RingHom.Finite.of_surjective _ (fun a ↦ ⟨a, rfl⟩)
  have hFin : G.Finite := (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (RingHom.Finite.tensorProductMap hi hfin)
  rw [trdeg_eq_of_integral_injection L G hinj (RingHom.Finite.to_isIntegral hFin),e.trdeg_eq,
    trdeg_eq_of_integral_injection k f hf (RingHom.Finite.to_isIntegral hfin)]
  simp [MvPolynomial.trdeg_of_isDomain]

set_option backward.isDefEq.respectTransparency false in
/-- Geometric components preserve their source component's dimension after
an arbitrary extension of the ground field. The affine variety may be
reducible or nonreduced, and the extension need not be finitely generated. -/
theorem trdeg_component_tensor_any (k L A : Type u) [Field k] [Field L] [CommRing A]
    [Algebra k L] [Algebra k A] [Algebra.FiniteType k A]
    (q : Ideal (L ⊗[k] A)) (hq : q ∈ minimalPrimes _) :
    trdeg L ((L ⊗[k] A) ⧸ q) =
      trdeg k (A ⧸ q.comap (Algebra.TensorProduct.includeRight (A := L) (R := k))) := by
  let : q.IsPrime := hq.isPrime
  let i := Algebra.TensorProduct.includeRight (A := L) (R := k) (B := A)
  let p := q.comap i
  let : p.IsPrime := Ideal.comap_isPrime _ _
  let J := p.map i
  have hJ : J ≤ q := Ideal.map_comap_le
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) L A L p
  let F := (Ideal.Quotient.factorₐ L hJ).comp e.toAlgHom
  let j := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ L J)
  have hj : Surjective j := e.symm.surjective.comp Ideal.Quotient.mk_surjective
  have hF : Surjective F := (Ideal.Quotient.factor_surjective hJ).comp e.surjective
  have hc : (RingHom.ker F.toRingHom).comap j.toRingHom = q := by
    ext x
    change F (j x) = 0 ↔ x ∈ q
    change Ideal.Quotient.factorₐ L hJ (e (e.symm _)) = 0 ↔ _
    rw [e.apply_symm_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hmin : RingHom.ker F.toRingHom ∈ minimalPrimes _ := by
    refine ⟨⟨RingHom.ker_isPrime _,bot_le⟩,?_⟩
    intro r hr hrF
    apply (Ideal.comap_le_comap_iff_of_surjective j.toRingHom hj _ _).mp
    rw [hc]
    have : r.IsPrime := hr.1
    apply hq.2 ⟨Ideal.comap_isPrime j.toRingHom r,bot_le⟩
    rw [← hc]
    exact Ideal.comap_mono hrF
  exact (Ideal.quotientKerAlgEquivOfSurjective hF).trdeg_eq.symm.trans
    (trdeg_component_of_fieldExtension k L (A ⧸ p) _ hmin)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
