/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalEquationIndex

/-! # Prime cyclic factors in the divisor-length formula

A zero-dimensional factor contributes no index, even if the equation is
zero on that factor. A positive-dimensional reduced component contributes
its genuine one-dimensional order with the residue algebra's scalar action.
-/

@[expose] public noncomputable section
open Function LinearMap Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w
variable {R : Type u} [CommRing R] {a : R}
variable {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem localEquationIndex_zero_of_finiteLength (a : R) (h : IsFiniteLength R M) :
    localEquationIndex a M = 0 := by
  let f := a • (LinearMap.id : M →ₗ[R] M)
  have hk := Module.length_eq_add_of_exact f.ker.subtype f.rangeRestrict
    f.ker.injective_subtype f.surjective_rangeRestrict
    (show Exact f.ker.subtype f.rangeRestrict by
      rw [LinearMap.exact_iff,LinearMap.ker_rangeRestrict,Submodule.range_subtype])
  have hq := Module.length_eq_add_of_exact f.range.subtype f.range.mkQ
    f.range.injective_subtype f.range.mkQ_surjective (LinearMap.exact_subtype_mkQ _)
  have hn : Module.length R f.ker ≠ ⊤ := Module.length_ne_top_iff.mpr
    (h.of_injective f.ker.injective_subtype)
  have hr : Module.length R f.range ≠ ⊤ := Module.length_ne_top_iff.mpr
    (h.of_injective f.range.injective_subtype)
  have hc : Module.length R (M ⧸ f.range) ≠ ⊤ := Module.length_ne_top_iff.mpr
    (h.of_surjective f.range.mkQ_surjective)
  have e := congrArg ENat.toNat (hk.symm.trans hq)
  simp [ENat.toNat_add,hn,hr,hc] at e
  change ((Module.length R (M ⧸ f.range)).toNat : ℤ) - (Module.length R f.ker).toNat = 0
  omega

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

theorem localParameterIndex_equiv (ha : IsFiniteLength R (R ⧸ Ideal.span {a})) [Module.Finite R M]
    [Module.Finite R N] (e : M ≃ₗ[R] N) : localEquationIndex a M = localEquationIndex a N := by
  let g : N →ₗ[R] PUnit.{v+1} := 0
  have h := localParameterIndex_exact ha e.toLinearMap g e.injective
    (Function.surjective_to_subsingleton _) ((e.toLinearMap.exact_zero_iff_surjective _).2 e.surjective)
  have hz : localEquationIndex a PUnit.{v+1} = 0 :=
    localEquationIndex_zero_of_finiteLength a (Module.length_ne_top_iff.mp (by simp))
  rwa [hz, add_zero,eq_comm] at h

theorem localEquationIndex_equiv (ha : a ∈ nonZeroDivisors R) [Module.Finite R M]
    [Module.Finite R N] (e : M ≃ₗ[R] N) : localEquationIndex a M = localEquationIndex a N :=
  localParameterIndex_equiv (isFiniteLength_quotient_span_singleton R ha) e

omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] in
/-- If the scalar acts regularly on a quotient ring, its index is that ring's
intrinsic vanishing order, not an order obtained from a normalization. -/
theorem localEquationIndex_surjectiveAlgebra_ord (S : Type w) [CommRing S] [Algebra R S]
    (hf : Surjective (algebraMap R S)) (h : algebraMap R S a ∈ nonZeroDivisors S) :
    localEquationIndex a S = ((Ring.ord S (algebraMap R S a)).toNat : ℤ) := by
  let z := algebraMap R S a
  let J : Ideal S := Ideal.span {z}
  let f := a • (LinearMap.id : S →ₗ[R] S)
  have hk : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact h.1 x (by simpa [f,Algebra.smul_def] using hx)
  have hr : f.range = J.restrictScalars R := by
    ext x
    change (∃ y : S, a • y = x) ↔ x ∈ J
    simp [J,z,Ideal.mem_span_singleton',Algebra.smul_def,mul_comm]
  have H : length R (S ⧸ f.range) = length S (S ⧸ J) := calc
    _ = length R (S ⧸ J.restrictScalars R) := (Submodule.quotEquivOfEq _ _ hr).length_eq
    _ = length R (S ⧸ J) := (Submodule.Quotient.restrictScalarsEquiv R J).length_eq
    _ = _ := Module.length_eq_of_surjective (R := S) (M := S ⧸ J) hf
  change ((length R (S ⧸ f.range)).toNat : ℤ) - (length R f.ker).toNat = _
  rw [H,hk,Module.length_bot]
  simp [Ring.ord,J,z]

omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] in
theorem localEquationIndex_quotient_ord (I : Ideal R) (h : Ideal.Quotient.mk I a ∈ nonZeroDivisors (R ⧸ I)) :
    localEquationIndex a (R ⧸ I) = ((Ring.ord (R ⧸ I) (Ideal.Quotient.mk I a)).toNat : ℤ) := by
  simpa only [Ideal.Quotient.algebraMap_eq] using
    localEquationIndex_surjectiveAlgebra_ord (a := a) (R ⧸ I) Ideal.Quotient.mk_surjective h

omit [IsNoetherianRing R] in
theorem localEquationIndex_prime_not_minimal (q : PrimeSpectrum R) (hq : q.asIdeal ∉ minimalPrimes R) :
    localEquationIndex a (R ⧸ q.asIdeal) = 0 := by
  have hp : q.asIdeal.IsMaximal := ((Ring.krullDimLE_one_iff.mp inferInstance) q.asIdeal q.isPrime).resolve_left hq
  apply localEquationIndex_zero_of_finiteLength
  apply Module.length_ne_top_iff.mp
  have : IsSimpleModule R (R ⧸ q.asIdeal) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hp)
  rw [Module.length_eq_one R (R ⧸ q.asIdeal)]
  simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
