/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorLengthAdditivity
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # The one-dimensional local intersection index

The index of multiplication by a local equation is additive without
Cohen–Macaulay or reducedness hypotheses on the module. Both individual
lengths are proven finite, rather than truncated by convention.
-/

@[expose] public noncomputable section
open Function LinearMap Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w t
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
/-- A parameter need not be a nonzerodivisor: embedded associated points
are permitted. Avoiding every minimal component gives finite colength. -/
theorem finiteLength_principal_of_avoids_minimal {a : R}
    (ha : ∀ p ∈ minimalPrimes R, a ∉ p) : IsFiniteLength R (R ⧸ Ideal.span {a}) := by
  let I : Ideal R := Ideal.span {a}
  have hA : IsArtinianRing (R ⧸ I) := by
    rw [isArtinianRing_iff_krullDimLE_zero,Ring.krullDimLE_zero_iff]
    intro q hq
    let f := Ideal.Quotient.mk I
    let P := q.comap f
    have hp : P.IsPrime := hq.comap f
    have hx : a ∈ P := by
      change f a ∈ q
      have hz : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [hz]; exact q.zero_mem
    have hm := ((Ring.krullDimLE_one_iff.mp inferInstance) P hp).resolve_left (fun h ↦ ha P h hx)
    have him := Ideal.map_eq_top_or_isMaximal_of_surjective f Ideal.Quotient.mk_surjective hm
    rw [show P.map f = q from Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective q] at him
    exact him.resolve_left hq.ne_top
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨isNoetherian_quotient I, isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩

variable {a : R} (ha : IsFiniteLength R (R ⧸ Ideal.span {a})) (h : a ∈ nonZeroDivisors R)

include ha in
private theorem finiteLength_of_parameter_zero {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : ∀ x : M, a • x = 0) : IsFiniteLength R M := by
  revert h
  induction ‹Module.Finite R M› using
      IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    intro _
    exact Module.length_ne_top_iff.mp (by simp)
  | quotient N p e =>
    intro hz
    let := p.2
    have hq : Ideal.Quotient.mk p.1 a = 0 := by
      have := congrArg e (hz (e.symm 1))
      simpa [Algebra.smul_def] using this
    have hp : Ideal.span {a} ≤ p.1 := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((Ideal.Quotient.eq_zero_iff_mem).mp hq))
    exact (IsFiniteLength.of_surjective ha (Submodule.factor_surjective hp)).of_injective e.injective
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    intro hz
    have H₁ := h₁ fun x ↦ hf (by rw [map_smul,map_zero,hz])
    have H₃ := h₃ fun x ↦ by
      obtain ⟨y,rfl⟩ := hg x
      rw [← map_smul,hz,map_zero]
    apply Module.length_ne_top_iff.mp
    rw [Module.length_eq_add_of_exact f g hf hg hfg]
    exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr H₁,Module.length_ne_top_iff.mpr H₃⟩

variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

include ha in
theorem parameterKernel_finiteLength : IsFiniteLength R (scalarKernel a M) := by
  apply finiteLength_of_parameter_zero ha
  intro x
  exact Subtype.ext x.property

include ha in
theorem parameterQuotient_finiteLength : IsFiniteLength R (scalarQuotient a M) := by
  apply finiteLength_of_parameter_zero ha
  intro x
  obtain ⟨v,rfl⟩ := (a • (LinearMap.id : M →ₗ[R] M)).range.mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

/-- The first Koszul Euler characteristic with the conventional sign
length of the cokernel minus length of the kernel. -/
def localEquationIndex (a : R) (M : Type v) [AddCommGroup M] [Module R M] : ℤ :=
  (Module.length R (scalarQuotient a M)).toNat - (Module.length R (scalarKernel a M)).toNat

include ha in
theorem parameterKernel_length_ne_top : Module.length R (scalarKernel a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (parameterKernel_finiteLength ha M)
include ha in
theorem parameterQuotient_length_ne_top : Module.length R (scalarQuotient a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (parameterQuotient_finiteLength ha M)

include h in
theorem scalarKernel_finiteLength : IsFiniteLength R (scalarKernel a M) :=
  parameterKernel_finiteLength (isFiniteLength_quotient_span_singleton R h) M
include h in
theorem scalarQuotient_finiteLength : IsFiniteLength R (scalarQuotient a M) :=
  parameterQuotient_finiteLength (isFiniteLength_quotient_span_singleton R h) M

include h in
theorem scalarKernel_length_ne_top : Module.length R (scalarKernel a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (scalarKernel_finiteLength h M)

include h in
theorem scalarQuotient_length_ne_top : Module.length R (scalarQuotient a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (scalarQuotient_finiteLength h M)

variable {A : Type v} {B : Type w} {C : Type t} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]

include ha in
theorem localParameterIndex_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g) :
    localEquationIndex a B = localEquationIndex a A + localEquationIndex a C := by
  have hh := congrArg ENat.toNat (scalarEuler_length_exact a f g hf hg he)
  simp [ENat.toNat_add,parameterKernel_length_ne_top ha,parameterQuotient_length_ne_top ha] at hh
  unfold localEquationIndex
  omega

include h in
theorem localEquationIndex_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g) :
    localEquationIndex a B = localEquationIndex a A + localEquationIndex a C :=
  localParameterIndex_exact (isFiniteLength_quotient_span_singleton R h) f g hf hg he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
