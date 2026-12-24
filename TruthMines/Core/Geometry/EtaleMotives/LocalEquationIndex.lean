/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.DivisorLengthAdditivity
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # The one-dimensional local intersection index

The index of multiplication by a local equation is additive without
Cohen–Macaulay or reducedness hypotheses on the module. Both individual
lengths are proven finite, rather than truncated by convention.
-/

@[expose] public noncomputable section
open Function LinearMap Module
namespace TruthMines.Core.Geometry.EtaleMotives
universe u v w t
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
variable {a : R} (ha : a ∈ nonZeroDivisors R)

include ha in
private theorem finiteLength_of_equation_zero {M : Type v} [AddCommGroup M] [Module R M]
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
    have hf := isFiniteLength_quotient_span_singleton R ha
    exact (IsFiniteLength.of_surjective hf (Submodule.factor_surjective hp)).of_injective e.injective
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
theorem scalarKernel_finiteLength : IsFiniteLength R (scalarKernel a M) := by
  apply finiteLength_of_equation_zero ha
  intro x
  exact Subtype.ext x.property

include ha in
theorem scalarQuotient_finiteLength : IsFiniteLength R (scalarQuotient a M) := by
  apply finiteLength_of_equation_zero ha
  intro x
  obtain ⟨v,rfl⟩ := (a • (LinearMap.id : M →ₗ[R] M)).range.mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

/-- The first Koszul Euler characteristic with the conventional sign
length of the cokernel minus length of the kernel. -/
def localEquationIndex (a : R) (M : Type v) [AddCommGroup M] [Module R M] : ℤ :=
  (Module.length R (scalarQuotient a M)).toNat - (Module.length R (scalarKernel a M)).toNat

include ha in
theorem scalarKernel_length_ne_top : Module.length R (scalarKernel a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (scalarKernel_finiteLength ha M)

include ha in
theorem scalarQuotient_length_ne_top : Module.length R (scalarQuotient a M) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (scalarQuotient_finiteLength ha M)

variable {A : Type v} {B : Type w} {C : Type t} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]

include ha in
theorem localEquationIndex_exact (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (he : Exact f g) :
    localEquationIndex a B = localEquationIndex a A + localEquationIndex a C := by
  have hh := congrArg ENat.toNat (scalarEuler_length_exact a f g hf hg he)
  simp [ENat.toNat_add,scalarKernel_length_ne_top ha,scalarQuotient_length_ne_top ha] at hh
  unfold localEquationIndex
  omega

end TruthMines.Core.Geometry.EtaleMotives
