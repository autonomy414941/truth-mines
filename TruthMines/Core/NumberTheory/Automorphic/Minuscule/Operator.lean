/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Cosets

/-!
# Spherical double-coset action on the actual fixed space

One sums over the cosets xK, i.e. classes under right multiplication by K.
The resulting operator applies to any complex representation, and its
evaluation on unramified induction gives the familiar pointwise formula.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Representatives of a coset act identically on a vector fixed by the
actual finite-place integer subgroup. -/
theorem sphericalAction_eq_of_coset_eq (v : Arith.FinPlace K)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) (w : sphericalInvariants v ρ)
    {x y : FinitePlaceGL n v}
    (h : QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) x = QuotientGroup.mk y) :
    ρ x w.val = ρ y w.val :=
  subgroupAction_eq_of_coset_eq (G := FinitePlaceGL n v) (V := V)
    (finitePlaceIntegralSubgroup n v) ρ w h

/-- Left multiplication by an integral element preserves the spherical support. -/
theorem sphericalCosetSupport_smul_mem (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (k : finitePlaceIntegralSubgroup n v) {c : FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v}
    (hc : c ∈ sphericalCosetSupport v a) : k.val • c ∈ sphericalCosetSupport v a :=
  doubleCosetSupport_smul_mem (finitePlaceIntegralSubgroup n v) a k hc

/-- Summing the true coset representatives preserves the hyperspecial fixed space. -/
theorem sphericalHeckeSum_mem_invariants (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) (w : sphericalInvariants v ρ) :
    (∑ c ∈ (sphericalCosetSupport_finite v a).toFinset, ρ (Quotient.out c) w.val) ∈
      sphericalInvariants v ρ :=
  doubleCosetSum_mem_invariants (V := V) (finitePlaceIntegralSubgroup n v) a
    (sphericalCosetSupport_finite v a) ρ w

/-- The unnormalized spherical double-coset operator, with the integer
subgroup of volume one. -/
def sphericalHeckeOperator (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    sphericalInvariants v ρ →ₗ[ℂ] sphericalInvariants v ρ :=
  doubleCosetOperator (G := FinitePlaceGL n v) (V := V) (finitePlaceIntegralSubgroup n v)
    a (sphericalCosetSupport_finite v a) ρ

private def principalValueAtLinear (v : Arith.FinPlace K) (α : Fin n → ℂˣ)
    (g : FinitePlaceGL n v) : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ where
  toFun w := w.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of the reusable fixed-space operator is the actual
coset sum on normalized unramified induction. -/
theorem sphericalHeckeOperator_valueAt (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (α : Fin n → ℂˣ) (w : UnramifiedSphericalSpace v α) (g : FinitePlaceGL n v) :
    UnramifiedSphericalSpace.valueAt v α
      (sphericalHeckeOperator (V := UnramifiedPrincipalSeriesSpace v α)
        v a (unramifiedPrincipalSeries v α) w) g =
      sphericalDoubleCosetValue v a α w g := by
  change principalValueAtLinear v α g
    (∑ c ∈ (sphericalCosetSupport_finite v a).toFinset,
      unramifiedPrincipalSeries v α (Quotient.out c) w.val) = _
  rw [map_sum]
  rfl

end

end TruthMines.Core.NumberTheory.Automorphic
