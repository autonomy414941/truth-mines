/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BranchParameterApproximation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicBranchOrder

/-! # The scalar index on one actual generic branch
Factors that are units only at the chosen prime are sufficient. All other
generic primes disappear with their actual vanishing localized images. -/

@[expose] public noncomputable section
open Function CategoryTheory Module LinearMap
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R]

/-- Equality of the scalar *actions* is enough: representatives in the base ring
need not coincide if their difference annihilates the module. -/
theorem herbrand_congr_action {a b a' b' : R} (M : ModuleCat.{v} R)
    {h : ∀ x : M, (a*b) • x = 0} {h' : ∀ x : M, (a'*b') • x = 0}
    (ha : ∀ x : M, a • x = a' • x) (hb : ∀ x : M, b • x = b' • x) :
    herbrand a b M h = herbrand a' b' M h' := by
  have e₁ : scalarOp a M = scalarOp a' M := LinearMap.ext ha
  have e₂ : scalarOp b M = scalarOp b' M := LinearMap.ext hb
  unfold herbrand euler
  rw [(evenHomologyRelative a b M h).toLinearEquiv.length_eq,
    (oddHomologyRelative a b M h).toLinearEquiv.length_eq,
    (evenHomologyRelative a' b' M h').toLinearEquiv.length_eq,
    (oddHomologyRelative a' b' M h').toLinearEquiv.length_eq,e₁,e₂]

open CurveBranch
variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
local instance oneBranchFintype : Fintype (minimalPrimes R) :=
  (minimalPrimes.finite_of_isNoetherianRing R).fintype
variable (P : minimalPrimes R)
local notation "B" => latticeModule (ModuleCat.of R R) P

private theorem weight_sum (c x : R) :
    (∑ q : minimalPrimes R, ((localComponentLength (componentPrime q) (scalarOp c B).range).toNat : ℤ) *
       (Ring.ord (R ⧸ q.val) (Ideal.Quotient.mk q.val x)).toNat) =
      ((localComponentLength (componentPrime P) (scalarOp c B).range).toNat : ℤ) *
        (Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk P.val x)).toNat := by
  apply Finset.sum_eq_single P
  · intro q _ hq
    simp [scalarImage_localLength_away (ModuleCat.of R R) c q P hq]
  · simp

/-- Branchwise scalar order formula. The units only have to be invertible at
the chosen component, and the coefficient ring may have other components. -/
theorem branchHerbrand_powers (π u v : R) (p q : ℕ) (hn : 0 < p+q)
    (hz : ∀ y : B, π^(p+q) • y = 0)
    (h₁ : IsFiniteLength R ((complementaryPowers B π (p+q) hz 1 hn).homology 1))
    (hu : u ∉ P.val) (hv : v ∉ P.val) :
    herbrand (u*π^p) (v*π^q) B (perturbedAnnihilator B π u v p q hz) =
      ((localComponentLength (componentPrime P) (scalarOp (π^q) B).range).toNat : ℤ) *
        (Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk P.val v)).toNat -
      ((localComponentLength (componentPrime P) (scalarOp (π^p) B).range).toNat : ℤ) *
        (Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk P.val u)).toNat := by
  obtain ⟨U,hU,eU,rU⟩ := lift_generic_parameter P u hu
  obtain ⟨V,hV,eV,rV⟩ := lift_generic_parameter P v hv
  calc
    _ = herbrand (U*π^p) (V*π^q) B (perturbedAnnihilator B π U V p q hz) :=
      herbrand_congr_action B (fun x ↦ by rw [mul_smul,mul_smul,eU])
        (fun x ↦ by rw [mul_smul,mul_smul,eV])
    _ = _ := by
      rw [perturbedPowers_order B π U V p q hn hz h₁ hU hV]
      change (∑ t, ((localComponentLength (componentPrime t) (scalarOp (π^q) B).range).toNat : ℤ) *
        (Ring.ord _ (Ideal.Quotient.mk t.val V)).toNat) -
        (∑ t, ((localComponentLength (componentPrime t) (scalarOp (π^p) B).range).toNat : ℤ) *
        (Ring.ord _ (Ideal.Quotient.mk t.val U)).toNat) = _
      rw [weight_sum,weight_sum,rU,rV]

/-- Clearing the same denominator in both entries on one actual generic branch
changes its signed index by the difference of the two scalar-image weights times
the divisor order of the denominator. The denominator need not avoid any other branch. -/
theorem branchHerbrand_commonDenominator (a b d : R) (hd : d ∉ P.val)
    (h : ∀ y : B, (a*b) • y = 0)
    (hf : ∀ i, IsFiniteLength R ((scalarComplex a b B h).homology i))
    (h' : ∀ y : B, ((d*a)*(d*b)) • y = 0) :
    herbrand (d*a) (d*b) B h' = herbrand a b B h +
      (((localComponentLength (componentPrime P) (scalarOp b B).range).toNat : ℤ) -
       ((localComponentLength (componentPrime P) (scalarOp a B).range).toNat : ℤ)) *
        (Ring.ord (R ⧸ P.val) (Ideal.Quotient.mk P.val d)).toNat := by
  obtain ⟨D,hD,eD,rD⟩ := lift_generic_parameter P d hd
  have h₁ := changeAnnihilator a b D B h
  have h₂ : ∀ y : B, ((D*a)*(D*b)) • y = 0 := by
    intro y
    rw [show (D*a)*(D*b) = D^2*(a*b) by ring,mul_smul,h,smul_zero]
  obtain ⟨ka,ca⟩ := And.intro
    (parameterKernel_finiteLength (finiteLength_principal_of_avoids_minimal hD) (scalarOp a B).range)
    (parameterQuotient_finiteLength (finiteLength_principal_of_avoids_minimal hD) (scalarOp a B).range)
  obtain ⟨kb,cb⟩ := And.intro
    (parameterKernel_finiteLength (finiteLength_principal_of_avoids_minimal hD) (scalarOp b B).range)
    (parameterQuotient_finiteLength (finiteLength_principal_of_avoids_minimal hD) (scalarOp b B).range)
  have hf' := scaledFirst_finite a b D B h hf ka ca
  calc
    _ = herbrand (D*a) (D*b) B h₂ :=
      herbrand_congr_action B (fun x ↦ by rw [mul_smul,mul_smul,eD])
        (fun x ↦ by rw [mul_smul,mul_smul,eD])
    _ = _ := by
      rw [herbrand_scaledSecond (D*a) b D B h₁ hf' kb cb,
        herbrand_scaledFirst a b D B h hf ka ca,localParameterIndex_associativity D hD,
        localParameterIndex_associativity D hD]
      change _ - (∑ q, ((localComponentLength (componentPrime q) (scalarOp a B).range).toNat : ℤ) *
        (Ring.ord _ (Ideal.Quotient.mk q.val D)).toNat) +
        (∑ q, ((localComponentLength (componentPrime q) (scalarOp b B).range).toNat : ℤ) *
        (Ring.ord _ (Ideal.Quotient.mk q.val D)).toNat) = _
      rw [weight_sum,weight_sum,rD]
      ring

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
