/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicParameterChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorAssociativity

/-! # Reading a periodic scalar index as actual curve orders

Multiplying complementary powers of a local branch parameter by units at the generic
points gives a sum of one-dimensional orders weighted by lengths of *localized* images.
All indices and multiplicities are intrinsic; neither a vanishing index nor the component
formula is an input. This is the local computation inside the proof of Stacks 42.6.2. -/

@[expose] public noncomputable section
open Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
local instance branchOrderFintype : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
variable (M : ModuleCat.{v} R) [Module.Finite R M] (π u v : R) (p q : ℕ)
    (hn : 0 < p+q) (hz : ∀ y : M, π^(p+q) • y = 0)
    (h₁ : IsFiniteLength R ((complementaryPowers M π (p+q) hz 1 hn).homology 1))
    (hu : ∀ P ∈ minimalPrimes R, u ∉ P) (hv : ∀ P ∈ minimalPrimes R, v ∉ P)

include hz in
theorem perturbedAnnihilator : ∀ y : M, ((u*π^p)*(v*π^q)) • y = 0 := by
  intro y
  rw [show (u*π^p)*(v*π^q) = (u*v)*(π^(p+q)) by rw [pow_add]; ring,
    mul_smul,hz,smul_zero]

include hn h₁ hu hv in
theorem perturbedPowers_order :
    herbrand (u*π^p) (v*π^q) M (perturbedAnnihilator M π u v p q hz) =
      (∑ P : minimalPrimes R, ((localComponentLength ⟨P.1,P.2.isPrime⟩ (scalarOp (π^q) M).range).toNat : ℤ) *
        (Ring.ord (R ⧸ P.1) (Ideal.Quotient.mk P.1 v)).toNat) -
      (∑ P : minimalPrimes R, ((localComponentLength ⟨P.1,P.2.isPrime⟩ (scalarOp (π^p) M).range).toNat : ℤ) *
        (Ring.ord (R ⧸ P.1) (Ideal.Quotient.mk P.1 u)).toNat) := by
  have h : ∀ y : M, (π^p*π^q) • y = 0 := by simpa only [←pow_add] using hz
  let K := scalarComplex (π^p) (π^q) M h
  have e : K = complementaryPowers M π (p+q) hz p (by omega) := by
    apply scalarComplex_congr M rfl
    simp
  have hf (j : ZMod 2) : IsFiniteLength R (K.homology j) := by
    rw [e]; exact complementary_finite M π (p+q) hz hn h₁ _ _ _
  have he : herbrand (π^p) (π^q) M h = 0 := by
    change -euler K = 0
    rw [e,complementary_euler_zero M π (p+q) hz hn h₁,neg_zero]
  have huk := parameterKernel_finiteLength (finiteLength_principal_of_avoids_minimal hu) (scalarOp (π^p) M).range
  have huc := parameterQuotient_finiteLength (finiteLength_principal_of_avoids_minimal hu) (scalarOp (π^p) M).range
  have hvk := parameterKernel_finiteLength (finiteLength_principal_of_avoids_minimal hv) (scalarOp (π^q) M).range
  have hvc := parameterQuotient_finiteLength (finiteLength_principal_of_avoids_minimal hv) (scalarOp (π^q) M).range
  let h' := changeAnnihilator (π^p) (π^q) u M h
  have hf' := scaledFirst_finite (π^p) (π^q) u M h hf huk huc
  rw [herbrand_scaledSecond (u*π^p) (π^q) v M h' hf' hvk hvc,
      herbrand_scaledFirst (π^p) (π^q) u M h hf huk huc,he,zero_sub,
      localParameterIndex_associativity u hu,localParameterIndex_associativity v hv]
  ring

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicIndex
