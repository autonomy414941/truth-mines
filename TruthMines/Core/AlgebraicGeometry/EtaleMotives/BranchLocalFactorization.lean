/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingleBranchHerbrand
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceBranchWeights

/-! # Genuine local exactness for a thickened component
Finiteness of the first nilpotent homology is *derived*, rather than added as
a hypothesis, from a local presentation as a quotient by a regular power. -/

@[expose] public noncomputable section
open Function Module LinearMap
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v
variable {R : Type u} [CommRing R] (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local notation "V" => Localization.AtPrime P.val
local notation "B" => latticeModule (ModuleCat.of R R) P

theorem action_of_equal_local {a b : R}
    (e : algebraMap R V a = algebraMap R V b) (z : B) : a • z = b • z := by
  apply intoLocal_injective P
  rw [map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,e]

theorem nilpotent_on_branch (π : R) (n : ℕ) (hn : algebraMap R V (π^n) = 0) :
    ∀ z : B, π^n • z = 0 := by
  intro z
  have H := action_of_equal_local P (a := π^n) (b := 0) (hn.trans (map_zero _).symm) z
  simpa using H

/-- In the exact quotient by π^(i+j), kernel of multiplication by π^i is
the image of multiplication by π^j. The ambient parameter must be regular;
its image in the target need not be regular. -/
theorem regularPowerQuotient_exact {A : Type v} [CommRing A] {C : Type u} [CommRing C]
    (f : A →+* C) (hf : Surjective f) (t : A) (ht : t ∈ nonZeroDivisors A)
    (i j : ℕ) (hk : RingHom.ker f = Ideal.span {t^(i+j)}) :
    ∀ z : C, f (t^i) * z = 0 → ∃ y : C, f (t^j) * y = z := by
  intro z hz
  obtain ⟨s,rfl⟩ := hf z
  have h : t^i * s ∈ RingHom.ker f := by rwa [RingHom.mem_ker,map_mul]
  rw [hk,Ideal.mem_span_singleton] at h
  obtain ⟨w,hw⟩ := h
  have h' := (mul_cancel_left_mem_nonZeroDivisors ((nonZeroDivisors A).pow_mem ht i)).mp
    (show t^i * s = t^i * (t^j*w) by simpa [pow_add,mul_assoc] using hw)
  exact ⟨f w,by rw [←map_mul,h']⟩

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- Only the true local presentation by a regular power is needed: generically
nonreduced curve branches are allowed, and the generic uniformizer is not
assumed regular in the zero-dimensional target. -/
theorem firstHomology_of_regularPowerQuotient {A : Type v} [CommRing A]
    (f : A →+* V) (hf : Surjective f) (t : A) (ht : t ∈ nonZeroDivisors A)
    (π : R) (he : f t = algebraMap R V π) (n : ℕ) (hn : 0 < n)
    (hk : RingHom.ker f = Ideal.span {t^n}) :
    ∃ hz : ∀ z : B, π^n • z = 0,
      IsFiniteLength R ((complementaryPowers B π n hz 1 hn).homology 1) := by
  have zloc : algebraMap R V (π^n) = 0 := by
    rw [map_pow,← he,← map_pow,← RingHom.mem_ker,hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  let hz := nilpotent_on_branch P π n zloc
  refine ⟨hz,?_⟩
  let hc := fun y : B ↦ show (π^1*π^(n-1)) • y = 0 by
    rw [←pow_add,show 1+(n-1) = n by omega]; exact hz y
  have H := finite_relative_of_exact_local P (π^(n-1)) (π^1) (by
    intro z hz'
    have hker : RingHom.ker f = Ideal.span {t^(1+(n-1))} := by rwa [show 1+(n-1) = n by omega]
    have hh := regularPowerQuotient_exact f hf t ht 1 (n-1) hker z
    simp only [map_pow,he] at hh
    simp only [map_pow] at hz' ⊢
    exact hh hz')
  exact H.of_surjective (oddHomologyRelative (π^1) (π^(n-1)) B hc).toLinearEquiv.symm.surjective

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
