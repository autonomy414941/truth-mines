/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PeriodicBranchOrder
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranchSeparation
public import Mathlib.RingTheory.Localization.BaseChange

/-! # The localized coefficient of a branch image
The image of scalar multiplication on the generic branch lattice has zero
length at other generic points. At its own point it recovers the localization
of the original image, including any nilpotent thickening. -/

@[expose] public noncomputable section
open Module LinearMap Function TensorProduct
open scoped Classical TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v w
variable {R : Type u} [CommRing R]
attribute [local instance] minimalPrime_instance

/-- Killing each element by some denominator kills the localized module. -/
theorem tensor_zero_of_denominators (S : Submonoid R) (M : Type v) [AddCommGroup M] [Module R M]
    (h : ∀ x : M, ∃ c ∈ S, c • x = 0) : Subsingleton (Localization S ⊗[R] M) := by
  have := (LocalizedModule.subsingleton_iff (S := S) (M := M)).mpr h
  exact (LocalizedModule.equivTensorProduct S M).surjective.subsingleton

/-- A surjective comparison inducing an injection at the chosen prime gives the
actual linear isomorphism after base change, in arbitrary relative universes. -/
def localizedSurjectionEquiv (p : PrimeSpectrum R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hs : Surjective f) (hk : ∀ x : f.ker, ∃ c ∈ p.asIdeal.primeCompl, c • x = 0) :
    Localization.AtPrime p.asIdeal ⊗[R] M ≃ₗ[Localization.AtPrime p.asIdeal]
      Localization.AtPrime p.asIdeal ⊗[R] N := by
  let A := Localization.AtPrime p.asIdeal
  have := tensor_zero_of_denominators p.asIdeal.primeCompl f.ker hk
  have he : Exact (f.ker.subtype.baseChange A) (f.baseChange A) :=
    Flat.lTensor_exact A (LinearMap.exact_subtype_ker_map f)
  apply LinearEquiv.ofBijective (f.baseChange A)
  refine ⟨?_,f.baseChange_surjective A hs⟩
  rw [← ker_eq_bot,LinearMap.exact_iff.mp he]
  exact range_eq_bot.mpr (Subsingleton.elim _ _)

variable (M : ModuleCat.{v} R) (a : R) (p q : minimalPrimes R)

abbrev latticeModule := ModuleCat.of R (lattice M p)
private abbrev toImage : (scalarOp a M).range →ₗ[R] (scalarOp a (latticeModule M p)).range :=
  ((component M p).comp (scalarOp a M).range.subtype).codRestrict _ (fun z ↦ by
    obtain ⟨x,hx⟩ := z.2
    exact ⟨component M p x,by change a • component M p x = component M p z.val; rw [← map_smul]; exact congrArg _ hx⟩)

theorem scalarImage_localLength_self :
    localComponentLength (componentPrime p) (scalarOp a (latticeModule M p)).range =
      localComponentLength (componentPrime p) (scalarOp a M).range := by
  let f := toImage M a p
  have hs : Surjective f := by
    intro z
    obtain ⟨y,hy⟩ := z.2
    obtain ⟨x,rfl⟩ := (show Surjective (component M p) from Submodule.mkQ_surjective _) y
    refine ⟨⟨a • x,⟨x,rfl⟩⟩,Subtype.ext ?_⟩
    exact (map_smul (component M p) a x).trans hy
  have hk (x : f.ker) : ∃ c ∈ p.1.primeCompl, c • x = 0 := by
    have h : component M p x.val.val = 0 := congrArg Subtype.val x.2
    have hz := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨c,hc,hx⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hz
    exact ⟨c,hc,Subtype.ext (Subtype.ext hx)⟩
  exact (localizedSurjectionEquiv (componentPrime p) f hs hk).length_eq.symm

theorem scalarImage_localLength_away (h : p ≠ q) :
    localComponentLength (componentPrime p) (scalarOp a (latticeModule M q)).range = 0 := by
  obtain ⟨c,hc,hw⟩ := exists_generic_annihilator M p q h
  have := tensor_zero_of_denominators p.1.primeCompl (scalarOp a (latticeModule M q)).range
    (fun x ↦ ⟨c,hc,Subtype.ext (hw x.val)⟩)
  exact length_eq_zero

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
