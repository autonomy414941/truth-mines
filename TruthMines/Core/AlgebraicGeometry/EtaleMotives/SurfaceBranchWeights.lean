/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalizedPrincipalPower
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceBranchCancellation
public import Mathlib.RingTheory.Localization.Algebra

/-! # Complementary weights at a height-one branch of a surface product

The parameter and its unit factors need only be given in the height-one
local ring, not by global elements. No discrete valuation, integrality, or
normality of the surface is used. -/

@[expose] public noncomputable section
open Module Function CategoryTheory
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
open PeriodicIndex
universe u v
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R]
    (g : A →+* R) (hg : Surjective g) (P : minimalPrimes R)
attribute [local instance] minimalPrime_instance
local instance surfaceWeightPrime : (Ideal.comap g P.val).IsPrime := P.property.isPrime.comap g
local notation "P₀" => Ideal.comap g (Subtype.val P)
local notation "T" => Localization.AtPrime P₀
local notation "V" => Localization.AtPrime P.val

include hg in
theorem localPrincipalSurjection (t : A) (hk : RingHom.ker g = Ideal.span {t}) :
    let l := Localization.localRingHom P₀ P.val g rfl
    Surjective l ∧ RingHom.ker l = Ideal.span {algebraMap A T t} := by
  let D := P.val
  let Q := P₀
  have H : Submonoid.map g Q.primeCompl = D.primeCompl := D.map_primeCompl_comap_of_surjective g hg
  have : IsLocalization (Q.primeCompl.map g) V := H.symm ▸ inferInstanceAs (IsLocalization.AtPrime V D)
  refine ⟨IsLocalization.map_surjective_of_surjective Q.primeCompl T V hg,?_⟩
  rw [show RingHom.ker (Localization.localRingHom Q D g rfl) = (RingHom.ker g).map (algebraMap A T) from IsLocalization.ker_map V g H, hk,Ideal.map_span,Set.image_singleton]

include hg in
/-- Compute the coefficient of the actual scalar image on the branch if the
ambient equation and test equation at this prime are associates of π^(i+j)
and π^i. The result is the complementary multiplicity, without a DVR assumption. -/
theorem branchWeight_of_local_factorization (t x : A) (hker : RingHom.ker g = Ideal.span {t})
    (π u v : T) (i j : ℕ) (hπ : π ∈ nonZeroDivisors T) (hu : IsUnit u) (hv : IsUnit v)
    (ht : algebraMap A T t = u*π^(i+j)) (hx : algebraMap A T x = v*π^i) :
    localComponentLength (componentPrime P) (scalarOp (g x) (latticeModule (ModuleCat.of R R) P)).range =
      j • Ring.ord T π := by
  let D := P.val
  let C := P₀
  let l : T →+* V := Localization.localRingHom C D g rfl
  obtain ⟨hs,hgKer⟩ := localPrincipalSurjection g hg P t hker
  have hk : RingHom.ker l = Ideal.span {π^(i+j)} := by
    rw [hgKer,ht,Ideal.span_singleton_mul_left_unit hu]
  rw [scalarImage_localLength_self,localLength_principalImage]
  change length V (Ideal.span {algebraMap R V (g x)}) = _
  rw [← Localization.localRingHom_to_map C D g rfl x,hx]
  change length V (Ideal.span {l (v * π^i)}) = _
  rw [map_mul,Ideal.span_singleton_mul_left_unit (hv.map l)]
  exact principalImage_of_regularPowerQuotient l π i j hπ hs hk

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveBranch
