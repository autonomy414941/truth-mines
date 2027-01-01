/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ConeSegreSupport
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.SegreMoment

/-! # The Segre class, graded without a purity assumption

In degree p the hyperplane power i can contribute only from a generic
component of dimension p+i. This gives a finite support even for p<0
and in the presence of generic nilpotents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]

def relevantPowers (p : ℤ) : Finset ℕ :=
  ((componentDegrees s).filter (p ≤ ·)).image (fun q ↦ (q-p).toNat)

theorem mem_relevantPowers (p : ℤ) (i : ℕ) :
    i ∈ relevantPowers s p ↔ p+i ∈ componentDegrees s := by
  classical
  simp only [relevantPowers, Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨d,⟨hd,hle⟩,hi⟩
    have : p+i = d := by omega
    rwa [this]
  · intro h
    exact ⟨p+i,⟨h,by omega⟩,by omega⟩

end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) {K : Type u} [Field K]
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "sZ" => I.subschemeι ≫ s
local notation "π" => exceptionalToOldCenter I

private theorem moment_zero (p : ℤ) (i : ℕ)
    (hm : letI := noetherianOverField s
          letI := completionProper I
          p+i ∉ componentDegrees (π ≫ sZ)) :
    geometricSegreMoment I s i p = 0 := by
  let := noetherianOverField s
  let := completionProper I
  let := noetherianOverField sZ
  let := noetherianOverField (π ≫ sZ)
  unfold geometricSegreMoment ProjectiveSpace.Graded.push
  change ChowPush.properChowPushOver π sZ (π ≫ sZ) rfl p _ = 0
  rw [hyperplaneMoment_zero_of_missing_degree (π ≫ sZ) (completionHyperplane_isLine I) p i hm,
    map_zero]

/-- Fulton's integral Segre class of a closed immersion: in every dimension
push forward the finite sum of positive hyperplane moments on P(C⊕1). -/
def geometricSegreClass : fieldChowFamily sZ := by
  letI := noetherianOverField s
  letI := completionProper I
  exact fun p ↦ ∑ i ∈ relevantPowers (π ≫ sZ) p, geometricSegreMoment I s i p

theorem geometricSegreClass_eq_sum (p : ℤ) (F : Finset ℕ)
    (hF : letI := noetherianOverField s
          letI := completionProper I
          relevantPowers (π ≫ sZ) p ⊆ F) :
    geometricSegreClass I s p = ∑ i ∈ F, geometricSegreMoment I s i p := by
  let := noetherianOverField s
  let := completionProper I
  apply Finset.sum_subset hF
  intro i _ hi
  exact moment_zero I s p i (fun hd ↦ hi ((mem_relevantPowers (π ≫ sZ) p i).mpr hd))

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
