/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectivePrincipalCap
public import TruthMines.Core.Geometry.EtaleMotives.ClosedCapProjection
public import TruthMines.Core.Geometry.EtaleMotives.FundamentalChowCap

/-! # First Chern cap on integral Chow groups of projective schemes
Stacks Project, Lemma 42.28.2, for a projectively embedded scheme locally
of finite type over any field. The scheme need not be smooth, reduced or
irreducible. A more general permitted input is any affine morphism to a
projective spectrum. The resulting map is independent of this presentation.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives
universe u v w
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {K : Type u} [Field K] {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]

/-- The integral first Chern homomorphism of a genuine rank-one
scheme-module sheaf in every dimension. All rational equivalences are
killed, including those supported on singular closed subvarieties. -/
def projectiveChowCap (j : X ⟶ Proj 𝒜) [IsAffineHom j] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    ChowGroup (.ofField s) (k+1) →+ ChowGroup (.ofField s) k :=
  ChowGroup.lift (.ofField s) (k+1) (lineBundleCapCycles (.ofField s) k hM) (by
    intro W hd q hq
    obtain ⟨c,hc,h₀⟩ := projective_relation_closed_push 𝒜 j s k hM W hd q hq
    rw [← hc,lineBundleCapCycles_closedGradedPush W.inclusion (.ofField s) k hM c,h₀,map_zero])

@[simp] theorem projectiveChowCap_mk (j : X ⟶ Proj 𝒜) [IsAffineHom j] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (a : degreeCycles (.ofField s) (k+1)) :
    projectiveChowCap 𝒜 j s k hM (QuotientAddGroup.mk' _ a) =
      lineBundleCapCycles (.ofField s) k hM a := rfl

/-- Embedded presentations can be changed freely even when their graded
rings, or their projective dimensions, differ. -/
theorem projectiveChowCap_presentation_independent {τ : Type w} {B : Type u} [CommRing B]
    [SetLike τ B] [AddSubgroupClass τ B] (ℬ : ℕ → τ) [GradedRing ℬ]
    (j : X ⟶ Proj 𝒜) [IsAffineHom j] (j' : X ⟶ Proj ℬ) [IsAffineHom j']
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    projectiveChowCap 𝒜 j s k hM = projectiveChowCap ℬ j' s k hM :=
  ChowGroup.hom_ext (fun _ ↦ rfl)

/-- The operator on the scheme-theoretic fundamental class, with genuine
generic multiplicities, is computed by restricting the section to its
reduced components. No claim that a zero-divisor is regular is used. -/
theorem projectiveChowCap_fundamental (j : X ⟶ Proj 𝒜) [IsAffineHom j] (t : X ⟶ Spec (.of K))
    [LocallyOfFiniteType t] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hs : ∀ η, sectionOnComponent s η ≠ 0)
    (hd : ∀ η : genericPoints X, (CycleDimensionFunction.ofField t).dim η.val = k+1) :
    projectiveChowCap 𝒜 j t k hM (QuotientAddGroup.mk' _
      ⟨fundamentalCycle X,fundamentalCycle_mem_of_genericDegree (.ofField t) (k+1) hd⟩) =
      QuotientAddGroup.mk (⟨fundamentalSectionIntersection hM s hs,by simpa using fundamentalSectionIntersection_mem (.ofField t) (k+1) hd hM s hs⟩ : degreeCycles (.ofField t) k) :=
  lineBundleCapCycles_fundamental (.ofField t) k hM s hs hd

end TruthMines.Core.Geometry.EtaleMotives
