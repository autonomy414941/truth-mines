/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectivePrincipalCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedCapProjection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalChowCap

/-! # First Chern cap on integral Chow groups of quasi-projective schemes
Stacks Project, Lemma 42.28.2, for a quasi-projective scheme locally
of finite type over any field. The scheme need not be smooth, reduced or
irreducible. The intrinsic construction uses condition (AF), proved for
any locally closed immersion or any affine morphism to a projective spectrum. The resulting map is independent of this presentation.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v w
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {K : Type u} [Field K] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]

/-- The integral first Chern homomorphism of a genuine rank-one
scheme-module sheaf in every dimension. All rational equivalences are
killed, including those supported on singular closed subvarieties. -/
def affineNeighborhoodChowCap (hX : HasFiniteAffineNeighborhoods X) (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    ChowGroup (.ofField s) (k+1) →+ ChowGroup (.ofField s) k :=
  ChowGroup.lift (.ofField s) (k+1) (lineBundleCapCycles (.ofField s) k hM) (by
    intro W hd q hq
    obtain ⟨c,hc,h₀⟩ := affineNeighborhood_relation_closed_push hX s k hM W hd q hq
    rw [← hc,lineBundleCapCycles_closedGradedPush W.inclusion (.ofField s) k hM c,h₀,map_zero])

theorem affineNeighborhoodChowCap_point (hX : HasFiniteAffineNeighborhoods X)
    (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (x : X) (hx : (CycleDimensionFunction.ofField t).dim x = k+1) :
    affineNeighborhoodChowCap hX t k hM (QuotientAddGroup.mk' _
      ⟨pointBasisOne X x,pointBasisOne_mem_degree (.ofField t) (k+1) x hx⟩) =
      (pointClosure X x).capLineBundle (.ofField t) k (by simpa only [pointClosure_generic] using hx) hM :=
  lineBundleCapCycles_point (.ofField t) k x hx hM

/-- Computation on cycles carried by *any* integral closed presentation:
canonical point closures are not forced on the caller. -/
theorem affineNeighborhoodChowCap_closedRepresentative (hX : HasFiniteAffineNeighborhoods X)
    (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (W : IntegralSubscheme X) (a : degreeCycles ((CycleDimensionFunction.ofField t).onClosed W.inclusion) (k+1)) :
    affineNeighborhoodChowCap hX t k hM (QuotientAddGroup.mk' _
      (closedGradedPush W.inclusion (.ofField t) (k+1) a)) =
      closedChowPush W.inclusion (.ofField t) k
        (lineBundleCapCycles ((CycleDimensionFunction.ofField t).onClosed W.inclusion) k
          (isRankOneSchemeModule_pullback W.inclusion hM) a) :=
  lineBundleCapCycles_closedGradedPush W.inclusion (.ofField t) k hM a


/-- An affine morphism into a projective spectrum supplies (AF);
every projective embedding is an instance. -/
def projectiveChowCap (j : X ⟶ Proj 𝒜) [IsAffineHom j] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    ChowGroup (.ofField s) (k+1) →+ ChowGroup (.ofField s) k :=
  affineNeighborhoodChowCap (finiteAffineNeighborhoods_affine_over_proj 𝒜 j) s k hM

/-- First Chern cap for every locally closed projective embedding, without
requiring the immersion to be affine or the scheme to be proper. -/
def quasiProjectiveChowCap (j : X ⟶ Proj 𝒜) [IsImmersion j] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    ChowGroup (.ofField s) (k+1) →+ ChowGroup (.ofField s) k :=
  affineNeighborhoodChowCap (finiteAffineNeighborhoods_quasiProjective 𝒜 j) s k hM

@[simp] theorem quasiProjectiveChowCap_mk (j : X ⟶ Proj 𝒜) [IsImmersion j] (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (a : degreeCycles (.ofField s) (k+1)) :
    quasiProjectiveChowCap 𝒜 j s k hM (QuotientAddGroup.mk' _ a) =
      lineBundleCapCycles (.ofField s) k hM a := rfl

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
