/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperWeilProduct

/-! # The generating relations for the first Chern cap on AF-schemes
Every defining relation is the closed push of a principal cycle killed by
the invertible sheaf on the integral closed subscheme carrying it. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {K : Type u} [Field K] {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]

theorem exists_principal_cycle_with_zero_cap [IsIntegral X] (hX : HasFiniteAffineNeighborhoods X)
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    (hd : (CycleDimensionFunction.ofField s).dim (genericPoint X) = k+2)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (q : X.functionField) (hq : q ≠ 0) :
    ∃ c : degreeCycles (.ofField s) (k+1), c.val = principalCycle q ∧ lineBundleCapCycles (.ofField s) k hM c = 0 := by
  let u := Units.mk0 q hq
  have hk : (CycleDimensionFunction.ofField s).dim (genericPoint X)-2 = k := by omega
  subst k
  exact ⟨firstWeilCycle (.ofField s) (principalCartier X u),cartierWeilCycle_principal X u,
    lineBundleCap_principal_of_affineNeighborhoods hX s hM u⟩

private theorem transport_principal_cap {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] [IsIntegral T]
    {δ ε : CycleDimensionFunction T} (he : δ = ε) (k : ℤ) (q : T.functionField)
    {N : T.Modules} (hN : IsRankOneSchemeModule N)
    (hh : ∃ c : degreeCycles ε (k+1), c.val = principalCycle q ∧ lineBundleCapCycles ε k hN c = 0) :
    ∃ c : degreeCycles δ (k+1), c.val = principalCycle q ∧ lineBundleCapCycles δ k hN c = 0 := by
  subst ε; exact hh

/-- Properly intersecting a rational principal divisor on each integral
closed subscheme is enough for the entire native relation subgroup; no
choice of presentation of the irreducible subscheme is imposed. -/
theorem affineNeighborhood_relation_closed_push (hX : HasFiniteAffineNeighborhoods X) (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] (k : ℤ) {M : X.Modules} (hM : IsRankOneSchemeModule M)
    (W : IntegralSubscheme X) (hd : (CycleDimensionFunction.ofField s).dim (W.inclusion (genericPoint W.carrier)) = (k+1)+1)
    (q : W.carrier.functionField) (hq : q ≠ 0) :
    ∃ c : degreeCycles ((CycleDimensionFunction.ofField s).onClosed W.inclusion) (k+1),
      closedGradedPush W.inclusion (.ofField s) (k+1) c = W.divisorInDegree (.ofField s) (k+1) hd q ∧
      lineBundleCapCycles ((CycleDimensionFunction.ofField s).onClosed W.inclusion) k
        (isRankOneSchemeModule_pullback W.inclusion hM) c = 0 := by
  let δ := CycleDimensionFunction.ofField s
  have he := ofField_onClosed W.inclusion s
  have hd' : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier) = k+2 := by
    rw [← he]
    change δ.dim (W.inclusion (genericPoint W.carrier)) = k+2
    exact hd.trans (by omega)
  let hN := isRankOneSchemeModule_pullback W.inclusion hM
  obtain ⟨c,hc,h₀⟩ := transport_principal_cap he k q hN
    (exists_principal_cycle_with_zero_cap (finiteAffineNeighborhoods_of_affineMap W.inclusion hX) (W.inclusion ≫ s) k hd' hN q hq)
  refine ⟨c,Subtype.ext ?_,h₀⟩
  exact congrArg (cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩) hc

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
