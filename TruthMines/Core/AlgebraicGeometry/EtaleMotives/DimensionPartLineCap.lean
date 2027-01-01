/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FundamentalCycleDimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedCartierCycles

/-! # The first Chern action on one dimension of a fundamental cycle

Only components of the selected dimension enter. The section can vanish
identically on lower dimensional components. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Module
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}
local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cycleDimensionPart_point (δ : CycleDimensionFunction X) (k : ℤ) (x : X) :
    cycleDimensionPart δ k (pointBasisOne X x) =
      if h : δ.dim x = k then ⟨pointBasisOne X x,pointBasisOne_mem_degree δ k x h⟩ else 0 := by
  split_ifs with h
  · exact cycleDimensionPart_of_homogeneous δ k ⟨_,pointBasisOne_mem_degree δ k x h⟩
  · apply Subtype.ext
    ext y
    rw [cycleDimensionPart_apply]
    by_cases e : x = y
    · subst y
      simp [h]
    · change (if δ.dim y = k then Finsupp.single x (1:ℤ) y else 0) = 0
      simp [e]

/-- The actual dimension and zero-scheme upper bound ensure that a section is
nonzero on each component one dimension above that bound. -/
theorem sectionOnComponent_ne_zero_of_bound (δ : CycleDimensionFunction X) (k : ℤ)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hZ : ∀ z : sectionZeroScheme hM s, δ.dim (sectionZeroImmersion hM s z) ≤ k)
    (η : genericPoints X) (hη : δ.dim η.val = k+1) : sectionOnComponent s η ≠ 0 := by
  intro hv
  let W := pointClosure X η.val
  let j := zeroComponentLift hM s W hv
  have H := hZ (j (genericPoint W.carrier))
  have e := congrArg (fun f : W.carrier ⟶ X ↦ f (genericPoint W.carrier)) (zeroComponentLift_fac hM s W hv)
  change sectionZeroImmersion hM s (j (genericPoint W.carrier)) = W.inclusion (genericPoint W.carrier) at e
  rw [e,pointClosure_generic,hη] at H
  omega

def dimensionSectionCut (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η : genericPoints X, δ.dim η.val = k+1 → sectionOnComponent s η ≠ 0)
    (η : genericPoints X) : degreeCycles δ k :=
  if hd : δ.dim η.val = k+1 then
    ⟨componentSectionCycle hM s η (h η hd),componentSectionCycle_mem δ k hM s η (h η hd) hd⟩ else 0

def dimensionSectionIntersection (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η : genericPoints X, δ.dim η.val = k+1 → sectionOnComponent s η ≠ 0) : degreeCycles δ k :=
  ∑ η : genericPoints X, (genericMultiplicity X η.val : ℤ) • dimensionSectionCut δ k hM s h η

theorem lineBundleCapCycles_fundamentalPart (δ : CycleDimensionFunction X) (k : ℤ)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (h : ∀ η : genericPoints X, δ.dim η.val = k+1 → sectionOnComponent s η ≠ 0) :
    lineBundleCapCycles δ k hM (cycleDimensionPart δ (k+1) (fundamentalCycle X)) =
      QuotientAddGroup.mk (dimensionSectionIntersection δ k hM s h) := by
  let q := QuotientAddGroup.mk' (rationalEquivalences δ k)
  change _ = q _
  rw [fundamentalCycle_eq_sum_pointBasisOne,dimensionSectionIntersection]
  simp only [map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro η _
  apply congrArg (fun c : ChowGroup δ k ↦ (genericMultiplicity X η.val : ℤ) • c)
  rw [cycleDimensionPart_point,dimensionSectionCut]
  split_ifs with hd
  · exact (lineBundleCapCycles_point δ k η.val hd hM).trans (capComponent_eq_section δ k hM s η (h η hd) hd)
  · simp

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
