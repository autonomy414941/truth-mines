/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ConstantLineChowCap
public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveLine

/-! The two normalizations for the marked-point ideal: its cap on the fundamental curve and the restriction of its Chern operator to a constant marked section. -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- On an integral scheme the first Chern operator on its fundamental
cycle gives the ordinary first divisor class of the actual module. -/
theorem lineBundleCapCycles_integral_fundamental [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    (hd : (CycleDimensionFunction.ofField s).dim (genericPoint X) = k+1)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) :
    let a : degreeCycles (.ofField s) (k+1) :=
      ⟨pointBasisOne X (genericPoint X),pointBasisOne_mem_degree _ _ _ hd⟩
    let e : (CycleDimensionFunction.ofField s).dim (genericPoint X)-1 = k := by omega
    lineBundleCapCycles (.ofField s) k hM a = (e ▸ lineBundleChowClass (.ofField s) hM) := by
  dsimp only
  rw [field_cap_point s k hM (genericPoint X) hd]
  let W := pointClosure X (genericPoint X)
  have hW : Surjective W.inclusion := ⟨by
    rw [← Set.range_eq_univ]
    exact (pointClosure_range _).trans (genericPoint_spec X)⟩
  have he : (CycleDimensionFunction.ofField (W.inclusion ≫ s)).dim (genericPoint W.carrier) - 1 = k := by
    rw [← ofField_onClosed W.inclusion s]
    change (CycleDimensionFunction.ofField s).dim ((pointClosure X (genericPoint X)).inclusion (genericPoint _))-1 = k
    rw [pointClosure_generic,hd]; omega
  have hy : (CycleDimensionFunction.ofField s).dim (genericPoint X)-1 = k := by omega
  simpa only [dite_eq_left hy,residueDegree_of_surjective_stalk,one_nsmul] using proper_lineBundleChowClass W.inclusion s k he hM

namespace ProjectiveLine
variable (K)

theorem genusZeroIdealCap (b : Bool) :
    let δ := CycleDimensionFunction.ofField (toBase K)
    let p : ℤ := δ.dim (genericPoint (lineScheme K))-1
    let e : δ.dim (genericPoint (lineScheme K)) = p+1 := by dsimp [p]; omega
    lineBundleCapCycles δ p (originIdealModule_rankOne K b)
      ⟨pointBasisOne (lineScheme K) (genericPoint _),pointBasisOne_mem_degree _ _ _ e⟩ =
        -(QuotientAddGroup.mk' _ (gradedMark K δ b)) := by
  dsimp only
  rw [lineBundleCapCycles_integral_fundamental _ _ (by omega)]
  exact lineBundleChowClass_originIdeal K _ b

variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]

instance : AlgebraicGeometry.IsNoetherian (overScheme K s) := by
  have : CompactSpace (overScheme K s) := QuasiCompact.compactSpace_of_compactSpace (projection K s)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (projection K s) }

/-- The restriction to the marked section of a class pulled back from
the projective factor acts by zero, in integral Chow groups. -/
theorem cap_marked_pullback_zero (hX : HasFiniteAffineNeighborhoods X) (k : ℤ) (b : Bool)
    {M : (lineScheme K).Modules} (hM : IsRankOneSchemeModule M) :
    affineNeighborhoodChowCap hX s k (isRankOneSchemeModule_pullback (marked K s b)
      (isRankOneSchemeModule_pullback (first K s) hM)) = 0 := by
  let e := (Scheme.Modules.pullbackComp (marked K s b) (first K s)).app M ≪≫
    (Scheme.Modules.pullbackCongr (marked_first K s b)).app M ≪≫
    ((Scheme.Modules.pullbackComp s (markSection K b)).app M).symm
  rw [affineNeighborhoodChowCap_iso hX s k e (isRankOneSchemeModule_pullback (marked K s b)
    (isRankOneSchemeModule_pullback (first K s) hM))
    (isRankOneSchemeModule_pullback s (isRankOneSchemeModule_pullback (markSection K b) hM))]
  exact affineNeighborhoodChowCap_of_constant hX s k (isRankOneSchemeModule_pullback (markSection K b) hM)

end ProjectiveLine
end TruthMines.Core.Geometry.EtaleMotives.ChowPush

