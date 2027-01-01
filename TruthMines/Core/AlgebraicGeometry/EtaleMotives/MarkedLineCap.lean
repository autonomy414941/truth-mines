/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ConstantLineChowCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveLine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SeparatedChowCap

/-! The two normalizations for the marked-point ideal: its cap on the fundamental curve and the restriction of its Chern operator to a constant marked section. -/

open _root_.AlgebraicGeometry CategoryTheory Limits TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- On an integral scheme the first Chern operator on its fundamental
cycle gives the ordinary first divisor class of the actual module. -/
theorem lineBundleCapCycles_integral_fundamental [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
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

variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]

instance : _root_.AlgebraicGeometry.IsNoetherian (overScheme K s) := by
  have : CompactSpace (overScheme K s) := QuasiCompact.compactSpace_of_compactSpace (projection K s)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (projection K s) }

/-- The restriction to the marked section of a class pulled back from
the projective factor acts by zero, in integral Chow groups. -/
theorem cap_marked_pullback_zero [IsSeparated s] (k : ℤ) (b : Bool)
    {M : (lineScheme K).Modules} (hM : IsRankOneSchemeModule M) :
    separatedChowCap s k (isRankOneSchemeModule_pullback (marked K s b)
      (isRankOneSchemeModule_pullback (first K s) hM)) = 0 := by
  let e := (Scheme.Modules.pullbackComp (marked K s b) (first K s)).app M ≪≫
    (Scheme.Modules.pullbackCongr (marked_first K s b)).app M ≪≫
    ((Scheme.Modules.pullbackComp s (markSection K b)).app M).symm
  obtain ⟨u⟩ := fieldSpectrum_hasGlobalFrame K (isRankOneSchemeModule_pullback (markSection K b) hM)
  let w := pullGlobalLineFrame s u ≪≫ e.symm
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (lineBundleCapCycles_of_globalFrame (.ofField s) k w) a

end ProjectiveLine
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
