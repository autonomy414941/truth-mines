/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowFlatNaturality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointCycleExpansion

/-! # Capping an integral cycle with an invertible sheaf
Each reduced irreducible component carries the actual restricted sheaf.
Its first divisor class on that component is pushed into the ambient
Chow group. This file begins on cycles, before proving descent. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}

/-- Value on one integral closed subscheme, in a prescribed degree. -/
def IntegralSubscheme.capLineBundle (W : IntegralSubscheme X) (δ : CycleDimensionFunction X)
    (k : ℤ) (h : δ.dim (W.inclusion (genericPoint W.carrier)) = k+1)
    (hM : IsRankOneSchemeModule M) : ChowGroup δ k := by
  let δW := δ.onClosed W.inclusion
  have hdeg : δW.dim (genericPoint W.carrier)-1 = k := by
    change δ.dim (W.inclusion (genericPoint W.carrier))-1 = k
    omega
  exact closedChowPush W.inclusion δ k
    (hdeg ▸ lineBundleChowClass δW (isRankOneSchemeModule_pullback W.inclusion hM))

/-- The cap product of a line bundle with a cycle, valued in the native
integral Chow group; coefficients on point closures are extended linearly. -/
def lineBundleCapCycles (δ : CycleDimensionFunction X) (k : ℤ) (hM : IsRankOneSchemeModule M) :
    degreeCycles δ (k+1) →+ ChowGroup δ k :=
  (extendPointCycles (fun x ↦ if h : δ.dim x = k+1 then
    (pointClosure X x).capLineBundle δ k (by simpa only [pointClosure_generic] using h) hM else 0)).comp
    (degreeCycles δ (k+1)).subtype

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
