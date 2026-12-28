/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagOrbit
public import TruthMines.Results.TripleProductBasic.Torus
public import TruthMines.Results.TripleProductBasic.OrbitVolume

/-!
# Weil volume and the arithmetic density

The root exponent in the chart will follow from this mass,
independently of the Whittaker formula.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

variable (v)

@[expose] public def mass (m : Exponents) : ℝ :=
  ∏ i, (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (m i))

public lemma mass_nonneg (m : Exponents) : 0 ≤ mass v m := by
  unfold mass
  exact prod_nonneg fun _ _ => zpow_nonneg (Nat.cast_nonneg _) _

public lemma flag_volume (m : Exponents) :
    flagHaar v (flagBox v m) = ENNReal.ofReal (mass v m) := by
  let : SigmaFinite (leftUnipotentQuotientMeasure 3 v) := orbit_sigma v
  rw [flagHaar,flagBox,Measure.pi_pi,mass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => zpow_nonneg (Nat.cast_nonneg _) _)]
  exact prod_congr rfl fun i _ => orbit_volume v (m i)

end TruthMines.Results.TripleProductBasic
