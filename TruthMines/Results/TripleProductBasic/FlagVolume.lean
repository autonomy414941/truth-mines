/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagOrbit
public import TruthMines.Results.TripleProductBasic.Torus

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

private lemma orbit_volume (m : B → ℤ) :
    leftUnipotentQuotientMeasure 3 v (iwasawaQuotientOrbit v m) =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) := by
  let a := iwasawaDiagonal v m
  have hP : Measurable (fun k : FinitePlaceGL 3 v => leftUnipotentProjection v (a * k)) :=
    (measurable_inverseCoset (Gn.N 3 (LocalField v))).comp (measurable_const_mul a)
  have he := congrArg (fun μ : Measure (LeftUnipotentQuotient 3 v) => μ Set.univ)
    (leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul v a)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,Measure.map_apply hP MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,finitePlaceSphericalHaar_unitMass,
    smul_eq_mul,mul_one,finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow] at he
  exact he

private lemma orbit_sigma : SigmaFinite (leftUnipotentQuotientMeasure 3 v) := by
  apply Measure.sigmaFinite_of_countable
    (Set.countable_range (iwasawaQuotientOrbit (n := 3) v))
  · rintro _ ⟨m,rfl⟩
    rw [orbit_volume]
    exact ENNReal.ofReal_lt_top
  · rw [Set.sUnion_range]
    exact (iwasawaQuotientOrbit_partition v).2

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
