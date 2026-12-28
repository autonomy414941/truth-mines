/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral

/-!
# Finite volumes of individual Iwasawa orbits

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

public lemma orbit_volume {n : ℕ} (m : Fin n → ℤ) :
    leftUnipotentQuotientMeasure n v (iwasawaQuotientOrbit v m) =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) := by
  let a := iwasawaDiagonal v m
  have hP : Measurable (fun k : FinitePlaceGL n v => leftUnipotentProjection v (a * k)) :=
    (measurable_inverseCoset (Gn.N n ((Place.fin v).Completion))).comp (measurable_const_mul a)
  have he := congrArg (fun μ : Measure (LeftUnipotentQuotient n v) => μ Set.univ)
    (leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul v a)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,Measure.map_apply hP MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,finitePlaceSphericalHaar_unitMass,
    smul_eq_mul,mul_one,finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow] at he
  exact he

public lemma orbit_sigma {n : ℕ} : SigmaFinite (leftUnipotentQuotientMeasure n v) := by
  apply Measure.sigmaFinite_of_countable
    (Set.countable_range (iwasawaQuotientOrbit (n := n) v))
  · rintro _ ⟨m,rfl⟩
    rw [orbit_volume]
    exact ENNReal.ofReal_lt_top
  · rw [Set.sUnion_range]
    exact (iwasawaQuotientOrbit_partition v).2

end TruthMines.Results.TripleProductBasic
