module

public import TruthMines.Results.UnitDistanceDensity3D.TrigTaylorSoundness
public import TruthMines.Results.UnitDistanceDensity3D.CertificateData
public import TruthMines.Results.UnitDistanceDensity3D.CertificateOriginToLowResonance
public import TruthMines.Results.UnitDistanceDensity3D.CertificateLowResonanceInner
public import TruthMines.Results.UnitDistanceDensity3D.CertificateLowResonanceOuter
public import TruthMines.Results.UnitDistanceDensity3D.CertificateLowerSubMidBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateUpperSubMidBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateLowerMidOnsetBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateLowerMidCoreBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateCentralMidLowerBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateCentralMidUpperBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateUpperMidCoreBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateUpperMidCrestBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateSubHighOnsetBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateSubHighCoreBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateHighLowerBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateHighCentralBand
public import TruthMines.Results.UnitDistanceDensity3D.CertificateHighAsymptoticBand

/-!
# Certified Upper Bounds on the Density of Unit-Distance-Avoiding Sets in `ℝ³`

Assembles the complete, unconditionally verified proof of the three-dimensional unit-distance
density bounds:

* `unitDistanceSupremeDensity ≤ 185537 / 1250000` (`= 0.1484296`),
* `unitDistanceSupremeDensity < 14843 / 100000` (`= 0.148430`),
* `upperCubeDensity A ≤ 185537 / 1250000` (and `< 14843 / 100000`) for every Lebesgue-measurable
  unit-distance-avoiding set `A ⊆ ℝ³`.

The proof combines:
1. Borel-subset-of-equal-measure and inner-regularity reduction for arbitrary Lebesgue-measurable
   (`NullMeasurableSet · volume`) sets, periodic torus embedding on `UnitAddTorus (Fin 3) = (ℝ / ℤ)³`
   at period `L + 2`, exact quaternion `B⁴ \ {0}` rotational autocorrelation averaging
   (`∫ q in quatBall, cos ⟨ξ, quatRotMap q v⟩ = Real.sinc (‖ξ‖ * ‖v‖) * (volume quatBall).toReal`),
   multivariate torus Parseval identity, and Davies's radial-derivative Fourier constraint
   (`δ² + ∑'_{n ≠ 0} ‖f̂(n)‖² cos ‖ξ(n)‖ = 0`) in `TruthMines.Core.Geometry.EuclideanPeriodization`,
   `RotationalAverage.lean`, and `SpectralDual.lean`.
2. Soundness of the fixed-point degree-9 Taylor + dyadic Ruffini-Horner verifier against
   `Mathlib.Analysis.Real.Pi.Bounds` in `GlobalCertSoundness.lean`, `TrigHornerSoundness.lean`,
   and `TrigTaylorSoundness.lean`.
3. Kernel verification (`decide +kernel`, zero `native_decide`) of the 96-cut, 702-radius,
   26-tier rational dual certificate in `CertificateData.lean` (with cosine multiplier `b = 0`)
   and the 16 contiguous frequency-band macro-block chains covering `[1/4, 10432]`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

open MeasureTheory

/-- Concatenation of all 16 contiguous macro-block frequency bands covering `[16/64, 667648/64] =
[1/4, 10432]`. -/
def certAllBlocks : List MacroBlock :=
  originToLowResonanceBlocks ++
  lowResonanceInnerBlocks ++
  lowResonanceOuterBlocks ++
  lowerSubMidBandBlocks ++
  upperSubMidBandBlocks ++
  lowerMidOnsetBandBlocks ++
  lowerMidCoreBandBlocks ++
  centralMidLowerBandBlocks ++
  centralMidUpperBandBlocks ++
  upperMidCoreBandBlocks ++
  upperMidCrestBandBlocks ++
  subHighOnsetBandBlocks ++
  subHighCoreBandBlocks ++
  highLowerBandBlocks ++
  highCentralBandBlocks ++
  highAsymptoticBandBlocks

/-- Contiguous macro-block chain certificate across the entire finite verification domain
`[16 / 64, T_TAIL_NUM / 64] = [1/4, 10432]`. -/
theorem certBlockChain_valid :
    checkBlockChain certHeader certRadii certTiers 16 T_TAIL_NUM certAllBlocks = true :=
  checkBlockChain_append
    (checkBlockChain_append
      (checkBlockChain_append
        (checkBlockChain_append
          (checkBlockChain_append
            (checkBlockChain_append
              (checkBlockChain_append
                (checkBlockChain_append
                  (checkBlockChain_append
                    (checkBlockChain_append
                      (checkBlockChain_append
                        (checkBlockChain_append
                          (checkBlockChain_append
                            (checkBlockChain_append
                              (checkBlockChain_append
                                originToLowResonanceChain_valid
                                lowResonanceInnerChain_valid)
                              lowResonanceOuterChain_valid)
                            lowerSubMidBandChain_valid)
                          upperSubMidBandChain_valid)
                        lowerMidOnsetBandChain_valid)
                      lowerMidCoreBandChain_valid)
                    centralMidLowerBandChain_valid)
                  centralMidUpperBandChain_valid)
                upperMidCoreBandChain_valid)
              upperMidCrestBandChain_valid)
            subHighOnsetBandChain_valid)
          subHighCoreBandChain_valid)
        highLowerBandChain_valid)
      highCentralBandChain_valid)
    highAsymptoticBandChain_valid

/-- Exact rational evaluation of the certified dual objective constant
`hdrB certHeader = 185537 / 1250000` (`= 0.1484296`). -/
theorem certHeader_hdrB : hdrB certHeader = (185537 : ℝ) / 1250000 := by
  unfold hdrB certHeader W_DEN
  norm_num

/-- Existence of a certified radial-derivative dual profile on `[0, ∞)` with objective constant
`B = 185537 / 1250000`. -/
theorem exists_certified_dualProfile :
    ∃ validCuts : List ValidRealCut,
      1 ≤ dualProfile (185537 / 1250000) (hdrA certHeader) (hdrCos certHeader) validCuts 0 ∧
      (∀ t : ℝ, 0 < t →
        0 ≤ dualProfile (185537 / 1250000) (hdrA certHeader) (hdrCos certHeader) validCuts t) := by
  have h := dualProfile_valid_of_global_and_chain certGlobalData_valid certBlockChain_valid
  rwa [certHeader_hdrB] at h

/-- **Measurable Set Upper Density Bound (`185537 / 1250000 = 0.1484296`)**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding subset `A ⊆ ℝ³`
has centered-cube upper density at most `185537 / 1250000`. -/
theorem upperCubeDensity_le_185537_div_1250000 {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 185537 / 1250000 := by
  rcases exists_certified_dualProfile with ⟨validCuts, h_zero, h_pos⟩
  exact upperCubeDensity_le_of_dualProfile (by norm_num)
    (hdrA certHeader) (hdrCos certHeader) validCuts h_zero h_pos hA_meas hA_avoid

/-- **Strict `14843 / 100000 = 0.148430` Upper Density Bound for Measurable Sets**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding subset `A ⊆ ℝ³`
satisfies `upperCubeDensity A < 14843 / 100000`. -/
theorem upperCubeDensity_lt_14843_div_100000 {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A < 14843 / 100000 :=
  (upperCubeDensity_le_185537_div_1250000 hA_meas hA_avoid).trans_lt (by norm_num)

/-- **Measurable Set Upper Density Bound (`14843 / 100000 = 0.148430`)**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding subset `A ⊆ ℝ³`
has centered-cube upper density at most `14843 / 100000`. -/
theorem upperCubeDensity_le_14843_div_100000 {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 14843 / 100000 :=
  (upperCubeDensity_lt_14843_div_100000 hA_meas hA_avoid).le

/-- **Supreme 3D Unit-Distance-Avoiding Density Bound (`m₁(ℝ³) ≤ 185537 / 1250000 = 0.1484296`)**:
The supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ³` is at most `185537 / 1250000`. -/
theorem unitDistanceSupremeDensity_le_185537_div_1250000 :
    unitDistanceSupremeDensity ≤ 185537 / 1250000 := by
  rcases exists_certified_dualProfile with ⟨validCuts, h_zero, h_pos⟩
  exact unitDistanceSupremeDensity_le_of_dualProfile (by norm_num)
    (hdrA certHeader) (hdrCos certHeader) validCuts h_zero h_pos

/-- **Strict `m₁(ℝ³) < 14843 / 100000 = 0.148430` Supreme Density Bound**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ³`
is strictly below `14843 / 100000`. -/
theorem unitDistanceSupremeDensity_lt_14843_div_100000 :
    unitDistanceSupremeDensity < 14843 / 100000 :=
  unitDistanceSupremeDensity_le_185537_div_1250000.trans_lt (by norm_num)

/-- **Supreme 3D Unit-Distance-Avoiding Density Bound (`m₁(ℝ³) ≤ 14843 / 100000 = 0.148430`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ³`
is at most `14843 / 100000`. -/
theorem unitDistanceSupremeDensity_le_14843_div_100000 :
    unitDistanceSupremeDensity ≤ 14843 / 100000 :=
  unitDistanceSupremeDensity_lt_14843_div_100000.le

/-- Strict improvement over Crocker's November 2026 rational bound
`74226299721 / 500000000000 = 0.148452599442`. -/
theorem unitDistanceSupremeDensity_lt_crocker_bound :
    unitDistanceSupremeDensity < 74226299721 / 500000000000 :=
  unitDistanceSupremeDensity_le_185537_div_1250000.trans_lt (by norm_num)

end TruthMines.Results.UnitDistanceDensity3D
