import TruthMines.UnitDistanceDensity4D.IntervalSoundness
import TruthMines.UnitDistanceDensity4D.CertificateData
import TruthMines.UnitDistanceDensity4D.CertificateOriginResonanceBand
import TruthMines.UnitDistanceDensity4D.CertificateSubcriticalShellBand
import TruthMines.UnitDistanceDensity4D.CertificateHarmonicInterferenceBand
import TruthMines.UnitDistanceDensity4D.CertificateIntermediateOscillationBand
import TruthMines.UnitDistanceDensity4D.CertificateDampedOscillationBand
import TruthMines.UnitDistanceDensity4D.CertificatePreAsymptoticBand
import TruthMines.UnitDistanceDensity4D.CertificateAsymptoticTransitionBand
import TruthMines.UnitDistanceDensity4D.CertificateFarAsymptoticBand

/-!
# Certified Upper Bounds on the Density of Unit-Distance-Avoiding Sets in `ℝ⁴`

Assembles the complete, unconditionally verified proof of the four-dimensional unit-distance
density bounds and the twelve-color measurable chromatic lower bound:

* `unitDistanceSupremeDensity ≤ 447209 / 5000000` (`= 0.0894418`),
* `unitDistanceSupremeDensity < 44721 / 500000` (`= 0.0894420`),
* `unitDistanceSupremeDensity < 8964961832167 / 100000000000000` (`< 1 / 11`),
* `upperCubeDensity A ≤ 447209 / 5000000` (and `< 44721 / 500000`) for every Lebesgue-measurable
  unit-distance-avoiding set `A ⊆ ℝ⁴`,
* `12 ≤ k` (`measurable_unitDistanceAvoiding_cover_12_le`) for every finite cover of `ℝ⁴` by
  `k` Lebesgue-measurable unit-distance-avoiding sets (`χ_m(ℝ⁴) ≥ 12`).

The proof combines:
1. Inner-regularity reduction, periodic torus embedding on `(ℝ / (L + 2)ℤ)⁴`, four-dimensional
   rotational autocorrelation averaging (`∫_{S³} e^{i ⟨ξ, r u⟩} dσ(u) = Ω₄(r ‖ξ‖) = 2 J₁(r ‖ξ‖) / (r ‖ξ‖)`),
   Parseval's identity, and the Davies radial-derivative Fourier constraint (`∫ 2 J₂(‖ξ‖) dμ = 0`)
   in `Defs.lean`, `Periodization.lean`, `BesselKernels.lean`, `RotationalAverage.lean`, and
   `SpectralDual.lean`.
2. Pure-kernel verification of the independence number `α = 26` of the 120-vertex regular 600-cell
   unit-distance shell (`r² = 1/3`) in `SixHundredCellCert.lean` and `SixHundredCell.lean`.
3. Pure-Mathlib alternating Bessel power-series remainders (`M = 30`), Pohlke `[4, ∞)` decay
   envelopes, and Hankel `M = 3` WKB envelopes on `[16, ∞)` in `BesselEnvelopes.lean`.
4. Soundness of the fixed-point Bessel-Hankel + Rolle second-derivative dyadic interval verifier
   against `Mathlib.Analysis.Real.Pi.Bounds` in `GlobalCertSoundness.lean` and
   `IntervalSoundness.lean`.
5. Kernel verification (`decide +kernel`, zero `native_decide`) of the 21-cut + 600-cell shell,
   129-radius rational dual certificate in `CertificateData.lean` and the 8 contiguous
   frequency-band dyadic interval modules covering `[0, 4096]` (`4,364` dyadic intervals total),
   together with certified Pohlke asymptotic tail positivity on `[4096, ∞)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

open MeasureTheory Set

private lemma glue_icc {f : ℝ → ℝ} {a b c : Nat}
    (h1 : ∀ t ∈ Set.Icc ((a : ℝ) / 256) ((b : ℝ) / 256), 0 ≤ f t)
    (h2 : ∀ t ∈ Set.Icc ((b : ℝ) / 256) ((c : ℝ) / 256), 0 ≤ f t) :
    ∀ t ∈ Set.Icc ((a : ℝ) / 256) ((c : ℝ) / 256), 0 ≤ f t := by
  intro t ht
  by_cases htb : t ≤ (b : ℝ) / 256
  · exact h1 t ⟨ht.1, htb⟩
  · exact h2 t ⟨le_of_not_ge htb, ht.2⟩

/-- Nonnegativity of `radialProfileScaled certHeader4 certRadii4` across the entire finite
verification domain `[0 / 256, 1048576 / 256] = [0, 4096]`, assembled from the 8 contiguous
frequency-band dyadic interval certificates. -/
theorem certRadialProfileScaled_nonneg_on_finite_domain
    (hrads : ∀ r ∈ certRadii4, RadiusSound4 r)
    (htiers : ∀ ts ∈ certTiers4, checkTierSpec4 certRadii4.length certRadii4 ts = true) :
    ∀ t ∈ Set.Icc ((0 : ℝ) / 256) ((1048576 : ℝ) / 256),
      0 ≤ radialProfileScaled certHeader4 certRadii4 t := by
  have b1 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers originResonanceSteps1_valid)
      (checkDyadicChain_sound hrads htiers originResonanceSteps2_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps3_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps4_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps5_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps6_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps7_valid))
      (checkDyadicChain_sound hrads htiers originResonanceSteps8_valid)
  have b2 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps1_valid)
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps2_valid))
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps3_valid))
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps4_valid))
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps5_valid))
      (checkDyadicChain_sound hrads htiers subcriticalShellSteps6_valid)
  have b3 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps1_valid)
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps2_valid))
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps3_valid))
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps4_valid))
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps5_valid))
      (checkDyadicChain_sound hrads htiers harmonicInterferenceSteps6_valid)
  have b4 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps1_valid)
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps2_valid))
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps3_valid))
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps4_valid))
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps5_valid))
      (checkDyadicChain_sound hrads htiers intermediateOscillationSteps6_valid)
  have b5 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps1_valid)
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps2_valid))
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps3_valid))
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps4_valid))
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps5_valid))
      (checkDyadicChain_sound hrads htiers dampedOscillationSteps6_valid)
  have b6 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps1_valid)
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps2_valid))
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps3_valid))
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps4_valid))
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps5_valid))
      (checkDyadicChain_sound hrads htiers preAsymptoticSteps6_valid)
  have b7 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps1_valid)
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps2_valid))
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps3_valid))
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps4_valid))
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps5_valid))
      (checkDyadicChain_sound hrads htiers asymptoticTransitionSteps6_valid)
  have b8 :=
    glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps1_valid)
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps2_valid))
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps3_valid))
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps4_valid))
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps5_valid))
      (checkDyadicChain_sound hrads htiers farAsymptoticSteps6_valid)
  simpa using glue_icc (glue_icc (glue_icc (glue_icc (glue_icc (glue_icc (glue_icc
    b1 b2) b3) b4) b5) b6) b7) b8

/-- Exact rational evaluation of the certified dual objective constant
`hdrB4 certHeader4 = 447209 / 5000000` (`= 0.0894418`). -/
theorem certHeader4_hdrB : hdrB4 certHeader4 = (447209 : ℝ) / 5000000 := by
  unfold hdrB4 certHeader4 W_DEN
  norm_num

/-- Existence of a certified 4D radial-derivative dual profile on `[0, ∞)` with objective constant
`B = 447209 / 5000000`. -/
theorem exists_certified_dualProfile :
    ∃ validCuts : List ValidAvoidingCut,
      1 ≤ dualProfile (447209 / 5000000) (hdrA4 certHeader4) (hdrD4 certHeader4) validCuts 0 ∧
      (∀ t : ℝ, 0 < t →
        0 ≤ dualProfile (447209 / 5000000) (hdrA4 certHeader4) (hdrD4 certHeader4) validCuts t) := by
  rcases checkGlobalData4_master certGlobalData4_valid with
    ⟨validCuts, _, hrads, htiers, hprof, h_zero, h_tail⟩
  rw [certHeader4_hdrB] at hprof h_zero h_tail
  refine ⟨validCuts, h_zero, fun t ht => ?_⟩
  by_cases ht_fin : t ≤ 4096
  · have hmem : t ∈ Set.Icc ((0 : ℝ) / 256) ((1048576 : ℝ) / 256) := by
      refine ⟨by linarith, ?_⟩
      have : ((1048576 : ℝ) / 256) = 4096 := by norm_num
      linarith
    have hrad := certRadialProfileScaled_nonneg_on_finite_domain hrads htiers t hmem
    have hpt := hprof t
    have hsw : (0 : ℝ) < (SCALE_W : ℝ) := by unfold SCALE_W; positivity
    nlinarith
  · have ht_ge : (T_TAIL : ℝ) ≤ t := by
      have : (T_TAIL : ℝ) = 4096 := by unfold T_TAIL; norm_num
      linarith
    exact h_tail t ht_ge

/-- Finite-box volume bound `(volume (A ∩ centeredCube L)).toReal ≤ (447209 / 5000000) * (L + 2)⁴`
for every `L > 0` and every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ⁴`. -/
theorem volume_inter_centeredCube_le_447209_div_5000000
    {A : Set Space4} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A)
    {L : ℝ} (hL : 0 < L) :
    (volume (A ∩ centeredCube L)).toReal ≤ (447209 / 5000000) * (L + 2) ^ 4 := by
  rcases exists_certified_dualProfile with ⟨validCuts, h_zero, h_pos⟩
  refine volume_inter_centeredCube_le_of_compact_volume_bound ?_ hA_meas hA_avoid hL
  intro L hL K hK_comp hK_cube hK_avoid
  exact compact_volume_le_of_dualProfile (by norm_num) (hdrA4 certHeader4) (hdrD4 certHeader4)
    validCuts h_zero h_pos hL hK_comp hK_cube hK_avoid

/-- **Measurable Set Upper Density Bound in `ℝ⁴` (`447209 / 5000000 = 0.0894418`)**:
Every Lebesgue-measurable unit-distance-avoiding subset `A ⊆ ℝ⁴` has centered-cube upper density
at most `447209 / 5000000`. -/
theorem upperCubeDensity_le_447209_div_5000000 {A : Set Space4}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 447209 / 5000000 := by
  rcases exists_certified_dualProfile with ⟨validCuts, h_zero, h_pos⟩
  exact upperCubeDensity_le_of_dualProfile (by norm_num)
    (hdrA4 certHeader4) (hdrD4 certHeader4) validCuts h_zero h_pos hA_meas hA_avoid

/-- **Strict `44721 / 500000 = 0.089442` Upper Density Bound for Measurable Sets in `ℝ⁴`**:
Every Lebesgue-measurable unit-distance-avoiding subset `A ⊆ ℝ⁴` satisfies
`upperCubeDensity A < 44721 / 500000`. -/
theorem upperCubeDensity_lt_44721_div_500000 {A : Set Space4}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A < 44721 / 500000 :=
  (upperCubeDensity_le_447209_div_5000000 hA_meas hA_avoid).trans_lt (by norm_num)

/-- **Measurable Set Upper Density Bound (`44721 / 500000 = 0.089442`)**:
Every Lebesgue-measurable unit-distance-avoiding subset `A ⊆ ℝ⁴` has centered-cube upper density
at most `44721 / 500000`. -/
theorem upperCubeDensity_le_44721_div_500000 {A : Set Space4}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ 44721 / 500000 :=
  (upperCubeDensity_lt_44721_div_500000 hA_meas hA_avoid).le

/-- **Supreme 4D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁴) ≤ 447209 / 5000000 = 0.0894418`)**:
The supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁴` is at most `447209 / 5000000`. -/
theorem unitDistanceSupremeDensity_le_447209_div_5000000 :
    unitDistanceSupremeDensity ≤ 447209 / 5000000 := by
  rcases exists_certified_dualProfile with ⟨validCuts, h_zero, h_pos⟩
  exact unitDistanceSupremeDensity_le_of_dualProfile (by norm_num)
    (hdrA4 certHeader4) (hdrD4 certHeader4) validCuts h_zero h_pos

/-- **Strict `m₁(ℝ⁴) < 44721 / 500000 = 0.089442` Supreme Density Bound**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁴`
is strictly below `44721 / 500000`. -/
theorem unitDistanceSupremeDensity_lt_44721_div_500000 :
    unitDistanceSupremeDensity < 44721 / 500000 :=
  unitDistanceSupremeDensity_le_447209_div_5000000.trans_lt (by norm_num)

/-- **Supreme 4D Unit-Distance-Avoiding Density Bound (`m₁(ℝ⁴) ≤ 44721 / 500000 = 0.089442`)**:
The supreme centered-cube upper density of Lebesgue-measurable unit-distance-avoiding sets in `ℝ⁴`
is at most `44721 / 500000`. -/
theorem unitDistanceSupremeDensity_le_44721_div_500000 :
    unitDistanceSupremeDensity ≤ 44721 / 500000 :=
  unitDistanceSupremeDensity_lt_44721_div_500000.le

/-- Strict improvement over Crocker's November 2026 rational bound
`8964961832167 / 100000000000000 = 0.08964961832167`. -/
theorem unitDistanceSupremeDensity_lt_crocker_bound :
    unitDistanceSupremeDensity < 8964961832167 / 100000000000000 :=
  unitDistanceSupremeDensity_le_447209_div_5000000.trans_lt (by norm_num)

/-- Strict eleven-coloring density threshold `m₁(ℝ⁴) < 1 / 11`. -/
theorem unitDistanceSupremeDensity_lt_one_div_11 :
    unitDistanceSupremeDensity < 1 / 11 :=
  unitDistanceSupremeDensity_le_447209_div_5000000.trans_lt (by norm_num)

/-- **Twelve-Color Measurable Chromatic Number Lower Bound (`χ_m(ℝ⁴) ≥ 12`)**:
Every finite cover `⋃ i : Fin k, C i = ℝ⁴` of four-dimensional Euclidean space by
Lebesgue-measurable unit-distance-avoiding sets requires at least `12` sets (`12 ≤ k`). -/
theorem measurable_unitDistanceAvoiding_cover_12_le {k : Nat} (C : Fin k → Set Space4)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    12 ≤ k := by
  let L : ℝ := 1000
  have hL_pos : 0 < L := by dsimp [L]; norm_num
  have hcube_eq : centeredCube L = ⋃ i ∈ (Finset.univ : Finset (Fin k)), C i ∩ centeredCube L := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, ← Set.iUnion_inter, hC_cover, Set.univ_inter]
  have hfin : ∀ i : Fin k, volume (C i ∩ centeredCube L) ≠ ⊤ := fun i =>
    ((measure_mono inter_subset_right).trans_lt (volume_centeredCube_lt_top L)).ne
  have hsum_ne_top : (∑ i : Fin k, volume (C i ∩ centeredCube L)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i _ => (hfin i).lt_top).ne
  have hvol_le : volume (centeredCube L) ≤ ∑ i : Fin k, volume (C i ∩ centeredCube L) := by
    conv_lhs => rw [hcube_eq]
    exact measure_biUnion_finset_le Finset.univ (fun i => C i ∩ centeredCube L)
  have htoReal : (volume (centeredCube L)).toReal ≤
      (∑ i : Fin k, volume (C i ∩ centeredCube L)).toReal :=
    ENNReal.toReal_mono hsum_ne_top hvol_le
  rw [volume_centeredCube hL_pos.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun i _ => hfin i)] at htoReal
  have hsum_ub : (∑ i : Fin k, (volume (C i ∩ centeredCube L)).toReal) ≤
      (k : ℝ) * ((447209 / 5000000) * (L + 2) ^ 4) := by
    calc (∑ i : Fin k, (volume (C i ∩ centeredCube L)).toReal)
      _ ≤ ∑ _i : Fin k, ((447209 : ℝ) / 5000000 * (L + 2) ^ 4) :=
          Finset.sum_le_sum fun i _ =>
            volume_inter_centeredCube_le_447209_div_5000000 (hC_meas i) (hC_avoid i) hL_pos
      _ = (k : ℝ) * ((447209 / 5000000) * (L + 2) ^ 4) := by
          simp [Finset.sum_const]
  by_contra hlt
  have hk11 : (k : ℝ) ≤ 11 := by exact_mod_cast (by omega : k ≤ 11)
  have h11 : (k : ℝ) * ((447209 / 5000000) * (L + 2) ^ 4) ≤
      11 * ((447209 / 5000000) * (L + 2) ^ 4) :=
    mul_le_mul_of_nonneg_right hk11 (by dsimp [L]; positivity)
  have hcomb : L ^ 4 ≤ 11 * ((447209 / 5000000) * (L + 2) ^ 4) :=
    htoReal.trans (hsum_ub.trans h11)
  dsimp [L] at hcomb
  norm_num at hcomb

end TruthMines.UnitDistanceDensity4D
