/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction
public import TruthMines.Results.YangMills4DMassGap.Statement

/-!
# Witnesses, Non-Vacuous Half-Torus Mass-Gap Bridge & Exclusions for `YangMills4DMassGap`

Machine-checked sanity and bridge theorems (`0 sorry`) accompanying
`TruthMines.Results.YangMills4DMassGap.Statement`:
* `wilsonActionG_sun_eq`, `wilsonMeasureG_sun_eq`, `siteReflectConfigG_sun_eq`,
  `periodicLift_siteReflectConfig`, `oneLoopSlopeSUN_two_eq`, `latticeSchwinger_apply`:
  definitional agreement with `Core` on `SUN N`, intertwining of `siteReflectConfig` with
  `reflection` under `periodicLift`, exact `SU(2)` 1-loop slope `11 / (3 π²)`, and public integral
  evaluation of `latticeSchwinger`.
* `isTimeReflectionClosed_of_singleShift`, `plaquettePlaneRaw_reflection`,
  `isTimeReflectionClosed_curvatureWitnessObs`, and `not_isTimeReflectionClosed_oppositeParityMix`:
  positive satisfiability witnesses of `IsTimeReflectionClosed` across all 6 spacetime curvature
  planes and the 6-plaquette scalar `plaquetteScalarRaw` channel, alongside constructive exclusion
  of unclosed `0^{++} + Z_k · 0^{-+}` opposite-parity mixtures (`Theorem W8-125(a,b)`).
* `wilson4D_continuum_os_mass_gap` & `wilson4D_continuum_os_mass_gap_of_wrapAround`: bridges uniform
  half-torus (`2 * n ≤ L_k(0)`) or periodic wrap-around exponential decay of `latticePolyConnected`
  under `periodicWilsonLaw` across any dense test-polynomial family (e.g. non-coincident positive-time
  polynomials) to `HasOSTimeMassGap`, together with `periodicWrapAround_pos_and_halfTorus_decay`
  (positive `L₀`-periodic satisfiability witness) and `periodic_eq_zero_of_all_nat_exp_decay`
  (documenting why unrestricted all-`n` decay on a fixed periodic torus would force zero).
* `isCompactSimpleGaugeGroup_sun2` & `witness_claim_sun2_of_su2`: positive satisfiability witness
  for `IsCompactSimpleGaugeGroup (SUN 2)` and `SUN 2` realization of `Claim.yangMills4DMassGap`.
* `not_isCompactSimpleGaugeGroup_of_comm`, `not_isCompactSimpleGaugeGroup_prod`, and
  `elementaryGaussianWick_not_NotWickGaussianOffDiagonal`: exclusions of Abelian gauge groups,
  direct-product gauge groups, and elementary / generalized-free Gaussian Wick fields.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory TruthMines.QuaternionRotation
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology NNReal ENNReal SchwartzMap

theorem wilsonActionG_sun_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (U : GaugeConfig N L) :
    wilsonActionG (CompactGraph.sunUnitaryInclusion N) β U = wilsonAction β U := rfl

theorem wilsonMeasureG_sun_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonMeasureG (CompactGraph.sunUnitaryInclusion N) L β = wilsonMeasure N L β := rfl

theorem oneLoopSlopeSUN_two_eq : oneLoopSlopeSUN 2 = 11 / (3 * Real.pi ^ 2) := by
  unfold oneLoopSlopeSUN; ring

theorem oneLoopSlopeSUN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < oneLoopSlopeSUN N := by
  unfold oneLoopSlopeSUN
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hN)
  positivity

theorem yangMills4DMassGapSU2_of_all_SUN (h : ∀ (N : ℕ) (hN : 2 ≤ N), YangMills4DMassGapSUN N hN) :
    Claim.yangMills4DMassGapSU2 := h 2 le_rfl

theorem witness_claim_sun2_of_su2 (h : Claim.yangMills4DMassGapSU2) :
    ∃ (d : ℕ) (hd : 2 ≤ d) (ρ : SUN 2 →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ),
      Function.Injective ρ ∧ HasYangMills4DMassGapWithRep (SUN 2) d hd ρ hρ :=
  ⟨2, le_rfl, CompactGraph.sunUnitaryInclusion 2, CompactGraph.continuous_sunUnitaryInclusion 2,
    CompactGraph.injective_sunUnitaryInclusion 2, ⟨oneLoopSlopeSUN 2, h⟩⟩

theorem latticeSchwinger_apply {G Label : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ} (w : Fin n → Label) (f : Schwinger.Test n) :
    latticeSchwinger μ O a n w f = ∫ x, f x * latticeCorrelation μ O a w x := by
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  let _ := Schwinger.testVolumeHasTemperateGrowth n
  rw [latticeSchwinger, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(latticeCorrelation_memLp μ O a w).coeFn_toLp] with x hx
  simp [hx, smul_eq_mul]

/-! ## 1. Non-Vacuous Half-Torus `periodicWilsonLaw` Exponential Clustering → `HasOSTimeMassGap` -/

noncomputable def latticePolyConnected {G Label : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) (p : Schwinger.TestPolynomial Label) (n : ℕ) : ℂ :=
  let S := latticeSchwinger μ O a; let vac := Finsupp.single (Schwinger.vacuumWord Label) (1 : ℂ)
  Schwinger.schwingerPair S p (Schwinger.advancePolynomial (Real.toNNReal (a * (n : ℝ))) p) -
    star (Schwinger.schwingerPair S vac p) * Schwinger.schwingerPair S vac p

theorem wilson4D_continuum_os_mass_gap {G Label J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (O : ℕ → Label → C(LinkField G, ℂ)) {F : Schwinger.Family Label}
    (hOSTime : Schwinger.ScalarOSTimeData F)
    (q : J → Schwinger.TestPolynomial Label)
    (hq : DenseRange (fun j => FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) (q j)))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hconv : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ (j : J) (t : ℝ≥0), Tendsto (fun k =>
        latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) ⌊(t : ℝ) / a k⌋₊)
        atTop (𝓝 (PhysicalScaleLimit.connected (Schwinger.intrinsicT hOSTime) (Schwinger.intrinsicVacuum hOSTime)
          (FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) (q j)) t)))
    (hdecay : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ j : J, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ n : ℕ, 2 * n ≤ L k 0 →
        ‖latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) n‖ ≤
          C * Real.exp (-Δ * (a k * (n : ℝ)))) :
    HasOSTimeMassGap hOSTime Δ ∧
      (∀ t : ℝ≥0, 0 < t → ‖vacuumRestriction (Schwinger.intrinsicT hOSTime t) (Schwinger.intrinsicVacuum hOSTime)‖ < 1) := by
  let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
  obtain ⟨h₀, hAdd, hPos, _, hΩunit, hΩ⟩ := Schwinger.intrinsic_time_semigroup_quantization hOSTime
  have hGap : HasOSTimeMassGap hOSTime Δ := fun u => by
    apply (vacuum_spectrum_iff_connected_decay (Schwinger.intrinsicT hOSTime u) (hPos u).1
      (Schwinger.intrinsicVacuum hOSTime) (hΩ u) hΩunit
      (fun j => FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) (q j))
      hq (Real.exp_pos _)).mpr
    intro j
    obtain ⟨C, hC⟩ := hdecay j
    refine ⟨C, fun m => ?_⟩
    let s : ℝ≥0 := m • u
    have hhalf : ∀ᶠ k in atTop, 2 * ⌊(s : ℝ) / a k⌋₊ ≤ L k 0 := by
      filter_upwards [(tendsto_atTop.mp (hTr.phys_vol 0)) (2 * (s : ℝ))] with k hk
      have hle := (PhysicalScaleLimit.latticeElapsed_interval (hTr.mesh_pos k) s.property).1
      unfold PhysicalScaleLimit.latticeElapsed at hle
      have hmul : a k * ((2 * ⌊(s : ℝ) / a k⌋₊ : ℕ) : ℝ) ≤ a k * (L k 0 : ℝ) :=
        calc a k * ((2 * ⌊(s : ℝ) / a k⌋₊ : ℕ) : ℝ)
            = 2 * (a k * (⌊(s : ℝ) / a k⌋₊ : ℝ)) := by push_cast; ring
          _ ≤ 2 * (s : ℝ) := mul_le_mul_of_nonneg_left hle zero_le_two
          _ ≤ a k * (L k 0 : ℝ) := hk
      exact Nat.cast_le.mp (le_of_mul_le_mul_left hmul (hTr.mesh_pos k))
    have hbd : ∀ᶠ k in atTop,
        ‖latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) ⌊(s : ℝ) / a k⌋₊‖ ≤
          C * Real.exp (-Δ * PhysicalScaleLimit.latticeElapsed (a k) (s : ℝ)) :=
      (hC.and hhalf).mono fun k ⟨hkC, hkH⟩ => hkC _ hkH
    have hlim := PhysicalScaleLimit.uniform_decay_passes hTr.mesh_pos s.property hTr.mesh_zero (hconv j s) hbd
    rw [PhysicalScaleLimit.connected, PhysicalScaleLimit.time_semigroup_nsmul _ h₀ hAdd u m] at hlim
    have hexp : -Δ * (s : ℝ) = (m : ℝ) * (-Δ * (u : ℝ)) := by
      dsimp [s]; simp [nsmul_eq_mul, mul_left_comm]
    calc
      _ ≤ C * Real.exp (-Δ * (s : ℝ)) := hlim
      _ = _ := by rw [hexp, Real.exp_nat_mul]
  exact ⟨hGap, fun t ht => ((real_spectrum_subset_iff_norm_le _ ((hPos t).1.orthogonalProjectionOnto_comp _)
    (Real.exp_pos _).le).mp (hGap t)).trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hΔ) ht))⟩

theorem wilson4D_continuum_os_mass_gap_of_wrapAround {G Label J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (O : ℕ → Label → C(LinkField G, ℂ)) {F : Schwinger.Family Label}
    (hOSTime : Schwinger.ScalarOSTimeData F)
    (q : J → Schwinger.TestPolynomial Label)
    (hq : DenseRange (fun j => FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) (q j)))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hconv : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ (j : J) (t : ℝ≥0), Tendsto (fun k =>
        latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) ⌊(t : ℝ) / a k⌋₊)
        atTop (𝓝 (PhysicalScaleLimit.connected (Schwinger.intrinsicT hOSTime) (Schwinger.intrinsicVacuum hOSTime)
          (FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) (q j)) t)))
    (hwrap : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ j : J, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ n : ℕ, n ≤ L k 0 →
        ‖latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) n‖ ≤
          C * (Real.exp (-Δ * (a k * (n : ℝ))) + Real.exp (-Δ * (a k * ((L k 0 - n : ℕ) : ℝ))))) :
    HasOSTimeMassGap hOSTime Δ ∧
      (∀ t : ℝ≥0, 0 < t → ‖vacuumRestriction (Schwinger.intrinsicT hOSTime t) (Schwinger.intrinsicVacuum hOSTime)‖ < 1) := by
  let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
  refine wilson4D_continuum_os_mass_gap ρ hρ hTr O hOSTime q hq hΔ hconv (fun j => ?_)
  obtain ⟨C, hC0, hC⟩ := hwrap j
  refine ⟨2 * C, hC.mono fun k hk n hn2 => ?_⟩
  have hnL : n ≤ L k 0 := by omega
  have hsub : (n : ℝ) ≤ ((L k 0 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ L k 0 - n)
  have hexp_le : Real.exp (-Δ * (a k * ((L k 0 - n : ℕ) : ℝ))) ≤ Real.exp (-Δ * (a k * (n : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_pos hΔ (hTr.mesh_pos k), hsub])
  calc ‖latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) (q j) n‖
      ≤ C * (Real.exp (-Δ * (a k * (n : ℝ))) + Real.exp (-Δ * (a k * ((L k 0 - n : ℕ) : ℝ)))) := hk n hnL
    _ ≤ 2 * C * Real.exp (-Δ * (a k * (n : ℝ))) := by nlinarith [hC0, hexp_le]

noncomputable def periodicWrapAroundSample (Δ a : ℝ) (L₀ n : ℕ) : ℝ :=
  Real.exp (-Δ * (a * ((n % L₀ : ℕ) : ℝ))) + Real.exp (-Δ * (a * ((L₀ - n % L₀ : ℕ) : ℝ)))

theorem periodicWrapAround_pos_and_halfTorus_decay {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    {L₀ : ℕ} (hL₀ : 0 < L₀) :
    (∀ n, periodicWrapAroundSample Δ a L₀ (n + L₀) = periodicWrapAroundSample Δ a L₀ n) ∧
    (∀ n, 0 < periodicWrapAroundSample Δ a L₀ n) ∧
    (∀ n, 2 * n ≤ L₀ → ‖(periodicWrapAroundSample Δ a L₀ n : ℂ)‖ ≤ 2 * Real.exp (-Δ * (a * (n : ℝ)))) := by
  refine ⟨fun n => by simp [periodicWrapAroundSample, Nat.add_mod_right],
    fun n => add_pos (Real.exp_pos _) (Real.exp_pos _), fun n hn2 => ?_⟩
  have hpos := add_pos (Real.exp_pos (-Δ * (a * ((n % L₀ : ℕ) : ℝ))))
    (Real.exp_pos (-Δ * (a * ((L₀ - n % L₀ : ℕ) : ℝ))))
  rw [Complex.norm_real, Real.norm_of_nonneg (by unfold periodicWrapAroundSample; exact hpos.le)]
  by_cases hnL : n = L₀
  · omega
  · have hlt : n < L₀ := by omega
    have hmod : n % L₀ = n := Nat.mod_eq_of_lt hlt
    have hsub : (n : ℝ) ≤ ((L₀ - n : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ L₀ - n)
    have hexp_le : Real.exp (-Δ * (a * ((L₀ - n : ℕ) : ℝ))) ≤ Real.exp (-Δ * (a * (n : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_pos hΔ ha, hsub])
    unfold periodicWrapAroundSample; rw [hmod]; linarith

theorem periodic_eq_zero_of_all_nat_exp_decay {c : ℕ → ℂ} {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hper : ∀ n, c (n + L₀) = c n) {Δ a C : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    (hdec : ∀ n : ℕ, ‖c n‖ ≤ C * Real.exp (-Δ * (a * (n : ℝ)))) : ∀ n, c n = 0 := by
  intro n
  have hmul : ∀ m : ℕ, c (n + m * L₀) = c n := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have hrate : 0 < Δ * (a * (L₀ : ℝ)) := mul_pos hΔ (mul_pos ha (Nat.cast_pos.mpr hL₀))
  have hbot : Tendsto (fun m : ℕ => -Δ * (a * ((n + m * L₀ : ℕ) : ℝ))) atTop atBot := by
    rw [tendsto_atBot]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt ((-B - Δ * (a * (n : ℝ))) / (Δ * (a * (L₀ : ℝ))))
    refine eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
    have hmR : (-B - Δ * (a * (n : ℝ))) / (Δ * (a * (L₀ : ℝ))) ≤ (m : ℝ) :=
      hM.le.trans (Nat.cast_le.mpr hm)
    have hmulR := (div_le_iff₀ hrate).mp hmR
    rw [Nat.cast_add, Nat.cast_mul,
      show -Δ * (a * ((n : ℝ) + (m : ℝ) * (L₀ : ℝ))) = -(Δ * (a * (n : ℝ))) - (m : ℝ) * (Δ * (a * (L₀ : ℝ))) by ring]
    linarith [hmulR]
  have hlim : Tendsto (fun m : ℕ => C * Real.exp (-Δ * (a * ((n + m * L₀ : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim fun m => by rw [← hmul m]; exact hdec (n + m * L₀))

/-! ## 2. Positive Satisfiability Witness `IsCompactSimpleGaugeGroup (SUN 2)` & Exclusions -/

private noncomputable def qToMat (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) - Complex.I * (q 3 : ℂ), -(q 2 : ℂ) - Complex.I * (q 1 : ℂ);
    (q 2 : ℂ) - Complex.I * (q 1 : ℂ), (q 0 : ℂ) + Complex.I * (q 3 : ℂ)]
private noncomputable def qOfSU2 (u : SUN 2) : EuclideanSpace ℝ (Fin 4) :=
  mk4 (u.1 0 0).re (-(u.1 0 1).im) (-(u.1 0 1).re) (-(u.1 0 0).im)
private noncomputable def vOfQ (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) := mk3 (q 1) (q 2) (q 3)

private lemma norm_mk4_one {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : ‖mk4 a b c d‖ = 1 := by
  have h2 : ‖mk4 a b c d‖ ^ 2 = 1 := by rw [norm_sq_eq_four]; simpa using h
  nlinarith [norm_nonneg (mk4 a b c d)]

private lemma qToMat_mem_sun2 {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) : qToMat q ∈ SUN 2 := by
  have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← norm_sq_eq_four, hq, one_pow]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_two]; simp only [qToMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; apply Complex.ext <;> simp <;> nlinarith⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat, Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> nlinarith

private noncomputable def qToSU2 (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) : SUN 2 := ⟨qToMat q, qToMat_mem_sun2 hq⟩

private lemma qToMat_qOfSU2 (u : SUN 2) : qToMat (qOfSU2 u) = u.1 := by
  rcases su2_entries_conj u with ⟨h11, h10⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat, qOfSU2, h11, h10] <;> apply Complex.ext <;> simp

private lemma norm_qOfSU2 (u : SUN 2) : ‖qOfSU2 u‖ = 1 := by
  have hd := congrArg Complex.re ((congrArg Matrix.det (qToMat_qOfSU2 u)).trans (Matrix.mem_specialUnitaryGroup_iff.mp u.2).2)
  have hsq : ‖qOfSU2 u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_four]; simp only [qToMat, qOfSU2, Matrix.det_fin_two, mk4_0, mk4_1, mk4_2, mk4_3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd ⊢
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re] at hd
    nlinarith
  nlinarith [norm_nonneg (qOfSU2 u)]

private lemma qToMat_qmul (p q : EuclideanSpace ℝ (Fin 4)) : qToMat p * qToMat q = qToMat (qmul p q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qToMat, qmul, Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> ring

private lemma qToSU2_mul {p q : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    qToSU2 p hp * qToSU2 q hq = qToSU2 (qmul p q) (by rw [qmul_norm, hp, hq, mul_one]) :=
  Subtype.ext (qToMat_qmul p q)

private lemma qToSU2_inv {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    (qToSU2 p hp)⁻¹ = qToSU2 (qconj p) (by rw [qconj_norm, hp]) := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← norm_sq_eq_four, hp]; norm_num
  refine inv_eq_of_mul_eq_one_right ((qToSU2_mul hp _).trans (Subtype.ext ?_))
  have h1 : qmul p (qconj p) = mk4 1 0 0 0 := eq_of_coords4 (by simp [qmul, qconj]; linear_combination hsq)
    (by simp [qmul, qconj]; ring) (by simp [qmul, qconj]; ring) (by simp [qmul, qconj]; ring)
  change qToMat (qmul p (qconj p)) = 1; rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat]

private lemma qmul_conj_eq {p q : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    qmul (qmul p q) (qconj p) = mk4 (q 0) (quatRotMap p (vOfQ q) 0) (quatRotMap p (vOfQ q) 1) (quatRotMap p (vOfQ q) 2) := by
  have hp2 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by rw [← norm_sq_eq_four]; exact hp2
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp only [qmul, qconj, quatRotMap, vOfQ, hp2, div_one, mk4_0, mk4_1, mk4_2, mk4_3, mk3_0, mk3_1, mk3_2]
  · linear_combination q 0 * hsq
  · ring
  · ring
  · ring

private lemma sun2_conj_of_re_eq {u w : SUN 2} (hre : (u.1 0 0).re = (w.1 0 0).re) : ∃ g : SUN 2, g * u * g⁻¹ = w := by
  have hsu : (qOfSU2 u) 0 ^ 2 + ‖vOfQ (qOfSU2 u)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow] at h; dsimp [vOfQ]; linarith
  have hsw : (qOfSU2 w) 0 ^ 2 + ‖vOfQ (qOfSU2 w)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 w); rw [norm_qOfSU2, one_pow] at h; dsimp [vOfQ]; linarith
  have hc : (qOfSU2 u) 0 = (qOfSU2 w) 0 := hre
  have hr2 : ‖vOfQ (qOfSU2 u)‖ ^ 2 = ‖vOfQ (qOfSU2 w)‖ ^ 2 := by rw [← hc] at hsw; linarith
  have hr : ‖vOfQ (qOfSU2 u)‖ = ‖vOfQ (qOfSU2 w)‖ := by nlinarith [norm_nonneg (vOfQ (qOfSU2 u)), norm_nonneg (vOfQ (qOfSU2 w))]
  by_cases h0 : ‖vOfQ (qOfSU2 u)‖ = 0
  · refine ⟨1, ?_⟩; simp only [one_mul, inv_one, mul_one]
    have hu0 : vOfQ (qOfSU2 u) = 0 := norm_eq_zero.mp h0; have hw0 : vOfQ (qOfSU2 w) = 0 := norm_eq_zero.mp (hr ▸ h0)
    have hq : qOfSU2 u = qOfSU2 w := eq_of_coords4 hc (by simpa [vOfQ] using congrArg (· 0) (hu0.trans hw0.symm))
      (by simpa [vOfQ] using congrArg (· 1) (hu0.trans hw0.symm)) (by simpa [vOfQ] using congrArg (· 2) (hu0.trans hw0.symm))
    exact Subtype.ext (by rw [← qToMat_qOfSU2 u, ← qToMat_qOfSU2 w, hq])
  · set r := ‖vOfQ (qOfSU2 u)‖
    obtain ⟨p₁, hp₁, he₁⟩ := exists_unitQuat_rot_e3 (r⁻¹ • vOfQ (qOfSU2 u)) (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h0])
    obtain ⟨p₂, hp₂, he₂⟩ := exists_unitQuat_rot_e3 (r⁻¹ • vOfQ (qOfSU2 w)) (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), ← hr, inv_mul_cancel₀ h0])
    have hp12 : ‖qmul p₂ (qconj p₁)‖ = 1 := by rw [qmul_norm, qconj_norm, hp₂, hp₁, mul_one]
    let g : SUN 2 := qToSU2 (qmul p₂ (qconj p₁)) hp12
    have hp1_ne : p₁ ≠ 0 := by intro h; simp [h] at hp₁
    have hp1c_ne : qconj p₁ ≠ 0 := by intro h; have := qconj_norm p₁; rw [h, norm_zero, hp₁] at this; norm_num at this
    have hp2_ne : p₂ ≠ 0 := by intro h; simp [h] at hp₂
    have hsmul (q : EuclideanSpace ℝ (Fin 4)) (hq : q ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) : quatRotMap q (r • v) = r • quatRotMap q v :=
      (quatRotLinearIsometry q hq).map_smul r v
    have hrot : quatRotMap (qmul p₂ (qconj p₁)) (vOfQ (qOfSU2 u)) = vOfQ (qOfSU2 w) := by
      rw [quatRotMap_mul hp2_ne hp1c_ne, show vOfQ (qOfSU2 u) = r • quatRotMap p₁ e3 by rw [he₁, smul_smul, mul_inv_cancel₀ h0, one_smul],
        hsmul _ hp1c_ne, quatRotMap_qconj_cancel hp1_ne, hsmul _ hp2_ne, he₂, smul_smul, mul_inv_cancel₀ h0, one_smul]
    refine ⟨g, Subtype.ext ?_⟩
    have hmul_eq : (g * u * g⁻¹).1 = qToMat (qmul (qmul (qmul p₂ (qconj p₁)) (qOfSU2 u)) (qconj (qmul p₂ (qconj p₁)))) := by
      change g.1 * u.1 * (g⁻¹ : SUN 2).1 = _
      rw [show g⁻¹ = qToSU2 (qconj (qmul p₂ (qconj p₁))) (by rw [qconj_norm, hp12]) from qToSU2_inv hp12, ← qToMat_qOfSU2 u]
      change qToMat (qmul p₂ (qconj p₁)) * qToMat (qOfSU2 u) * qToMat (qconj (qmul p₂ (qconj p₁))) = _
      rw [qToMat_qmul, qToMat_qmul]
    rw [hmul_eq, qmul_conj_eq hp12, ← qToMat_qOfSU2 w]; congr 1; rw [hrot, hc]; exact eq_of_coords4 rfl rfl rfl rfl

theorem isCompactSimpleGaugeGroup_sun2 : IsCompactSimpleGaugeGroup (SUN 2) := by
  have hConn : ConnectedSpace (SUN 2) := by
    suffices hpc : PathConnectedSpace (SUN 2) from inferInstance
    have hJ (u : SUN 2) : Joined (1 : SUN 2) u := by
      set c := (qOfSU2 u) 0; set r := ‖vOfQ (qOfSU2 u)‖; set θ := Real.arccos c
      have hcr : c ^ 2 + r ^ 2 = 1 := by
        rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow] at h; dsimp [c, r, vOfQ]; linarith
      let v : EuclideanSpace ℝ (Fin 3) := if r = 0 then e3 else r⁻¹ • vOfQ (qOfSU2 u)
      have hv1 : ‖v‖ ^ 2 = 1 := by
        by_cases h0 : r = 0
        · simp [v, h0, norm_e3]
        · simp only [v, h0, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow]
          rw [sq_abs, inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 h0)
      have hrv : r • v = vOfQ (qOfSU2 u) := by
        by_cases h0 : r = 0
        · simp [v, h0, norm_eq_zero.mp h0]
        · simp only [v, h0, ↓reduceIte, smul_smul, mul_inv_cancel₀ h0, one_smul]
      let γ : C(unitInterval, SUN 2) := ⟨fun t => qToSU2
        (mk4 (Real.cos ((t : ℝ) * θ)) (Real.sin ((t : ℝ) * θ) * v 0) (Real.sin ((t : ℝ) * θ) * v 1) (Real.sin ((t : ℝ) * θ) * v 2))
        (norm_mk4_one (by have hvs := norm_sq_eq_three v; rw [hv1] at hvs; linear_combination Real.cos_sq_add_sin_sq ((t : ℝ) * θ) - Real.sin ((t : ℝ) * θ) ^ 2 * hvs)),
        continuous_induced_rng.mpr (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> dsimp [qToSU2, qToMat] <;> fun_prop)⟩
      refine ⟨⟨γ, ?_, ?_⟩⟩
      · apply Subtype.ext; simp only [γ, Set.Icc.coe_zero, zero_mul, Real.cos_zero, Real.sin_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp [qToSU2, qToMat]
      · apply Subtype.ext; simp only [γ, Set.Icc.coe_one, one_mul]
        have hc_le : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩
        have hcos : Real.cos θ = c := Real.cos_arccos hc_le.1 hc_le.2
        have hsin : Real.sin θ = r := by rw [Real.sin_arccos, show 1 - c ^ 2 = r ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
        rw [← qToMat_qOfSU2 u]; change qToMat _ = qToMat (qOfSU2 u); congr 1
        rw [hcos, hsin]; exact eq_of_coords4 rfl (congrArg (· 0) hrv) (congrArg (· 1) hrv) (congrArg (· 2) hrv)
    exact ⟨⟨1⟩, fun x y => (hJ x).symm.trans (hJ y)⟩
  have hNonComm : ∃ g h : SUN 2, g * h ≠ h * g := by
    refine ⟨qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num)), qToSU2 (mk4 0 0 1 0) (norm_mk4_one (by norm_num)), fun heq => ?_⟩
    have h00 := congrArg (fun m : SUN 2 => (m.1 0 0).im) heq
    rw [qToSU2_mul, qToSU2_mul] at h00; simp [qToSU2, qToMat, qmul] at h00; linarith
  refine ⟨hConn, hNonComm, fun H hNorm hClosed => ?_, 2, le_rfl, CompactGraph.sunUnitaryInclusion 2,
    CompactGraph.continuous_sunUnitaryInclusion 2, CompactGraph.injective_sunUnitaryInclusion 2⟩
  by_cases hall : ∀ u ∈ H, ‖vOfQ (qOfSU2 u)‖ = 0
  · right; refine ((Set.finite_singleton (1 : SUN 2)).insert su2NegOne).subset fun u hu => ?_
    have hv0 : vOfQ (qOfSU2 u) = 0 := norm_eq_zero.mp (hall u hu)
    have h10 : (qOfSU2 u) 1 = 0 := congrArg (· 0) hv0
    have h20 : (qOfSU2 u) 2 = 0 := congrArg (· 1) hv0
    have h30 : (qOfSU2 u) 3 = 0 := congrArg (· 2) hv0
    have hc2 : (qOfSU2 u) 0 ^ 2 = 1 := by
      have h1 := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow, h10, h20, h30] at h1; linarith
    rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
    · right; apply Subtype.ext; rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 1 0 0 0 from eq_of_coords4 hc1 h10 h20 h30]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat]
    · left; apply Subtype.ext; rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 (-1) 0 0 0 from eq_of_coords4 hcm1 h10 h20 h30]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat, su2NegOne]
  · left; push Not at hall; obtain ⟨u, huH, hr_ne⟩ := hall
    set c := (u.1 0 0).re; set r := ‖vOfQ (qOfSU2 u)‖
    have hcr : c ^ 2 + r ^ 2 = 1 := by
      rw [norm_sq_eq_three]; have h := norm_sq_eq_four (qOfSU2 u); rw [norm_qOfSU2, one_pow] at h; dsimp [c, r, qOfSU2, vOfQ] at h ⊢; linarith
    have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr_ne)
    let u₀ : SUN 2 := qToSU2 (mk4 c 0 0 r) (norm_mk4_one (by simpa using hcr))
    obtain ⟨g₀, hg₀⟩ := sun2_conj_of_re_eq (u := u) (w := u₀) (by simp [u₀, qToSU2, qToMat, c])
    have hu₀H : u₀ ∈ H := hg₀ ▸ hNorm.conj_mem u huH g₀
    let gi : SUN 2 := qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num))
    let ψ : SUN 2 → ℝ := fun g => (((g * u₀ * g⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re)
    have hψ_cont : Continuous ψ := Complex.continuous_re.comp
      ((continuous_subtype_val.comp (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)).matrix_elem 0 0)
    have hψ1 : ψ 1 = 1 := by
      have h1 : (1 : SUN 2) * u₀ * (1 : SUN 2)⁻¹ * u₀⁻¹ = 1 := by group
      show (((1 * u₀ * (1 : SUN 2)⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re) = 1; rw [h1]; rfl
    have hψgi : ψ gi = 2 * c ^ 2 - 1 := by
      have hprod : gi * u₀ * gi⁻¹ * u₀⁻¹ =
          qToSU2 (qmul (qmul (qmul (mk4 0 1 0 0) (mk4 c 0 0 r)) (qconj (mk4 0 1 0 0))) (qconj (mk4 c 0 0 r)))
            (by rw [qmul_norm, qmul_norm, qmul_norm, qconj_norm, qconj_norm, norm_mk4_one (by norm_num), norm_mk4_one (by simpa using hcr)]; norm_num) := by
        dsimp [gi, u₀]; rw [qToSU2_inv, qToSU2_inv, qToSU2_mul, qToSU2_mul, qToSU2_mul]
      show (((gi * u₀ * gi⁻¹ * u₀⁻¹ : SUN 2).1 0 0).re) = _; rw [hprod]; simp [qToSU2, qToMat, qmul, qconj]; linarith
    have hIcc : Set.Icc (2 * c ^ 2 - 1) 1 ⊆ ψ '' Set.univ :=
      (isPreconnected_univ.image ψ hψ_cont.continuousOn).Icc_subset ⟨gi, Set.mem_univ _, hψgi⟩ ⟨1, Set.mem_univ _, hψ1⟩
    let Uopen : Set (SUN 2) := {x | 2 * c ^ 2 - 1 < (x.1 0 0).re}
    have hUopen : IsOpen Uopen := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0))
    have h1U : (1 : SUN 2) ∈ Uopen := by change 2 * c ^ 2 - 1 < 1; nlinarith [hr_pos]
    have hUH : Uopen ⊆ (H : Set (SUN 2)) := fun x hx => by
      have hx1 : (x.1 0 0).re ≤ 1 := by
        have h1 := norm_sq_eq_four (qOfSU2 x); rw [norm_qOfSU2, one_pow] at h1
        dsimp [qOfSU2] at h1; nlinarith [sq_nonneg (x.1 0 1).im, sq_nonneg (x.1 0 1).re, sq_nonneg (x.1 0 0).im]
      obtain ⟨g, _, hgψ⟩ := hIcc ⟨le_of_lt hx, hx1⟩
      obtain ⟨k, hk⟩ := sun2_conj_of_re_eq (u := g * u₀ * g⁻¹ * u₀⁻¹) (w := x) hgψ
      exact hk ▸ hNorm.conj_mem _ (H.mul_mem (hNorm.conj_mem u₀ hu₀H g) (H.inv_mem hu₀H)) k
    have hOpenH : IsOpen (H : Set (SUN 2)) := H.isOpen_of_mem_nhds (g := 1) (hUopen.mem_nhds h1U |> Filter.mem_of_superset <| hUH)
    exact SetLike.ext' ((isClopen_iff.mp ⟨hClosed, hOpenH⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩))

theorem not_isCompactSimpleGaugeGroup_of_comm (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : ¬ IsCompactSimpleGaugeGroup G := by
  rintro ⟨_, ⟨g, h, hne⟩, _⟩; exact hne (mul_comm g h)

theorem not_isCompactSimpleGaugeGroup_prod (G₁ G₂ : Type) [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [CompactSpace G₁] [CompactSpace G₂] [T2Space G₁] [T2Space G₂] [Infinite G₁] [Nontrivial G₂] :
    ¬ IsCompactSimpleGaugeGroup (G₁ × G₂) := by
  rintro ⟨_, _, hnorm, _⟩; let H : Subgroup (G₁ × G₂) := MonoidHom.ker (MonoidHom.snd G₁ G₂)
  rcases hnorm H (MonoidHom.normal_ker _) (isClosed_singleton.preimage continuous_snd) with htop | hfin
  · obtain ⟨g₂, hg₂⟩ := exists_ne (1 : G₂); exact hg₂ (show (1, g₂) ∈ H from htop ▸ Subgroup.mem_top _)
  · exact (Set.infinite_univ.image (f := fun g : G₁ => (g, (1 : G₂)))
      fun _ _ _ _ h => congrArg Prod.fst h).not_finite (hfin.subset fun _ ⟨x, _, hx⟩ => hx ▸ (rfl : (x, (1 : G₂)) ∈ H))

theorem elementaryGaussianWick_not_NotWickGaussianOffDiagonal (F : Schwinger.Family Unit)
    (μ : Schwinger.Test 1 → ℂ) (C : Schwinger.Test 1 → Schwinger.Test 1 → ℂ)
    (h1 : ∀ f, F 1 (fun _ => ()) f = μ f) (h2 : ∀ f g, F 2 (fun _ => ()) (Schwinger.combineTests f g) = C f g + μ f * μ g)
    (h3 : ∀ a b c, F 3 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests a b) c) =
      μ a * C b c + μ b * C a c + μ c * C a b + μ a * μ b * μ c)
    (h4 : ∀ a b c d, F 4 (fun _ => ()) (Schwinger.combineTests (Schwinger.combineTests (Schwinger.combineTests a b) c) d) =
      (C a b * C c d + C a c * C b d + C a d * C b c) + (μ a * μ b * C c d + μ a * μ c * C b d + μ a * μ d * C b c +
        μ b * μ c * C a d + μ b * μ d * C a c + μ c * μ d * C a b) + μ a * μ b * μ c * μ d) :
    ¬ NotWickGaussianOffDiagonal F := by
  rintro (⟨f, _, hne⟩ | ⟨f, _, hne⟩)
  · apply hne; unfold ursell3; simp only [h1, h2, h3]; ring
  · apply hne; unfold ursell4 ursell3 ursell2; simp only [h1, h2, h3, h4]; ring

/-! ## 3. `siteReflectConfig` Intertwining, Curvature `IsTimeReflectionClosed` Witnesses & Opposite-Parity Exclusion -/

def siteReflectConfigG {G : Type} [Inv G] {L : Fin 4 → ℕ} (U : Link4D L → G) : Link4D L → G :=
  fun e => if e.2 = 0 then (U (reflectPartnerLink e))⁻¹ else U (reflectPartnerLink e)

theorem siteReflectConfigG_sun_eq {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    siteReflectConfigG U = siteReflectConfig U := rfl

theorem periodicLift_siteReflectConfigG {G : Type} [Inv G] {L : Fin 4 → ℕ} (U : Link4D L → G) :
    periodicLift (siteReflectConfigG U) = reflection (periodicLift U) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [periodicLift, siteReflectConfigG, reflectPartnerLink, reflection, ↓reduceIte]
    congr 1; congr 1; apply Prod.ext
    · funext ν
      by_cases hν : ν = 0
      · subst hν; simp [siteReflectShift, timeSite, reflectSite]; ring
      · simp [siteReflectShift, timeSite, reflectSite, Function.update_of_ne hν]
    · rfl
  · simp only [periodicLift, siteReflectConfigG, reflectPartnerLink, reflection, hμ, ↓reduceIte]
    congr 1; apply Prod.ext
    · funext ν
      by_cases hν : ν = 0
      · subst hν; simp [siteReflect, reflectSite]
      · simp [siteReflect, reflectSite, Function.update_of_ne hν]
    · rfl

theorem periodicLift_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    periodicLift (siteReflectConfig U) = reflection (periodicLift U) :=
  periodicLift_siteReflectConfigG U

theorem isTimeReflectionClosed_of_singleShift {G Label' : Type} [Inv G] [TopologicalSpace G]
    (O' : ℕ → Label' → C(LinkField G, ℂ)) (reflLabel : Label' → Label') (shift : Label' → SiteZ4)
    (h : ∀ k l u, star (O' k l (reflection u)) = O' k (reflLabel l) (latticeTranslate (shift l) u)) :
    IsTimeReflectionClosed O' := by
  classical
  refine ⟨fun l => Finsupp.single (reflLabel l, shift l) 1, fun k l u => ?_⟩
  have hsup : (Finsupp.single (reflLabel l, shift l) (1 : ℂ)).support = {(reflLabel l, shift l)} := by
    ext q; simp [eq_comm]
  rw [hsup, Finset.sum_singleton, Finsupp.single_eq_same, one_mul, h]

theorem plaquettePlaneRaw_reflection {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) {μ ν : Fin 4} (hμν : μ < ν) (u : LinkField G) :
    plaquettePlaneRaw ρ μ ν (reflection u) =
      plaquettePlaneRaw ρ μ ν (latticeTranslate (if μ = 0 then timeSite (-1) 0 else 0) u) := by
  have hν0 : ν ≠ 0 := by intro h; subst h; exact (Nat.not_lt_zero μ.val hμν)
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [↓reduceIte, plaquettePlaneRaw]
    set z : SiteZ4 := timeSite (-1) 0
    have hz1 : reflectSite (0 : SiteZ4) = 0 := by
      ext α; by_cases hα : α = 0 <;> simp [reflectSite, hα]
    have hz2 : reflectSite (shiftSiteZ4 0 0) = z := by
      ext α; by_cases hα : α = 0
      · subst hα; simp [reflectSite, shiftSiteZ4, z, timeSite]
      · simp [reflectSite, shiftSiteZ4, z, timeSite, Function.update_of_ne hα]
    have hz3 : timeSite (-1) (reflectSite (shiftSiteZ4 0 ν)) = shiftSiteZ4 0 ν + z := by
      ext α; by_cases hα : α = 0
      · subst hα; simp [timeSite, reflectSite, shiftSiteZ4, z, Function.update_of_ne (Ne.symm hν0)]
      · simp [timeSite, reflectSite, shiftSiteZ4, z, Function.update_of_ne hα]
    have hz4 : (0 : SiteZ4) = shiftSiteZ4 0 0 + z := by
      ext α; by_cases hα : α = 0
      · subst hα; simp [shiftSiteZ4, z, timeSite]
      · simp [shiftSiteZ4, z, timeSite, Function.update_of_ne hα]
    set A := latticeTranslate z u (0, 0)
    set B := latticeTranslate z u (shiftSiteZ4 0 0, ν)
    set C := latticeTranslate z u (shiftSiteZ4 0 ν, 0)
    set D := latticeTranslate z u (0, ν)
    have hL : plaquetteHolonomyZ4 (reflection u) 0 0 ν = A⁻¹ * D * C * B⁻¹ := by
      unfold plaquetteHolonomyZ4
      have e1 : reflection u (0, 0) = A⁻¹ := by simp [reflection, hz1, A, latticeTranslate, z]
      have e2 : reflection u (shiftSiteZ4 0 0, ν) = D := by simp [reflection, hν0, hz2, D, latticeTranslate]
      have e3 : (reflection u (shiftSiteZ4 0 ν, 0))⁻¹ = C := by simp [reflection, hz3, C, latticeTranslate]
      have e4 : (reflection u (0, ν))⁻¹ = B⁻¹ := by
        simp only [reflection, hν0, ↓reduceIte, hz1]; congr 1
        simp [B, latticeTranslate, ← hz4]
      rw [e1, e2, e3, e4]
    have hR : plaquetteHolonomyZ4 (latticeTranslate z u) 0 0 ν = A * B * C⁻¹ * D⁻¹ := rfl
    have hgrp : A * (A⁻¹ * D * C * B⁻¹) * A⁻¹ = (A * B * C⁻¹ * D⁻¹)⁻¹ := by group
    have hmul_inv (g : G) : (ρ g⁻¹).1 * (ρ g).1 = 1 := by
      have hg : ρ g⁻¹ * ρ g = 1 := by rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
      exact congrArg Subtype.val hg
    have hinv_rho (g : G) : (ρ g⁻¹).1 = star (ρ g).1 := by
      calc (ρ g⁻¹).1 = (ρ g⁻¹).1 * ((ρ g).1 * star (ρ g).1) := by
            rw [(Matrix.mem_unitaryGroup_iff.mp (ρ g).2), Matrix.mul_one]
        _ = ((ρ g⁻¹).1 * (ρ g).1) * star (ρ g).1 := (Matrix.mul_assoc _ _ _).symm
        _ = star (ρ g).1 := by rw [hmul_inv g, Matrix.one_mul]
    have htr : ((ρ (A⁻¹ * D * C * B⁻¹)).1.trace).re = ((ρ (A * B * C⁻¹ * D⁻¹)).1.trace).re := by
      have hc : (ρ (A * (A⁻¹ * D * C * B⁻¹) * A⁻¹)).1.trace = (ρ (A⁻¹ * D * C * B⁻¹)).1.trace := by
        have hm : (ρ (A * (A⁻¹ * D * C * B⁻¹) * A⁻¹)).1 =
            (ρ A).1 * ((ρ (A⁻¹ * D * C * B⁻¹)).1 * (ρ A⁻¹).1) := by
          simp [map_mul, Matrix.mul_assoc]
        rw [hm, Matrix.trace_mul_comm, Matrix.mul_assoc, hmul_inv A, Matrix.mul_one]
      rw [← hc, hgrp, hinv_rho]
      simp [Matrix.trace, Matrix.diag]
    rw [hL, hR, htr]
  · simp only [hμ0, ↓reduceIte, latticeTranslate_zero]
    have hr0 : reflectSite (0 : SiteZ4) = 0 := by
      ext α; by_cases hα : α = 0 <;> simp [reflectSite, hα]
    have hrμ : reflectSite (shiftSiteZ4 0 μ) = shiftSiteZ4 0 μ := by
      ext α; by_cases hα : α = 0
      · subst hα; simp [reflectSite, shiftSiteZ4, Function.update_of_ne (Ne.symm hμ0)]
      · simp [reflectSite, shiftSiteZ4, Function.update_of_ne hα]
    have hrν : reflectSite (shiftSiteZ4 0 ν) = shiftSiteZ4 0 ν := by
      ext α; by_cases hα : α = 0
      · subst hα; simp [reflectSite, shiftSiteZ4, Function.update_of_ne (Ne.symm hν0)]
      · simp [reflectSite, shiftSiteZ4, Function.update_of_ne hα]
    have hhol : plaquetteHolonomyZ4 (reflection u) 0 μ ν = plaquetteHolonomyZ4 u 0 μ ν := by
      simp [plaquetteHolonomyZ4, reflection, hμ0, hν0, hr0, hrμ, hrν]
    simp [plaquettePlaneRaw, hhol]

abbrev CurvaturePlaneLabel : Type := Option {p : Fin 4 × Fin 4 // p.1 < p.2}

lemma continuous_plaquettePlaneRaw {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (μ ν : Fin 4) : Continuous (plaquettePlaneRaw ρ μ ν) := by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  unfold plaquettePlaneRaw plaquetteHolonomyZ4
  exact continuous_const.sub ((hcT.comp (hρ.comp (by fun_prop))).div_const _)

noncomputable def curvatureWitnessObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z c : ℕ → ℝ) (k : ℕ) : CurvaturePlaneLabel → C(LinkField G, ℂ)
  | none =>
      ⟨fun u => ((Z k * plaquetteScalarRaw ρ u - c k : ℝ) : ℂ), by
        have hsc : Continuous (plaquetteScalarRaw ρ) := by
          unfold plaquetteScalarRaw
          refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
          by_cases h : μ < ν
          · simpa [h] using continuous_plaquettePlaneRaw ρ hρ μ ν
          · simpa [h] using continuous_const
        exact Complex.continuous_ofReal.comp ((continuous_const.mul hsc).sub continuous_const)⟩
  | some p =>
      ⟨fun u => ((Z k * plaquettePlaneRaw ρ p.1.1 p.1.2 u - c k / 6 : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_plaquettePlaneRaw ρ hρ p.1.1 p.1.2)).sub continuous_const)⟩

theorem isTimeReflectionClosed_curvatureWitnessObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z c : ℕ → ℝ) :
    IsTimeReflectionClosed (curvatureWitnessObs ρ hρ Z c) := by
  classical
  let shiftOf (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : SiteZ4 :=
    if p.1.1 = 0 then timeSite (-1) 0 else 0
  let cMap : CurvaturePlaneLabel → Finsupp (CurvaturePlaneLabel × SiteZ4) ℂ
    | some p => Finsupp.single (some p, shiftOf p) 1
    | none => (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}).sum fun p =>
        Finsupp.single (some p, shiftOf p) 1
  refine ⟨cMap, fun k l u => ?_⟩
  cases l with
  | some p =>
      have hsup : (cMap (some p)).support = {(some p, shiftOf p)} := by
        ext q; simp [cMap, eq_comm]
      rw [hsup, Finset.sum_singleton]
      simp only [cMap, Finsupp.single_eq_same, one_mul, curvatureWitnessObs, ContinuousMap.coe_mk,
        Complex.star_def, Complex.conj_ofReal, plaquettePlaneRaw_reflection ρ p.2 u, shiftOf]
  | none =>
      have hinj : Function.Injective (fun p : {p : Fin 4 × Fin 4 // p.1 < p.2} => (some p, shiftOf p)) :=
        fun a b hab => Option.some_injective _ (congrArg Prod.fst hab)
      let fPair (q : CurvaturePlaneLabel × SiteZ4) : ℂ :=
        cMap none q * curvatureWitnessObs ρ hρ Z c k q.1 (latticeTranslate q.2 u)
      have hsup : (cMap none).support ⊆
          (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}).image (fun p => (some p, shiftOf p)) := by
        intro q hq
        rw [Finsupp.mem_support_iff] at hq
        dsimp [cMap] at hq
        rw [Finsupp.finsetSum_apply] at hq
        obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        have hp_eq : (some p, shiftOf p) = q := by
          by_contra hne; exact hp (Finsupp.single_eq_of_ne (Ne.symm hne))
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp_eq⟩
      have hsum_eq : ∑ q ∈ (cMap none).support, fPair q =
          ∑ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
            curvatureWitnessObs ρ hρ Z c k (some p) (latticeTranslate (shiftOf p) u) := by
        rw [Finset.sum_subset hsup (fun q _ hnot => by
          dsimp [fPair]; rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]),
          Finset.sum_image (fun a _ b _ h => hinj h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hc1 : cMap none (some p, shiftOf p) = 1 := by
          dsimp [cMap]; rw [Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single p (fun b _ hb => Finsupp.single_eq_of_ne (fun h => hb (hinj h.symm)))
            (fun h => (h (Finset.mem_univ p)).elim), Finsupp.single_eq_same]
        dsimp [fPair]; rw [hc1, one_mul]
      change star (curvatureWitnessObs ρ hρ Z c k none (reflection u)) = ∑ q ∈ (cMap none).support, fPair q
      rw [hsum_eq]
      simp only [curvatureWitnessObs, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal]
      have hcard : ((Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}).card : ℝ) = 6 := by
        have hc : (Finset.univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}).card = 6 := by decide
        exact_mod_cast hc
      have hsc : plaquetteScalarRaw ρ (reflection u) =
          ∑ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, plaquettePlaneRaw ρ p.1.1 p.1.2 (latticeTranslate (shiftOf p) u) := by
        unfold plaquetteScalarRaw
        rw [← Finset.sum_product']
        have hsub : ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin 4 × Fin 4)),
            (if q.1 < q.2 then plaquettePlaneRaw ρ q.1 q.2 (reflection u) else 0) =
            ∑ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, plaquettePlaneRaw ρ p.1.1 p.1.2 (reflection u) := by
          rw [← Finset.sum_filter, ← Finset.sum_coe_sort (s := (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin 4 × Fin 4 => q.1 < q.2))]
          refine Finset.sum_bij (fun p _ => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Subtype.ext (congrArg (fun x : {p : Fin 4 × Fin 4 // p.1 < p.2} => x.1) h))
            (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, b.2⟩⟩,
              Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        rw [hsub]
        refine Finset.sum_congr rfl fun p _ => plaquettePlaneRaw_reflection ρ p.2 u
      rw [hsc, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
      ring

theorem not_isTimeReflectionClosed_oppositeParityMix {G : Type} [Group G] [TopologicalSpace G]
    (Φeven Φodd : C(LinkField G, ℝ)) (Z : ℕ → ℝ) (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 1)
    (u₀ u₁ : LinkField G)
    (h_tr0 : ∀ z : SiteZ4, latticeTranslate z u₀ = u₀) (h_ref0 : reflection u₀ = u₀)
    (he0 : Φeven u₀ ≠ 0)
    (h_tr1 : ∀ z : SiteZ4, latticeTranslate z u₁ = u₁)
    (he1 : Φeven (reflection u₁) = Φeven u₁)
    (ho1 : Φodd (reflection u₁) = -Φodd u₁) (ho1_ne : Φodd u₁ ≠ 0) :
    ¬ IsTimeReflectionClosed (fun k (_ : Unit) =>
      ⟨fun u => ((Φeven u + Z k * Φodd u : ℝ) : ℂ), by fun_prop⟩) := by
  rintro ⟨c, hc⟩
  let S : ℂ := ∑ p ∈ (c ()).support, c () p
  have h0 := hc 0 () u₀
  simp only [ContinuousMap.coe_mk, h_ref0, hZ0, zero_mul, add_zero, Complex.star_def,
    Complex.conj_ofReal, h_tr0, ← Finset.sum_mul] at h0
  have he0C : (Φeven u₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0
  have hS1 : S = 1 := mul_right_cancel₀ he0C (by simpa [S, one_mul] using h0.symm)
  have h1 := hc 1 () u₁
  simp only [ContinuousMap.coe_mk, hZ1, one_mul, he1, ho1, Complex.star_def,
    Complex.conj_ofReal, h_tr1, ← Finset.sum_mul] at h1
  rw [show ∑ x ∈ (c ()).support, (c ()) x = S from rfl, hS1, one_mul] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at hre
  exact ho1_ne (by linarith)

end TruthMines.Results.YangMills4DMassGap
