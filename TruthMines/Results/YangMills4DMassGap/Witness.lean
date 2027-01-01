/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeReflectionAction
public import TruthMines.Results.YangMills4DMassGap.Statement

/-!
# Witnesses and Regression Lemmas for `YangMills4DMassGap`

Machine-checked sanity, bridge, positive-regression, and exclusion theorems (`0 sorry`)
accompanying `TruthMines.Results.YangMills4DMassGap.Statement`:
* `wilsonActionG_sun_eq`, `wilsonMeasureG_sun_eq`, `siteReflectConfigG_sun_eq`,
  `periodicLift_siteReflectConfig`, `oneLoopSlopeSUN_two_eq`, `latticeSchwinger_apply`:
  definitional agreement with `Core` on `SUN N`, intertwining of `siteReflectConfig` with
  `reflection` under `periodicLift`, exact `SU(2)` 1-loop slope `11 / (3 π²)`, and integral
  evaluation of `latticeSchwinger`.
* `reflectedTestPair_uniformlyNonCoincident` supplies the separated test used in
  `GridBridge`. The latter derives density, fixed-time convergence and the spectral
  implication for both clauses using bounds on a moving grid of compact single words.
  The scalar examples `periodicWrapAround_pos_and_halfTorus_decay` and
  `periodic_eq_zero_of_all_nat_exp_decay` illustrate finite-volume periodicity.
* `hasReflectedDoubleOffDiagLimit_of_zeroShiftEq`,
  `hasReflectedDoubleOffDiagLimit_of_partnerDefectZero`,
  `hasReflectedDoubleOffDiagLimit_siteCenteredScalarUnit`,
  `hasReflectedDoubleOffDiagLimit_siteCenteredMixedPlanes`,
  `hasReflectedDoubleOffDiagLimit_scalarOnlyObs`, and
  `hasReflectedDoubleOffDiagLimit_mixedPlaneObs`: positive regression lemmas verifying that
  `HasReflectedDoubleOffDiagLimit` covers single-label `plaquetteScalarRaw` on `Unit`, all 6
  curvature planes with arbitrary `k`-varying mixing ratio `Z₂(k)/Z₁(k)`, and planes with
  independent centerings `c(k, p)` (unconditionally for site-centered stencils and under 1-lattice-step
  electric time-shift vanishing for raw corner-anchored stencils).
* `electricTimeDiffSU2`, `gaugeInvariant_electricTimeDiffSU2`,
  `dependsOn_electricTimeDiffSU2`, `electricTimeDiffSU2_reflection`,
  `exists_electricTimeDiffSU2_eq_two`: a nonzero local gauge-invariant odd observation.
* `tendsto_odd_product_of_reflectedDouble`, `not_hasReflectedDoubleOffDiagLimit_of_unbounded_odd`:
  the renormalized odd pairing must converge. The unscaled electric pairing always vanishes
  along a continuum trajectory, as proved in `ElectricTimeDifference`.
* `isCompactSimpleGaugeGroup_sun2`, `isOneLoopSlopeG_sun2`, conditional implication
  `witness_claim_sun2_of_su2`, `not_isCompactSimpleGaugeGroup_of_comm`,
  `not_isCompactSimpleGaugeGroup_prod`, `elementaryGaussianWick_not_NotWickGaussianOffDiagonal`,
  and `osWightmanLaplaceMatched_integrable`: `SUN 2` group and 1-loop Lie-algebra slope witnesses,
  exclusions of Abelian groups, direct-product groups, and elementary / generalized-free Gaussian
  Wick fields, and Bochner `Integrable` certification for both multi-time slice integrals in
  `OSWightmanLaplaceMatched`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory TruthMines.Core.Geometry.QuaternionRotation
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

/-! ## 1. Separated products and the finite periodic time direction -/

/-- Every reflected product `reflectedTestPair timeFlip f (translationTest n (-timeVector t) g)` of
strictly positive-time, internally non-coincident tests `f` and `g` is automatically
`UniformlyNonCoincident` uniformly across all forward shifts `t ≥ 0` (so `HasReflectedDoubleOffDiagLimit`
controls all separated OS pairings without touching coincident diagonals). -/
theorem reflectedTestPair_uniformlyNonCoincident {m n : ℕ} (f : Schwinger.Test m)
    (g : Schwinger.Test n) {δ : ℝ} (hδ : 0 < δ)
    (hf_pos : ∀ x ∈ tsupport (f : _ → ℂ), ∀ i : Fin m, δ ≤ x i 0)
    (hf_sep : ∀ x ∈ tsupport (f : _ → ℂ), ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → δ ≤ ‖x i₁ - x i₂‖)
    (hg_pos : ∀ y ∈ tsupport (g : _ → ℂ), ∀ j : Fin n, δ ≤ y j 0)
    (hg_sep : ∀ y ∈ tsupport (g : _ → ℂ), ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → δ ≤ ‖y j₁ - y j₂‖)
    (t : ℝ≥0) :
    UniformlyNonCoincident (Schwinger.reflectedTestPair Schwinger.timeFlip f
      (Schwinger.translationTest n (-Schwinger.timeVector (t : ℝ)) g)) := by
  let F := Schwinger.reflectedTestPair Schwinger.timeFlip f
    (Schwinger.translationTest n (-Schwinger.timeVector (t : ℝ)) g)
  let L₁ : (Fin (m + n) → Schwinger.Euclidean4) → (Fin m → Schwinger.Euclidean4) :=
    fun X i => Schwinger.timeFlip (X (Fin.castAdd n i.rev))
  let L₂ : (Fin (m + n) → Schwinger.Euclidean4) → (Fin n → Schwinger.Euclidean4) :=
    fun X j => X (Fin.natAdd m j) + -Schwinger.timeVector (t : ℝ)
  have hL₁_cont : Continuous L₁ := continuous_pi fun i =>
    Schwinger.timeFlip.continuous.comp (continuous_apply _)
  have hL₂_cont : Continuous L₂ := continuous_pi fun j =>
    (continuous_apply (Fin.natAdd m j)).add continuous_const
  have hsub₁ : tsupport (F : _ → ℂ) ⊆ L₁ ⁻¹' tsupport (f : _ → ℂ) := by
    refine closure_minimal (fun X hX => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage hL₁_cont)
    rw [Function.mem_support] at hX ⊢
    intro h0; apply hX
    simp only [F, Schwinger.reflectedTestPair_apply, Schwinger.translationTest_apply]
    change star (f (L₁ X)) * g (L₂ X) = 0
    rw [h0, star_zero, zero_mul]
  have hsub₂ : tsupport (F : _ → ℂ) ⊆ L₂ ⁻¹' tsupport (g : _ → ℂ) := by
    refine closure_minimal (fun X hX => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage hL₂_cont)
    rw [Function.mem_support] at hX ⊢
    intro h0; apply hX
    simp only [F, Schwinger.reflectedTestPair_apply, Schwinger.translationTest_apply]
    change star (f (L₁ X)) * g (L₂ X) = 0
    rw [h0, mul_zero]
  refine ⟨δ, hδ, fun X hX a b hab => ?_⟩
  have hX₁ : L₁ X ∈ tsupport (f : _ → ℂ) := hsub₁ hX
  have hX₂ : L₂ X ∈ tsupport (g : _ → ℂ) := hsub₂ hX
  revert b hab
  refine Fin.addCases (fun i₁ b => ?_) (fun j₁ b => ?_) a
  · refine Fin.addCases (fun i₂ hab => ?_) (fun j₂ _ => ?_) b
    · have hi : i₁.rev ≠ i₂.rev := fun h => hab (congrArg (Fin.castAdd n) (Fin.rev_injective h))
      have hsep := hf_sep (L₁ X) hX₁ i₁.rev i₂.rev hi
      have hnorm : ‖L₁ X i₁.rev - L₁ X i₂.rev‖ = ‖X (Fin.castAdd n i₁) - X (Fin.castAdd n i₂)‖ := by
        dsimp [L₁]; rw [Fin.rev_rev, Fin.rev_rev, ← map_sub]; exact Schwinger.timeFlip.norm_map _
      rwa [hnorm] at hsep
    · have h1 := hf_pos (L₁ X) hX₁ i₁.rev
      simp only [L₁, Fin.rev_rev, Schwinger.timeFlip_apply, ↓reduceIte] at h1
      have h2 := hg_pos (L₂ X) hX₂ j₂
      have h2' : L₂ X j₂ 0 = X (Fin.natAdd m j₂) 0 - (t : ℝ) := by
        simp [L₂, Schwinger.timeVector, sub_eq_add_neg]
      rw [h2'] at h2
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
      have h0le : δ ≤ ‖(X (Fin.castAdd n i₁) - X (Fin.natAdd m j₂)) 0‖ := by
        change δ ≤ ‖X (Fin.castAdd n i₁) 0 - X (Fin.natAdd m j₂) 0‖
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      exact h0le.trans (PiLp.norm_apply_le (X (Fin.castAdd n i₁) - X (Fin.natAdd m j₂)) 0)
  · refine Fin.addCases (fun i₂ _ => ?_) (fun j₂ hab => ?_) b
    · have h1 := hf_pos (L₁ X) hX₁ i₂.rev
      simp only [L₁, Fin.rev_rev, Schwinger.timeFlip_apply, ↓reduceIte] at h1
      have h2 := hg_pos (L₂ X) hX₂ j₁
      have h2' : L₂ X j₁ 0 = X (Fin.natAdd m j₁) 0 - (t : ℝ) := by
        simp [L₂, Schwinger.timeVector, sub_eq_add_neg]
      rw [h2'] at h2
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property
      have h0le : δ ≤ ‖(X (Fin.natAdd m j₁) - X (Fin.castAdd n i₂)) 0‖ := by
        change δ ≤ ‖X (Fin.natAdd m j₁) 0 - X (Fin.castAdd n i₂) 0‖
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      exact h0le.trans (PiLp.norm_apply_le (X (Fin.natAdd m j₁) - X (Fin.castAdd n i₂)) 0)
    · have hj : j₁ ≠ j₂ := fun h => hab (congrArg (Fin.natAdd m) h)
      have hsep := hg_sep (L₂ X) hX₂ j₁ j₂ hj
      have heq : L₂ X j₁ - L₂ X j₂ = X (Fin.natAdd m j₁) - X (Fin.natAdd m j₂) := by
        dsimp [L₂]; abel
      rwa [heq] at hsep

/-- Scalar `L₀`-periodic wrap-around sample demonstrating non-contradiction of the half-torus
restriction `2 * n ≤ L₀` (paired with `periodic_eq_zero_of_all_nat_exp_decay` below). -/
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

private noncomputable def su2LieLinear : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![-Complex.I * (v 2 : ℂ), -(v 1 : ℂ) - Complex.I * (v 0 : ℂ);
    (v 1 : ℂ) - Complex.I * (v 0 : ℂ), Complex.I * (v 2 : ℂ)]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

private lemma su2LieLinear_injective : Function.Injective su2LieLinear := by
  intro v w h
  have h01 := congr_fun (congr_fun h 0) 1
  have h11 := congr_fun (congr_fun h 1) 1
  have hv0 : v 0 = w 0 := by
    have hi := congrArg Complex.im h01; simp [su2LieLinear] at hi; linarith
  have hv1 : v 1 = w 1 := by
    have hr := congrArg Complex.re h01; simp [su2LieLinear] at hr; linarith
  have hv2 : v 2 = w 2 := by
    have hi := congrArg Complex.im h11; simp [su2LieLinear] at hi; linarith
  funext k; fin_cases k
  · exact hv0
  · exact hv1
  · exact hv2

private def su2Cross2 (v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (v 1 * w 2 - v 2 * w 1), 2 * (v 2 * w 0 - v 0 * w 2), 2 * (v 0 * w 1 - v 1 * w 0)]

private lemma su2LieLinear_comm (v w : Fin 3 → ℝ) :
    su2LieLinear v * su2LieLinear w - su2LieLinear w * su2LieLinear v =
      su2LieLinear (su2Cross2 v w) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2LieLinear, su2Cross2] <;>
    apply Complex.ext <;> simp <;> ring

/-- Exact 1-loop Lie-algebra slope witness for `SUN 2` in its fundamental unitary representation,
confirming `IsOneLoopSlopeG (CompactGraph.sunUnitaryInclusion 2) (oneLoopSlopeSUN 2)`. -/
theorem isOneLoopSlopeG_sun2 :
    IsOneLoopSlopeG (CompactGraph.sunUnitaryInclusion 2) (oneLoopSlopeSUN 2) := by
  let 𝔤 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) := LinearMap.range su2LieLinear
  have hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤 := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨su2Cross2 v w, (su2LieLinear_comm v w).symm⟩
  refine ⟨𝔤, hLie, ?_, ?_, ?_⟩
  · intro X
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v = 0
      · subst hv
        refine ⟨fun _ => 1, continuous_const, rfl, fun i j => ?_⟩
        rw [map_zero]
        simpa [CompactGraph.sunUnitaryInclusion] using
          hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
      · have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
          by_contra hle; push Not at hle
          have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          apply hv; funext k; fin_cases k
          · exact hv0
          · exact hv1
          · exact hv2
        set r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
        have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt hsq_pos.le
        have hunit (t : ℝ) : ‖mk4 (Real.cos (r * t)) (Real.sin (r * t) * (v 0 / r))
            (Real.sin (r * t) * (v 1 / r)) (Real.sin (r * t) * (v 2 / r))‖ = 1 := by
          refine norm_mk4_one ?_
          have hdiv : (v 0 / r) ^ 2 + (v 1 / r) ^ 2 + (v 2 / r) ^ 2 = 1 := by
            rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
          linear_combination Real.cos_sq_add_sin_sq (r * t) + Real.sin (r * t) ^ 2 * hdiv
        let γ : ℝ → SUN 2 := fun t => qToSU2
          (mk4 (Real.cos (r * t)) (Real.sin (r * t) * (v 0 / r))
            (Real.sin (r * t) * (v 1 / r)) (Real.sin (r * t) * (v 2 / r))) (hunit t)
        have hγ_cont : Continuous γ :=
          continuous_induced_rng.mpr (continuous_matrix fun i j => by
            fin_cases i <;> fin_cases j <;> dsimp [γ, qToSU2, qToMat] <;> fun_prop)
        have hγ0 : γ 0 = 1 := by
          apply Subtype.ext
          ext i j; fin_cases i <;> fin_cases j <;> simp [γ, qToSU2, qToMat]
        have hlin : HasDerivAt (fun t : ℝ => r * t) r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
        have hdc : HasDerivAt (fun t : ℝ => ((Real.cos (r * t) : ℝ) : ℂ)) 0 0 := by
          have h1 : HasDerivAt (fun t : ℝ => Real.cos (r * t)) (-Real.sin (r * 0) * r) 0 :=
            HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_cos (r * 0)) hlin
          have h0 : -Real.sin (r * 0) * r = 0 := by simp
          rw [h0] at h1
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
        have hds (k : Fin 3) :
            HasDerivAt (fun t : ℝ => ((Real.sin (r * t) * (v k / r) : ℝ) : ℂ)) (v k : ℂ) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => Real.sin (r * t) * (v k / r))
              ((Real.cos (r * 0) * r) * (v k / r)) 0 :=
            (HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin (r * 0)) hlin).mul_const (v k / r)
          have hval : (Real.cos (r * 0) * r) * (v k / r) = v k := by
            simp only [mul_zero, Real.cos_zero, one_mul]
            exact mul_div_cancel₀ (v k) hr_pos.ne'
          rw [hval] at h1
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
        refine ⟨γ, hγ_cont, hγ0, fun i j => ?_⟩
        fin_cases i <;> fin_cases j
        · convert hdc.sub ((hds 2).const_mul Complex.I) using 1
          · funext t; dsimp [CompactGraph.sunUnitaryInclusion, γ, qToSU2, qToMat]
          · simp [su2LieLinear]
        · convert (hds 1).neg.sub ((hds 0).const_mul Complex.I) using 1
          · funext t; dsimp [CompactGraph.sunUnitaryInclusion, γ, qToSU2, qToMat]
          · simp [su2LieLinear]
        · convert (hds 1).sub ((hds 0).const_mul Complex.I) using 1
          · funext t; dsimp [CompactGraph.sunUnitaryInclusion, γ, qToSU2, qToMat]
          · simp [su2LieLinear]
        · convert hdc.add ((hds 2).const_mul Complex.I) using 1
          · funext t; dsimp [CompactGraph.sunUnitaryInclusion, γ, qToSU2, qToMat]
          · simp [su2LieLinear]
    · rintro ⟨γ, _, hγ0, hd⟩
      have hd' (i j : Fin 2) : HasDerivAt (fun t : ℝ => (γ t).1 i j) (X i j) 0 := hd i j
      have hd_star (i j : Fin 2) :
          HasDerivAt (fun t : ℝ => star ((γ t).1 i j)) (star (X i j)) 0 :=
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd' i j))
      have h0_mat : (γ 0).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val hγ0
      have hskew (i j : Fin 2) : star (X j i) + X i j = 0 := by
        have hunit_t (t : ℝ) :
            star ((γ t).1 0 i) * (γ t).1 0 j + star ((γ t).1 1 i) * (γ t).1 1 j =
              (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
          have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp (γ t).2.1) i) j
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using hu
        have hderiv1 := ((hd_star 0 i).mul (hd' 0 j)).add ((hd_star 1 i).mul (hd' 1 j))
        have hderiv0 : HasDerivAt
            (fun t : ℝ => star ((γ t).1 0 i) * (γ t).1 0 j + star ((γ t).1 1 i) * (γ t).1 1 j) 0 0 := by
          simpa only [funext hunit_t] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
        have heq := hderiv1.unique hderiv0
        rw [h0_mat] at heq
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, add_comm] at heq ⊢ <;> exact heq
      have htr0 : X 0 0 + X 1 1 = 0 := by
        have hdet_t (t : ℝ) :
            (γ t).1 0 0 * (γ t).1 1 1 - (γ t).1 0 1 * (γ t).1 1 0 = (1 : ℂ) := by
          have hd1 := (Matrix.mem_specialUnitaryGroup_iff.mp (γ t).2).2
          simpa [Matrix.det_fin_two] using hd1
        have hderiv1 := ((hd' 0 0).mul (hd' 1 1)).sub ((hd' 0 1).mul (hd' 1 0))
        have hderiv0 : HasDerivAt
            (fun t : ℝ => (γ t).1 0 0 * (γ t).1 1 1 - (γ t).1 0 1 * (γ t).1 1 0) 0 0 := by
          simpa only [funext hdet_t] using hasDerivAt_const (0 : ℝ) (1 : ℂ)
        have heq := hderiv1.unique hderiv0
        rw [h0_mat] at heq
        simpa using heq
      refine ⟨![-(X 0 1).im, -(X 0 1).re, -(X 0 0).im], ?_⟩
      have hs00 := hskew 0 0
      have hs01 := hskew 0 1
      have h00_re : (X 0 0).re = 0 := by
        have h := congrArg Complex.re hs00; simp at h; linarith
      have h11_re : (X 1 1).re = 0 := by
        have h := congrArg Complex.re htr0; simp [h00_re] at h; linarith
      have h11_im : (X 1 1).im = -(X 0 0).im := by
        have h := congrArg Complex.im htr0; simp at h; linarith
      have h10_re : (X 1 0).re = -(X 0 1).re := by
        have h := congrArg Complex.re hs01; simp at h; linarith
      have h10_im : (X 1 0).im = (X 0 1).im := by
        have h := congrArg Complex.im hs01; simp at h; linarith
      ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;> simp [su2LieLinear, h00_re, h11_re, h11_im, h10_re, h10_im]
  · refine ⟨su2LieLinear ![0, 0, 1], ⟨![0, 0, 1], rfl⟩, fun h0 => ?_⟩
    have h11 := congrArg Complex.im (congr_fun (congr_fun h0 1) 1)
    simp [su2LieLinear] at h11
  · intro X
    obtain ⟨v, hv⟩ := X.2
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] 𝔤 := LinearEquiv.ofInjective su2LieLinear su2LieLinear_injective
    have he_apply (w : Fin 3 → ℝ) : (e w : Matrix (Fin 2) (Fin 2) ℂ) = su2LieLinear w := rfl
    have hX_eq : X = e v := Subtype.ext hv.symm
    let ad2 : 𝔤 →ₗ[ℝ] 𝔤 :=
      (lieAdjointSubmodule 𝔤 hLie X).comp (lieAdjointSubmodule 𝔤 hLie X)
    have hconj_apply (w : Fin 3 → ℝ) :
        (e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) w = su2Cross2 v (su2Cross2 v w) := by
      apply e.injective
      apply Subtype.ext
      have hsymm : e ((e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) w) = ad2 (e w) :=
        e.apply_symm_apply (ad2 (e w))
      rw [hsymm]
      change (ad2 (e w)).1 = su2LieLinear (su2Cross2 v (su2Cross2 v w))
      dsimp [ad2, lieAdjointSubmodule]
      rw [hX_eq, he_apply, he_apply, su2LieLinear_comm, su2LieLinear_comm]
    have htr_ad : LinearMap.trace ℝ 𝔤 ad2 = -8 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      have hc := LinearMap.trace_conj' ad2 e.symm
      change LinearMap.trace ℝ (Fin 3 → ℝ) (e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) =
        LinearMap.trace ℝ 𝔤 ad2 at hc
      rw [← hc, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
        Pi.basisFun_repr, hconj_apply, Fin.sum_univ_three]
      simp [su2Cross2]
      ring
    have htr_mat : (X.1 * X.1).trace.re = -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      rw [← hv]
      simp [su2LieLinear, Matrix.trace, Fin.sum_univ_two]
      ring
    change -(LinearMap.trace ℝ 𝔤 ad2) =
      (24 * Real.pi ^ 2 / (11 * (2 : ℝ))) * oneLoopSlopeSUN 2 * (-(X.1 * X.1).trace.re)
    rw [htr_ad, htr_mat]
    unfold oneLoopSlopeSUN
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi]
    ring

/-- Conditional implication showing that a proof of `Claim.yangMills4DMassGapSU2` witnesses the
`G = SUN 2` conclusion of `Claim.yangMills4DMassGap` (via `b₀ = oneLoopSlopeSUN 2` and
`isOneLoopSlopeG_sun2`). -/
theorem witness_claim_sun2_of_su2 (h : Claim.yangMills4DMassGapSU2) :
    ∃ (d : ℕ) (hd : 2 ≤ d) (ρ : SUN 2 →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ),
      Function.Injective ρ ∧ HasYangMills4DMassGapWithRep (SUN 2) d hd ρ hρ :=
  ⟨2, le_rfl, CompactGraph.sunUnitaryInclusion 2, CompactGraph.continuous_sunUnitaryInclusion 2,
    CompactGraph.injective_sunUnitaryInclusion 2, ⟨oneLoopSlopeSUN 2, isOneLoopSlopeG_sun2, h⟩⟩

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

/-- Elementary and generalized-free Gaussian Wick fields (whose 3-point and 4-point correlations
factor through 1-point and 2-point data) fail `NotWickGaussianOffDiagonal`. -/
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

/-! ## 3. `siteReflectConfig` Intertwining, `HasReflectedDoubleOffDiagLimit` Regressions & Concrete `SUN 2` Opposite-Parity Exclusion -/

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

theorem plaquettePlaneRaw_shifted_reflection {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) {ν : Fin 4} (hν : (0 : Fin 4) < ν) (u : LinkField G) :
    plaquettePlaneRaw ρ 0 ν (latticeTranslate (timeSite (-1) 0) (reflection u)) =
      plaquettePlaneRaw ρ 0 ν u := by
  have h := plaquettePlaneRaw_reflection ρ hν (reflection u)
  simp only [↓reduceIte] at h
  rw [reflection_involutive u] at h
  exact h.symm

lemma continuous_plaquettePlaneRaw {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (μ ν : Fin 4) : Continuous (plaquettePlaneRaw ρ μ ν) := by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  unfold plaquettePlaneRaw plaquetteHolonomyZ4
  exact continuous_const.sub ((hcT.comp (hρ.comp (by fun_prop))).div_const _)

lemma continuous_plaquetteScalarRaw {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) :
    Continuous (plaquetteScalarRaw ρ) := by
  unfold plaquetteScalarRaw
  refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simpa [h] using continuous_plaquettePlaneRaw ρ hρ μ ν
  · simpa [h] using continuous_const

/-- General partner-defect criterion for `HasReflectedDoubleOffDiagLimit`: if `O'` converges
off-diagonally to `F'` along `φ` and replacing `Sum.inr l` (`reflectedPartnerObs O'`) by
`O' (refl l)` introduces a vanishing off-diagonal defect as `k → ∞` (e.g. a 1-lattice-step
translation `a_{φ k} → 0`), then `HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F'` holds. -/
theorem hasReflectedDoubleOffDiagLimit_of_partnerDefectZero {G Label' : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (O' : ℕ → Label' → C(LinkField G, ℂ)) (φ : ℕ → ℕ) (F' : Schwinger.Family Label')
    (refl : Label' → Label')
    (hlim : ∀ n (w : Fin n → Label') (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (O' (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f)))
    (hdef : ∀ n (w : Fin n → Label' ⊕ Label') (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k =>
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (reflectedDoubleObs O' (φ k)) (a (φ k)) n w f -
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (O' (φ k)) (a (φ k)) n (Sum.elim id refl ∘ w) f) atTop (𝓝 0)) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F' := by
  refine ⟨fun n w => F' n (Sum.elim id refl ∘ w), fun _ _ _ _ => rfl, fun n w f hf => ?_⟩
  let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
  simpa using (hdef n w f hf).add (hlim n (Sum.elim id refl ∘ w) f hf)

/-- Zero-shift reflection covariance (`reflectedPartnerObs O' k l = O' k (refl l)`) unconditionally
implies `HasReflectedDoubleOffDiagLimit` from off-diagonal convergence of `O'` alone. -/
theorem hasReflectedDoubleOffDiagLimit_of_zeroShiftEq {G Label' : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (O' : ℕ → Label' → C(LinkField G, ℂ)) (φ : ℕ → ℕ) (F' : Schwinger.Family Label')
    (refl : Label' → Label')
    (hrefl : ∀ k l u, star (O' k l (reflection u)) = O' k (refl l) u)
    (hlim : ∀ n (w : Fin n → Label') (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (O' (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f))) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr O' φ F' := by
  refine hasReflectedDoubleOffDiagLimit_of_partnerDefectZero ρ hρ hTr O' φ F' refl hlim
    (fun n w f _ => ?_)
  have heq (k : ℕ) : reflectedDoubleObs O' (φ k) = O' (φ k) ∘ Sum.elim id refl := by
    funext s; cases s with
    | inl l => rfl
    | inr l => ext u; exact hrefl (φ k) l u
  have hS (k : ℕ) :
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (reflectedDoubleObs O' (φ k)) (a (φ k)) n w f -
      latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (O' (φ k)) (a (φ k)) n (Sum.elim id refl ∘ w) f = 0 := by
    let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
    rw [heq k]
    change latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (O' (φ k) ∘ Sum.elim id refl) (a (φ k)) n w f -
      latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (O' (φ k) ∘ Sum.elim id refl) (a (φ k)) n w f = 0
    exact sub_self _
  simp [hS]

abbrev CurvaturePlaneIdx : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Site-reflection-symmetric curvature plane stencil (`½(P_{0ν}(0) + P_{0ν}(-e₀))` on electric
planes, `P_{μν}(0)` on magnetic planes), fixed identically at site `0` under `reflection`. -/
noncomputable def siteCenteredPlaneRaw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν : Fin 4) (u : LinkField G) : ℝ :=
  if μ = 0 then
    (plaquettePlaneRaw ρ μ ν u + plaquettePlaneRaw ρ μ ν (latticeTranslate (timeSite (-1) 0) u)) / 2
  else plaquettePlaneRaw ρ μ ν u

theorem siteCenteredPlaneRaw_reflection {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) {μ ν : Fin 4} (hμν : μ < ν) (u : LinkField G) :
    siteCenteredPlaneRaw ρ μ ν (reflection u) = siteCenteredPlaneRaw ρ μ ν u := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [siteCenteredPlaneRaw, ↓reduceIte, plaquettePlaneRaw_reflection ρ hμν u,
      plaquettePlaneRaw_shifted_reflection ρ hμν u]
    ring
  · simp only [siteCenteredPlaneRaw, hμ0, ↓reduceIte, plaquettePlaneRaw_reflection ρ hμν u,
      latticeTranslate_zero]

noncomputable def siteCenteredScalarRaw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (u : LinkField G) : ℝ :=
  ∑ p : CurvaturePlaneIdx, siteCenteredPlaneRaw ρ p.1.1 p.1.2 u

lemma continuous_siteCenteredPlaneRaw {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (μ ν : Fin 4) : Continuous (siteCenteredPlaneRaw ρ μ ν) := by
  unfold siteCenteredPlaneRaw
  by_cases h : μ = 0
  · simp only [h, ↓reduceIte]
    exact ((continuous_plaquettePlaneRaw ρ hρ 0 ν).add
      ((continuous_plaquettePlaneRaw ρ hρ 0 ν).comp (continuous_latticeTranslate _))).div_const _
  · simpa [h] using continuous_plaquettePlaneRaw ρ hρ μ ν

noncomputable def siteCenteredScalarUnitObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z c : ℕ → ℝ) (k : ℕ) (_ : Unit) : C(LinkField G, ℂ) :=
  ⟨fun u => ((Z k * siteCenteredScalarRaw ρ u - c k : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_const.mul
      (continuous_finsetSum _ fun p _ => continuous_siteCenteredPlaneRaw ρ hρ p.1.1 p.1.2)).sub continuous_const)⟩

/-- Positive Regression 1a (Unconditional): single-label site-centered `Tr F²` scalar curvature on
`Label' = Unit` satisfies `HasReflectedDoubleOffDiagLimit` directly from its off-diagonal limit. -/
theorem hasReflectedDoubleOffDiagLimit_siteCenteredScalarUnit {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z c : ℕ → ℝ) (φ : ℕ → ℕ) (F' : Schwinger.Family Unit)
    (hlim : ∀ n (w : Fin n → Unit) (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (siteCenteredScalarUnitObs ρ hρ Z c (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f))) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr (siteCenteredScalarUnitObs ρ hρ Z c) φ F' :=
  hasReflectedDoubleOffDiagLimit_of_zeroShiftEq ρ hρ hTr _ φ F' id (fun k _ u => by
    simp only [siteCenteredScalarUnitObs, ContinuousMap.coe_mk, Complex.star_def,
      Complex.conj_ofReal]
    congr 2; congr 1; unfold siteCenteredScalarRaw
    exact Finset.sum_congr rfl fun p _ => siteCenteredPlaneRaw_reflection ρ p.2 u) hlim

noncomputable def siteCenteredMixedPlaneObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z₁ Z₂ c : ℕ → CurvaturePlaneIdx → ℝ) (k : ℕ) (p : CurvaturePlaneIdx) : C(LinkField G, ℂ) :=
  ⟨fun u => ((Z₁ k p * siteCenteredPlaneRaw ρ p.1.1 p.1.2 u +
      Z₂ k p * siteCenteredScalarRaw ρ u - c k p : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (((continuous_const.mul
      (continuous_siteCenteredPlaneRaw ρ hρ p.1.1 p.1.2)).add (continuous_const.mul
      (continuous_finsetSum _ fun q _ => continuous_siteCenteredPlaneRaw ρ hρ q.1.1 q.1.2))).sub continuous_const)⟩

/-- Positive Regression 2a (Unconditional): all 6 curvature planes with arbitrary `k`-varying
mixing ratios `Z₂(k, p) / Z₁(k, p)` and arbitrary independent centerings `c(k, p)` satisfy
`HasReflectedDoubleOffDiagLimit` directly from their off-diagonal limit. -/
theorem hasReflectedDoubleOffDiagLimit_siteCenteredMixedPlanes {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z₁ Z₂ c : ℕ → CurvaturePlaneIdx → ℝ) (φ : ℕ → ℕ) (F' : Schwinger.Family CurvaturePlaneIdx)
    (hlim : ∀ n (w : Fin n → CurvaturePlaneIdx) (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (siteCenteredMixedPlaneObs ρ hρ Z₁ Z₂ c (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f))) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr (siteCenteredMixedPlaneObs ρ hρ Z₁ Z₂ c) φ F' :=
  hasReflectedDoubleOffDiagLimit_of_zeroShiftEq ρ hρ hTr _ φ F' id (fun k p u => by
    simp only [siteCenteredMixedPlaneObs, ContinuousMap.coe_mk, Complex.star_def,
      Complex.conj_ofReal, siteCenteredPlaneRaw_reflection ρ p.2 u]
    have hsc : siteCenteredScalarRaw ρ (reflection u) = siteCenteredScalarRaw ρ u := by
      unfold siteCenteredScalarRaw
      exact Finset.sum_congr rfl fun q _ => siteCenteredPlaneRaw_reflection ρ q.2 u
    rw [hsc]; rfl) hlim

/-- Raw corner-anchored single-label `plaquetteScalarRaw` observable on `Label' = Unit`. -/
noncomputable def scalarOnlyObs {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z c : ℕ → ℝ) (k : ℕ) (_ : Unit) : C(LinkField G, ℂ) :=
  ⟨fun u => ((Z k * plaquetteScalarRaw ρ u - c k : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_plaquetteScalarRaw ρ hρ)).sub continuous_const)⟩

private lemma plaquetteScalarRaw_eq_sum_idx {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (u : LinkField G) :
    plaquetteScalarRaw ρ u = ∑ p : CurvaturePlaneIdx, plaquettePlaneRaw ρ p.1.1 p.1.2 u := by
  unfold plaquetteScalarRaw
  rw [← Finset.sum_product', ← Finset.sum_filter,
    ← Finset.sum_coe_sort (s := (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin 4 × Fin 4 => q.1 < q.2))]
  refine Finset.sum_bij (fun p _ => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (congrArg (fun x : CurvaturePlaneIdx => x.1) h))
    (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, b.2⟩⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

/-- Exact 1-lattice-step electric time-shift difference for single-label `scalarOnlyObs` under
reflection (independent of the centering constant `c k`). -/
theorem reflectedPartnerObs_scalarOnlyObs_sub {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z c : ℕ → ℝ) (k : ℕ) (u : LinkField G) :
    reflectedPartnerObs (scalarOnlyObs ρ hρ Z c) k () u - scalarOnlyObs ρ hρ Z c k () u =
      ((Z k * ∑ p : CurvaturePlaneIdx,
        (plaquettePlaneRaw ρ p.1.1 p.1.2 (latticeTranslate (if p.1.1 = 0 then timeSite (-1) 0 else 0) u) -
          plaquettePlaneRaw ρ p.1.1 p.1.2 u) : ℝ) : ℂ) := by
  change star (scalarOnlyObs ρ hρ Z c k () (reflection u)) - scalarOnlyObs ρ hρ Z c k () u = _
  simp only [scalarOnlyObs, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal]
  rw [plaquetteScalarRaw_eq_sum_idx ρ (reflection u), plaquetteScalarRaw_eq_sum_idx ρ u]
  have hr : ∑ p : CurvaturePlaneIdx, plaquettePlaneRaw ρ p.1.1 p.1.2 (reflection u) =
      ∑ p : CurvaturePlaneIdx,
        plaquettePlaneRaw ρ p.1.1 p.1.2 (latticeTranslate (if p.1.1 = 0 then timeSite (-1) 0 else 0) u) :=
    Finset.sum_congr rfl fun p _ => plaquettePlaneRaw_reflection ρ p.2 u
  rw [hr, Finset.sum_sub_distrib]
  push_cast; ring

/-- Positive Regression 1b: raw corner-anchored `scalarOnlyObs` (`plaquetteScalarRaw` alone on
`Label' = Unit`) satisfies `HasReflectedDoubleOffDiagLimit` whenever the 1-lattice-step electric
time-shift defect vanishes off-diagonally as `a_{φ k} → 0`. -/
theorem hasReflectedDoubleOffDiagLimit_scalarOnlyObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z c : ℕ → ℝ) (φ : ℕ → ℕ) (F' : Schwinger.Family Unit)
    (hlim : ∀ n (w : Fin n → Unit) (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (scalarOnlyObs ρ hρ Z c (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f)))
    (hshift : ∀ n (w : Fin n → Unit ⊕ Unit) (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k =>
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (reflectedDoubleObs (scalarOnlyObs ρ hρ Z c) (φ k)) (a (φ k)) n w f -
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (scalarOnlyObs ρ hρ Z c (φ k)) (a (φ k)) n (fun _ => ()) f) atTop (𝓝 0)) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr (scalarOnlyObs ρ hρ Z c) φ F' :=
  hasReflectedDoubleOffDiagLimit_of_partnerDefectZero ρ hρ hTr _ φ F' id hlim fun n w f hf => by
    have hw : (Sum.elim id id ∘ w) = (fun _ : Fin n => ()) := funext fun _ => Subsingleton.elim _ _
    rw [hw]; exact hshift n w f hf

/-- Raw corner-anchored 6-plane curvature family matching `FixedStencilCurvatureLimit.all_planes`
with arbitrary `k`-varying `Z₁(k, p), Z₂(k, p)` and arbitrary independent centerings `c(k, p)`. -/
noncomputable def mixedPlaneObs {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z₁ Z₂ c : ℕ → CurvaturePlaneIdx → ℝ) (k : ℕ) (p : CurvaturePlaneIdx) : C(LinkField G, ℂ) :=
  ⟨fun u => ((Z₁ k p * plaquettePlaneRaw ρ p.1.1 p.1.2 u +
      Z₂ k p * plaquetteScalarRaw ρ u - c k p : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (((continuous_const.mul
      (continuous_plaquettePlaneRaw ρ hρ p.1.1 p.1.2)).add (continuous_const.mul
      (continuous_plaquetteScalarRaw ρ hρ))).sub continuous_const)⟩

theorem reflectedPartnerObs_mixedPlaneObs_sub {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z₁ Z₂ c : ℕ → CurvaturePlaneIdx → ℝ) (k : ℕ) (p : CurvaturePlaneIdx) (u : LinkField G) :
    reflectedPartnerObs (mixedPlaneObs ρ hρ Z₁ Z₂ c) k p u - mixedPlaneObs ρ hρ Z₁ Z₂ c k p u =
      ((Z₁ k p * (plaquettePlaneRaw ρ p.1.1 p.1.2 (latticeTranslate (if p.1.1 = 0 then timeSite (-1) 0 else 0) u) -
          plaquettePlaneRaw ρ p.1.1 p.1.2 u) +
        Z₂ k p * ∑ q : CurvaturePlaneIdx,
          (plaquettePlaneRaw ρ q.1.1 q.1.2 (latticeTranslate (if q.1.1 = 0 then timeSite (-1) 0 else 0) u) -
            plaquettePlaneRaw ρ q.1.1 q.1.2 u) : ℝ) : ℂ) := by
  change star (mixedPlaneObs ρ hρ Z₁ Z₂ c k p (reflection u)) - mixedPlaneObs ρ hρ Z₁ Z₂ c k p u = _
  simp only [mixedPlaneObs, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal,
    plaquettePlaneRaw_reflection ρ p.2 u]
  rw [plaquetteScalarRaw_eq_sum_idx ρ (reflection u), plaquetteScalarRaw_eq_sum_idx ρ u]
  have hr : ∑ q : CurvaturePlaneIdx, plaquettePlaneRaw ρ q.1.1 q.1.2 (reflection u) =
      ∑ q : CurvaturePlaneIdx,
        plaquettePlaneRaw ρ q.1.1 q.1.2 (latticeTranslate (if q.1.1 = 0 then timeSite (-1) 0 else 0) u) :=
    Finset.sum_congr rfl fun q _ => plaquettePlaneRaw_reflection ρ q.2 u
  rw [hr, Finset.sum_sub_distrib]
  push_cast; ring

/-- Positive Regression 2b: raw corner-anchored 6-plane curvature family `mixedPlaneObs` with
arbitrary `k`-varying `Z₂(k, p)/Z₁(k, p)` and arbitrary independent centerings `c(k, p)` satisfies
`HasReflectedDoubleOffDiagLimit` whenever 1-lattice-step electric shift defects vanish off-diagonally. -/
theorem hasReflectedDoubleOffDiagLimit_mixedPlaneObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z₁ Z₂ c : ℕ → CurvaturePlaneIdx → ℝ) (φ : ℕ → ℕ) (F' : Schwinger.Family CurvaturePlaneIdx)
    (hlim : ∀ n (w : Fin n → CurvaturePlaneIdx) (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (mixedPlaneObs ρ hρ Z₁ Z₂ c (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f)))
    (hshift : ∀ n (w : Fin n → CurvaturePlaneIdx ⊕ CurvaturePlaneIdx) (f : Schwinger.Test n),
      UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k =>
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (reflectedDoubleObs (mixedPlaneObs ρ hρ Z₁ Z₂ c) (φ k)) (a (φ k)) n w f -
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (mixedPlaneObs ρ hρ Z₁ Z₂ c (φ k)) (a (φ k)) n (Sum.elim id id ∘ w) f) atTop (𝓝 0)) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr (mixedPlaneObs ρ hρ Z₁ Z₂ c) φ F' :=
  hasReflectedDoubleOffDiagLimit_of_partnerDefectZero ρ hρ hTr _ φ F' id hlim hshift

/-! ### Concrete `SUN 2` Odd Local Observable & Growing-`Z_k` Opposite-Parity Exclusion -/

theorem plaquettePlaneRaw_gaugeTransformZ4 {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν : Fin 4) (g : SiteZ4 → G) (u : LinkField G) :
    plaquettePlaneRaw ρ μ ν (gaugeTransformZ4 g u) = plaquettePlaneRaw ρ μ ν u := by
  have hcomm : shiftSiteZ4 (shiftSiteZ4 0 μ) ν = shiftSiteZ4 (shiftSiteZ4 0 ν) μ := by
    by_cases h : μ = ν
    · subst h; rfl
    · ext α
      by_cases hαμ : α = μ
      · subst hαμ; simp [shiftSiteZ4, Function.update_of_ne h]
      · by_cases hαν : α = ν
        · subst hαν; simp [shiftSiteZ4, Function.update_of_ne (Ne.symm h)]
        · simp [shiftSiteZ4, Function.update_of_ne hαμ, Function.update_of_ne hαν]
  have hhol : plaquetteHolonomyZ4 (gaugeTransformZ4 g u) 0 μ ν =
      g 0 * plaquetteHolonomyZ4 u 0 μ ν * (g 0)⁻¹ := by
    unfold plaquetteHolonomyZ4 gaugeTransformZ4
    dsimp only
    rw [hcomm]; group
  have hmul_inv (x : G) : (ρ x⁻¹).1 * (ρ x).1 = 1 := by
    have hx : ρ x⁻¹ * ρ x = 1 := by rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
    exact congrArg Subtype.val hx
  have htr : ((ρ (g 0 * plaquetteHolonomyZ4 u 0 μ ν * (g 0)⁻¹)).1.trace).re =
      ((ρ (plaquetteHolonomyZ4 u 0 μ ν)).1.trace).re := by
    have hm : (ρ (g 0 * plaquetteHolonomyZ4 u 0 μ ν * (g 0)⁻¹)).1 =
        (ρ (g 0)).1 * ((ρ (plaquetteHolonomyZ4 u 0 μ ν)).1 * (ρ (g 0)⁻¹).1) := by
      simp [map_mul, Matrix.mul_assoc]
    rw [hm, Matrix.trace_mul_comm, Matrix.mul_assoc, hmul_inv (g 0), Matrix.mul_one]
  unfold plaquettePlaneRaw
  rw [hhol, htr]

/-- Concrete gauge-invariant 7-link `SUN 2` time-reflection-odd local observable
`P_{01}(0) - P_{01}(-e₀)` (lattice time-difference of the `(0, 1)` electric plaquette). -/
noncomputable def electricTimeDiffSU2 : C(LinkField (SUN 2), ℝ) :=
  ⟨fun u => plaquettePlaneRaw (CompactGraph.sunUnitaryInclusion 2) 0 1 u -
      plaquettePlaneRaw (CompactGraph.sunUnitaryInclusion 2) 0 1 (latticeTranslate (timeSite (-1) 0) u),
    (continuous_plaquettePlaneRaw _ (CompactGraph.continuous_sunUnitaryInclusion 2) 0 1).sub
      ((continuous_plaquettePlaneRaw _ (CompactGraph.continuous_sunUnitaryInclusion 2) 0 1).comp
        (continuous_latticeTranslate _))⟩

theorem gaugeInvariant_electricTimeDiffSU2 :
    GaugeInvariant (fun u => (electricTimeDiffSU2 u : ℂ)) := by
  intro g u
  have htr_g : latticeTranslate (timeSite (-1) 0) (gaugeTransformZ4 g u) =
      gaugeTransformZ4 (fun x => g (x + timeSite (-1) 0)) (latticeTranslate (timeSite (-1) 0) u) := by
    funext ⟨x, μ⟩
    simp [latticeTranslate, gaugeTransformZ4, shiftSiteZ4_add_offset]
  simp only [electricTimeDiffSU2, ContinuousMap.coe_mk, htr_g,
    plaquettePlaneRaw_gaugeTransformZ4]

theorem dependsOn_electricTimeDiffSU2 :
    ∃ supp : Finset LinkZ4, DependsOn (fun u => (electricTimeDiffSU2 u : ℂ)) (supp : Set LinkZ4) := by
  classical
  refine ⟨{(0, 0), (shiftSiteZ4 0 0, 1), (shiftSiteZ4 0 1, 0), (0, 1),
    (0 + timeSite (-1) 0, 0), (shiftSiteZ4 0 0 + timeSite (-1) 0, 1),
    (shiftSiteZ4 0 1 + timeSite (-1) 0, 0), (0 + timeSite (-1) 0, 1)}, ?_⟩
  intro u v h
  have hmem (e : LinkZ4) (he : e ∈ ({(0, 0), (shiftSiteZ4 0 0, 1), (shiftSiteZ4 0 1, 0), (0, 1),
      (0 + timeSite (-1) 0, 0), (shiftSiteZ4 0 0 + timeSite (-1) 0, 1),
      (shiftSiteZ4 0 1 + timeSite (-1) 0, 0), (0 + timeSite (-1) 0, 1)} : Finset LinkZ4)) :
      u e = v e := h e he
  have h1 : plaquetteHolonomyZ4 u 0 0 1 = plaquetteHolonomyZ4 v 0 0 1 := by
    unfold plaquetteHolonomyZ4
    rw [hmem (0, 0) (by simp), hmem (shiftSiteZ4 0 0, 1) (by simp),
      hmem (shiftSiteZ4 0 1, 0) (by simp), hmem (0, 1) (by simp)]
  have h2 : plaquetteHolonomyZ4 (latticeTranslate (timeSite (-1) 0) u) 0 0 1 =
      plaquetteHolonomyZ4 (latticeTranslate (timeSite (-1) 0) v) 0 0 1 := by
    unfold plaquetteHolonomyZ4 latticeTranslate
    rw [hmem (0 + timeSite (-1) 0, 0) (by simp), hmem (shiftSiteZ4 0 0 + timeSite (-1) 0, 1) (by simp),
      hmem (shiftSiteZ4 0 1 + timeSite (-1) 0, 0) (by simp), hmem (0 + timeSite (-1) 0, 1) (by simp)]
  simp only [electricTimeDiffSU2, ContinuousMap.coe_mk, plaquettePlaneRaw, h1, h2]

theorem electricTimeDiffSU2_reflection (u : LinkField (SUN 2)) :
    electricTimeDiffSU2 (reflection u) = -electricTimeDiffSU2 u := by
  have h01 : (0 : Fin 4) < 1 := by decide
  simp only [electricTimeDiffSU2, ContinuousMap.coe_mk,
    plaquettePlaneRaw_reflection _ h01 u, ↓reduceIte,
    plaquettePlaneRaw_shifted_reflection _ h01 u]
  ring

theorem exists_electricTimeDiffSU2_eq_two :
    ∃ u₁ : LinkField (SUN 2), electricTimeDiffSU2 u₁ = 2 := by
  classical
  let u₁ : LinkField (SUN 2) := fun e => if e = (0, 0) then su2NegOne else 1
  refine ⟨u₁, ?_⟩
  have ne1 : ((shiftSiteZ4 0 0, (1 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h =>
    absurd (congrArg Prod.snd h) (by decide)
  have ne2 : ((shiftSiteZ4 0 1, (0 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h => by
    have h1 := congrArg (fun p : LinkZ4 => p.1 1) h
    simp [shiftSiteZ4] at h1
  have ne3 : (((0 : SiteZ4), (1 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h =>
    absurd (congrArg Prod.snd h) (by decide)
  have nez0 : ((timeSite (-1) 0, (0 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h => by
    have h0 := congrArg (fun p : LinkZ4 => p.1 0) h
    simp [timeSite] at h0
  have nez1 : ((shiftSiteZ4 0 0 + timeSite (-1) 0, (1 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h =>
    absurd (congrArg Prod.snd h) (by decide)
  have nez2 : ((shiftSiteZ4 0 1 + timeSite (-1) 0, (0 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h => by
    have h1 := congrArg (fun p : LinkZ4 => p.1 1) h
    simp [shiftSiteZ4, timeSite] at h1
  have nez3 : ((timeSite (-1) 0, (1 : Fin 4)) : LinkZ4) ≠ (0, 0) := fun h =>
    absurd (congrArg Prod.snd h) (by decide)
  have hhol0 : plaquetteHolonomyZ4 u₁ 0 0 1 = su2NegOne := by
    unfold plaquetteHolonomyZ4
    simp [u₁, ne1, ne2, ne3]
  have hholz : plaquetteHolonomyZ4 (latticeTranslate (timeSite (-1) 0) u₁) 0 0 1 = 1 := by
    unfold plaquetteHolonomyZ4 latticeTranslate
    simp [u₁, nez0, nez1, nez2, nez3]
  have htr_neg : ((CompactGraph.sunUnitaryInclusion 2 su2NegOne).1.trace).re = -2 := by
    simp [CompactGraph.sunUnitaryInclusion, Matrix.trace, su2NegOne]
  have htr_one : ((CompactGraph.sunUnitaryInclusion 2 1).1.trace).re = 2 := by
    simp [CompactGraph.sunUnitaryInclusion, Matrix.trace]
  simp only [electricTimeDiffSU2, ContinuousMap.coe_mk, plaquettePlaneRaw, hhol0, hholz,
    htr_neg, htr_one]
  norm_num

lemma integrable_mul_latticeCorrelation {G Label : Type} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) {n : ℕ} (w : Fin n → Label) (f : Schwinger.Test n) :
    Integrable (fun x => f x * latticeCorrelation μ O a w x) volume := by
  let _ := Schwinger.testVolumeHasTemperateGrowth n
  refine (f.integrable.norm.mul_const (∏ j : Fin n, ‖O (w j)‖)).mono'
    (f.continuous.aestronglyMeasurable.mul (latticeCorrelation_memLp μ O a w).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa [latticeCorrelation] using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ fun _ =>
    (norm_prod _ _).le.trans <| Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousMap.norm_coe_le_norm _ _)

/-- The alternating sum over the doubled labels isolates the actual renormalized
odd two-point pairing. No lower bound on the bare observable is imposed. -/
theorem tendsto_odd_product_of_reflectedDouble {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Φeven : ℕ → C(LinkField G, ℝ)) (Φodd : C(LinkField G, ℝ))
    (heven : ∀ k u, Φeven k (reflection u) = Φeven k u)
    (hodd : ∀ u, Φodd (reflection u) = -Φodd u)
    (Z : ℕ → ℝ) (φ : ℕ → ℕ)
    (f : Schwinger.Test 2) (hf : UniformlyNonCoincident f)
    {F' : Schwinger.Family Unit} (hd : HasReflectedDoubleOffDiagLimit ρ hρ hTr
      (fun k (_ : Unit) => ⟨fun u => ((Φeven k u + Z k * Φodd u : ℝ) : ℂ),
        Complex.continuous_ofReal.comp ((Φeven k).continuous.add (continuous_const.mul Φodd.continuous))⟩)
      φ F') :
    let _ := hTr.neZero
    let _ : Fact (Continuous ρ) := ⟨hρ⟩
    ∃ z : ℂ, Tendsto (fun k => (Z (φ k) : ℂ) ^ 2 *
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (fun _ : Unit => ⟨fun u => (Φodd u : ℂ), Complex.continuous_ofReal.comp Φodd.continuous⟩)
          (a (φ k)) 2 (fun _ => ()) f) atTop (𝓝 z) := by
  let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
  let Obad (k : ℕ) (_ : Unit) : C(LinkField G, ℂ) :=
    ⟨fun u => ((Φeven k u + Z k * Φodd u : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((Φeven k).continuous.add (continuous_const.mul Φodd.continuous))⟩
  let Oodd (_ : Unit) : C(LinkField G, ℂ) :=
    ⟨fun u => (Φodd u : ℂ), Complex.continuous_ofReal.comp Φodd.continuous⟩
  let w2 (s₀ s₁ : Unit ⊕ Unit) : Fin 2 → Unit ⊕ Unit := fun i => if i = 0 then s₀ else s₁
  let p : Unit ⊕ Unit := Sum.inl ()
  let m : Unit ⊕ Unit := Sum.inr ()
  obtain ⟨F₂, _, hlim₂⟩ := hd
  have hcomb_lim : Tendsto (fun k =>
      let μk := periodicWilsonLaw ρ (L (φ k)) (β (φ k))
      let Dk := reflectedDoubleObs Obad (φ k)
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 p p) f -
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 p m) f -
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 m p) f +
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 m m) f) atTop
      (𝓝 (F₂ 2 (w2 p p) f - F₂ 2 (w2 p m) f - F₂ 2 (w2 m p) f + F₂ 2 (w2 m m) f)) :=
    (((hlim₂ 2 (w2 p p) f hf).sub (hlim₂ 2 (w2 p m) f hf)).sub (hlim₂ 2 (w2 m p) f hf)).add
      (hlim₂ 2 (w2 m m) f hf)
  have hcomb_eq (k : ℕ) :
      let μk := periodicWilsonLaw ρ (L (φ k)) (β (φ k))
      let Dk := reflectedDoubleObs Obad (φ k)
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 p p) f -
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 p m) f -
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 m p) f +
      latticeSchwinger μk Dk (a (φ k)) 2 (w2 m m) f =
      (((4 * (Z (φ k)) ^ 2 : ℝ) : ℂ)) *
        latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k))) Oodd (a (φ k)) 2 (fun _ => ()) f := by
    set μk := periodicWilsonLaw ρ (L (φ k)) (β (φ k))
    set Dk := reflectedDoubleObs Obad (φ k)
    set ak := a (φ k)
    have hcorr (x : Fin 2 → Schwinger.Euclidean4) :
        latticeCorrelation μk Dk ak (w2 p p) x -
        latticeCorrelation μk Dk ak (w2 p m) x -
        latticeCorrelation μk Dk ak (w2 m p) x +
        latticeCorrelation μk Dk ak (w2 m m) x =
        (((4 * (Z (φ k)) ^ 2 : ℝ) : ℂ)) * latticeCorrelation μk Oodd ak (fun _ => ()) x := by
      let prodOf (w : Fin 2 → Unit ⊕ Unit) (u : LinkField G) : ℂ :=
        ∏ j : Fin 2, Dk (w j) (latticeTranslate (fun μ₀ => ⌊x j μ₀ / ak⌋) u)
      have hi (w : Fin 2 → Unit ⊕ Unit) : Integrable (prodOf w) μk := by
        have hc_prod : Continuous (prodOf w) := continuous_finsetProd _ fun j _ =>
          (Dk (w j)).continuous.comp (continuous_latticeTranslate _)
        exact hc_prod.integrable_of_hasCompactSupport (.of_compactSpace _)
      unfold latticeCorrelation
      change ∫ u, prodOf (w2 p p) u ∂μk - ∫ u, prodOf (w2 p m) u ∂μk -
        ∫ u, prodOf (w2 m p) u ∂μk + ∫ u, prodOf (w2 m m) u ∂μk = _
      have hs1 := integral_sub (hi (w2 p p)) (hi (w2 p m))
      have hs2 := integral_sub ((hi (w2 p p)).sub (hi (w2 p m))) (hi (w2 m p))
      have ha3 := integral_add (((hi (w2 p p)).sub (hi (w2 p m))).sub (hi (w2 m p))) (hi (w2 m m))
      dsimp only [Pi.sub_apply, Pi.add_apply] at hs1 hs2 ha3
      rw [← hs1, ← hs2, ← ha3, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp [prodOf]
      rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      set u₀ := latticeTranslate (fun μ₀ => ⌊x 0 μ₀ / ak⌋) u
      set u₁ := latticeTranslate (fun μ₀ => ⌊x 1 μ₀ / ak⌋) u
      have hp (v : LinkField G) : Dk p v = ((Φeven (φ k) v + Z (φ k) * Φodd v : ℝ) : ℂ) := rfl
      have hm (v : LinkField G) : Dk m v = ((Φeven (φ k) v - Z (φ k) * Φodd v : ℝ) : ℂ) := by
        change star (Obad (φ k) () (reflection v)) = _
        simp only [Obad, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal,
          heven (φ k) v, hodd v]
        push_cast; ring
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [w2, ↓reduceIte, h10, hp, hm, Oodd, ContinuousMap.coe_mk]
      push_cast; ring
    simp only [latticeSchwinger_apply]
    have hI (w : Fin 2 → Unit ⊕ Unit) := integrable_mul_latticeCorrelation μk Dk ak w f
    have hS1 := integral_sub (hI (w2 p p)) (hI (w2 p m))
    have hS2 := integral_sub ((hI (w2 p p)).sub (hI (w2 p m))) (hI (w2 m p))
    have hA3 := integral_add (((hI (w2 p p)).sub (hI (w2 p m))).sub (hI (w2 m p))) (hI (w2 m m))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hS1 hS2 hA3
    change (∫ x, f x * latticeCorrelation μk Dk ak (w2 p p) x) -
        (∫ x, f x * latticeCorrelation μk Dk ak (w2 p m) x) -
        (∫ x, f x * latticeCorrelation μk Dk ak (w2 m p) x) +
        (∫ x, f x * latticeCorrelation μk Dk ak (w2 m m) x) =
      (((4 * (Z (φ k)) ^ 2 : ℝ) : ℂ)) * ∫ x, f x * latticeCorrelation μk Oodd ak (fun _ => ()) x
    rw [← hS1, ← hS2, ← hA3, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx := congrArg (fun z => f x * z) (hcorr x)
    linear_combination hx
  refine ⟨_, (hcomb_lim.div_const (4 : ℂ)).congr fun k => ?_⟩
  change _ / (4 : ℂ) = (Z (φ k) : ℂ) ^ 2 *
    latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k))) Oodd (a (φ k)) 2 (fun _ => ()) f
  rw [hcomb_eq k]
  push_cast
  ring

/-- Divergence of the product excludes the doubled limit, even if the bare pairing decays. -/
theorem not_hasReflectedDoubleOffDiagLimit_of_unbounded_odd {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Φeven : ℕ → C(LinkField G, ℝ)) (Φodd : C(LinkField G, ℝ))
    (heven : ∀ k u, Φeven k (reflection u) = Φeven k u)
    (hodd : ∀ u, Φodd (reflection u) = -Φodd u)
    (Z : ℕ → ℝ) (φ : ℕ → ℕ)
    (f : Schwinger.Test 2) (hf : UniformlyNonCoincident f)
    (hprod : let _ := hTr.neZero
      let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => (Z (φ k)) ^ 2 *
        ‖latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
          (fun _ : Unit => ⟨fun u => (Φodd u : ℂ), Complex.continuous_ofReal.comp Φodd.continuous⟩)
          (a (φ k)) 2 (fun _ => ()) f‖) atTop atTop)
    (F' : Schwinger.Family Unit) :
    ¬ HasReflectedDoubleOffDiagLimit ρ hρ hTr
      (fun k (_ : Unit) => ⟨fun u => ((Φeven k u + Z k * Φodd u : ℝ) : ℂ),
        Complex.continuous_ofReal.comp ((Φeven k).continuous.add (continuous_const.mul Φodd.continuous))⟩)
      φ F' := by
  intro hd
  obtain ⟨z, hz⟩ := tendsto_odd_product_of_reflectedDouble ρ hρ hTr Φeven Φodd heven hodd Z φ f hf hd
  apply not_tendsto_atTop_of_tendsto_nhds hz.norm
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hprod

/-! ## 4. Bochner Integrability of Multi-Time `OSWightmanLaplaceMatched` Slices (`arXiv:2612.40437` Audit) -/

private noncomputable def timeSliceLinear (n : ℕ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → Schwinger.Euclidean4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s j => Schwinger.timeVector (s j)
      map_add' := fun s t => funext fun j => Schwinger.timeVector_add (s j) (t j)
      map_smul' := fun c s => funext fun j => by
        ext μ; by_cases hμ : μ = 0 <;> simp [Schwinger.timeVector, EuclideanSpace.single, hμ] }

private lemma timeSlice_hasTemperateGrowth {n : ℕ} (x : Fin (n + 1) → Schwinger.Euclidean4) :
    Function.HasTemperateGrowth (fun s : Fin (n + 1) → ℝ => fun j => x j + Schwinger.timeVector (s j)) := by
  have heq : (fun s : Fin (n + 1) → ℝ => fun j => x j + Schwinger.timeVector (s j)) =
      fun s => x + timeSliceLinear n s := rfl
  rw [heq]
  exact (Function.HasTemperateGrowth.const x).add (timeSliceLinear n).hasTemperateGrowth

private lemma timeSlice_antilipschitz {n : ℕ} (x : Fin (n + 1) → Schwinger.Euclidean4) :
    AntilipschitzWith 1 (fun s : Fin (n + 1) → ℝ => fun j => x j + Schwinger.timeVector (s j)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  rw [Real.dist_eq, ← Schwinger.timeVector_norm (s j - t j)]
  have hsub : Schwinger.timeVector (s j - t j) =
      (x j + Schwinger.timeVector (s j)) - (x j + Schwinger.timeVector (t j)) := by
    ext μ; by_cases hμ : μ = 0 <;> simp [Schwinger.timeVector, EuclideanSpace.single, hμ]
  rw [hsub, ← dist_eq_norm]
  exact dist_le_pi_dist (fun k => x k + Schwinger.timeVector (s k))
    (fun k => x k + Schwinger.timeVector (t k)) j

private lemma integrable_schwartz_timeSlice {n : ℕ} (φ : Schwinger.Test (n + 1))
    (x : Fin (n + 1) → Schwinger.Euclidean4) :
    Integrable (fun s : Fin (n + 1) → ℝ => φ (fun j => x j + Schwinger.timeVector (s j))) volume := by
  let hHaar : (volume : Measure (Fin (n + 1) → ℝ)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  let _ : (volume : Measure (Fin (n + 1) → ℝ)).HasTemperateGrowth :=
    Measure.IsAddHaarMeasure.instHasTemperateGrowth
  let slice : 𝓢(Fin (n + 1) → ℝ, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (timeSlice_hasTemperateGrowth x)
      (timeSlice_antilipschitz x) φ
  exact slice.integrable

/-- Every Minkowski multi-time Fourier slice integrand in `OSWightmanLaplaceMatched` is genuinely
Bochner-integrable on `Fin (n + 1) → ℝ`, ruling out `¬ Integrable → ∫ = 0` vacuity. -/
theorem osWightmanLaplaceMatched_lhs_integrable {n : ℕ} (g : Schwinger.Test (n + 1))
    (E : Fin n → ℝ) (x : Fin (n + 1) → Schwinger.Euclidean4) :
    Integrable (fun s : Fin (n + 1) → ℝ => g (fun j => x j + Schwinger.timeVector (s j)) *
      Complex.exp (Complex.I * ((∑ r : Fin n, E r * (s r.succ - s r.castSucc) : ℝ) : ℂ))) volume := by
  have hI := (integrable_schwartz_timeSlice g x).norm
  have hCont : Continuous (fun s : Fin (n + 1) → ℝ =>
      g (fun j => x j + Schwinger.timeVector (s j)) *
        Complex.exp (Complex.I * ((∑ r : Fin n, E r * (s r.succ - s r.castSucc) : ℝ) : ℂ))) := by
    have hc1 : Continuous (fun s : Fin (n + 1) → ℝ => fun j => x j + Schwinger.timeVector (s j)) :=
      continuous_const.add (timeSliceLinear n).continuous
    refine (g.continuous.comp hc1).mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    exact Complex.continuous_ofReal.comp (continuous_finsetSum _ fun r _ =>
      continuous_const.mul ((continuous_apply r.succ).sub (continuous_apply r.castSucc)))
  refine hI.mono' hCont.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every Euclidean multi-time Laplace slice integrand in `OSWightmanLaplaceMatched` is genuinely
Bochner-integrable on `Fin (n + 1) → ℝ` whenever `PositiveOrdered f`, `∀ r, 0 ≤ E r`, and
`∀ j, x j 0 = 0`, ruling out `¬ Integrable → ∫ = 0` vacuity. -/
theorem osWightmanLaplaceMatched_rhs_integrable {n : ℕ} {f : Schwinger.Test (n + 1)}
    (hf : Schwinger.PositiveOrdered f) {E : Fin n → ℝ} (hE : ∀ r, 0 ≤ E r)
    {x : Fin (n + 1) → Schwinger.Euclidean4} (hx : ∀ j, x j 0 = 0) :
    Integrable (fun τ : Fin (n + 1) → ℝ => f (fun j => x j + Schwinger.timeVector (τ j)) *
      (Real.exp (-∑ r : Fin n, E r * (τ r.succ - τ r.castSucc)) : ℂ)) volume := by
  have hI := (integrable_schwartz_timeSlice f x).norm
  have hCont : Continuous (fun τ : Fin (n + 1) → ℝ =>
      f (fun j => x j + Schwinger.timeVector (τ j)) *
        (Real.exp (-∑ r : Fin n, E r * (τ r.succ - τ r.castSucc)) : ℂ)) := by
    have hc1 : Continuous (fun τ : Fin (n + 1) → ℝ => fun j => x j + Schwinger.timeVector (τ j)) :=
      continuous_const.add (timeSliceLinear n).continuous
    refine (f.continuous.comp hc1).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_))
    exact (continuous_finsetSum _ fun r _ =>
      continuous_const.mul ((continuous_apply r.succ).sub (continuous_apply r.castSucc))).neg
  refine hI.mono' hCont.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  by_cases hch : Schwinger.PositiveTimeChamber (fun j => x j + Schwinger.timeVector (τ j))
  · have hcoord (k : Fin (n + 1)) : (x k + Schwinger.timeVector (τ k)) 0 = τ k := by
      simp [Schwinger.timeVector, EuclideanSpace.single, hx k]
    have hsum_nonneg : 0 ≤ ∑ r : Fin n, E r * (τ r.succ - τ r.castSucc) := by
      refine Finset.sum_nonneg fun r _ => mul_nonneg (hE r) (sub_nonneg.mpr ?_)
      have hlt := hch.2 r.castSucc_lt_succ
      dsimp only at hlt
      rw [hcoord r.castSucc, hcoord r.succ] at hlt
      exact hlt.le
    have hexp_le : Real.exp (-∑ r : Fin n, E r * (τ r.succ - τ r.castSucc)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nonneg)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) hexp_le
  · rw [(hf _ hch).1, zero_mul, norm_zero]

/-- Combined Bochner integrability witness for both sides of `OSWightmanLaplaceMatched`. -/
theorem osWightmanLaplaceMatched_integrable {n : ℕ} {f g : Schwinger.Test (n + 1)}
    (hfg : OSWightmanLaplaceMatched f g) {E : Fin n → ℝ} (hE : ∀ r, 0 ≤ E r)
    {x : Fin (n + 1) → Schwinger.Euclidean4} (hx : ∀ j, x j 0 = 0) :
    Integrable (fun s : Fin (n + 1) → ℝ => g (fun j => x j + Schwinger.timeVector (s j)) *
      Complex.exp (Complex.I * ((∑ r : Fin n, E r * (s r.succ - s r.castSucc) : ℝ) : ℂ))) volume ∧
    Integrable (fun τ : Fin (n + 1) → ℝ => f (fun j => x j + Schwinger.timeVector (τ j)) *
      (Real.exp (-∑ r : Fin n, E r * (τ r.succ - τ r.castSucc)) : ℂ)) volume :=
  ⟨osWightmanLaplaceMatched_lhs_integrable g E x, osWightmanLaplaceMatched_rhs_integrable hfg.1 hE hx⟩

end TruthMines.Results.YangMills4DMassGap
