/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Results.YangMills4DMassGap.Statement

/-!
# Witnesses, Lattice-to-OS Mass-Gap Bridge & Trivial-Model Exclusions for `YangMills4DMassGap`

Machine-checked sanity and bridge theorems (`0 sorry`) accompanying
`TruthMines.Results.YangMills4DMassGap.Statement` (separated from `Statement.lean` per the
`TruthMines/Results/` package convention):
* `wilsonActionG_sun_eq`, `wilsonMeasureG_sun_eq`: definitional agreement with `Core` on `SUN N`.
* `wilson4D_continuum_os_mass_gap`: bridges uniform lattice exponential decay of
  `latticePolyConnected` under `periodicWilsonProbLaw` directly to `HasOSTimeMassGap`.
* `isCompactSimpleGaugeGroup_sun2` & `yangMills4DMassGapSU2_of_general`: positive satisfiability
  witness for `IsCompactSimpleGaugeGroup` on `SUN 2` and deduction of `Claim.yangMills4DMassGapSU2`
  from `Claim.yangMills4DMassGap`.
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

theorem yangMills4DMassGapSU2_of_all_SUN (h : ∀ (N : ℕ) (hN : 2 ≤ N), YangMills4DMassGapSUN N hN) :
    Claim.yangMills4DMassGapSU2 := h 2 le_rfl

/-! ## 1. `periodicWilsonProbLaw` Lattice Exponential Clustering → `HasOSTimeMassGap` Bridge -/

noncomputable def latticePolyConnected {G Label : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (O : Label → C(LinkField G, ℂ)) (a : ℝ) (p : Schwinger.TestPolynomial Label) (n : ℕ) : ℂ :=
  let S := latticeSchwinger μ O a; let vac := Finsupp.single (Schwinger.vacuumWord Label) (1 : ℂ)
  Schwinger.schwingerPair S p (Schwinger.advancePolynomial (Real.toNNReal (a * (n : ℝ))) p) -
    star (Schwinger.schwingerPair S vac p) * Schwinger.schwingerPair S vac p

theorem wilson4D_continuum_os_mass_gap {G Label : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} (hTr : YangMillsScalingTrajectory a β L)
    (O : ℕ → Label → C(LinkField G, ℂ)) {F : Schwinger.Family Label}
    (hOSTime : Schwinger.ScalarOSTimeData F) {Δ : ℝ} (hΔ : 0 < Δ)
    (hconv : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ p (t : ℝ≥0), Tendsto (fun k =>
        latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) p ⌊(t : ℝ) / a k⌋₊)
        atTop (𝓝 (PhysicalScaleLimit.connected (Schwinger.intrinsicT hOSTime) (Schwinger.intrinsicVacuum hOSTime)
          (FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected) p) t)))
    (hdecay : let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      ∀ p, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ n : ℕ,
        ‖latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) p n‖ ≤
          C * Real.exp (-Δ * (a k * (n : ℝ)))) :
    HasOSTimeMassGap hOSTime Δ ∧
      (∀ t : ℝ≥0, 0 < t → ‖vacuumRestriction (Schwinger.intrinsicT hOSTime t) (Schwinger.intrinsicVacuum hOSTime)‖ < 1) := by
  let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
  obtain ⟨h₀, hAdd, hPos, _, hΩunit, hΩ⟩ := Schwinger.intrinsic_time_semigroup_quantization hOSTime
  have hGap : HasOSTimeMassGap hOSTime Δ := fun t => PhysicalScaleLimit.physical_gap_of_uniform_samples
    (Schwinger.intrinsicT hOSTime) h₀ hAdd (fun s => (hPos s).1) (Schwinger.intrinsicVacuum hOSTime) hΩunit hΩ
    (FormDomain.quantize (Schwinger.schwingerForm F hOSTime.reflected))
    (FormDomain.denseRange_quantize (Schwinger.schwingerForm F hOSTime.reflected))
    a hTr.mesh_pos hTr.mesh_zero
    (fun k p n => latticePolyConnected (periodicWilsonLaw ρ (L k) (β k)) (O k) (a k) p n)
    Δ hconv hdecay t
  exact ⟨hGap, fun t ht => ((real_spectrum_subset_iff_norm_le _ ((hPos t).1.orthogonalProjectionOnto_comp _)
    (Real.exp_pos _).le).mp (hGap t)).trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hΔ) ht))⟩

/-! ## 2. Positive Satisfiability Witness `IsCompactSimpleGaugeGroup (SUN 2)` &Exclusions -/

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

theorem yangMills4DMassGapSU2_of_general (h : Claim.yangMills4DMassGap) : Claim.yangMills4DMassGapSU2 :=
  h (SUN 2) isCompactSimpleGaugeGroup_sun2 2 le_rfl (CompactGraph.sunUnitaryInclusion 2)
    (CompactGraph.continuous_sunUnitaryInclusion 2) (CompactGraph.injective_sunUnitaryInclusion 2)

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

end TruthMines.Results.YangMills4DMassGap
