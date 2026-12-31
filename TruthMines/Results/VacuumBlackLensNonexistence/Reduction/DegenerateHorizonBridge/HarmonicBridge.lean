module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge.EvenSmooth
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge.OrientedCollar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Orbit-Metric Bridge for the Degenerate Horizon Collar

Connects an oriented 5D degenerate Gaussian-null collar `oc : OrientedDegenerateCollar S c1 c2`
to `oc.gn.CollarHarmonicData` and smooth pole-even representatives on an open box enclosing
`[0, r₁] × [0, L]`:

1. Elementary box-shrinking (`exists_pos_box_around_rect`), openness of `regularExterior S`,
   and the exact 2×2 Hodge-star pullback lemma (`hodge_pullback_orbit`) for the orbit metric
   `q_orb = D⁻¹ ((dr/r + η ds)² + B² ds²)`.
2. Smooth `C^∞` pole-even extensions of `Γ`, `D`, `β`, `detDivS2_0`, `detDivS2_L`, partition-glued
   `Y_sm`, and smooth conjugate 1-form coefficients `(Q_sm, Sform_sm)` and `X_sm` on an open
   rectangle `U_rs = (-δ_r, r₁ + δ_r) × (-δ_s, L + δ_s)`.
3. Pointwise orbit-metric pullback from `c1.atlas` (`LocalCircularChart`) via the Schur-complement
   identity `metricGN_schur_orbitEta`, global sign rigidity `τ ∈ {1, -1}` on connected
   `(0, r₁) × (0, L)`, closure `∂_r Sform = ∂_s Q` giving `CollarHarmonicData.y_harmonic`,
   exact identification `x_phys = τ * col.x` via MVT and `oc.horizon_tendsto`, sign fixing
   `τ = 1` via `oc.pole_zero_pos_x`, and exact collar Gram agreement `hg_col`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Box Shrinking, Openness of `regularExterior`, and 2×2 Hodge Pullback -/

/-- If `f` is continuous on `(-δ_r, r₀ + δ_r) × (-δ_s, sMax + δ_s)` and strictly positive on the
compact rectangle `[0, r₀] × [0, sMax]`, then `f` stays strictly positive on a smaller open box
`(-δ_r', r₀ + δ_r') × (-δ_s', sMax + δ_s')`. -/
theorem exists_pos_box_around_rect {r₀ sMax δ_r δ_s : ℝ}
    (hr₀ : 0 < r₀) (hsMax : 0 < sMax) (hδr : 0 < δ_r) (hδs : 0 < δ_s)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    (hf_pos : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 sMax, 0 < f r s) :
    ∃ δ_r' ∈ Ioc 0 δ_r, ∃ δ_s' ∈ Ioc 0 δ_s,
      ∀ r ∈ Ioo (-δ_r') (r₀ + δ_r'), ∀ s ∈ Ioo (-δ_s') (sMax + δ_s'), 0 < f r s := by
  let K₀ : Set (ℝ × ℝ) := Icc 0 r₀ ×ˢ Icc 0 sMax
  let K₁ : Set (ℝ × ℝ) := Icc (-(δ_r / 2)) (r₀ + δ_r / 2) ×ˢ Icc (-(δ_s / 2)) (sMax + δ_s / 2)
  have hK₀_sub : K₀ ⊆ Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
     ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hK₁_sub : K₁ ⊆ Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
     ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hK₀_ne : K₀.Nonempty := ⟨(0, 0), ⟨le_rfl, hr₀.le⟩, ⟨le_rfl, hsMax.le⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK₀_ne
    (hf_cont.mono hK₀_sub)
  set m := f p₀.1 p₀.2
  have hm_pos : 0 < m := hf_pos p₀.1 hp₀.1 p₀.2 hp₀.2
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hf_cont.mono hK₁_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (m / 2) (half_pos hm_pos)
  refine ⟨min (δ_r / 2) (η / 2), ⟨lt_min (half_pos hδr) (half_pos hη_pos),
      (min_le_left _ _).trans (half_lt_self hδr).le⟩,
    min (δ_s / 2) (η / 2), ⟨lt_min (half_pos hδs) (half_pos hη_pos),
      (min_le_left _ _).trans (half_lt_self hδs).le⟩, ?_⟩
  intro r hr s hs
  let r' : ℝ := max 0 (min r₀ r)
  let s' : ℝ := max 0 (min sMax s)
  have hr'_mem : r' ∈ Icc 0 r₀ := ⟨le_max_left _ _, max_le hr₀.le (min_le_left _ _)⟩
  have hs'_mem : s' ∈ Icc 0 sMax := ⟨le_max_left _ _, max_le hsMax.le (min_le_left _ _)⟩
  have hK₀_mem : (r', s') ∈ K₀ := ⟨hr'_mem, hs'_mem⟩
  have hK₁_p : (r, s) ∈ K₁ :=
    ⟨⟨by linarith [hr.1, min_le_left (δ_r / 2) (η / 2)],
      by linarith [hr.2, min_le_left (δ_r / 2) (η / 2)]⟩,
     ⟨by linarith [hs.1, min_le_left (δ_s / 2) (η / 2)],
      by linarith [hs.2, min_le_left (δ_s / 2) (η / 2)]⟩⟩
  have hK₁_p' : (r', s') ∈ K₁ :=
    ⟨⟨by linarith [hr'_mem.1], by linarith [hr'_mem.2]⟩,
     ⟨by linarith [hs'_mem.1], by linarith [hs'_mem.2]⟩⟩
  have hdr : |r - r'| < η := by
    have hδr_le : min (δ_r / 2) (η / 2) ≤ η / 2 := min_le_right _ _
    rcases le_total r 0 with hr0 | hr0
    · have : r' = 0 := by simp [r', min_eq_right (hr0.trans hr₀.le), max_eq_left hr0]
      rw [this, sub_zero, abs_of_nonpos hr0]; linarith [hr.1]
    · rcases le_total r r₀ with hrr | hrr
      · have : r' = r := by simp [r', min_eq_right hrr, max_eq_right hr0]
        rw [this, sub_self, abs_zero]; exact hη_pos
      · have : r' = r₀ := by simp [r', min_eq_left hrr, max_eq_right hr₀.le]
        rw [this, abs_of_nonneg (by linarith)]; linarith [hr.2]
  have hds : |s - s'| < η := by
    have hδs_le : min (δ_s / 2) (η / 2) ≤ η / 2 := min_le_right _ _
    rcases le_total s 0 with hs0 | hs0
    · have : s' = 0 := by simp [s', min_eq_right (hs0.trans hsMax.le), max_eq_left hs0]
      rw [this, sub_zero, abs_of_nonpos hs0]; linarith [hs.1]
    · rcases le_total s sMax with hss | hss
      · have : s' = s := by simp [s', min_eq_right hss, max_eq_right hs0]
        rw [this, sub_self, abs_zero]; exact hη_pos
      · have : s' = sMax := by simp [s', min_eq_left hss, max_eq_right hsMax.le]
        rw [this, abs_of_nonneg (by linarith)]; linarith [hs.2]
  have hdist : dist (r, s) (r', s') < η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hdr hds
  have hclose : |f r s - f r' s'| < m / 2 := by
    simpa [Real.dist_eq] using hη (r, s) hK₁_p (r', s') hK₁_p' hdist
  have hge : m ≤ f r' s' := hmin hK₀_mem
  linarith [(abs_lt.mp hclose).1]

lemma isOpen_exterior (S : SmoothVacuumBlackHoleExterior) : IsOpen S.exterior :=
  (S.timeOrient.isOpen_chronologicalPast _).inter (S.timeOrient.isOpen_chronologicalFuture _)

lemma regularExterior_eq_pos {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1) :
    regularExterior S = {p ∈ S.exterior | 0 < (c2.orbitMap p).1} := by
  ext p
  simp only [regularExterior, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hlin⟩
    exact ⟨hp, (c2.orbitMap_pos_iff p hp).mpr hlin⟩
  · rintro ⟨hp, hpos⟩
    exact ⟨hp, (c2.orbitMap_pos_iff p hp).mp hpos⟩

lemma isOpen_regularExterior {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1) :
    IsOpen (regularExterior S) := by
  rw [regularExterior_eq_pos c2]
  rw [isOpen_iff_mem_nhds]
  intro p ⟨hp_ext, hp_pos⟩
  have hcont : ContinuousAt c2.orbitMap p :=
    c2.orbitMap_continuous.continuousAt ((isOpen_exterior S).mem_nhds hp_ext)
  have h1 : {q : S.M | 0 < (c2.orbitMap q).1} ∈ 𝓝 p :=
    hcont.preimage_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hp_pos)
  exact Filter.inter_mem ((isOpen_exterior S).mem_nhds hp_ext) h1

/-- Explicit `2 × 2` orbit metric matrix `D⁻¹ ((dr/r + η ds)² + B² ds²)` in `(r, s)` coordinates. -/
def orbitMetricMat (D B η r : ℝ) : WeylMap.BaseMat :=
  !![1 / (D * r ^ 2), η / (D * r); η / (D * r), (η ^ 2 + B ^ 2) / D]

lemma orbitMetricMat_symm (D B η r : ℝ) : (orbitMetricMat D B η r)ᵀ = orbitMetricMat D B η r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orbitMetricMat]

lemma orbitMetricMat_det {D B η r : ℝ} (hD : D ≠ 0) (hr : r ≠ 0) :
    (orbitMetricMat D B η r).det = (B / (D * r)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [orbitMetricMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hD, hr]
  ring

lemma orbitMetricMat_inv_eq {D B η r : ℝ} (hD : D ≠ 0) (hB : B ≠ 0) (hr : r ≠ 0) :
    (orbitMetricMat D B η r)⁻¹ =
      !![D * r ^ 2 * (1 + η ^ 2 / B ^ 2), -(D * r * η / B ^ 2);
         -(D * r * η / B ^ 2), D / B ^ 2] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitMetricMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hD, hB, hr] <;>
    ring

/-- Pure `2 × 2` Hodge-star pullback lemma: if `Jᵀ * Q * J = orbitMetricMat D B η r` and `xz`
is `σ` times the `Q`-Hodge star of `yz` (`σ ∈ {1, -1}`), then `x_rs = Jᵀ *ᵥ xz` satisfies the
exact `(r, s)` conjugate equations with uniform sign `τ = -(σ * sign(det J)) ∈ {1, -1}`. -/
theorem hodge_pullback_orbit {Q J : WeylMap.BaseMat} {r D B η σ : ℝ}
    (hQ : WeylMap.IsPosDef2 Q) (hr : 0 < r) (hD : 0 < D) (hB : 0 < B)
    (hpull : Jᵀ * Q * J = orbitMetricMat D B η r)
    (hσ : σ = 1 ∨ σ = -1)
    {yz xz : Fin 2 → ℝ}
    (hx0 : xz 0 = σ * (-Real.sqrt Q.det * (Q⁻¹ 1 0 * yz 0 + Q⁻¹ 1 1 * yz 1)))
    (hx1 : xz 1 = σ * (Real.sqrt Q.det * (Q⁻¹ 0 0 * yz 0 + Q⁻¹ 0 1 * yz 1))) :
    J.det ≠ 0 ∧
    let τ : ℝ := -(σ * (if 0 < J.det then (1 : ℝ) else -1))
    let y_rs : Fin 2 → ℝ := Jᵀ *ᵥ yz
    let x_rs : Fin 2 → ℝ := Jᵀ *ᵥ xz
    (τ = 1 ∨ τ = -1) ∧
    x_rs 0 = τ * ((y_rs 1 - η * r * y_rs 0) / (r * B)) ∧
    x_rs 1 = τ * (r * η * ((y_rs 1 - η * r * y_rs 0) / (r * B)) - r * B * y_rs 0) := by
  have hM_det : (orbitMetricMat D B η r).det = (B / (D * r)) ^ 2 :=
    orbitMetricMat_det hD.ne' hr.ne'
  have hdet_eq : J.det ^ 2 * Q.det = (B / (D * r)) ^ 2 := by
    have h := congrArg Matrix.det hpull
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hM_det] at h
    linarith [sq J.det]
  have hBDr_pos : 0 < B / (D * r) := by positivity
  have hJ_det_ne : J.det ≠ 0 := by
    intro h0
    rw [h0] at hdet_eq
    nlinarith [sq_pos_of_pos hBDr_pos]
  set sJ : ℝ := if 0 < J.det then (1 : ℝ) else -1
  have hsJ : sJ = 1 ∨ sJ = -1 := by
    dsimp only [sJ]; split_ifs <;> simp
  have hJ_sqrt : J.det * Real.sqrt Q.det = sJ * (B / (D * r)) := by
    have hsq : (J.det * Real.sqrt Q.det) ^ 2 = (B / (D * r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ.det_pos.le, hdet_eq]
    have habs : |J.det * Real.sqrt Q.det| = B / (D * r) := by
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hBDr_pos.le]
    have hsqrt_pos : 0 < Real.sqrt Q.det := Real.sqrt_pos.mpr hQ.det_pos
    dsimp only [sJ]
    split_ifs with hpos
    · rw [one_mul, ← habs, abs_of_pos (mul_pos hpos hsqrt_pos)]
    · have hneg : J.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hJ_det_ne
      rw [← habs, abs_of_neg (mul_neg_of_neg_of_pos hneg hsqrt_pos)]
      ring
  set M := orbitMetricMat D B η r
  have hM_det_ne : M.det ≠ 0 := by rw [hM_det]; exact (sq_pos_of_pos hBDr_pos).ne'
  have hQ_inv : Q⁻¹ = J * M⁻¹ * Jᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have hJT_det : Jᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hJ_det_ne
    have h1 : Jᵀ * (Q * (J * M⁻¹ * Jᵀ)) = Jᵀ * 1 := by
      calc Jᵀ * (Q * (J * M⁻¹ * Jᵀ))
          = (Jᵀ * Q * J) * M⁻¹ * Jᵀ := by simp only [Matrix.mul_assoc]
        _ = M * M⁻¹ * Jᵀ := by rw [hpull]
        _ = 1 * Jᵀ := by rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det_ne)]
        _ = Jᵀ * 1 := by simp
    have h2 := congrArg (fun X => Jᵀ⁻¹ * X) h1
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Jᵀ (isUnit_iff_ne_zero.mpr hJT_det),
      Matrix.one_mul] at h2
    simpa only [Matrix.mul_assoc] using h2
  let ε : WeylMap.BaseMat := !![0, -1; 1, 0]
  have hxz_eq : xz = (σ * Real.sqrt Q.det) • (ε *ᵥ (Q⁻¹ *ᵥ yz)) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hx0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, ε, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, Fin.isValue, hx1, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, ε, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  have hJeJ : Jᵀ * ε * J = J.det • ε := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ε, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;>
      ring
  have hx_rs_eq : Jᵀ *ᵥ xz = (σ * sJ * (B / (D * r))) • (ε *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz))) := by
    have hsmul_mv : (J.det • ε) *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz)) =
        J.det • (ε *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz))) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    calc Jᵀ *ᵥ xz
        = (σ * Real.sqrt Q.det) • (Jᵀ *ᵥ (ε *ᵥ ((J * M⁻¹ * Jᵀ) *ᵥ yz))) := by
            rw [hxz_eq, Matrix.mulVec_smul, hQ_inv]
      _ = (σ * Real.sqrt Q.det) • ((Jᵀ * ε * J) *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (σ * Real.sqrt Q.det) • ((J.det • ε) *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz))) := by rw [hJeJ]
      _ = (σ * sJ * (B / (D * r))) • (ε *ᵥ (M⁻¹ *ᵥ (Jᵀ *ᵥ yz))) := by
            rw [hsmul_mv, smul_smul]; congr 1
            calc σ * Real.sqrt Q.det * J.det = σ * (J.det * Real.sqrt Q.det) := by ring
              _ = σ * (sJ * (B / (D * r))) := by rw [hJ_sqrt]
              _ = σ * sJ * (B / (D * r)) := by ring
  have hMinv := orbitMetricMat_inv_eq (η := η) hD.ne' hB.ne' hr.ne'
  refine ⟨hJ_det_ne, ?_, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> rcases hsJ with h | h <;> simp [h]
  · have h0 := congrFun hx_rs_eq 0
    simp only [M, hMinv, ε, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
    rw [h0]
    field_simp [hr.ne', hD.ne', hB.ne']
    ring
  · have h1 := congrFun hx_rs_eq 1
    simp only [M, hMinv, ε, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
    rw [h1]
    field_simp [hr.ne', hD.ne', hB.ne']
    ring

/-! ## Section 2: Smooth Pole-Even Collar Functions on an Open Box -/

lemma Γ_smooth_and_parity {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) ∧
    (∀ t, |t| < oc.ε_s → oc.gn.Γ (-t) = oc.gn.Γ t) ∧
    (∀ t, |t| < oc.ε_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)) := by
  have hhs0_cd : ContDiffOn ℝ ∞ (fun s : ℝ => oc.gn.hs 0 s) (Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) := by
    have h0 : (0 : ℝ) ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      ⟨neg_lt_zero.mpr oc.ε_l_pos, by linarith [oc.gn.l₀_pos, oc.ε_l_pos]⟩
    exact oc.hs_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun s hs => ⟨h0, hs⟩)
  have hhs0_cont : ContinuousOn (fun s : ℝ => oc.gn.hs 0 s) (Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) :=
    hhs0_cd.continuousOn
  have h0_mem : (0 : ℝ) ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
    ⟨neg_lt_zero.mpr oc.ε_l_pos, by linarith [oc.gn.l₀_pos, oc.ε_l_pos]⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Smoothness of `Γ(s) = exp(-(s * ∫₀¹ hs(0, t * s) dt))` via `contDiffOn_unitInterval_integral`.
    let U2 : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)
    have hU2 : IsOpen U2 := isOpen_Ioo.prod isOpen_Ioo
    let W2 : Set ((ℝ × ℝ) × ℝ) := {q | q.2 * q.1.2 ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)}
    have hW2 : IsOpen W2 :=
      isOpen_Ioo.preimage (continuous_snd.mul (continuous_snd.comp continuous_fst))
    have hUW2 : U2 ×ˢ Icc (0 : ℝ) 1 ⊆ W2 := fun ⟨⟨_, s⟩, t⟩ ⟨⟨_, hs⟩, ht⟩ =>
      mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr oc.ε_s_pos) (by linarith [oc.gn.L_pos, oc.ε_s_pos]) hs ht
    have hF2 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => oc.gn.hs 0 (q.2 * q.1.2)) W2 :=
      hhs0_cd.comp (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)).contDiffOn (fun _ hq => hq)
    have hI2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, oc.gn.hs 0 (t * p.2)) U2 :=
      contDiffOn_unitInterval_integral hU2 hW2 hUW2 hF2
    have hI1 : ContDiffOn ℝ ∞ (fun s : ℝ => ∫ t in (0 : ℝ)..1, oc.gn.hs 0 (t * s))
        (Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) :=
      hI2.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
        (fun s hs => ⟨⟨by norm_num, by norm_num⟩, hs⟩)
    have hEq : EqOn oc.gn.Γ (fun s : ℝ => Real.exp (-(s * ∫ t in (0 : ℝ)..1, oc.gn.hs 0 (t * s))))
        (Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) := by
      intro s _
      unfold SmoothGaussianNullCollar.Γ
      congr 2
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have hcomp := intervalIntegral.integral_comp_mul_right (fun u => oc.gn.hs 0 u) hs0
          (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        rw [hcomp, mul_inv_cancel_left₀ hs0]
    exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_id.mul hI1).neg).congr hEq
  · -- Evenness around `0`.
    intro t ht
    unfold SmoothGaussianNullCollar.Γ
    congr 2
    have hcongr : ∫ u in (0 : ℝ)..t, oc.gn.hs 0 (-u) = ∫ u in (0 : ℝ)..t, -oc.gn.hs 0 u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have habs : |u| < oc.ε_s := by
        rw [mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans_lt ((le_abs_self t).trans_lt ht)
        · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
      exact (oc.gn_parity_zero 0 h0_mem u habs).2.1
    have hneg := intervalIntegral.integral_comp_neg (f := fun u => oc.gn.hs 0 u) (a := (0 : ℝ)) (b := t)
    simp only [neg_zero] at hneg
    rw [hcongr, intervalIntegral.integral_neg] at hneg
    rw [intervalIntegral.integral_symm (-t) 0, ← hneg, neg_neg]
  · -- Evenness around `L`.
    intro t ht
    unfold SmoothGaussianNullCollar.Γ
    congr 2
    have hI_0L : IntervalIntegrable (fun u => oc.gn.hs 0 u) volume 0 oc.gn.L :=
      (hhs0_cont.mono (fun u hu => ⟨by linarith [hu.1, oc.ε_s_pos],
        by linarith [hu.2, oc.ε_s_pos]⟩)).intervalIntegrable_of_Icc oc.gn.L_pos.le
    have hI_Lp : IntervalIntegrable (fun u => oc.gn.hs 0 u) volume oc.gn.L (oc.gn.L + t) := by
      refine (hhs0_cont.mono fun u hu => ?_).intervalIntegrable
      rw [mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [oc.gn.L_pos, (abs_lt.mp ht).1, (abs_lt.mp ht).2],
               by linarith [oc.gn.L_pos, (abs_lt.mp ht).1, (abs_lt.mp ht).2]⟩
    have hI_Lm : IntervalIntegrable (fun u => oc.gn.hs 0 u) volume oc.gn.L (oc.gn.L - t) := by
      refine (hhs0_cont.mono fun u hu => ?_).intervalIntegrable
      rw [mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [oc.gn.L_pos, (abs_lt.mp ht).1, (abs_lt.mp ht).2],
               by linarith [oc.gn.L_pos, (abs_lt.mp ht).1, (abs_lt.mp ht).2]⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI_0L hI_Lp,
      ← intervalIntegral.integral_add_adjacent_intervals hI_0L hI_Lm]
    congr 1
    have hshift1 : ∫ u in oc.gn.L..(oc.gn.L + t), oc.gn.hs 0 u =
        ∫ v in (0 : ℝ)..t, oc.gn.hs 0 (oc.gn.L + v) := by
      simp
    have hshift2 : ∫ u in oc.gn.L..(oc.gn.L - t), oc.gn.hs 0 u =
        ∫ v in (0 : ℝ)..(-t), oc.gn.hs 0 (oc.gn.L + v) := by
      simp [sub_eq_add_neg]
    have hneg := intervalIntegral.integral_comp_neg (f := fun v => oc.gn.hs 0 (oc.gn.L + v))
      (a := (0 : ℝ)) (b := t)
    simp only [neg_zero, ← sub_eq_add_neg] at hneg
    have hcongr : ∫ v in (0 : ℝ)..t, oc.gn.hs 0 (oc.gn.L + v) =
        ∫ v in (0 : ℝ)..t, -oc.gn.hs 0 (oc.gn.L - v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      have habs : |v| < oc.ε_s := by
        rw [mem_uIcc] at hv
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans_lt ((le_abs_self t).trans_lt ht)
        · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
      exact (oc.gn_parity_L 0 h0_mem v habs).2.1
    rw [hshift1, hshift2, intervalIntegral.integral_symm (-t) 0, ← hneg, hcongr,
      intervalIntegral.integral_neg]

/-- Intermediate smooth pole-even data constructed on an open box `U_rs` around `[0, r₁] × [0, L]`
before establishing `hd.y_harmonic` and `hg_col`. -/
structure PreHarmonicCollarData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  r₁ : ℝ
  r₁_pos : 0 < r₁
  δ_r : ℝ
  δ_r_pos : 0 < δ_r
  δ_s : ℝ
  δ_s_pos : 0 < δ_s
  δ_s_lt : δ_s < oc.gn.L / 6
  δ_s_le : δ_s ≤ oc.ε_s
  Γ_smooth : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δ_s) (oc.gn.L + δ_s))
  Γ_even_zero : ∀ t, |t| < δ_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_even_L : ∀ t, |t| < δ_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  Γr_le : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L, oc.gn.Γ s * r ≤ oc.gn.l₀
  U_rs_maps : ∀ p ∈ Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s),
    oc.gn.Γ p.2 * p.1 ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ∧
    p.2 ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)
  D_pos_box : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
    0 < oc.gn.D (oc.gn.Γ s * r) s
  β_pos_box : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
    0 < oc.gn.β (oc.gn.Γ s * r) s
  detDivS2_0 : ℝ → ℝ → ℝ
  detDivS2_L : ℝ → ℝ → ℝ
  detDivS2_0_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_0 p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_L_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_L p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_0_even : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s,
    detDivS2_0 r (-s) = detDivS2_0 r s
  detDivS2_L_even : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    detDivS2_L r (-t) = detDivS2_L r t
  detDivS2_0_eq : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * detDivS2_0 r s
  detDivS2_L_eq : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * detDivS2_L r t
  detDivS2_0_pos : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Ico 0 oc.gn.L, 0 < detDivS2_0 r s
  detDivS2_L_pos : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Ico 0 oc.gn.L, 0 < detDivS2_L r t
  Y_sm : ℝ → ℝ → ℝ
  B_sm : ℝ → ℝ → ℝ
  η_sm : ℝ → ℝ → ℝ
  P_sm : ℝ → ℝ → ℝ
  Q_sm : ℝ → ℝ → ℝ
  Sform_sm : ℝ → ℝ → ℝ
  X_sm : ℝ → ℝ → ℝ
  Y_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  B_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => B_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  η_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => η_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  Q_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  Sform_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Sform_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  X_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  B_sm_def : ∀ r s, B_sm r s = Real.sqrt (oc.gn.β (oc.gn.Γ s * r) s * oc.gn.D (oc.gn.Γ s * r) s)
  η_sm_def : ∀ r s, η_sm r s = oc.gn.orbitEta r s
  P_sm_def : ∀ r s, P_sm r s = Y_sm r s + r * p1 Y_sm r s
  Q_sm_def : ∀ r s, Q_sm r s = (p2 Y_sm r s - η_sm r s * P_sm r s) / B_sm r s
  Sform_sm_def : ∀ r s, Sform_sm r s = r * (η_sm r s * Q_sm r s - B_sm r s * P_sm r s)
  X_sm_def : ∀ r s, X_sm r s = ∫ u in (0 : ℝ)..1, Q_sm (u * r) s
  Y_sm_eq : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L,
    Y_sm r s = 2 * oc.gn.Γ s * Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * (oc.gn.f (oc.gn.Γ s * r) s).det)
  X_sm_even_zero : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, X_sm r (-s) = X_sm r s
  X_sm_even_L : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    X_sm r (oc.gn.L + t) = X_sm r (oc.gn.L - t)

/-- Stage 1 of `PreHarmonicCollarData`: open box `U_a`, smooth `D, β, η`, pole-divided
`detDivS2_0, detDivS2_L`, and shrunk radius `r₁` where both pole quotients are positive. -/
structure PreDetDivData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r₁ : ℝ
  r₁_pos : 0 < r₁
  r₁_le : r₁ ≤ r₀
  hr₀_spec : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 oc.gn.L,
    oc.gn.Γ s * r ≤ oc.gn.l₀ ∧ 0 < oc.gn.D (oc.gn.Γ s * r) s
  δr_a : ℝ
  δr_a_pos : 0 < δr_a
  δs_a : ℝ
  δs_a_pos : 0 < δs_a
  δs_a_le : δs_a ≤ oc.ε_s
  δs_a_lt : δs_a < oc.gn.L / 6
  Γ_cd_a : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δs_a) (oc.gn.L + δs_a))
  Γ_ev0 : ∀ t, |t| < oc.ε_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_evL : ∀ t, |t| < oc.ε_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  U_a_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2))
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
    (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s))
  hD_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hβ_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.β (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hη_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.orbitEta p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  detDivS2_0 : ℝ → ℝ → ℝ
  detDivS2_L : ℝ → ℝ → ℝ
  hdiv0_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_0 p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hdivL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_L p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hdiv0_ev : ∀ r ∈ Ioo (-δr_a) (r₀ + δr_a), ∀ s ∈ Ioo (-δs_a) δs_a,
    detDivS2_0 r (-s) = detDivS2_0 r s
  hdivL_ev : ∀ r ∈ Ioo (-δr_a) (r₀ + δr_a), ∀ t ∈ Ioo (-δs_a) δs_a,
    detDivS2_L r (-t) = detDivS2_L r t
  hdet0_cc : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * detDivS2_0 r s
  hdetL_cc : ∀ r ∈ Icc 0 r₀, ∀ t ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * detDivS2_L r t
  hdiv0_pos_cc : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Ico 0 oc.gn.L, 0 < detDivS2_0 r s
  hdivL_pos_cc : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Ico 0 oc.gn.L, 0 < detDivS2_L r t

/-- Stage 0 helper: initial open box around `[0, r₀] × [0, L]` with smooth pulled-back
`D, β, η, det f`. -/
private structure InitialBoxData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  hr₀_spec : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 oc.gn.L,
    oc.gn.Γ s * r ≤ oc.gn.l₀ ∧ 0 < oc.gn.D (oc.gn.Γ s * r) s
  δr_a : ℝ
  δr_a_pos : 0 < δr_a
  δs_a : ℝ
  δs_a_pos : 0 < δs_a
  δs_a_le : δs_a ≤ oc.ε_s
  δs_a_lt : δs_a < oc.gn.L / 6
  Γ_cd_a : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δs_a) (oc.gn.L + δs_a))
  Γ_ev0 : ∀ t, |t| < oc.ε_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_evL : ∀ t, |t| < oc.ε_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  U_a_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2))
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
    (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s))
  hD_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hβ_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.β (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hη_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.orbitEta p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hdetf_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.f (oc.gn.Γ p.2 * p.1) p.2).det)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))

/-- Build Stage 0 (`InitialBoxData oc`). -/
private lemma buildInitialBox_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (InitialBoxData oc) := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  obtain ⟨hΓ_cd0, hΓ_ev0, hΓ_evL⟩ := Γ_smooth_and_parity oc
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := oc.gn.exists_D_pos_radius
  have hΓr_cont0 : ContinuousOn (fun p : ℝ × ℝ => oc.gn.Γ p.2 * p.1)
      (Ioo (-1 : ℝ) (r₀ + 1) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) :=
    (hΓ_cd0.continuousOn.comp continuousOn_snd (fun _ hp => hp.2)).mul continuousOn_fst
  obtain ⟨δr_a1, hδr_a1, δs_a1, hδs_a1, hlow⟩ := exists_pos_box_around_rect hr₀_pos hL zero_lt_one
    oc.ε_s_pos (f := fun r s => oc.gn.Γ s * r + oc.ε_l) (hΓr_cont0.add continuousOn_const)
    (fun r hr s _ => by linarith [mul_nonneg (oc.gn.Γ_pos s).le hr.1, oc.ε_l_pos])
  obtain ⟨δr_a2, hδr_a2, δs_a2, hδs_a2, hhigh⟩ := exists_pos_box_around_rect hr₀_pos hL zero_lt_one
    oc.ε_s_pos (f := fun r s => (oc.gn.l₀ + oc.ε_l) - oc.gn.Γ s * r)
    (continuousOn_const.sub hΓr_cont0)
    (fun r hr s hs => by linarith [(hr₀_spec r hr s hs).1, oc.ε_l_pos])
  set δr_a := min δr_a1 δr_a2
  set δs_a := min (min δs_a1 δs_a2) (min oc.ε_s (oc.gn.L / 7))
  have hδr_a : 0 < δr_a := lt_min hδr_a1.1 hδr_a2.1
  have hδs_a : 0 < δs_a := lt_min (lt_min hδs_a1.1 hδs_a2.1) (lt_min oc.ε_s_pos (by positivity))
  have hδr_a_le1 : δr_a ≤ δr_a1 := min_le_left _ _
  have hδr_a_le2 : δr_a ≤ δr_a2 := min_le_right _ _
  have hδs_a_le1 : δs_a ≤ δs_a1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδs_a_le2 : δs_a ≤ δs_a2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδs_a_le : δs_a ≤ oc.ε_s := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_a_lt : δs_a < oc.gn.L / 6 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let U_a : Set (ℝ × ℝ) := Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a)
  have hU_a_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) U_a
      (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)) := by
    rintro ⟨r, s⟩ ⟨hr, hs⟩
    have h1 := hlow r ⟨by linarith [hr.1, hδr_a_le1], by linarith [hr.2, hδr_a_le1]⟩ s
      ⟨by linarith [hs.1, hδs_a_le1], by linarith [hs.2, hδs_a_le1]⟩
    have h2 := hhigh r ⟨by linarith [hr.1, hδr_a_le2], by linarith [hr.2, hδr_a_le2]⟩ s
      ⟨by linarith [hs.1, hδs_a_le2], by linarith [hs.2, hδs_a_le2]⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hΓ_cd_a : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δs_a) (oc.gn.L + δs_a)) :=
    hΓ_cd0.mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have hmap_cd_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) U_a :=
    ((hΓ_cd_a.comp contDiffOn_snd (fun _ hp => hp.2)).mul contDiffOn_fst).prodMk contDiffOn_snd
  have hF_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.F (oc.gn.Γ p.2 * p.1) p.2) U_a :=
    oc.F_smooth.comp hmap_cd_a hU_a_maps
  have hhs_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.hs (oc.gn.Γ p.2 * p.1) p.2) U_a :=
    oc.hs_smooth.comp hmap_cd_a hU_a_maps
  have ha_a : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.a (oc.gn.Γ p.2 * p.1) p.2 i) U_a :=
    fun i => (oc.a_smooth i).comp hmap_cd_a hU_a_maps
  have hβ_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.β (oc.gn.Γ p.2 * p.1) p.2) U_a :=
    oc.β_smooth.comp hmap_cd_a hU_a_maps
  have hC_a : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.C (oc.gn.Γ p.2 * p.1) p.2 i) U_a :=
    fun i => (oc.C_smooth i).comp hmap_cd_a hU_a_maps
  have hf_a : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 i j) U_a :=
    fun i j => (oc.f_smooth i j).comp hmap_cd_a hU_a_maps
  have hD_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2) U_a := by
    unfold SmoothGaussianNullCollar.D
    exact (((ha_a 0).mul (((hf_a 0 0).mul (ha_a 0)).add ((hf_a 0 1).mul (ha_a 1)))).add
      ((ha_a 1).mul (((hf_a 1 0).mul (ha_a 0)).add ((hf_a 1 1).mul (ha_a 1))))).sub hF_a
  have hhs0_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.hs 0 p.2) U_a := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      ⟨neg_lt_zero.mpr oc.ε_l_pos, by linarith [oc.gn.l₀_pos, oc.ε_l_pos]⟩
    exact oc.hs_smooth.comp (contDiffOn_const.prodMk contDiffOn_snd)
      (fun p hp => ⟨h0_mem, (hU_a_maps hp).2⟩)
  have hη_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.orbitEta p.1 p.2) U_a := by
    unfold SmoothGaussianNullCollar.orbitEta
    exact (hhs_a.sub hhs0_a).sub
      (((ha_a 0).mul (((hf_a 0 0).mul (hC_a 0)).add ((hf_a 0 1).mul (hC_a 1)))).add
       ((ha_a 1).mul (((hf_a 1 0).mul (hC_a 0)).add ((hf_a 1 1).mul (hC_a 1)))))
  have hdetf_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.f (oc.gn.Γ p.2 * p.1) p.2).det) U_a := by
    have hEq : (fun p : ℝ × ℝ => (oc.gn.f (oc.gn.Γ p.2 * p.1) p.2).det) =
        fun p : ℝ × ℝ => oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 0 0 * oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 1 1 -
          oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 0 1 * oc.gn.f (oc.gn.Γ p.2 * p.1) p.2 1 0 := by
      funext p; exact Matrix.det_fin_two _
    rw [hEq]
    exact ((hf_a 0 0).mul (hf_a 1 1)).sub ((hf_a 0 1).mul (hf_a 1 0))
  exact ⟨{
    r₀ := r₀, r₀_pos := hr₀_pos, hr₀_spec := hr₀_spec
    δr_a := δr_a, δr_a_pos := hδr_a
    δs_a := δs_a, δs_a_pos := hδs_a, δs_a_le := hδs_a_le, δs_a_lt := hδs_a_lt
    Γ_cd_a := hΓ_cd_a, Γ_ev0 := hΓ_ev0, Γ_evL := hΓ_evL
    U_a_maps := hU_a_maps, hD_a := hD_a, hβ_a := hβ_a, hη_a := hη_a, hdetf_a := hdetf_a }⟩

/-- Stage 1a helper: opaque pole-divided determinant quotients `detDivS2_0, detDivS2_L`. -/
private structure RawDetDivData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  r₀ : ℝ
  r₀_pos : 0 < r₀
  hr₀_spec : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 oc.gn.L,
    oc.gn.Γ s * r ≤ oc.gn.l₀ ∧ 0 < oc.gn.D (oc.gn.Γ s * r) s
  δr_a : ℝ
  δr_a_pos : 0 < δr_a
  δs_a : ℝ
  δs_a_pos : 0 < δs_a
  δs_a_le : δs_a ≤ oc.ε_s
  δs_a_lt : δs_a < oc.gn.L / 6
  Γ_cd_a : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δs_a) (oc.gn.L + δs_a))
  Γ_ev0 : ∀ t, |t| < oc.ε_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_evL : ∀ t, |t| < oc.ε_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  U_a_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2))
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
    (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s))
  hD_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.D (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hβ_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.β (oc.gn.Γ p.2 * p.1) p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hη_a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => oc.gn.orbitEta p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  detDivS2_0 : ℝ → ℝ → ℝ
  detDivS2_L : ℝ → ℝ → ℝ
  hdiv0_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_0 p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hdivL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_L p.1 p.2)
    (Ioo (-δr_a) (r₀ + δr_a) ×ˢ Ioo (-δs_a) (oc.gn.L + δs_a))
  hdiv0_ev : ∀ r ∈ Ioo (-δr_a) (r₀ + δr_a), ∀ s ∈ Ioo (-δs_a) δs_a,
    detDivS2_0 r (-s) = detDivS2_0 r s
  hdivL_ev : ∀ r ∈ Ioo (-δr_a) (r₀ + δr_a), ∀ t ∈ Ioo (-δs_a) δs_a,
    detDivS2_L r (-t) = detDivS2_L r t
  hdet0_cc : ∀ r ∈ Icc 0 r₀, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * detDivS2_0 r s
  hdetL_cc : ∀ r ∈ Icc 0 r₀, ∀ t ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * detDivS2_L r t

/-- Build Stage 1a (`RawDetDivData oc`). -/
private lemma buildRawDetDiv_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (RawDetDivData oc) := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  obtain ⟨ib⟩ := buildInitialBox_exists oc
  let g0 (r s : ℝ) : ℝ :=
    (oc.gn.f (oc.gn.Γ s * r) s).det - (oc.gn.f (oc.gn.Γ 0 * r) 0).det
  let gL (r t : ℝ) : ℝ :=
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det -
      (oc.gn.f (oc.gn.Γ oc.gn.L * r) oc.gn.L).det
  have hdetf_r0 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.f (oc.gn.Γ 0 * p.1) 0).det)
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) := by
    have hmap0 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
        (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) :=
      contDiffOn_fst.prodMk (contDiffOn_const (c := (0 : ℝ)))
    have h := ib.hdetf_a.comp hmap0
      (fun p hp => ⟨hp.1, ⟨neg_lt_zero.mpr ib.δs_a_pos, by linarith [ib.δs_a_pos]⟩⟩)
    exact h
  have hdetf_rL : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.f (oc.gn.Γ oc.gn.L * p.1) oc.gn.L).det)
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) := by
    have hmapL : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, oc.gn.L))
        (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) :=
      contDiffOn_fst.prodMk (contDiffOn_const (c := oc.gn.L))
    have h := ib.hdetf_a.comp hmapL
      (fun p hp => ⟨hp.1, ⟨by linarith [ib.δs_a_pos], by linarith [ib.δs_a_pos]⟩⟩)
    exact h
  have hrev_maps : MapsTo (fun p : ℝ × ℝ => (p.1, oc.gn.L - p.2))
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a))
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) :=
    fun p hp => ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hg0_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g0 p.1 p.2)
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) :=
    ib.hdetf_a.sub hdetf_r0
  have hrev_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, oc.gn.L - p.2))
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) :=
    contDiffOn_fst.prodMk ((contDiffOn_const (c := oc.gn.L)).sub contDiffOn_snd)
  have hgL_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gL p.1 p.2)
      (Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a) ×ˢ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a)) := by
    have hcomp := ib.hdetf_a.comp hrev_cd hrev_maps
    exact hcomp.sub hdetf_rL
  have hδs_sub : Ioo (-ib.δs_a) ib.δs_a ⊆ Ioo (-ib.δs_a) (oc.gn.L + ib.δs_a) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hg0_ev : ∀ r ∈ Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a), ∀ s ∈ Ioo (-ib.δs_a) ib.δs_a,
      g0 r (-s) = g0 r s := by
    intro r hr s hs
    have habs : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le ib.δs_a_le
    have hΓs : oc.gn.Γ (-s) = oc.gn.Γ s := ib.Γ_ev0 s habs
    have hl : oc.gn.Γ s * r ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      (ib.U_a_maps (show (r, s) ∈ _ from ⟨hr, hδs_sub hs⟩)).1
    have hfs := (oc.gn_parity_zero (oc.gn.Γ s * r) hl s habs).2.2.2.2.2
    simp only [g0, hΓs, hfs]
  have hgL_ev : ∀ r ∈ Ioo (-ib.δr_a) (ib.r₀ + ib.δr_a), ∀ t ∈ Ioo (-ib.δs_a) ib.δs_a,
      gL r (-t) = gL r t := by
    intro r hr t ht
    have habs : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le ib.δs_a_le
    have hΓt : oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t) := ib.Γ_evL t habs
    have hl : oc.gn.Γ (oc.gn.L - t) * r ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      (ib.U_a_maps (hrev_maps (show (r, t) ∈ _ from ⟨hr, hδs_sub ht⟩))).1
    have hft := (oc.gn_parity_L (oc.gn.Γ (oc.gn.L - t) * r) hl t habs).2.2.2.2.2
    dsimp only [gL]
    rw [sub_neg_eq_add, hΓt, hft]
  obtain ⟨hdiv0_cd, hdiv0_ev, hdiv0_eq⟩ := smoothDivByS2_spec (g := g0) (neg_lt_zero.mpr ib.δs_a_pos)
    (by linarith [ib.δs_a_pos]) ib.δs_a_pos hδs_sub hg0_cd
    (fun _ _ => by dsimp only [g0]; exact sub_self _) hg0_ev
  obtain ⟨hdivL_cd, hdivL_ev, hdivL_eq⟩ := smoothDivByS2_spec (g := gL) (neg_lt_zero.mpr ib.δs_a_pos)
    (by linarith [ib.δs_a_pos]) ib.δs_a_pos hδs_sub hgL_cd
    (fun _ _ => by dsimp only [gL]; rw [sub_zero, sub_self]) hgL_ev
  have hdet0_cc : ∀ r ∈ Icc 0 ib.r₀, ∀ s ∈ Icc 0 oc.gn.L,
      (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * smoothDivByS2 g0 r s := by
    intro r hr s hs
    have hax : (oc.gn.f (oc.gn.Γ 0 * r) 0).det = 0 :=
      oc.gn.detf_axis_left _ ⟨mul_nonneg (oc.gn.Γ_pos 0).le hr.1,
        (ib.hr₀_spec r hr 0 ⟨le_rfl, hL.le⟩).1⟩
    have h1 := hdiv0_eq r ⟨by linarith [hr.1, ib.δr_a_pos], by linarith [hr.2, ib.δr_a_pos]⟩ s
      ⟨by linarith [hs.1, ib.δs_a_pos], by linarith [hs.2, ib.δs_a_pos]⟩
    simpa only [g0, hax, sub_zero] using h1
  have hdetL_cc : ∀ r ∈ Icc 0 ib.r₀, ∀ t ∈ Icc 0 oc.gn.L,
      (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * smoothDivByS2 gL r t := by
    intro r hr t ht
    have hax : (oc.gn.f (oc.gn.Γ oc.gn.L * r) oc.gn.L).det = 0 :=
      oc.gn.detf_axis_right _ ⟨mul_nonneg (oc.gn.Γ_pos oc.gn.L).le hr.1,
        (ib.hr₀_spec r hr oc.gn.L ⟨hL.le, le_rfl⟩).1⟩
    have h1 := hdivL_eq r ⟨by linarith [hr.1, ib.δr_a_pos], by linarith [hr.2, ib.δr_a_pos]⟩ t
      ⟨by linarith [ht.1, ib.δs_a_pos], by linarith [ht.2, ib.δs_a_pos]⟩
    simpa only [gL, hax, sub_zero] using h1
  exact ⟨{
    r₀ := ib.r₀, r₀_pos := ib.r₀_pos, hr₀_spec := ib.hr₀_spec
    δr_a := ib.δr_a, δr_a_pos := ib.δr_a_pos
    δs_a := ib.δs_a, δs_a_pos := ib.δs_a_pos, δs_a_le := ib.δs_a_le, δs_a_lt := ib.δs_a_lt
    Γ_cd_a := ib.Γ_cd_a, Γ_ev0 := ib.Γ_ev0, Γ_evL := ib.Γ_evL
    U_a_maps := ib.U_a_maps, hD_a := ib.hD_a, hβ_a := ib.hβ_a, hη_a := ib.hη_a
    detDivS2_0 := smoothDivByS2 g0, detDivS2_L := smoothDivByS2 gL
    hdiv0_cd := hdiv0_cd, hdivL_cd := hdivL_cd
    hdiv0_ev := hdiv0_ev, hdivL_ev := hdivL_ev
    hdet0_cc := hdet0_cc, hdetL_cc := hdetL_cc }⟩

/-- Build Stage 1 (`PreDetDivData oc`): positivity of `detDivS2_0, detDivS2_L` at the poles and
shrunk positive radius `r₁`. -/
lemma buildPreDetDiv_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (PreDetDivData oc) := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  obtain ⟨rd⟩ := buildRawDetDiv_exists oc
  have hU_a_open : IsOpen (Ioo (-rd.δr_a) (rd.r₀ + rd.δr_a) ×ˢ Ioo (-rd.δs_a) (oc.gn.L + rd.δs_a)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈
      Ioo (-rd.δr_a) (rd.r₀ + rd.δr_a) ×ˢ Ioo (-rd.δs_a) (oc.gn.L + rd.δs_a) :=
    ⟨⟨neg_lt_zero.mpr rd.δr_a_pos, by linarith [rd.r₀_pos, rd.δr_a_pos]⟩,
     ⟨neg_lt_zero.mpr rd.δs_a_pos, by linarith [rd.δs_a_pos]⟩⟩
  have hdiv0_00_pos : 0 < rd.detDivS2_0 0 0 := by
    have hcont : ContinuousAt (fun s => Real.sqrt (rd.detDivS2_0 0 s)) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        ((rd.hdiv0_cd.continuousOn.continuousAt (hU_a_open.mem_nhds h00_mem)).comp
          (continuous_const.prodMk continuous_id).continuousAt)
    have hlim1 : Tendsto (fun s => Real.sqrt (oc.gn.f 0 s).det / s) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt (rd.detDivS2_0 0 0))) := by
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hL] with s hs
      have h1 := rd.hdet0_cc 0 ⟨le_rfl, rd.r₀_pos.le⟩ s (Ioo_subset_Icc_self hs)
      simp only [mul_zero] at h1
      rw [h1, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le, mul_div_cancel_left₀ _ hs.1.ne']
    have hlim2 : Tendsto (fun s => Real.sqrt (oc.gn.f 0 s).det / s) (𝓝[>] (0 : ℝ))
        (𝓝 (oc.gn.sqrtDetf0' 0)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp (oc.gn.sqrtDetf0_deriv 0 ⟨le_rfl, hL.le⟩)
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 oc.gn.L \ {0}] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT hL] with s hs
          exact ⟨Ioo_subset_Icc_self hs, hs.1.ne'⟩))
      refine (hd.mono_left hle).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [slope_def_field, oc.gn.detf_axis_left 0 ⟨le_rfl, oc.gn.l₀_pos.le⟩]
    have hsq_pos : 0 < Real.sqrt (rd.detDivS2_0 0 0) := by
      rw [tendsto_nhds_unique hlim1 hlim2]
      exact oc.gn.sqrtDetf0'_left_pos
    by_contra hle
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  have hdivL_00_pos : 0 < rd.detDivS2_L 0 0 := by
    have hcont : ContinuousAt (fun t => Real.sqrt (rd.detDivS2_L 0 t)) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        ((rd.hdivL_cd.continuousOn.continuousAt (hU_a_open.mem_nhds h00_mem)).comp
          (continuous_const.prodMk continuous_id).continuousAt)
    have hlim1 : Tendsto (fun t => -(Real.sqrt (oc.gn.f 0 (oc.gn.L - t)).det / t)) (𝓝[>] (0 : ℝ))
        (𝓝 (-Real.sqrt (rd.detDivS2_L 0 0))) := by
      refine (hcont.tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hL] with t ht
      have h1 := rd.hdetL_cc 0 ⟨le_rfl, rd.r₀_pos.le⟩ t (Ioo_subset_Icc_self ht)
      simp only [mul_zero] at h1
      rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le, mul_div_cancel_left₀ _ ht.1.ne']
    have hlim2 : Tendsto (fun t => -(Real.sqrt (oc.gn.f 0 (oc.gn.L - t)).det / t)) (𝓝[>] (0 : ℝ))
        (𝓝 (oc.gn.sqrtDetf0' oc.gn.L)) := by
      have hd := hasDerivWithinAt_iff_tendsto_slope.mp (oc.gn.sqrtDetf0_deriv oc.gn.L ⟨hL.le, le_rfl⟩)
      have htend_Lm : Tendsto (fun t : ℝ => oc.gn.L - t) (𝓝[>] (0 : ℝ))
          (𝓝[Icc 0 oc.gn.L \ {oc.gn.L}] oc.gn.L) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h1 : Tendsto (fun t : ℝ => oc.gn.L - t) (𝓝[>] (0 : ℝ)) (𝓝 (oc.gn.L - 0)) :=
            ((tendsto_const_nhds (x := oc.gn.L)).sub tendsto_id).mono_left nhdsWithin_le_nhds
          simpa only [sub_zero] using h1
        · filter_upwards [Ioo_mem_nhdsGT hL] with t ht
          refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
          simp only [Set.mem_singleton_iff]
          linarith [ht.1]
      refine (hd.comp htend_Lm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, slope_def_field,
        oc.gn.detf_axis_right 0 ⟨le_rfl, oc.gn.l₀_pos.le⟩, Real.sqrt_zero, sub_zero,
        sub_sub_cancel_left]
      field_simp [ht.ne']
    have hsq_pos : 0 < Real.sqrt (rd.detDivS2_L 0 0) := by
      have heq := tendsto_nhds_unique hlim1 hlim2
      linarith [oc.gn.sqrtDetf0'_right_neg]
    by_contra hle
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  have hcont0 : ContinuousAt (fun r : ℝ => rd.detDivS2_0 r 0) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => rd.detDivS2_0 p.1 p.2)
      (f := fun r : ℝ => (r, (0 : ℝ))) (x := (0 : ℝ))
      (rd.hdiv0_cd.continuousOn.continuousAt (hU_a_open.mem_nhds h00_mem))
      (continuous_id.prodMk continuous_const).continuousAt
  have hcontL : ContinuousAt (fun r : ℝ => rd.detDivS2_L r 0) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => rd.detDivS2_L p.1 p.2)
      (f := fun r : ℝ => (r, (0 : ℝ))) (x := (0 : ℝ))
      (rd.hdivL_cd.continuousOn.continuousAt (hU_a_open.mem_nhds h00_mem))
      (continuous_id.prodMk continuous_const).continuousAt
  have hr1_ev0 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < rd.detDivS2_0 r 0 :=
    hcont0.eventually (isOpen_Ioi.mem_nhds hdiv0_00_pos)
  have hr1_evL : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < rd.detDivS2_L r 0 :=
    hcontL.eventually (isOpen_Ioi.mem_nhds hdivL_00_pos)
  obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.eventually_nhds_iff.mp (hr1_ev0.and hr1_evL)
  set r₁ := min (r_b / 2) rd.r₀
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr_b_pos) rd.r₀_pos
  have hr₁_le : r₁ ≤ rd.r₀ := min_le_right _ _
  have hdiv0_pos_cc : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Ico 0 oc.gn.L, 0 < rd.detDivS2_0 r s := by
    intro r hr s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hdist : dist r 0 < r_b := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_b_pos))
      exact (hr_b hdist).1
    · have h1 := rd.hdet0_cc r ⟨hr.1, hr.2.trans hr₁_le⟩ s ⟨hs.1, hs.2.le⟩
      have hdet_pos := oc.gn.detf_pos_open (oc.gn.Γ s * r)
        ⟨mul_nonneg (oc.gn.Γ_pos s).le hr.1, (rd.hr₀_spec r ⟨hr.1, hr.2.trans hr₁_le⟩ s ⟨hs.1, hs.2.le⟩).1⟩
        s ⟨hs_pos, hs.2⟩
      rw [h1] at hdet_pos
      exact pos_of_mul_pos_right hdet_pos (sq_nonneg s)
  have hdivL_pos_cc : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Ico 0 oc.gn.L, 0 < rd.detDivS2_L r t := by
    intro r hr t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hdist : dist r 0 < r_b := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact hr.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_b_pos))
      exact (hr_b hdist).2
    · have h1 := rd.hdetL_cc r ⟨hr.1, hr.2.trans hr₁_le⟩ t ⟨ht.1, ht.2.le⟩
      have hLt : oc.gn.L - t ∈ Ioo 0 oc.gn.L := ⟨by linarith [ht.2], by linarith [ht_pos]⟩
      have hdet_pos := oc.gn.detf_pos_open (oc.gn.Γ (oc.gn.L - t) * r)
        ⟨mul_nonneg (oc.gn.Γ_pos _).le hr.1,
         (rd.hr₀_spec r ⟨hr.1, hr.2.trans hr₁_le⟩ (oc.gn.L - t) (Ioo_subset_Icc_self hLt)).1⟩
        (oc.gn.L - t) hLt
      rw [h1] at hdet_pos
      exact pos_of_mul_pos_right hdet_pos (sq_nonneg t)
  exact ⟨{
    r₀ := rd.r₀, r₀_pos := rd.r₀_pos, r₁ := r₁, r₁_pos := hr₁_pos, r₁_le := hr₁_le
    hr₀_spec := rd.hr₀_spec
    δr_a := rd.δr_a, δr_a_pos := rd.δr_a_pos
    δs_a := rd.δs_a, δs_a_pos := rd.δs_a_pos, δs_a_le := rd.δs_a_le, δs_a_lt := rd.δs_a_lt
    Γ_cd_a := rd.Γ_cd_a, Γ_ev0 := rd.Γ_ev0, Γ_evL := rd.Γ_evL
    U_a_maps := rd.U_a_maps, hD_a := rd.hD_a, hβ_a := rd.hβ_a, hη_a := rd.hη_a
    detDivS2_0 := rd.detDivS2_0, detDivS2_L := rd.detDivS2_L
    hdiv0_cd := rd.hdiv0_cd, hdivL_cd := rd.hdivL_cd
    hdiv0_ev := rd.hdiv0_ev, hdivL_ev := rd.hdivL_ev
    hdet0_cc := rd.hdet0_cc, hdetL_cc := rd.hdetL_cc
    hdiv0_pos_cc := hdiv0_pos_cc, hdivL_pos_cc := hdivL_pos_cc }⟩

/-- Stage 2 helper: shrunk box `U_rs` with opaque smooth `Y_sm, B_sm, η_sm` and their parities. -/
private structure GluedYData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  r₁ : ℝ
  r₁_pos : 0 < r₁
  δ_r : ℝ
  δ_r_pos : 0 < δ_r
  δ_s : ℝ
  δ_s_pos : 0 < δ_s
  δ_s_lt : δ_s < oc.gn.L / 6
  δ_s_le : δ_s ≤ oc.ε_s
  Γ_smooth : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δ_s) (oc.gn.L + δ_s))
  Γ_even_zero : ∀ t, |t| < δ_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_even_L : ∀ t, |t| < δ_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  Γr_le : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L, oc.gn.Γ s * r ≤ oc.gn.l₀
  U_rs_maps : MapsTo (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2))
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
    (Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ×ˢ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s))
  D_pos_box : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
    0 < oc.gn.D (oc.gn.Γ s * r) s
  β_pos_box : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
    0 < oc.gn.β (oc.gn.Γ s * r) s
  detDivS2_0 : ℝ → ℝ → ℝ
  detDivS2_L : ℝ → ℝ → ℝ
  detDivS2_0_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_0 p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_L_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_L p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_0_even : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s,
    detDivS2_0 r (-s) = detDivS2_0 r s
  detDivS2_L_even : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    detDivS2_L r (-t) = detDivS2_L r t
  detDivS2_0_eq : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * detDivS2_0 r s
  detDivS2_L_eq : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * detDivS2_L r t
  detDivS2_0_pos : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Ico 0 oc.gn.L, 0 < detDivS2_0 r s
  detDivS2_L_pos : ∀ r ∈ Icc 0 r₁, ∀ t ∈ Ico 0 oc.gn.L, 0 < detDivS2_L r t
  Y_sm : ℝ → ℝ → ℝ
  B_sm : ℝ → ℝ → ℝ
  η_sm : ℝ → ℝ → ℝ
  Y_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  B_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => B_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  η_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => η_sm p.1 p.2)
    (Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  B_pos_box : ∀ p ∈ Ioo (-δ_r) (r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s), 0 < B_sm p.1 p.2
  B_sm_def : ∀ r s, B_sm r s = Real.sqrt (oc.gn.β (oc.gn.Γ s * r) s * oc.gn.D (oc.gn.Γ s * r) s)
  η_sm_def : ∀ r s, η_sm r s = oc.gn.orbitEta r s
  Y_sm_eq : ∀ r ∈ Icc 0 r₁, ∀ s ∈ Icc 0 oc.gn.L,
    Y_sm r s = 2 * oc.gn.Γ s * Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * (oc.gn.f (oc.gn.Γ s * r) s).det)
  Y_sm_odd_zero : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, Y_sm r (-s) = -Y_sm r s
  Y_sm_odd_L : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    Y_sm r (oc.gn.L + t) = -Y_sm r (oc.gn.L - t)
  B_sm_even_zero : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, B_sm r (-s) = B_sm r s
  B_sm_even_L : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    B_sm r (oc.gn.L + t) = B_sm r (oc.gn.L - t)
  η_sm_odd_zero : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, η_sm r (-s) = -η_sm r s
  η_sm_odd_L : ∀ r ∈ Ioo (-δ_r) (r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    η_sm r (oc.gn.L + t) = -η_sm r (oc.gn.L - t)

/-- Build Stage 2 (`GluedYData oc`): shrink `U_a` and glue `Y_sm` via `Real.smoothTransition`. -/
private lemma buildGluedY_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (GluedYData oc) := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  obtain ⟨pd⟩ := buildPreDetDiv_exists oc
  have hsub1 : Ioo (-pd.δr_a) (pd.r₁ + pd.δr_a) ×ˢ Ioo (-pd.δs_a) (oc.gn.L + pd.δs_a) ⊆
      Ioo (-pd.δr_a) (pd.r₀ + pd.δr_a) ×ˢ Ioo (-pd.δs_a) (oc.gn.L + pd.δs_a) :=
    prod_mono (Ioo_subset_Ioo le_rfl (by linarith [pd.r₁_le])) Subset.rfl
  have hsub23 : Ioo (-pd.δr_a) (pd.r₁ + pd.δr_a) ×ˢ Ioo (-pd.δs_a) (2 * oc.gn.L / 3 + pd.δs_a) ⊆
      Ioo (-pd.δr_a) (pd.r₀ + pd.δr_a) ×ˢ Ioo (-pd.δs_a) (oc.gn.L + pd.δs_a) :=
    prod_mono (Ioo_subset_Ioo le_rfl (by linarith [pd.r₁_le])) (Ioo_subset_Ioo le_rfl (by linarith))
  obtain ⟨δr1, hδr1, δs1, hδs1, hD_box⟩ := exists_pos_box_around_rect pd.r₁_pos hL pd.δr_a_pos pd.δs_a_pos
    (pd.hD_a.continuousOn.mono hsub1)
    (fun r hr s hs => (pd.hr₀_spec r ⟨hr.1, hr.2.trans pd.r₁_le⟩ s hs).2)
  obtain ⟨δr2, hδr2, δs2, hδs2, hβ_box⟩ := exists_pos_box_around_rect pd.r₁_pos hL pd.δr_a_pos pd.δs_a_pos
    (pd.hβ_a.continuousOn.mono hsub1)
    (fun r hr s hs => oc.gn.β_pos _ ⟨mul_nonneg (oc.gn.Γ_pos s).le hr.1,
      (pd.hr₀_spec r ⟨hr.1, hr.2.trans pd.r₁_le⟩ s hs).1⟩ s hs)
  obtain ⟨δr3, hδr3, δs3, hδs3, hdiv0_box⟩ := exists_pos_box_around_rect pd.r₁_pos (by positivity : 0 < 2 * oc.gn.L / 3)
    pd.δr_a_pos pd.δs_a_pos (pd.hdiv0_cd.continuousOn.mono hsub23)
    (fun r hr s hs => pd.hdiv0_pos_cc r hr s ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨δr4, hδr4, δs4, hδs4, hdivL_box⟩ := exists_pos_box_around_rect pd.r₁_pos (by positivity : 0 < 2 * oc.gn.L / 3)
    pd.δr_a_pos pd.δs_a_pos (pd.hdivL_cd.continuousOn.mono hsub23)
    (fun r hr t ht => pd.hdivL_pos_cc r hr t ⟨ht.1, by linarith [ht.2]⟩)
  set δ_r := min (min δr1 δr2) (min δr3 δr4)
  set δ_s := min (min δs1 δs2) (min δs3 δs4)
  have hδ_r : 0 < δ_r := lt_min (lt_min hδr1.1 hδr2.1) (lt_min hδr3.1 hδr4.1)
  have hδ_s : 0 < δ_s := lt_min (lt_min hδs1.1 hδs2.1) (lt_min hδs3.1 hδs4.1)
  have hδr_le1 : δ_r ≤ δr1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr_le2 : δ_r ≤ δr2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr_le3 : δ_r ≤ δr3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr_le4 : δ_r ≤ δr4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδs_le1 : δ_s ≤ δs1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδs_le2 : δ_s ≤ δs2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδs_le3 : δ_s ≤ δs3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδs_le4 : δ_s ≤ δs4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδr_le_a : δ_r ≤ pd.δr_a := hδr_le1.trans hδr1.2
  have hδs_le_a : δ_s ≤ pd.δs_a := hδs_le1.trans hδs1.2
  have hδs_lt : δ_s < oc.gn.L / 6 := hδs_le_a.trans_lt pd.δs_a_lt
  have hδs_le : δ_s ≤ oc.ε_s := hδs_le_a.trans pd.δs_a_le
  have hU_rs_open : IsOpen (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hU_rs_sub_a : Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) ⊆
      Ioo (-pd.δr_a) (pd.r₀ + pd.δr_a) ×ˢ Ioo (-pd.δs_a) (oc.gn.L + pd.δs_a) :=
    prod_mono (Ioo_subset_Ioo (by linarith) (by linarith [pd.r₁_le]))
      (Ioo_subset_Ioo (by linarith) (by linarith))
  have hD_pos_rs : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
      0 < oc.gn.D (oc.gn.Γ s * r) s := fun r hr s hs =>
    hD_box r ⟨by linarith [hr.1, hδr_le1], by linarith [hr.2, hδr_le1]⟩ s
           ⟨by linarith [hs.1, hδs_le1], by linarith [hs.2, hδs_le1]⟩
  have hβ_pos_rs : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
      0 < oc.gn.β (oc.gn.Γ s * r) s := fun r hr s hs =>
    hβ_box r ⟨by linarith [hr.1, hδr_le2], by linarith [hr.2, hδr_le2]⟩ s
           ⟨by linarith [hs.1, hδs_le2], by linarith [hs.2, hδs_le2]⟩
  have hdiv0_pos_23 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) (2 * oc.gn.L / 3 + δ_s),
      0 < pd.detDivS2_0 r s := fun r hr s hs =>
    hdiv0_box r ⟨by linarith [hr.1, hδr_le3], by linarith [hr.2, hδr_le3]⟩ s
              ⟨by linarith [hs.1, hδs_le3], by linarith [hs.2, hδs_le3]⟩
  have hdivL_pos_23 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) (2 * oc.gn.L / 3 + δ_s),
      0 < pd.detDivS2_L r t := fun r hr t ht =>
    hdivL_box r ⟨by linarith [hr.1, hδr_le4], by linarith [hr.2, hδr_le4]⟩ t
              ⟨by linarith [ht.1, hδs_le4], by linarith [ht.2, hδs_le4]⟩
  -- Define smooth glued `Y_sm` using `Real.smoothTransition` partition of unity.
  let χ (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - oc.gn.L / 3) / (oc.gn.L / 3))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  have hχ_one : ∀ s, s ≤ oc.gn.L / 3 → χ s = 1 := fun s hs => by
    dsimp only [χ]
    have hle : (s - oc.gn.L / 3) / (oc.gn.L / 3) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  have hχ_zero : ∀ s, 2 * oc.gn.L / 3 ≤ s → χ s = 0 := fun s hs => by
    dsimp only [χ]
    have hge : 1 ≤ (s - oc.gn.L / 3) / (oc.gn.L / 3) := by
      rw [le_div_iff₀ (by positivity : 0 < oc.gn.L / 3)]; linarith
    rw [Real.smoothTransition.one_of_one_le hge, sub_self]
  let Y1 (r s : ℝ) : ℝ :=
    χ s * (2 * oc.gn.Γ s * s * Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_0 r s))
  let Y2 (r s : ℝ) : ℝ :=
    (1 - χ s) * (2 * oc.gn.Γ s * (oc.gn.L - s) *
      Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_L r (oc.gn.L - s)))
  let Y_sm (r s : ℝ) : ℝ := Y1 r s + Y2 r s
  have hΓ_cd_rs : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δ_s) (oc.gn.L + δ_s)) :=
    pd.Γ_cd_a.mono (Ioo_subset_Ioo (by linarith) (by linarith))
  have hY1_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y1 p.1 p.2)
      (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) := by
    intro ⟨r, s⟩ ⟨hr, hs⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hs_hi : s < 2 * oc.gn.L / 3 + δ_s
    · have hpos : 0 < oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_0 r s :=
        mul_pos (hD_pos_rs r hr s hs) (hdiv0_pos_23 r hr s ⟨hs.1, hs_hi⟩)
      have hD_at := (pd.hD_a.mono hU_rs_sub_a).contDiffAt (hU_rs_open.mem_nhds ⟨hr, hs⟩)
      have hdiv_at := (pd.hdiv0_cd.mono hU_rs_sub_a).contDiffAt (hU_rs_open.mem_nhds ⟨hr, hs⟩)
      have hΓ_at := (hΓ_cd_rs.comp contDiffOn_snd (fun _ hp => hp.2)).contDiffAt
        (hU_rs_open.mem_nhds ⟨hr, hs⟩)
      exact (hχ_cd.comp contDiff_snd).contDiffAt.mul
        (((contDiffAt_const.mul hΓ_at).mul contDiffAt_snd).mul
          ((Real.contDiffAt_sqrt hpos.ne').comp (r, s) (hD_at.mul hdiv_at)))
    · have hs_gt : 2 * oc.gn.L / 3 < s := by linarith
      have hev : (fun p : ℝ × ℝ => Y1 p.1 p.2) =ᶠ[𝓝 (r, s)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hs_gt] with p hp
        simp [Y1, hχ_zero p.2 hp.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hY2_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y2 p.1 p.2)
      (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) := by
    intro ⟨r, s⟩ ⟨hr, hs⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hs_lo : oc.gn.L / 3 - δ_s < s
    · have hLs : oc.gn.L - s ∈ Ioo (-δ_s) (2 * oc.gn.L / 3 + δ_s) :=
        ⟨by linarith [hs.2], by linarith⟩
      have hpos : 0 < oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_L r (oc.gn.L - s) :=
        mul_pos (hD_pos_rs r hr s hs) (hdivL_pos_23 r hr (oc.gn.L - s) hLs)
      have hD_at := (pd.hD_a.mono hU_rs_sub_a).contDiffAt (hU_rs_open.mem_nhds ⟨hr, hs⟩)
      have hrev_at : (r, oc.gn.L - s) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
        ⟨hr, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
      have hdiv_at := ((pd.hdivL_cd.mono hU_rs_sub_a).contDiffAt (hU_rs_open.mem_nhds hrev_at)).comp
        (r, s) (contDiffAt_fst.prodMk (contDiffAt_const.sub contDiffAt_snd))
      have hΓ_at := (hΓ_cd_rs.comp contDiffOn_snd (fun _ hp => hp.2)).contDiffAt
        (hU_rs_open.mem_nhds ⟨hr, hs⟩)
      exact (contDiffAt_const.sub (hχ_cd.comp contDiff_snd).contDiffAt).mul
        (((contDiffAt_const.mul hΓ_at).mul (contDiffAt_const.sub contDiffAt_snd)).mul
          ((Real.contDiffAt_sqrt hpos.ne').comp (r, s) (hD_at.mul hdiv_at)))
    · have hs_lt : s < oc.gn.L / 3 := by linarith
      have hev : (fun p : ℝ × ℝ => Y2 p.1 p.2) =ᶠ[𝓝 (r, s)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hs_lt] with p hp
        simp [Y2, hχ_one p.2 hp.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hY_sm_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y_sm p.1 p.2)
      (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) := hY1_cd.add hY2_cd
  have hY_sm_eq : ∀ r ∈ Icc 0 pd.r₁, ∀ s ∈ Icc 0 oc.gn.L,
      Y_sm r s = 2 * oc.gn.Γ s * Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * (oc.gn.f (oc.gn.Γ s * r) s).det) := by
    intro r hr s hs
    have h1 : Y1 r s = χ s * (2 * oc.gn.Γ s *
        Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * (oc.gn.f (oc.gn.Γ s * r) s).det)) := by
      rcases le_or_gt s (2 * oc.gn.L / 3) with hle | hgt
      · have hdet := pd.hdet0_cc r ⟨hr.1, hr.2.trans pd.r₁_le⟩ s hs
        dsimp only [Y1]
        rw [hdet]
        have hmul : oc.gn.D (oc.gn.Γ s * r) s * (s ^ 2 * pd.detDivS2_0 r s) =
            s ^ 2 * (oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_0 r s) := by ring
        rw [hmul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
        ring
      · simp [Y1, hχ_zero s hgt.le]
    have h2 : Y2 r s = (1 - χ s) * (2 * oc.gn.Γ s *
        Real.sqrt (oc.gn.D (oc.gn.Γ s * r) s * (oc.gn.f (oc.gn.Γ s * r) s).det)) := by
      rcases le_or_gt (oc.gn.L / 3) s with hge | hlt
      · have hdet := pd.hdetL_cc r ⟨hr.1, hr.2.trans pd.r₁_le⟩ (oc.gn.L - s)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [sub_sub_cancel] at hdet
        dsimp only [Y2]
        rw [hdet]
        have hmul : oc.gn.D (oc.gn.Γ s * r) s * ((oc.gn.L - s) ^ 2 * pd.detDivS2_L r (oc.gn.L - s)) =
            (oc.gn.L - s) ^ 2 * (oc.gn.D (oc.gn.Γ s * r) s * pd.detDivS2_L r (oc.gn.L - s)) := by ring
        rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hs.2])]
        ring
      · simp [Y2, hχ_one s hlt.le]
    dsimp only [Y_sm]
    rw [h1, h2]
    ring
  let B_sm (r s : ℝ) : ℝ := Real.sqrt (oc.gn.β (oc.gn.Γ s * r) s * oc.gn.D (oc.gn.Γ s * r) s)
  let η_sm (r s : ℝ) : ℝ := oc.gn.orbitEta r s
  have hB_pos_rs : ∀ p ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s), 0 < B_sm p.1 p.2 :=
    fun p hp => Real.sqrt_pos.mpr (mul_pos (hβ_pos_rs p.1 hp.1 p.2 hp.2) (hD_pos_rs p.1 hp.1 p.2 hp.2))
  have hB_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => B_sm p.1 p.2)
      (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hpos : 0 < oc.gn.β (oc.gn.Γ p.2 * p.1) p.2 * oc.gn.D (oc.gn.Γ p.2 * p.1) p.2 :=
      mul_pos (hβ_pos_rs p.1 hp.1 p.2 hp.2) (hD_pos_rs p.1 hp.1 p.2 hp.2)
    have hβD := ((pd.hβ_a.mono hU_rs_sub_a).mul (pd.hD_a.mono hU_rs_sub_a)).contDiffAt (hU_rs_open.mem_nhds hp)
    exact (Real.contDiffAt_sqrt hpos.ne').comp p hβD
  have hη_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => η_sm p.1 p.2)
      (Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s)) := pd.hη_a.mono hU_rs_sub_a
  have hδs_sub_rs : Ioo (-δ_s) δ_s ⊆ Ioo (-δ_s) (oc.gn.L + δ_s) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hD_ev0 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s,
      oc.gn.D (oc.gn.Γ (-s) * r) (-s) = oc.gn.D (oc.gn.Γ s * r) s := by
    intro r hr s hs
    have habs : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le hδs_le
    have hΓs := pd.Γ_ev0 s habs
    have hpt : (r, s) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, hδs_sub_rs hs⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have hp := oc.gn_parity_zero (oc.gn.Γ s * r) hl s habs
    simp only [SmoothGaussianNullCollar.D, hΓs, hp.1, hp.2.2.1, hp.2.2.2.2.2]
  have hD_evL : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
      oc.gn.D (oc.gn.Γ (oc.gn.L + t) * r) (oc.gn.L + t) =
      oc.gn.D (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) := by
    intro r hr t ht
    have habs : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le hδs_le
    have hΓt := pd.Γ_evL t habs
    have hpt : (r, oc.gn.L - t) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have hp := oc.gn_parity_L (oc.gn.Γ (oc.gn.L - t) * r) hl t habs
    simp only [SmoothGaussianNullCollar.D, hΓt, hp.1, hp.2.2.1, hp.2.2.2.2.2]
  have hY_odd0 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, Y_sm r (-s) = -Y_sm r s := by
    intro r hr s hs
    have habs : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le hδs_le
    have hs1 : s ≤ oc.gn.L / 3 := by linarith [hs.2, hδs_lt]
    have hns1 : -s ≤ oc.gn.L / 3 := by linarith [hs.1, hδs_lt]
    have hΓs := pd.Γ_ev0 s habs
    have hDs := hD_ev0 r hr s hs
    have hdivs := pd.hdiv0_ev r ⟨by linarith [hr.1], by linarith [hr.2, pd.r₁_le]⟩ s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [Y_sm, Y1, Y2]
    rw [hχ_one (-s) hns1, hχ_one s hs1, hDs, hΓs, hdivs]
    ring
  have hY_oddL : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
      Y_sm r (oc.gn.L + t) = -Y_sm r (oc.gn.L - t) := by
    intro r hr t ht
    have habs : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le hδs_le
    have hpt : 2 * oc.gn.L / 3 ≤ oc.gn.L + t := by linarith [ht.1, hδs_lt]
    have hmt : 2 * oc.gn.L / 3 ≤ oc.gn.L - t := by linarith [ht.2, hδs_lt]
    have hΓt := pd.Γ_evL t habs
    have hDt := hD_evL r hr t ht
    have hdivt := pd.hdivL_ev r ⟨by linarith [hr.1], by linarith [hr.2, pd.r₁_le]⟩ t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    dsimp only [Y_sm, Y1, Y2]
    rw [hχ_zero (oc.gn.L + t) hpt, hχ_zero (oc.gn.L - t) hmt, hDt, hΓt]
    have hs1 : oc.gn.L - (oc.gn.L + t) = -t := by ring
    have hs2 : oc.gn.L - (oc.gn.L - t) = t := by ring
    rw [hs1, hs2, hdivt]
    ring
  have hB_ev0 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, B_sm r (-s) = B_sm r s := by
    intro r hr s hs
    have habs : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le hδs_le
    have hΓs := pd.Γ_ev0 s habs
    have hpt : (r, s) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, hδs_sub_rs hs⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have hβs := (oc.gn_parity_zero (oc.gn.Γ s * r) hl s habs).2.2.2.1
    dsimp only [B_sm]
    rw [hD_ev0 r hr s hs, hΓs, hβs]
  have hB_evL : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
      B_sm r (oc.gn.L + t) = B_sm r (oc.gn.L - t) := by
    intro r hr t ht
    have habs : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le hδs_le
    have hΓt := pd.Γ_evL t habs
    have hpt : (r, oc.gn.L - t) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have hβt := (oc.gn_parity_L (oc.gn.Γ (oc.gn.L - t) * r) hl t habs).2.2.2.1
    dsimp only [B_sm]
    rw [hD_evL r hr t ht, hΓt, hβt]
  have hη_odd0 : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, η_sm r (-s) = -η_sm r s := by
    intro r hr s hs
    have habs : |s| < oc.ε_s := (abs_lt.mpr hs).trans_le hδs_le
    have hΓs := pd.Γ_ev0 s habs
    have hpt : (r, s) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, hδs_sub_rs hs⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have h0_mem : (0 : ℝ) ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      ⟨neg_lt_zero.mpr oc.ε_l_pos, by linarith [oc.gn.l₀_pos, oc.ε_l_pos]⟩
    have hp := oc.gn_parity_zero (oc.gn.Γ s * r) hl s habs
    have hp0 := oc.gn_parity_zero 0 h0_mem s habs
    have hC0 : oc.gn.C (oc.gn.Γ s * r) (-s) 0 = -oc.gn.C (oc.gn.Γ s * r) s 0 := congrFun hp.2.2.2.2.1 0
    have hC1 : oc.gn.C (oc.gn.Γ s * r) (-s) 1 = -oc.gn.C (oc.gn.Γ s * r) s 1 := congrFun hp.2.2.2.2.1 1
    simp only [η_sm, SmoothGaussianNullCollar.orbitEta, hΓs, hp.2.1, hp0.2.1, hp.2.2.1,
      hp.2.2.2.2.2, hC0, hC1]
    ring
  have hη_oddL : ∀ r ∈ Ioo (-δ_r) (pd.r₁ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
      η_sm r (oc.gn.L + t) = -η_sm r (oc.gn.L - t) := by
    intro r hr t ht
    have habs : |t| < oc.ε_s := (abs_lt.mpr ht).trans_le hδs_le
    have hΓt := pd.Γ_evL t habs
    have hpt : (r, oc.gn.L - t) ∈ Ioo (-δ_r) (pd.r₁ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s) :=
      ⟨hr, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    have hl := (pd.U_a_maps (hU_rs_sub_a hpt)).1
    have h0_mem : (0 : ℝ) ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) :=
      ⟨neg_lt_zero.mpr oc.ε_l_pos, by linarith [oc.gn.l₀_pos, oc.ε_l_pos]⟩
    have hp := oc.gn_parity_L (oc.gn.Γ (oc.gn.L - t) * r) hl t habs
    have hp0 := oc.gn_parity_L 0 h0_mem t habs
    have hC0 : oc.gn.C (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L + t) 0 =
        -oc.gn.C (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) 0 := congrFun hp.2.2.2.2.1 0
    have hC1 : oc.gn.C (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L + t) 1 =
        -oc.gn.C (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t) 1 := congrFun hp.2.2.2.2.1 1
    simp only [η_sm, SmoothGaussianNullCollar.orbitEta, hΓt, hp.2.1, hp0.2.1, hp.2.2.1,
      hp.2.2.2.2.2, hC0, hC1]
    ring
  exact ⟨{
    r₁ := pd.r₁, r₁_pos := pd.r₁_pos
    δ_r := δ_r, δ_r_pos := hδ_r, δ_s := δ_s, δ_s_pos := hδ_s
    δ_s_lt := hδs_lt, δ_s_le := hδs_le
    Γ_smooth := hΓ_cd_rs
    Γ_even_zero := fun t ht => pd.Γ_ev0 t (ht.trans_le hδs_le)
    Γ_even_L := fun t ht => pd.Γ_evL t (ht.trans_le hδs_le)
    Γr_le := fun r hr s hs => (pd.hr₀_spec r ⟨hr.1, hr.2.trans pd.r₁_le⟩ s hs).1
    U_rs_maps := fun p hp => pd.U_a_maps (hU_rs_sub_a hp)
    D_pos_box := hD_pos_rs, β_pos_box := hβ_pos_rs
    detDivS2_0 := pd.detDivS2_0, detDivS2_L := pd.detDivS2_L
    detDivS2_0_smooth := pd.hdiv0_cd.mono hU_rs_sub_a
    detDivS2_L_smooth := pd.hdivL_cd.mono hU_rs_sub_a
    detDivS2_0_even := fun r hr s hs =>
      pd.hdiv0_ev r ⟨by linarith [hr.1], by linarith [hr.2, pd.r₁_le]⟩ s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    detDivS2_L_even := fun r hr t ht =>
      pd.hdivL_ev r ⟨by linarith [hr.1], by linarith [hr.2, pd.r₁_le]⟩ t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    detDivS2_0_eq := fun r hr s hs => pd.hdet0_cc r ⟨hr.1, hr.2.trans pd.r₁_le⟩ s hs
    detDivS2_L_eq := fun r hr t ht => pd.hdetL_cc r ⟨hr.1, hr.2.trans pd.r₁_le⟩ t ht
    detDivS2_0_pos := pd.hdiv0_pos_cc, detDivS2_L_pos := pd.hdivL_pos_cc
    Y_sm := Y_sm, B_sm := B_sm, η_sm := η_sm
    Y_sm_smooth := hY_sm_cd, B_sm_smooth := hB_cd, η_sm_smooth := hη_cd
    B_pos_box := hB_pos_rs
    B_sm_def := fun _ _ => rfl, η_sm_def := fun _ _ => rfl, Y_sm_eq := hY_sm_eq
    Y_sm_odd_zero := hY_odd0, Y_sm_odd_L := hY_oddL
    B_sm_even_zero := hB_ev0, B_sm_even_L := hB_evL
    η_sm_odd_zero := hη_odd0, η_sm_odd_L := hη_oddL }⟩

/-- Construct `PreHarmonicCollarData oc` by propagating `C^∞` smoothness and pole parities
from `GluedYData oc` to `P_sm, Q_sm, Sform_sm, X_sm`. -/
theorem buildPreHarmonicCollar_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (PreHarmonicCollarData oc) := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  obtain ⟨gy⟩ := buildGluedY_exists oc
  have hU_rs_open : IsOpen (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) :=
    isOpen_Ioo.prod isOpen_Ioo
  let P_sm (r s : ℝ) : ℝ := gy.Y_sm r s + r * p1 gy.Y_sm r s
  let Q_sm (r s : ℝ) : ℝ := (p2 gy.Y_sm r s - gy.η_sm r s * P_sm r s) / gy.B_sm r s
  let Sform_sm (r s : ℝ) : ℝ := r * (gy.η_sm r s * Q_sm r s - gy.B_sm r s * P_sm r s)
  let X_sm (r s : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, Q_sm (u * r) s
  have hP_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => P_sm p.1 p.2)
      (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) :=
    gy.Y_sm_smooth.add (contDiffOn_fst.mul (contDiffOn_p1 hU_rs_open gy.Y_sm_smooth))
  have hQ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q_sm p.1 p.2)
      (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) :=
    ((contDiffOn_p2 hU_rs_open gy.Y_sm_smooth).sub (gy.η_sm_smooth.mul hP_cd)).div gy.B_sm_smooth
      (fun p hp => (gy.B_pos_box p hp).ne')
  have hSform_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Sform_sm p.1 p.2)
      (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) :=
    contDiffOn_fst.mul ((gy.η_sm_smooth.mul hQ_cd).sub (gy.B_sm_smooth.mul hP_cd))
  have hX_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X_sm p.1 p.2)
      (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) := by
    let Wx : Set ((ℝ × ℝ) × ℝ) :=
      {q | (q.2 * q.1.1, q.1.2) ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)}
    have hWx : IsOpen Wx :=
      hU_rs_open.preimage ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))
    have hUWx : (Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s)) ×ˢ
        Icc (0 : ℝ) 1 ⊆ Wx := fun ⟨⟨r, s⟩, u⟩ ⟨⟨hr, hs⟩, hu⟩ =>
      ⟨mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr gy.δ_r_pos) (by linarith [gy.r₁_pos, gy.δ_r_pos]) hr hu, hs⟩
    have hFx : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => Q_sm (q.2 * q.1.1) q.1.2) Wx :=
      hQ_cd.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst)).contDiffOn (fun _ hq => hq)
    exact contDiffOn_unitInterval_integral hU_rs_open hWx hUWx hFx
  have hδs_sub_rs : Ioo (-gy.δ_s) gy.δ_s ⊆ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hQ_ev0 : ∀ r ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r), ∀ s ∈ Ioo (-gy.δ_s) gy.δ_s,
      Q_sm r (-s) = Q_sm r s := by
    intro r hr s hs
    have hp2 : p2 gy.Y_sm r (-s) = p2 gy.Y_sm r s :=
      odd_p2_even gy.δ_s_pos hδs_sub_rs gy.Y_sm_smooth gy.Y_sm_odd_zero r hr s hs
    have hp1 : p1 gy.Y_sm r (-s) = -p1 gy.Y_sm r s := by
      unfold p1
      have hev : (fun u => gy.Y_sm u (-s)) =ᶠ[𝓝 r] fun u => -gy.Y_sm u s := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact gy.Y_sm_odd_zero u hu s hs
      rw [hev.deriv_eq, deriv.fun_neg]
    dsimp only [Q_sm, P_sm]
    rw [hp2, hp1, gy.Y_sm_odd_zero r hr s hs, gy.η_sm_odd_zero r hr s hs, gy.B_sm_even_zero r hr s hs]
    ring
  have hQ_evL : ∀ r ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r), ∀ t ∈ Ioo (-gy.δ_s) gy.δ_s,
      Q_sm r (oc.gn.L + t) = Q_sm r (oc.gn.L - t) := by
    intro r hr t ht
    have hp2 : p2 gy.Y_sm r (oc.gn.L + t) = p2 gy.Y_sm r (oc.gn.L - t) := by
      let f (w : ℝ) : ℝ := gy.Y_sm r (oc.gn.L - w)
      have hfd : ∀ w ∈ Ioo (-gy.δ_s) gy.δ_s,
          HasDerivAt f (-p2 gy.Y_sm r (oc.gn.L - w)) w := fun w hw => by
        have hpt : (r, oc.gn.L - w) ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r) ×ˢ Ioo (-gy.δ_s) (oc.gn.L + gy.δ_s) :=
          ⟨hr, ⟨by linarith [hw.2], by linarith [hw.1]⟩⟩
        have h1 := (hasDerivAt_p2 hU_rs_open gy.Y_sm_smooth hpt).comp w
          ((hasDerivAt_id' w).const_sub oc.gn.L)
        exact h1.congr_deriv (by ring)
      have hf_diff : ∀ w ∈ Ioo (-gy.δ_s) gy.δ_s, DifferentiableAt ℝ f w := fun w hw =>
        (hfd w hw).differentiableAt
      have hf_odd : ∀ w ∈ Ioo (-gy.δ_s) gy.δ_s, f (-w) = -f w := fun w hw => by
        dsimp only [f]; rw [sub_neg_eq_add]; exact gy.Y_sm_odd_L r hr w hw
      have hd_ev := deriv_odd_is_even gy.δ_s_pos hf_diff hf_odd t ht
      have hnt : -t ∈ Ioo (-gy.δ_s) gy.δ_s := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [(hfd (-t) hnt).deriv, (hfd t ht).deriv, sub_neg_eq_add] at hd_ev
      linarith
    have hp1 : p1 gy.Y_sm r (oc.gn.L + t) = -p1 gy.Y_sm r (oc.gn.L - t) := by
      unfold p1
      have hev : (fun u => gy.Y_sm u (oc.gn.L + t)) =ᶠ[𝓝 r] fun u => -gy.Y_sm u (oc.gn.L - t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact gy.Y_sm_odd_L u hu t ht
      rw [hev.deriv_eq, deriv.fun_neg]
    dsimp only [Q_sm, P_sm]
    rw [hp2, hp1, gy.Y_sm_odd_L r hr t ht, gy.η_sm_odd_L r hr t ht, gy.B_sm_even_L r hr t ht]
    ring
  have hX_ev0 : ∀ r ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r), ∀ s ∈ Ioo (-gy.δ_s) gy.δ_s,
      X_sm r (-s) = X_sm r s := by
    intro r hr s hs
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact hQ_ev0 (u * r)
      (mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr gy.δ_r_pos) (by linarith [gy.r₁_pos, gy.δ_r_pos]) hr hu)
      s hs
  have hX_evL : ∀ r ∈ Ioo (-gy.δ_r) (gy.r₁ + gy.δ_r), ∀ t ∈ Ioo (-gy.δ_s) gy.δ_s,
      X_sm r (oc.gn.L + t) = X_sm r (oc.gn.L - t) := by
    intro r hr t ht
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact hQ_evL (u * r)
      (mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr gy.δ_r_pos) (by linarith [gy.r₁_pos, gy.δ_r_pos]) hr hu)
      t ht
  exact ⟨{
    r₁ := gy.r₁, r₁_pos := gy.r₁_pos
    δ_r := gy.δ_r, δ_r_pos := gy.δ_r_pos
    δ_s := gy.δ_s, δ_s_pos := gy.δ_s_pos
    δ_s_lt := gy.δ_s_lt, δ_s_le := gy.δ_s_le
    Γ_smooth := gy.Γ_smooth
    Γ_even_zero := gy.Γ_even_zero, Γ_even_L := gy.Γ_even_L
    Γr_le := gy.Γr_le, U_rs_maps := gy.U_rs_maps
    D_pos_box := gy.D_pos_box, β_pos_box := gy.β_pos_box
    detDivS2_0 := gy.detDivS2_0, detDivS2_L := gy.detDivS2_L
    detDivS2_0_smooth := gy.detDivS2_0_smooth, detDivS2_L_smooth := gy.detDivS2_L_smooth
    detDivS2_0_even := gy.detDivS2_0_even, detDivS2_L_even := gy.detDivS2_L_even
    detDivS2_0_eq := gy.detDivS2_0_eq, detDivS2_L_eq := gy.detDivS2_L_eq
    detDivS2_0_pos := gy.detDivS2_0_pos, detDivS2_L_pos := gy.detDivS2_L_pos
    Y_sm := gy.Y_sm, B_sm := gy.B_sm, η_sm := gy.η_sm
    P_sm := P_sm, Q_sm := Q_sm, Sform_sm := Sform_sm, X_sm := X_sm
    Y_sm_smooth := gy.Y_sm_smooth, B_sm_smooth := gy.B_sm_smooth, η_sm_smooth := gy.η_sm_smooth
    Q_sm_smooth := hQ_cd, Sform_sm_smooth := hSform_cd, X_sm_smooth := hX_cd
    B_sm_def := gy.B_sm_def, η_sm_def := gy.η_sm_def
    P_sm_def := fun _ _ => rfl, Q_sm_def := fun _ _ => rfl
    Sform_sm_def := fun _ _ => rfl, X_sm_def := fun _ _ => rfl
    Y_sm_eq := gy.Y_sm_eq
    X_sm_even_zero := hX_ev0, X_sm_even_L := hX_evL }⟩

/-! ## Section 3: Orbit-Metric Pullback and Pointwise Hodge-Star Equations -/

/-- On `regularExterior S`, the first Weyl coordinate `(c2.orbitMap p).1` equals the doubled
Killing area `2 √(-det (S.killingGram p))`. -/
lemma orbitMap_fst_eq_doubledArea {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (c2 : GlobalWeylMapData S c1)
    {p : S.M} (hp : p ∈ regularExterior S) :
    (c2.orbitMap p).1 = 2 * Real.sqrt (-(S.killingGram p).det) := by
  obtain ⟨c, hc⟩ := c1.atlas (c1.proj p)
  set z := c.chart (c1.proj p)
  have hz : z ∈ c.chart.target := c.chart.map_source hc
  obtain ⟨_, _, hchart⟩ := c2.hodge_on_chart c
  have hy := (hchart z hz).1
  have hsymm : c.chart.symm z = c1.proj p := c.chart.left_inv hc
  have hsec_proj : c1.proj (c.sec z) = c1.proj p := by rw [c.proj_sec z hz, hsymm]
  have hgram : S.killingGram (c.sec z) = S.killingGram p := by
    rw [← c1.gramOnB_eq _ (c.sec_mem z hz), hsec_proj, c1.gramOnB_eq p hp]
  dsimp only at hy
  rw [c2.weylOnB_eq p hp, ← hsymm, hy]
  unfold WeylMap.doubledArea WeylMap.areaRho
  dsimp only
  rw [hgram]

/-- Bilinear expansion of a continuous bilinear form along the standard `Pi.single` basis of
`ι → ℝ`. -/
private lemma bilinear_expand {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] V) (u w : ι → ℝ) :
    B (L u) (L w) = ∑ i : ι, ∑ j : ι, u i * w j * B (L (Pi.single i 1)) (L (Pi.single j 1)) := by
  have hsum : ∀ x : ι → ℝ, x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := fun x => by
    funext k; simp [Pi.single_apply]
  conv_lhs => rw [hsum u, hsum w]
  rw [map_sum, map_sum, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, _root_.smul_apply]
  simp only [smul_eq_mul]
  ring

/-- Exact vanishing of the `(0, 3, 4)` components of `metricGN *ᵥ u_hor` for the Schur-horizontal
lift `u_hor = ![dv, dl, ds, dφ0, dφ1]`. -/
private lemma metricGN_horizontal_orth (gn : SmoothGaussianNullCollar) {r s : ℝ}
    (hr : r ≠ 0) (hD : gn.D (gn.Γ s * r) s ≠ 0) (dr ds : ℝ) :
    let l := gn.Γ s * r
    let D := gn.D l s
    let η := gn.orbitEta r s
    let dl := gn.Γ s * (dr - gn.hs 0 s * r * ds)
    let dv := (dr / r + η * ds) / (l * D)
    let dφ0 := -(l * gn.a l s 0 * dv + gn.C l s 0 * ds)
    let dφ1 := -(l * gn.a l s 1 * dv + gn.C l s 1 * ds)
    let u : Coord5 := ![dv, dl, ds, dφ0, dφ1]
    (gn.metricGN (l, s) *ᵥ u) 0 = 0 ∧
    (gn.metricGN (l, s) *ᵥ u) 3 = 0 ∧
    (gn.metricGN (l, s) *ᵥ u) 4 = 0 := by
  have hΓ : gn.Γ s ≠ 0 := (gn.Γ_pos s).ne'
  have hl : gn.Γ s * r ≠ 0 := mul_ne_zero hΓ hr
  have hf10 : gn.f (gn.Γ s * r) s 1 0 = gn.f (gn.Γ s * r) s 0 1 := gn.f_symm _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [SmoothGaussianNullCollar.metricGN, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hf10]
    field_simp [hΓ, hr, hD]
    simp only [SmoothGaussianNullCollar.D, SmoothGaussianNullCollar.orbitEta, hf10]
    ring
  · simp [SmoothGaussianNullCollar.metricGN, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hf10]
    ring
  · simp [SmoothGaussianNullCollar.metricGN, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hf10]
    ring

/-- Pointwise orbit-metric pullback and Hodge-star equations on `(0, r₁) × (0, L)`. -/
theorem pointwise_orbit_hodge {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) (pre : PreHarmonicCollarData oc)
    {r₀' s₀' : ℝ} (hr₀' : r₀' ∈ Ioo 0 pre.r₁) (hs₀' : s₀' ∈ Ioo 0 oc.gn.L) :
    let x_phys : ℝ → ℝ → ℝ := fun r s => (c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s)).2
    (pre.Q_sm r₀' s₀' ≠ 0 ∨ pre.Sform_sm r₀' s₀' ≠ 0) ∧
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      p1 x_phys r₀' s₀' = τ * pre.Q_sm r₀' s₀' ∧
      p2 x_phys r₀' s₀' = τ * pre.Sform_sm r₀' s₀' := by
  have hL : 0 < oc.gn.L := oc.gn.L_pos
  have hΓ_pos : 0 < oc.gn.Γ s₀' := oc.gn.Γ_pos s₀'
  set l₀' := oc.gn.Γ s₀' * r₀'
  have hl₀'_pos : 0 < l₀' := mul_pos hΓ_pos hr₀'.1
  have hl₀'_le : l₀' ≤ oc.gn.l₀ := pre.Γr_le r₀' (Ioo_subset_Icc_self hr₀') s₀' (Ioo_subset_Icc_self hs₀')
  set p₀ := oc.collarSec l₀' s₀'
  have hp₀_reg : p₀ ∈ regularExterior S :=
    (oc.collarSec_regular_iff l₀' ⟨hl₀'_pos, hl₀'_le⟩ s₀' (Ioo_subset_Icc_self hs₀')).mpr hs₀'
  obtain ⟨c, hc_src⟩ := c1.atlas (c1.proj p₀)
  set z₀ := c.chart (c1.proj p₀)
  have hz₀ : z₀ ∈ c.chart.target := c.chart.map_source hc_src
  have hsymm_z0 : c.chart.symm z₀ = c1.proj p₀ := c.chart.left_inv hc_src
  have hproj_sec0 : c1.proj (c.sec z₀) = c1.proj p₀ := by rw [c.proj_sec z₀ hz₀, hsymm_z0]
  obtain ⟨t₀, θ₁₀, θ₂₀, hflow0⟩ :=
    (c1.proj_fiber_eq (c.sec z₀) (c.sec_mem z₀ hz₀) p₀ hp₀_reg).mp hproj_sec0
  let v₀ : Slot → ℝ := fun s => match s with
    | .inl 0 => z₀.1 | .inl 1 => z₀.2 | .inr 0 => t₀ | .inr 1 => θ₁₀ | .inr 2 => θ₂₀
  have hcirc_v0 : circularChartMap S c.sec v₀ = p₀ := hflow0
  let x₀ : Coord5 := ![0, l₀', s₀', 0, 0]
  have hG_x0 : oc.GMap x₀ = p₀ := oc.GMap_base l₀' s₀'
  -- Open neighborhoods and smoothness of `π := c.chart ∘ c1.proj` at `p₀`.
  let U_chart : Set S.M := regularExterior S ∩ c1.proj ⁻¹' c.chart.source
  have hU_chart_open : IsOpen U_chart := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hq_reg, hq_src⟩
    have hcont : ContinuousAt c1.proj q :=
      c1.proj_smooth.continuousOn.continuousAt ((isOpen_regularExterior c2).mem_nhds hq_reg)
    exact Filter.inter_mem ((isOpen_regularExterior c2).mem_nhds hq_reg)
      (hcont.preimage_mem_nhds (c.chart.open_source.mem_nhds hq_src))
  have hp₀_chart : p₀ ∈ U_chart := ⟨hp₀_reg, hc_src⟩
  let π : S.M → Plane := fun q => c.chart (c1.proj q)
  have hπ_smooth : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ π p₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ c1.proj p₀ :=
      c1.proj_smooth.contMDiffAt ((isOpen_regularExterior c2).mem_nhds hp₀_reg)
    have h2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c.chart (c1.proj p₀) :=
      (contMDiffOn_of_mem_maximalAtlas c.chart_mem).contMDiffAt (c.chart.open_source.mem_nhds hc_src)
    exact h2.comp p₀ h1
  have hπ_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π p₀ := hπ_smooth.mdifferentiableAt (by simp)
  -- Smoothness of `circularChartMap S c.sec` at `v₀` and `oc.GMap` at `x₀`.
  have hcirc_smooth : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞ (circularChartMap S c.sec) v₀ := by
    have h0_inl : ContDiff ℝ ∞ (fun v : Slot → ℝ => v (Sum.inl 0)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inl 0)).contDiff
    have h1_inl : ContDiff ℝ ∞ (fun v : Slot → ℝ => v (Sum.inl 1)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inl 1)).contDiff
    have hproj_base : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) ∞
        (fun v : Slot → ℝ => (v (Sum.inl 0), v (Sum.inl 1))) v₀ :=
      (h0_inl.prodMk h1_inl).contMDiff.contMDiffAt
    have hsec_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ c.sec z₀ :=
      c.sec_smooth.contMDiffAt (c.chart.open_target.mem_nhds hz₀)
    have hsec_v : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) ∞
        (fun v : Slot → ℝ => c.sec (v (Sum.inl 0), v (Sum.inl 1))) v₀ := hsec_at.comp v₀ hproj_base
    have h0 : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Slot → ℝ => v (Sum.inr 0)) v₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 0)).contDiff.contMDiff.contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Slot → ℝ => v (Sum.inr 1)) v₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 1)).contDiff.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Slot → ℝ => v (Sum.inr 2)) v₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 2)).contDiff.contMDiff.contMDiffAt
    have hax := S.axial_smooth.contMDiffAt.comp v₀ ((h1.prodMk h2).prodMk hsec_v)
    exact S.station_smooth.contMDiffAt.comp v₀ (h0.prodMk hax)
  have hcirc_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S c.sec) v₀ :=
    hcirc_smooth.mdifferentiableAt (by simp)
  have hx₀_dom : x₀ ∈ {y : Coord5 | y 1 ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ∧
      y 2 ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)} := by
    show l₀' ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ∧ s₀' ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)
    exact ⟨⟨by linarith [hl₀'_pos, oc.ε_l_pos], by linarith [hl₀'_le, oc.ε_l_pos]⟩,
      ⟨by linarith [hs₀'.1, oc.ε_s_pos], by linarith [hs₀'.2, oc.ε_s_pos]⟩⟩
  have hG_dom_open : IsOpen {y : Coord5 | y 1 ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ∧
      y 2 ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)} :=
    (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))
  have hG_smooth : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ oc.GMap x₀ :=
    oc.GMap_smooth.contMDiffAt (hG_dom_open.mem_nhds hx₀_dom)
  have hG_md : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) oc.GMap x₀ :=
    hG_smooth.mdifferentiableAt (by simp)
  -- `π ∘ circularChartMap S c.sec = L_plane` near `v₀`, hence `Dπ (L_c_p u) = (u (.inl 0), u (.inl 1))`.
  let Dπ : TangentSpace 𝓘(ℝ, Coord5) p₀ →L[ℝ] Plane := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π p₀
  let L_c : (Slot → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) (circularChartMap S c.sec v₀) :=
    mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S c.sec) v₀
  let L_G : Coord5 →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) (oc.GMap x₀) :=
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) oc.GMap x₀
  let L_c_p : (Slot → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₀ := hcirc_v0 ▸ L_c
  let L_G_p : Coord5 →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p₀ := hG_x0 ▸ L_G
  have hDπ_Lc : ∀ u : Slot → ℝ, Dπ (L_c_p u) = (u (Sum.inl 0), u (Sum.inl 1)) := by
    let L_plane : (Slot → ℝ) →L[ℝ] Plane :=
      (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : Slot)).prod
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1 : Slot))
    have hev : (π ∘ circularChartMap S c.sec) =ᶠ[𝓝 v₀] fun v => L_plane v := by
      have h1 : ∀ᶠ v in 𝓝 v₀, circularChartMap S c.sec v ∈ U_chart :=
        hcirc_smooth.continuousAt.preimage_mem_nhds (hU_chart_open.mem_nhds (by rwa [hcirc_v0]))
      have h2 : ∀ᶠ v in 𝓝 v₀, (v (Sum.inl 0), v (Sum.inl 1)) ∈ c.chart.target :=
        ((continuous_apply (Sum.inl 0 : Slot)).prodMk
          (continuous_apply (Sum.inl 1 : Slot))).continuousAt.preimage_mem_nhds
          (c.chart.open_target.mem_nhds hz₀)
      filter_upwards [h1, h2] with v hv1 hv2
      have hproj := (c1.proj_fiber_eq (c.sec (v (Sum.inl 0), v (Sum.inl 1))) (c.sec_mem _ hv2)
        (circularChartMap S c.sec v) hv1.1).mpr ⟨v (Sum.inr 0), v (Sum.inr 1), v (Sum.inr 2), rfl⟩
      dsimp only [Function.comp_apply, π, L_plane]
      rw [← hproj, c.proj_sec _ hv2, c.chart.right_inv hv2]
      rfl
    have hfd_c : fderiv ℝ (π ∘ circularChartMap S c.sec) v₀ = L_plane := by
      rw [hev.fderiv_eq]
      exact L_plane.hasFDerivAt.fderiv
    have hmf_c : (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) (π ∘ circularChartMap S c.sec) v₀ :
        (Slot → ℝ) →L[ℝ] Plane) = fderiv ℝ (π ∘ circularChartMap S c.sec) v₀ := mfderiv_eq_fderiv
    have heq_mf : (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) (π ∘ circularChartMap S c.sec) v₀ :
        (Slot → ℝ) →L[ℝ] Plane) = L_plane := hmf_c.trans hfd_c
    have aux : ∀ (q : S.M) (hq : circularChartMap S c.sec v₀ = q)
        (hπ_q : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π q) (u : Slot → ℝ),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π q : TangentSpace 𝓘(ℝ, Coord5) q →L[ℝ] Plane)
          ((hq ▸ L_c) u) = (u (Sum.inl 0), u (Sum.inl 1)) := by
      rintro _ rfl hπ_q u
      dsimp only
      have hcomp := mfderiv_comp v₀ hπ_q hcirc_md
      have h2 := congrArg (fun M : (Slot → ℝ) →L[ℝ] Plane => M u) (hcomp.symm.trans heq_mf)
      exact h2
    exact aux p₀ hcirc_v0 hπ_md
  -- Smoothness of `φ(r, s) = π (oc.collarSec (oc.gn.Γ s * r) s)` near `(r₀', s₀')` and `Dπ ∘ L_G_p`.
  let φ : ℝ × ℝ → Plane := fun p => π (oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)
  have hU_rs_open : IsOpen (Ioo (-pre.δ_r) (pre.r₁ + pre.δ_r) ×ˢ Ioo (-pre.δ_s) (oc.gn.L + pre.δ_s)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hpt_U : (r₀', s₀') ∈ Ioo (-pre.δ_r) (pre.r₁ + pre.δ_r) ×ˢ Ioo (-pre.δ_s) (oc.gn.L + pre.δ_s) :=
    ⟨⟨by linarith [hr₀'.1, pre.δ_r_pos], by linarith [hr₀'.2, pre.δ_r_pos]⟩,
     ⟨by linarith [hs₀'.1, pre.δ_s_pos], by linarith [hs₀'.2, pre.δ_s_pos]⟩⟩
  have hls_smooth : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) (r₀', s₀') :=
    (((pre.Γ_smooth.contDiffAt (isOpen_Ioo.mem_nhds hpt_U.2)).comp (r₀', s₀') contDiffAt_snd).mul
      contDiffAt_fst).prodMk contDiffAt_snd
  have hcol_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞ (fun p : ℝ × ℝ => oc.collarSec p.1 p.2)
      (l₀', s₀') :=
    oc.collarSec_smooth.contMDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx₀_dom.1, hx₀_dom.2⟩)
  have hcol_comp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞
      (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2) (r₀', s₀') :=
    hcol_at.comp (r₀', s₀') hls_smooth.contMDiffAt
  have hφ_cd : ContDiffAt ℝ ∞ φ (r₀', s₀') := by
    have hπ_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ π
        ((fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2) (r₀', s₀')) := hπ_smooth
    exact (hπ_at.comp (r₀', s₀') hcol_comp).contDiffAt
  have hφ_diff : DifferentiableAt ℝ φ (r₀', s₀') := hφ_cd.differentiableAt (by simp)
  -- `Dπ (L_G_p w) = fderiv ℝ (π ∘ oc.GMap) x₀ w`, and `π ∘ oc.GMap` is smooth at `x₀`.
  have hπG_diff : DifferentiableAt ℝ (π ∘ oc.GMap) x₀ := by
    have hcd : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ (π ∘ oc.GMap) x₀ :=
      (hG_x0.symm ▸ hπ_smooth).comp x₀ hG_smooth
    exact hcd.contDiffAt.differentiableAt (by simp)
  have hDπ_LG_comp : ∀ w : Coord5, Dπ (L_G_p w) = fderiv ℝ (π ∘ oc.GMap) x₀ w := by
    have hmf_eq : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) (π ∘ oc.GMap) x₀ : Coord5 →L[ℝ] Plane) =
        fderiv ℝ (π ∘ oc.GMap) x₀ := mfderiv_eq_fderiv
    have aux : ∀ (q : S.M) (hq : oc.GMap x₀ = q)
        (hπ_q : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π q) (w : Coord5),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) π q : TangentSpace 𝓘(ℝ, Coord5) q →L[ℝ] Plane)
          ((hq ▸ L_G) w) = fderiv ℝ (π ∘ oc.GMap) x₀ w := by
      rintro _ rfl hπ_q w
      dsimp only
      have hcomp := mfderiv_comp x₀ hπ_q hG_md
      have h2 := congrArg (fun M : Coord5 →L[ℝ] Plane => M w) (hcomp.symm.trans hmf_eq)
      exact h2
    exact aux p₀ hG_x0 hπ_md
  -- `π (oc.GMap x) = π (oc.collarSec (x 1) (x 2))` near `x₀`.
  have hπG_ev : (fun x : Coord5 => π (oc.GMap x)) =ᶠ[𝓝 x₀]
      fun x : Coord5 => π (oc.collarSec (x 1) (x 2)) := by
    have h1 : ∀ᶠ x in 𝓝 x₀, oc.GMap x ∈ U_chart :=
      hG_smooth.continuousAt.preimage_mem_nhds (hU_chart_open.mem_nhds (by rwa [hG_x0]))
    have hsec_U : ∀ᶠ x : Coord5 in 𝓝 x₀, oc.collarSec (x 1) (x 2) ∈ U_chart := by
      have hc : ContinuousAt (fun x : Coord5 => oc.collarSec (x 1) (x 2)) x₀ :=
        ContinuousAt.comp (g := fun p : ℝ × ℝ => oc.collarSec p.1 p.2)
          (f := fun x : Coord5 => (x 1, x 2)) (x := x₀) hcol_at.continuousAt
          ((continuous_apply 1).prodMk (continuous_apply 2)).continuousAt
      exact hc.preimage_mem_nhds (hU_chart_open.mem_nhds hp₀_chart)
    filter_upwards [h1, hsec_U] with x hx1 hx2
    obtain ⟨t, θ₁, θ₂, horb⟩ := oc.GMap_orbit x
    have hproj := (c1.proj_fiber_eq (oc.collarSec (x 1) (x 2)) hx2.1 (oc.GMap x) hx1.1).mpr
      ⟨t, θ₁, θ₂, horb⟩
    dsimp only [π]
    rw [hproj]
  have hDπ_LG_ker : ∀ k ∈ ({0, 3, 4} : Finset Slot5), Dπ (L_G_p (Pi.single k 1)) = 0 := by
    intro k hk
    rw [hDπ_LG_comp]
    let γ : ℝ → Coord5 := fun t => x₀ + t • Pi.single k 1
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ_d : HasDerivAt γ (Pi.single k 1) 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ)) |>.const_add x₀
    have hπG_γ0 : (fun x : Coord5 => π (oc.GMap x)) =ᶠ[𝓝 (γ 0)]
        fun x : Coord5 => π (oc.collarSec (x 1) (x 2)) := hγ0.symm ▸ hπG_ev
    have hev0 : ((π ∘ oc.GMap) ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => π p₀ := by
      filter_upwards [hγ_d.continuousAt.tendsto.eventually hπG_γ0] with t ht
      have h12 : γ t 1 = l₀' ∧ γ t 2 = s₀' := by
        dsimp only [γ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        fin_cases k <;> simp at hk <;> simp [x₀]
      show π (oc.GMap (γ t)) = π p₀
      rw [ht, h12.1, h12.2]
    have hfd : HasFDerivAt (π ∘ oc.GMap) (fderiv ℝ (π ∘ oc.GMap) x₀) (γ 0) := by
      rw [hγ0]; exact hπG_diff.hasFDerivAt
    have hd1 : HasDerivAt ((π ∘ oc.GMap) ∘ γ) (fderiv ℝ (π ∘ oc.GMap) x₀ (Pi.single k 1)) 0 :=
      hfd.comp_hasDerivAt 0 hγ_d
    have hd2 : HasDerivAt ((π ∘ oc.GMap) ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (π p₀)).congr_of_eventuallyEq hev0
    exact hd1.unique hd2
  -- Along base directions `(dr, ds)`, `Dπ (L_G_p ![0, dl, ds, 0, 0]) = fderiv ℝ φ (r₀', s₀') (dr, ds)`.
  have hDπ_LG_base : ∀ dr ds : ℝ,
      let dl := oc.gn.Γ s₀' * (dr - oc.gn.hs 0 s₀' * r₀' * ds)
      Dπ (L_G_p ![0, dl, ds, 0, 0]) = fderiv ℝ φ (r₀', s₀') (dr, ds) := by
    intro dr ds
    dsimp only
    rw [hDπ_LG_comp]
    let dl := oc.gn.Γ s₀' * (dr - oc.gn.hs 0 s₀' * r₀' * ds)
    let γ : ℝ → Coord5 := fun t =>
      ![0, oc.gn.Γ (s₀' + t * ds) * (r₀' + t * dr), s₀' + t * ds, 0, 0]
    have hγ0 : γ 0 = x₀ := by ext k; fin_cases k <;> simp [γ, x₀, l₀']
    have hs_d : HasDerivAt (fun t : ℝ => s₀' + t * ds) ds 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const ds).const_add s₀'
    have hr_d : HasDerivAt (fun t : ℝ => r₀' + t * dr) dr 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const dr).const_add r₀'
    have hγ_d : HasDerivAt γ ![0, dl, ds, 0, 0] 0 := by
      have hcoord : ∀ k : Slot5, HasDerivAt (fun t : ℝ => γ t k) ((![0, dl, ds, 0, 0] : Coord5) k) 0 := by
        intro k
        fin_cases k
        · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · have hΓ0 : HasDerivAt oc.gn.Γ (-oc.gn.hs 0 s₀' * oc.gn.Γ s₀') (s₀' + 0 * ds) := by
            simpa only [zero_mul, add_zero] using oc.gn.Γ_hasDerivAt hs₀'
          have hΓ_d := hΓ0.comp (0 : ℝ) hs_d
          have hmul := hΓ_d.mul hr_d
          have hval : (-oc.gn.hs 0 s₀' * oc.gn.Γ s₀' * ds) * (r₀' + 0 * dr) +
              oc.gn.Γ (s₀' + 0 * ds) * dr = dl := by
            simp only [zero_mul, add_zero]; dsimp only [dl]; ring
          exact hmul.congr_deriv hval
        · exact hs_d
        · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hfd := hasFDerivAt_pi.mpr fun k => (hcoord k).hasFDerivAt
      convert hfd.hasDerivAt using 1
      ext k; simp
    have hφ_curve : HasDerivAt (fun t : ℝ => φ (r₀' + t * dr, s₀' + t * ds))
        (fderiv ℝ φ (r₀', s₀') (dr, ds)) 0 := by
      have hc : HasDerivAt (fun t : ℝ => (r₀' + t * dr, s₀' + t * ds)) (dr, ds) 0 :=
        hr_d.prodMk hs_d
      have hfd : HasFDerivAt φ (fderiv ℝ φ (r₀', s₀')) (r₀' + 0 * dr, s₀' + 0 * ds) := by
        simpa only [zero_mul, add_zero] using hφ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hc
    have hπG_γ0 : (fun x : Coord5 => π (oc.GMap x)) =ᶠ[𝓝 (γ 0)]
        fun x : Coord5 => π (oc.collarSec (x 1) (x 2)) := hγ0.symm ▸ hπG_ev
    have hev : ((π ∘ oc.GMap) ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => φ (r₀' + t * dr, s₀' + t * ds) := by
      filter_upwards [hγ_d.continuousAt.tendsto.eventually hπG_γ0] with t ht
      simpa [γ, φ] using ht
    have hfd : HasFDerivAt (π ∘ oc.GMap) (fderiv ℝ (π ∘ oc.GMap) x₀) (γ 0) := by
      rw [hγ0]; exact hπG_diff.hasFDerivAt
    have hd1 : HasDerivAt ((π ∘ oc.GMap) ∘ γ) (fderiv ℝ (π ∘ oc.GMap) x₀ ![0, dl, ds, 0, 0]) 0 :=
      hfd.comp_hasDerivAt 0 hγ_d
    have hd2 : HasDerivAt ((π ∘ oc.GMap) ∘ γ) (fderiv ℝ φ (r₀', s₀') (dr, ds)) 0 :=
      hφ_curve.congr_of_eventuallyEq hev
    exact hd1.unique hd2
  -- Define Jacobian `J` of `φ` at `(r₀', s₀')` and prove `Jᵀ * c.q z₀ * J = orbitMetricMat D B η r₀'`.
  let J : WeylMap.BaseMat :=
    !![(fderiv ℝ φ (r₀', s₀') (1, 0)).1, (fderiv ℝ φ (r₀', s₀') (0, 1)).1;
       (fderiv ℝ φ (r₀', s₀') (1, 0)).2, (fderiv ℝ φ (r₀', s₀') (0, 1)).2]
  have hJ_mulVec : ∀ dr ds : ℝ,
      ((J *ᵥ ![dr, ds]) 0, (J *ᵥ ![dr, ds]) 1) = fderiv ℝ φ (r₀', s₀') (dr, ds) := by
    intro dr ds
    have hsplit : (dr, ds) = dr • ((1 : ℝ), (0 : ℝ)) + ds • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul]
    ext <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  set D₀ := oc.gn.D l₀' s₀'
  set B₀ := pre.B_sm r₀' s₀'
  set η₀ := pre.η_sm r₀' s₀'
  have hD₀_pos : 0 < D₀ := pre.D_pos_box r₀' hpt_U.1 s₀' hpt_U.2
  have hβ₀_pos : 0 < oc.gn.β l₀' s₀' := pre.β_pos_box r₀' hpt_U.1 s₀' hpt_U.2
  have hB₀_pos : 0 < B₀ := by
    dsimp only [B₀]; rw [pre.B_sm_def]; exact Real.sqrt_pos.mpr (mul_pos hβ₀_pos hD₀_pos)
  -- Express `S.g.form p₀` pullback on `L_c_p` and `L_G_p`.
  have hGc_bilin : ∀ u w : Slot → ℝ,
      S.g.form p₀ (L_c_p u) (L_c_p w) =
        ∑ i : Slot, ∑ j : Slot, u i * w j *
          WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ i j := by
    have aux : ∀ (q : S.M) (hq : circularChartMap S c.sec v₀ = q) (u w : Slot → ℝ),
        S.g.form q ((hq ▸ L_c) u) ((hq ▸ L_c) w) =
          ∑ i : Slot, ∑ j : Slot, u i * w j *
            WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ i j := by
      rintro _ rfl u w
      dsimp only
      rw [bilinear_expand (S.g.form (circularChartMap S c.sec v₀)) L_c u w]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (u i * w j * ·) (c.metric_pullback z₀ hz₀ t₀ θ₁₀ θ₂₀ i j)
    exact aux p₀ hcirc_v0
  have hGG_bilin : ∀ u w : Coord5,
      S.g.form p₀ (L_G_p u) (L_G_p w) =
        u ⬝ᵥ (oc.gn.metricGN (l₀', s₀') *ᵥ w) := by
    have aux : ∀ (q : S.M) (hq : oc.GMap x₀ = q) (u w : Coord5),
        S.g.form q ((hq ▸ L_G) u) ((hq ▸ L_G) w) =
          u ⬝ᵥ (oc.gn.metricGN (l₀', s₀') *ᵥ w) := by
      rintro _ rfl u w
      dsimp only
      rw [bilinear_expand (S.g.form (oc.GMap x₀)) L_G u w]
      have hmet : ∀ i j : Slot5,
          S.g.form (oc.GMap x₀) (L_G (Pi.single i 1)) (L_G (Pi.single j 1)) =
            oc.gn.metricGN (l₀', s₀') i j := fun i j =>
        oc.GMap_metric l₀' hx₀_dom.1 s₀' hx₀_dom.2 0 0 0 i j
      simp_rw [hmet]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact aux p₀ hG_x0
  -- Bijectivity of `L_c_p` lets us pull back the 3 fiber vectors `k ∈ {0, 3, 4}` and any horizontal lift.
  have hLc_bij : Function.Bijective L_c_p := by
    have aux : ∀ (q : S.M) (hq : circularChartMap S c.sec v₀ = q),
        Function.Bijective (hq ▸ L_c : (Slot → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) q) := by
      rintro _ rfl; exact c.local_diffeo z₀ hz₀ t₀ θ₁₀ θ₂₀
    exact aux p₀ hcirc_v0
  let idx3 : Fin 3 → Slot5 := ![0, 3, 4]
  have hidx3_mem : ∀ a : Fin 3, idx3 a ∈ ({0, 3, 4} : Finset Slot5) := by
    intro a; fin_cases a <;> simp [idx3]
  have hex_uk : ∀ a : Fin 3, ∃ u : Slot → ℝ, L_c_p u = L_G_p (Pi.single (idx3 a) 1) :=
    fun a => hLc_bij.2 _
  choose uk huk using hex_uk
  have huk_inl : ∀ a : Fin 3, ∀ b : Fin 2, uk a (Sum.inl b) = 0 := by
    intro a b
    have h0 : (uk a (Sum.inl 0), uk a (Sum.inl 1)) = (0, 0) := by
      rw [← hDπ_Lc (uk a), huk a, hDπ_LG_ker (idx3 a) (hidx3_mem a)]
      rfl
    fin_cases b
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  let M3 : Mat := Matrix.of fun i a => uk a (Sum.inr i)
  let G3 : Mat := S.killingGram (c.sec z₀)
  have hM3_G3_M3 : M3ᵀ * G3 * M3 =
      corotatingGram (fun i => l₀' * oc.gn.a l₀' s₀' i) (l₀' ^ 2 * D₀) (oc.gn.f l₀' s₀') := by
    ext a b
    have h1 : S.g.form p₀ (L_c_p (uk a)) (L_c_p (uk b)) =
        (M3ᵀ * G3 * M3) a b := by
      rw [hGc_bilin (uk a) (uk b)]
      rw [Fintype.sum_sum_type]
      have hleft0 : ∑ i : Fin 2, ∑ j : Slot, uk a (Sum.inl i) * uk b j *
          WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inl i) j = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [huk_inl a i, zero_mul, zero_mul]
      rw [hleft0, zero_add]
      simp_rw [Fintype.sum_sum_type]
      have hmid0 : ∀ i : Fin 3, ∑ j : Fin 2, uk a (Sum.inr i) * uk b (Sum.inl j) *
          WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inr i) (Sum.inl j) = 0 :=
        fun i => Finset.sum_eq_zero fun j _ => by rw [huk_inl b j, mul_zero, zero_mul]
      simp_rw [hmid0, zero_add]
      simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
        Matrix.transpose_apply, M3, G3, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 : S.g.form p₀ (L_c_p (uk a)) (L_c_p (uk b)) =
        oc.gn.metricGN (l₀', s₀') (idx3 a) (idx3 b) := by
      rw [huk a, huk b, hGG_bilin]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [← h1, h2]
    have hf10 := oc.gn.f_symm l₀' s₀'
    fin_cases a <;> fin_cases b <;>
      simp [idx3, SmoothGaussianNullCollar.metricGN, corotatingGram, D₀,
        SmoothGaussianNullCollar.D, hf10] <;>
      ring
  have hM3G3_det : (M3ᵀ * G3).det ≠ 0 := by
    have hdet := congrArg Matrix.det hM3_G3_M3
    rw [Matrix.det_mul, corotatingGram_det _ _ _ (oc.gn.f_symm l₀' s₀')] at hdet
    have hf_det : 0 < (oc.gn.f l₀' s₀').det :=
      oc.gn.detf_pos_open l₀' ⟨hl₀'_pos.le, hl₀'_le⟩ s₀' hs₀'
    have hnz : -(l₀' ^ 2 * D₀) * (oc.gn.f l₀' s₀').det ≠ 0 := by
      have : 0 < l₀' ^ 2 * D₀ * (oc.gn.f l₀' s₀').det := by positivity
      linarith
    intro h0
    rw [h0, zero_mul] at hdet
    exact hnz hdet.symm
  -- Quadratic form equality on arbitrary `(dr, ds)`.
  have hquad : ∀ dr ds : ℝ,
      ![dr, ds] ⬝ᵥ ((Jᵀ * c.q z₀ * J) *ᵥ ![dr, ds]) =
      ![dr, ds] ⬝ᵥ (orbitMetricMat D₀ B₀ η₀ r₀' *ᵥ ![dr, ds]) := by
    intro dr ds
    let dl := oc.gn.Γ s₀' * (dr - oc.gn.hs 0 s₀' * r₀' * ds)
    let dv := (dr / r₀' + η₀ * ds) / (l₀' * D₀)
    let dφ0 := -(l₀' * oc.gn.a l₀' s₀' 0 * dv + oc.gn.C l₀' s₀' 0 * ds)
    let dφ1 := -(l₀' * oc.gn.a l₀' s₀' 1 * dv + oc.gn.C l₀' s₀' 1 * ds)
    let uG : Coord5 := ![dv, dl, ds, dφ0, dφ1]
    obtain ⟨uC, huC⟩ := hLc_bij.2 (L_G_p uG)
    -- `.inl` components of `uC` equal `J *ᵥ ![dr, ds]`.
    have huC_inl : (uC (Sum.inl 0), uC (Sum.inl 1)) = ((J *ᵥ ![dr, ds]) 0, (J *ᵥ ![dr, ds]) 1) := by
      rw [hJ_mulVec dr ds, ← hDπ_Lc uC, huC]
      have huG_split : uG = ![0, dl, ds, 0, 0] + dv • Pi.single 0 1 +
          dφ0 • Pi.single 3 1 + dφ1 • Pi.single 4 1 := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        fin_cases k <;> simp [uG]
      have hLG_eq : L_G_p uG = L_G_p ![0, dl, ds, 0, 0] +
          dv • L_G_p (Pi.single 0 1) + dφ0 • L_G_p (Pi.single 3 1) +
          dφ1 • L_G_p (Pi.single 4 1) := by
        rw [huG_split, map_add, map_add, map_add, map_smul, map_smul, map_smul]
      rw [hLG_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        hDπ_LG_base dr ds, hDπ_LG_ker 0 (by simp), hDπ_LG_ker 3 (by simp),
        hDπ_LG_ker 4 (by simp), smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
    -- `.inr` components of `uC` vanish by orthogonality to `uk a` and invertibility of `M3ᵀ * G3`.
    have huC_inr : ∀ j : Fin 3, uC (Sum.inr j) = 0 := by
      let v_inr : Fin 3 → ℝ := fun j => uC (Sum.inr j)
      have hv0 : (M3ᵀ * G3) *ᵥ v_inr = 0 := by
        ext a
        have horth_a : (oc.gn.metricGN (l₀', s₀') *ᵥ uG) (idx3 a) = 0 := by
          obtain ⟨h0, h3, h4⟩ := metricGN_horizontal_orth oc.gn hr₀'.1.ne' hD₀_pos.ne' dr ds
          have hη₀ : η₀ = oc.gn.orbitEta r₀' s₀' := pre.η_sm_def r₀' s₀'
          have huG_eq : uG = ![(dr / r₀' + oc.gn.orbitEta r₀' s₀' * ds) /
              (oc.gn.Γ s₀' * r₀' * oc.gn.D (oc.gn.Γ s₀' * r₀') s₀'),
              oc.gn.Γ s₀' * (dr - oc.gn.hs 0 s₀' * r₀' * ds), ds,
              -(oc.gn.Γ s₀' * r₀' * oc.gn.a (oc.gn.Γ s₀' * r₀') s₀' 0 *
                ((dr / r₀' + oc.gn.orbitEta r₀' s₀' * ds) /
                  (oc.gn.Γ s₀' * r₀' * oc.gn.D (oc.gn.Γ s₀' * r₀') s₀')) +
                oc.gn.C (oc.gn.Γ s₀' * r₀') s₀' 0 * ds),
              -(oc.gn.Γ s₀' * r₀' * oc.gn.a (oc.gn.Γ s₀' * r₀') s₀' 1 *
                ((dr / r₀' + oc.gn.orbitEta r₀' s₀' * ds) /
                  (oc.gn.Γ s₀' * r₀' * oc.gn.D (oc.gn.Γ s₀' * r₀') s₀')) +
                oc.gn.C (oc.gn.Γ s₀' * r₀') s₀' 1 * ds)] := by
            simp only [uG, dv, dl, dφ0, dφ1, D₀, hη₀, l₀']
          rw [huG_eq]
          fin_cases a
          · exact h0
          · exact h3
          · exact h4
        have hLHS : S.g.form p₀ (L_c_p (uk a)) (L_c_p uC) = 0 := by
          rw [huk a, huC, hGG_bilin]
          have hdot : Pi.single (idx3 a) (1 : ℝ) ⬝ᵥ (oc.gn.metricGN (l₀', s₀') *ᵥ uG) =
              (oc.gn.metricGN (l₀', s₀') *ᵥ uG) (idx3 a) := by
            simp [dotProduct, Pi.single_apply]
          rw [hdot, horth_a]
        have hRHS : S.g.form p₀ (L_c_p (uk a)) (L_c_p uC) =
            ((M3ᵀ * G3) *ᵥ v_inr) a := by
          rw [hGc_bilin (uk a) uC, Fintype.sum_sum_type]
          have hleft0 : ∑ i : Fin 2, ∑ j : Slot, uk a (Sum.inl i) * uC j *
              WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inl i) j = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
              rw [huk_inl a i, zero_mul, zero_mul]
          rw [hleft0, zero_add]
          simp_rw [Fintype.sum_sum_type]
          have hmid0 : ∀ i : Fin 3, ∑ j : Fin 2, uk a (Sum.inr i) * uC (Sum.inl j) *
              WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inr i) (Sum.inl j) = 0 :=
            fun i => Finset.sum_eq_zero fun j _ => by
              simp [WeylMap.blockMetric]
          simp_rw [hmid0, zero_add]
          simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₂₂, Matrix.mulVec, dotProduct,
            Matrix.mul_apply, Matrix.transpose_apply, M3, G3, v_inr, Matrix.of_apply,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [← hRHS, hLHS]; rfl
      have hv_eq : v_inr = 0 := by
        have h := congrArg (fun x => (M3ᵀ * G3)⁻¹ *ᵥ x) hv0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM3G3_det),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      intro j; exact congrFun hv_eq j
    -- Compute `S.g.form p₀ (L_c_p uC) (L_c_p uC)` in both coordinates!
    have hsideC : S.g.form p₀ (L_c_p uC) (L_c_p uC) =
        ![dr, ds] ⬝ᵥ ((Jᵀ * c.q z₀ * J) *ᵥ ![dr, ds]) := by
      rw [hGc_bilin uC uC, Fintype.sum_sum_type]
      have hright0 : ∑ i : Fin 3, ∑ j : Slot, uC (Sum.inr i) * uC j *
          WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inr i) j = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [huC_inr i, zero_mul, zero_mul]
      rw [hright0, add_zero]
      simp_rw [Fintype.sum_sum_type]
      have hmid0 : ∀ i : Fin 2, ∑ j : Fin 3, uC (Sum.inl i) * uC (Sum.inr j) *
          WeylMap.blockMetric c.q (fun z => S.killingGram (c.sec z)) z₀ (Sum.inl i) (Sum.inr j) = 0 :=
        fun i => Finset.sum_eq_zero fun j _ => by rw [huC_inr j, mul_zero, zero_mul]
      simp_rw [hmid0, add_zero]
      have h0 : uC (Sum.inl 0) = (J *ᵥ ![dr, ds]) 0 := congrArg Prod.fst huC_inl
      have h1 : uC (Sum.inl 1) = (J *ᵥ ![dr, ds]) 1 := congrArg Prod.snd huC_inl
      simp only [WeylMap.blockMetric, Matrix.fromBlocks_apply₁₁, Fin.sum_univ_two, h0, h1,
        dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hsideG : S.g.form p₀ (L_c_p uC) (L_c_p uC) =
        ![dr, ds] ⬝ᵥ (orbitMetricMat D₀ B₀ η₀ r₀' *ᵥ ![dr, ds]) := by
      rw [huC, hGG_bilin]
      have hschur := oc.gn.metricGN_schur_orbitEta hr₀'.1.ne' hD₀_pos.ne' dv dr ds dφ0 dφ1
      have hψ0 : dφ0 + l₀' * oc.gn.a l₀' s₀' 0 * dv + oc.gn.C l₀' s₀' 0 * ds = 0 := by
        dsimp only [dφ0]; ring
      have hψ1 : dφ1 + l₀' * oc.gn.a l₀' s₀' 1 * dv + oc.gn.C l₀' s₀' 1 * ds = 0 := by
        dsimp only [dφ1]; ring
      have hη₀_eq : η₀ = oc.gn.orbitEta r₀' s₀' := pre.η_sm_def r₀' s₀'
      have hωv : dv - (dr / r₀' + oc.gn.orbitEta r₀' s₀' * ds) / (l₀' * oc.gn.D l₀' s₀') = 0 := by
        dsimp only [dv, D₀]; rw [hη₀_eq]; ring
      have hBsq : B₀ ^ 2 = oc.gn.β l₀' s₀' * D₀ := by
        dsimp only [B₀]; rw [pre.B_sm_def]; exact Real.sq_sqrt (mul_pos hβ₀_pos hD₀_pos).le
      dsimp only at hschur
      change uG ⬝ᵥ (oc.gn.metricGN (l₀', s₀') *ᵥ uG) = _
      rw [show uG = ![dv, oc.gn.Γ s₀' * (dr - oc.gn.hs 0 s₀' * r₀' * ds), ds, dφ0, dφ1] from rfl,
        hschur]
      rw [show dφ0 + l₀' * oc.gn.a l₀' s₀' 0 * dv + oc.gn.C l₀' s₀' 0 * ds = 0 from hψ0,
        show dφ1 + l₀' * oc.gn.a l₀' s₀' 1 * dv + oc.gn.C l₀' s₀' 1 * ds = 0 from hψ1,
        hωv]
      simp only [orbitMetricMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, sub_zero, zero_pow,
        Ne, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
      dsimp only [D₀, l₀'] at hBsq hD₀_pos ⊢
      rw [hBsq, hη₀_eq]
      field_simp [hr₀'.1.ne', hD₀_pos.ne']
      ring
    exact hsideC.symm.trans hsideG
  -- Polarize `hquad` to get `Jᵀ * c.q z₀ * J = orbitMetricMat D₀ B₀ η₀ r₀'`.
  have hpull : Jᵀ * c.q z₀ * J = orbitMetricMat D₀ B₀ η₀ r₀' := by
    have hq_symm : (Jᵀ * c.q z₀ * J)ᵀ = Jᵀ * c.q z₀ * J := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (c.q_pos z₀ hz₀).symm, Matrix.mul_assoc]
    have h10 : (Jᵀ * c.q z₀ * J) 1 0 = (Jᵀ * c.q z₀ * J) 0 1 := by
      have h := congrFun (congrFun hq_symm 0) 1
      simpa [Matrix.transpose_apply] using h
    have hq10 := hquad 1 0
    have hq01 := hquad 0 1
    have hq11 := hquad 1 1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h10, orbitMetricMat, Matrix.of_apply] at hq10 hq01 hq11
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [orbitMetricMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith [hq10, hq01, hq11, h10]
  -- Pull back `c2.hodge_on_chart c` along `φ` using `hodge_pullback_orbit`.
  obtain ⟨σ, hσ, hchart⟩ := c2.hodge_on_chart c
  obtain ⟨_, hhod, hconf⟩ := hchart z₀ hz₀
  let y_ch : Plane → ℝ := fun u => (c2.weylOnB (c.chart.symm u)).1
  let x_ch : Plane → ℝ := fun u => (c2.weylOnB (c.chart.symm u)).2
  have hch_smooth : ContDiffAt ℝ ∞ (fun u : Plane => c2.weylOnB (c.chart.symm u)) z₀ := by
    have hev : (fun u : Plane => c2.weylOnB (c.chart.symm u)) =ᶠ[𝓝 z₀]
        fun u : Plane => c2.orbitMap (c.sec u) := by
      filter_upwards [c.chart.open_target.mem_nhds hz₀] with u hu
      rw [← c.proj_sec u hu, ← c2.weylOnB_eq (c.sec u) (c.sec_mem u hu)]
    have hsec_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ c.sec z₀ :=
      c.sec_smooth.contMDiffAt (c.chart.open_target.mem_nhds hz₀)
    have hom_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ c2.orbitMap (c.sec z₀) := by
      have hreg := c2.orbitMap_smooth_regular
      rw [← regularExterior_eq_pos c2] at hreg
      exact hreg.contMDiffAt ((isOpen_regularExterior c2).mem_nhds (c.sec_mem z₀ hz₀))
    exact (hom_at.comp z₀ hsec_at).contDiffAt.congr_of_eventuallyEq hev
  have hy_ch_diff : DifferentiableAt ℝ y_ch z₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp z₀ (hch_smooth.differentiableAt (by simp))
  have hx_ch_diff : DifferentiableAt ℝ x_ch z₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp z₀ (hch_smooth.differentiableAt (by simp))
  -- Chain rule relating `p1, p2` of `y_phys, x_phys` to `Jᵀ *ᵥ (partialP y_ch, partialP x_ch)`.
  let y_phys (r s : ℝ) : ℝ := (c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s)).1
  let x_phys (r s : ℝ) : ℝ := (c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s)).2
  have hphys_eq_ch : (fun p : ℝ × ℝ => c2.orbitMap (oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)) =ᶠ[𝓝 (r₀', s₀')]
      fun p : ℝ × ℝ => c2.weylOnB (c.chart.symm (φ p)) := by
    have hcol_cont : ContinuousAt (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2) (r₀', s₀') :=
      hcol_comp.continuousAt
    filter_upwards [hcol_cont.preimage_mem_nhds (hU_chart_open.mem_nhds hp₀_chart)] with p hp
    dsimp only [φ, π]
    rw [c.chart.left_inv hp.2, c2.weylOnB_eq _ hp.1]
  have hy_phys_eq_Y : (fun p : ℝ × ℝ => y_phys p.1 p.2) =ᶠ[𝓝 (r₀', s₀')]
      fun p : ℝ × ℝ => p.1 * pre.Y_sm p.1 p.2 := by
    have hmem : Ioo 0 pre.r₁ ×ˢ Ioo 0 oc.gn.L ∈ 𝓝 (r₀', s₀') :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hr₀', hs₀'⟩
    filter_upwards [hmem] with p ⟨hpr, hps⟩
    have hl_le := pre.Γr_le p.1 (Ioo_subset_Icc_self hpr) p.2 (Ioo_subset_Icc_self hps)
    have hl_pos : 0 < oc.gn.Γ p.2 * p.1 := mul_pos (oc.gn.Γ_pos p.2) hpr.1
    have hreg := (oc.collarSec_regular_iff _ ⟨hl_pos, hl_le⟩ p.2 (Ioo_subset_Icc_self hps)).mpr hps
    have h1 := orbitMap_fst_eq_doubledArea c2 hreg
    have hdet := oc.killingGram_det (oc.gn.Γ p.2 * p.1) ⟨hl_pos.le, hl_le⟩ p.2 (Ioo_subset_Icc_self hps)
    have hY := pre.Y_sm_eq p.1 (Ioo_subset_Icc_self hpr) p.2 (Ioo_subset_Icc_self hps)
    dsimp only [y_phys]
    rw [h1, hdet, neg_mul, neg_neg, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl_pos.le, hY]
    ring
  have hchain_f : ∀ (g : Plane → ℝ), DifferentiableAt ℝ g z₀ →
      ∀ (F : ℝ → ℝ → ℝ), (fun p : ℝ × ℝ => F p.1 p.2) =ᶠ[𝓝 (r₀', s₀')] (fun p => g (φ p)) →
        ![p1 F r₀' s₀', p2 F r₀' s₀'] = Jᵀ *ᵥ ![WeylMap.partialP 0 g z₀, WeylMap.partialP 1 g z₀] := by
    intro g hg F hF
    have hfd := hg.hasFDerivAt.comp (r₀', s₀') hφ_diff.hasFDerivAt
    have hsplit : ∀ v : Plane, fderiv ℝ g z₀ v =
        v.1 * WeylMap.partialP 0 g z₀ + v.2 * WeylMap.partialP 1 g z₀ := fun v => by
      have hv : v = v.1 • WeylBlackLens.dir 0 + v.2 • WeylBlackLens.dir 1 := by
        ext <;> simp [WeylBlackLens.dir]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    have hp1 : p1 F r₀' s₀' = fderiv ℝ g z₀ (fderiv ℝ φ (r₀', s₀') (1, 0)) := by
      have hev1 : (fun u => F u s₀') =ᶠ[𝓝 r₀'] fun u => g (φ (u, s₀')) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hF
      unfold p1
      rw [hev1.deriv_eq]
      have hc1 : HasDerivAt (fun u : ℝ => (u, s₀')) (1, 0) r₀' :=
        (hasDerivAt_id r₀').prodMk (hasDerivAt_const r₀' s₀')
      exact (hfd.comp_hasDerivAt r₀' hc1).deriv
    have hp2 : p2 F r₀' s₀' = fderiv ℝ g z₀ (fderiv ℝ φ (r₀', s₀') (0, 1)) := by
      have hev2 : (fun t => F r₀' t) =ᶠ[𝓝 s₀'] fun t => g (φ (r₀', t)) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hF
      unfold p2
      rw [hev2.deriv_eq]
      have hc2 : HasDerivAt (fun t : ℝ => (r₀', t)) (0, 1) s₀' :=
        (hasDerivAt_const s₀' r₀').prodMk (hasDerivAt_id s₀')
      exact (hfd.comp_hasDerivAt s₀' hc2).deriv
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hp1, hsplit, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, J, Matrix.of_apply,
        Matrix.cons_val_one]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, hp2, hsplit, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, J, Matrix.of_apply,
        Matrix.cons_val_zero]
  have hy_chain := hchain_f y_ch hy_ch_diff y_phys (hphys_eq_ch.mono fun _ h => congrArg Prod.fst h)
  have hx_chain := hchain_f x_ch hx_ch_diff x_phys (hphys_eq_ch.mono fun _ h => congrArg Prod.snd h)
  have hy_p1 : p1 y_phys r₀' s₀' = pre.P_sm r₀' s₀' := by
    have hev1 : (fun u => y_phys u s₀') =ᶠ[𝓝 r₀'] fun u => u * pre.Y_sm u s₀' :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hy_phys_eq_Y
    unfold p1
    rw [hev1.deriv_eq, pre.P_sm_def]
    have hdY := hasDerivAt_p1 hU_rs_open pre.Y_sm_smooth hpt_U
    have hmul : HasDerivAt (fun u => u * pre.Y_sm u s₀')
        (1 * pre.Y_sm r₀' s₀' + r₀' * p1 pre.Y_sm r₀' s₀') r₀' := (hasDerivAt_id r₀').mul hdY
    rw [hmul.deriv]; ring
  have hy_p2 : p2 y_phys r₀' s₀' = r₀' * p2 pre.Y_sm r₀' s₀' := by
    have hev2 : (fun t => y_phys r₀' t) =ᶠ[𝓝 s₀'] fun t => r₀' * pre.Y_sm r₀' t :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hy_phys_eq_Y
    unfold p2
    rw [hev2.deriv_eq]
    have hdY := hasDerivAt_p2 hU_rs_open pre.Y_sm_smooth hpt_U
    exact (hdY.const_mul r₀').deriv
  obtain ⟨hJ_ne, hτ, hx_rs0, hx_rs1⟩ := hodge_pullback_orbit (c.q_pos z₀ hz₀) hr₀'.1 hD₀_pos hB₀_pos
    hpull hσ (yz := ![WeylMap.partialP 0 y_ch z₀, WeylMap.partialP 1 y_ch z₀])
    (xz := ![WeylMap.partialP 0 x_ch z₀, WeylMap.partialP 1 x_ch z₀])
    (by simpa [WeylMap.hodgeStar] using hhod 0) (by simpa [WeylMap.hodgeStar] using hhod 1)
  have hQ_eq : ((Jᵀ *ᵥ ![WeylMap.partialP 0 y_ch z₀, WeylMap.partialP 1 y_ch z₀]) 1 -
      η₀ * r₀' * (Jᵀ *ᵥ ![WeylMap.partialP 0 y_ch z₀, WeylMap.partialP 1 y_ch z₀]) 0) / (r₀' * B₀) =
      pre.Q_sm r₀' s₀' := by
    rw [← hy_chain, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      hy_p1, hy_p2, pre.Q_sm_def]
    dsimp only [η₀, B₀]
    field_simp [hr₀'.1.ne', hB₀_pos.ne']
  have hS_eq : r₀' * η₀ * pre.Q_sm r₀' s₀' - r₀' * B₀ *
      (Jᵀ *ᵥ ![WeylMap.partialP 0 y_ch z₀, WeylMap.partialP 1 y_ch z₀]) 0 = pre.Sform_sm r₀' s₀' := by
    rw [← hy_chain, Matrix.cons_val_zero, hy_p1, pre.Sform_sm_def]
    ring
  rw [← hx_chain, Matrix.cons_val_zero, hQ_eq] at hx_rs0
  rw [← hx_chain, Matrix.cons_val_one, Matrix.cons_val_zero, hQ_eq, hS_eq] at hx_rs1
  -- Nonvanishing `(Q_sm, Sform_sm) ≠ (0, 0)` from `det(weylJacobian * J) ≠ 0`.
  have hnz : pre.Q_sm r₀' s₀' ≠ 0 ∨ pre.Sform_sm r₀' s₀' ≠ 0 := by
    by_contra h0
    rcases not_or.mp h0 with ⟨hQ0, hS0⟩
    rw [not_ne_iff] at hQ0 hS0
    have hdet_conf := congrArg Matrix.det hconf
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hdet_conf
    have hWJ_ne : (WeylMap.weylJacobian y_ch x_ch z₀).det ≠ 0 := by
      intro hw0; rw [hw0] at hdet_conf; linarith [(c.q_pos z₀ hz₀).det_pos]
    have hprod_ne : (WeylMap.weylJacobian y_ch x_ch z₀ * J).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hWJ_ne hJ_ne
    have hrow1_0 : (WeylMap.weylJacobian y_ch x_ch z₀ * J) 1 0 = 0 := by
      have h1 : (WeylMap.weylJacobian y_ch x_ch z₀ * J) 1 0 = p1 x_phys r₀' s₀' := by
        have := congrFun hx_chain 0
        simpa [WeylMap.weylJacobian, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Fin.sum_univ_two, mul_comm] using this.symm
      rw [h1, hx_rs0, hQ0, mul_zero]
    have hrow1_1 : (WeylMap.weylJacobian y_ch x_ch z₀ * J) 1 1 = 0 := by
      have h1 : (WeylMap.weylJacobian y_ch x_ch z₀ * J) 1 1 = p2 x_phys r₀' s₀' := by
        have := congrFun hx_chain 1
        simpa [WeylMap.weylJacobian, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Fin.sum_univ_two, mul_comm] using this.symm
      rw [h1, hx_rs1, hS0, mul_zero]
    have hdet0 : (WeylMap.weylJacobian y_ch x_ch z₀ * J).det = 0 := by
      rw [Matrix.det_fin_two, hrow1_0, hrow1_1]; ring
    exact hprod_ne hdet0
  exact ⟨hnz, -(σ * (if 0 < J.det then 1 else -1)), hτ, hx_rs0, hx_rs1⟩

/-! ## Section 4: Global Sign Rigidity, `CollarHarmonicData`, and Collar Gram Agreement -/

/-- Complete smooth collar bridge data exported to `DegenerateHorizonBridge.lean`. -/
structure SmoothCollarBridgeData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) where
  hd : oc.gn.CollarHarmonicData
  δ_r : ℝ
  δ_r_pos : 0 < δ_r
  δ_s : ℝ
  δ_s_pos : 0 < δ_s
  δ_s_lt : δ_s < oc.gn.L / 6
  δ_s_le : δ_s ≤ oc.ε_s
  Γ_smooth : ContDiffOn ℝ ∞ oc.gn.Γ (Ioo (-δ_s) (oc.gn.L + δ_s))
  Γ_even_zero : ∀ t, |t| < δ_s → oc.gn.Γ (-t) = oc.gn.Γ t
  Γ_even_L : ∀ t, |t| < δ_s → oc.gn.Γ (oc.gn.L + t) = oc.gn.Γ (oc.gn.L - t)
  U_rs_maps : ∀ p ∈ Ioo (-δ_r) (hd.r₀ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s),
    oc.gn.Γ p.2 * p.1 ∈ Ioo (-oc.ε_l) (oc.gn.l₀ + oc.ε_l) ∧
    p.2 ∈ Ioo (-oc.ε_s) (oc.gn.L + oc.ε_s)
  D_pos_box : ∀ r ∈ Ioo (-δ_r) (hd.r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) (oc.gn.L + δ_s),
    0 < oc.gn.D (oc.gn.Γ s * r) s
  detDivS2_0 : ℝ → ℝ → ℝ
  detDivS2_L : ℝ → ℝ → ℝ
  detDivS2_0_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_0 p.1 p.2)
    (Ioo (-δ_r) (hd.r₀ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_L_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => detDivS2_L p.1 p.2)
    (Ioo (-δ_r) (hd.r₀ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  detDivS2_0_even : ∀ r ∈ Ioo (-δ_r) (hd.r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s,
    detDivS2_0 r (-s) = detDivS2_0 r s
  detDivS2_L_even : ∀ r ∈ Ioo (-δ_r) (hd.r₀ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    detDivS2_L r (-t) = detDivS2_L r t
  detDivS2_0_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ s * r) s).det = s ^ 2 * detDivS2_0 r s
  detDivS2_L_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ t ∈ Icc 0 oc.gn.L,
    (oc.gn.f (oc.gn.Γ (oc.gn.L - t) * r) (oc.gn.L - t)).det = t ^ 2 * detDivS2_L r t
  detDivS2_0_pos : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Ico 0 oc.gn.L, 0 < detDivS2_0 r s
  detDivS2_L_pos : ∀ r ∈ Icc 0 hd.r₀, ∀ t ∈ Ico 0 oc.gn.L, 0 < detDivS2_L r t
  X_sm : ℝ → ℝ → ℝ
  X_sm_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X_sm p.1 p.2)
    (Ioo (-δ_r) (hd.r₀ + δ_r) ×ˢ Ioo (-δ_s) (oc.gn.L + δ_s))
  X_sm_even_zero : ∀ r ∈ Ioo (-δ_r) (hd.r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, X_sm r (-s) = X_sm r s
  X_sm_even_L : ∀ r ∈ Ioo (-δ_r) (hd.r₀ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s,
    X_sm r (oc.gn.L + t) = X_sm r (oc.gn.L - t)
  X_sm_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L,
    (oc.gn.toNormalizedCollar hd).X r s = X_sm r s
  hg_col : ∀ r ∈ Ioo 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L,
    c2.w.g ((oc.gn.toNormalizedCollar hd).y r s, (oc.gn.toNormalizedCollar hd).x r s) =
      stationaryGram oc.Ω (oc.gn.Γ s ^ 2 * r ^ 2 * oc.gn.D (oc.gn.Γ s * r) s)
        (fun i => oc.gn.Γ s * r * oc.gn.a (oc.gn.Γ s * r) s i) (oc.gn.f (oc.gn.Γ s * r) s)

/-- Build `SmoothCollarBridgeData oc` unconditionally from any `OrientedDegenerateCollar`. -/
theorem buildSmoothCollarBridge_exists {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {c2 : GlobalWeylMapData S c1}
    (oc : OrientedDegenerateCollar S c1 c2) :
    Nonempty (SmoothCollarBridgeData oc) := by
  obtain ⟨pre⟩ := buildPreHarmonicCollar_exists oc
  let U_rs : Set (ℝ × ℝ) := Ioo (-pre.δ_r) (pre.r₁ + pre.δ_r) ×ˢ Ioo (-pre.δ_s) (oc.gn.L + pre.δ_s)
  let U_int : Set (ℝ × ℝ) := Ioo 0 pre.r₁ ×ˢ Ioo 0 oc.gn.L
  have hU_rs_open : IsOpen U_rs := isOpen_Ioo.prod isOpen_Ioo
  have hU_int_open : IsOpen U_int := isOpen_Ioo.prod isOpen_Ioo
  have hU_int_sub : U_int ⊆ U_rs :=
    prod_mono (Ioo_subset_Ioo (by linarith [pre.δ_r_pos]) (by linarith [pre.δ_r_pos]))
      (Ioo_subset_Ioo (by linarith [pre.δ_s_pos]) (by linarith [pre.δ_s_pos]))
  have hIcc_sub : Icc 0 pre.r₁ ×ˢ Icc 0 oc.gn.L ⊆ U_rs :=
    prod_mono (fun r hr => ⟨by linarith [hr.1, pre.δ_r_pos], by linarith [hr.2, pre.δ_r_pos]⟩)
      (fun s hs => ⟨by linarith [hs.1, pre.δ_s_pos], by linarith [hs.2, pre.δ_s_pos]⟩)
  let x_phys (r s : ℝ) : ℝ := (c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s)).2
  let y_phys (r s : ℝ) : ℝ := (c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s)).1
  -- Smoothness of `x_phys` on `U_int`.
  have hx_phys_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => x_phys p.1 p.2) U_int := by
    have hmap_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) U_int :=
      ((pre.Γ_smooth.mono (Ioo_subset_Ioo (by linarith [pre.δ_s_pos]) (by linarith [pre.δ_s_pos]))).comp
        contDiffOn_snd (fun _ hp => hp.2)).mul contDiffOn_fst |>.prodMk contDiffOn_snd
    have hsec_cd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞
        (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2) U_int :=
      oc.collarSec_smooth.comp hmap_cd.contMDiffOn (fun p hp => pre.U_rs_maps p (hU_int_sub hp))
    have hom_cd : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ c2.orbitMap (regularExterior S) := by
      rw [regularExterior_eq_pos c2]; exact c2.orbitMap_smooth_regular
    have hreg_maps : MapsTo (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)
        U_int (regularExterior S) := fun p ⟨hr, hs⟩ =>
      (oc.collarSec_regular_iff _ ⟨mul_pos (oc.gn.Γ_pos p.2) hr.1,
        pre.Γr_le p.1 (Ioo_subset_Icc_self hr) p.2 (Ioo_subset_Icc_self hs)⟩
        p.2 (Ioo_subset_Icc_self hs)).mpr hs
    have hpair : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c2.orbitMap (oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)) U_int :=
      (hom_cd.comp hsec_cd hreg_maps).contDiffOn
    exact contDiff_snd.comp_contDiffOn hpair
  -- Global sign rigidity: there is a single constant `τ ∈ {1, -1}` on `U_int`.
  have hglobal_sign : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ r ∈ Ioo 0 pre.r₁, ∀ s ∈ Ioo 0 oc.gn.L,
        p1 x_phys r s = τ * pre.Q_sm r s ∧ p2 x_phys r s = τ * pre.Sform_sm r s := by
    let Tpos : Set (ℝ × ℝ) :=
      {p | p1 x_phys p.1 p.2 = pre.Q_sm p.1 p.2 ∧ p2 x_phys p.1 p.2 = pre.Sform_sm p.1 p.2}
    let Tneg : Set (ℝ × ℝ) :=
      {p | p1 x_phys p.1 p.2 = -pre.Q_sm p.1 p.2 ∧ p2 x_phys p.1 p.2 = -pre.Sform_sm p.1 p.2}
    have hcover : U_int ⊆ Tpos ∪ Tneg := fun ⟨r, s⟩ ⟨hr, hs⟩ => by
      obtain ⟨_, τ, hτ, h1, h2⟩ := pointwise_orbit_hodge oc pre hr hs
      rcases hτ with rfl | rfl
      · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
      · exact Or.inr ⟨by simpa using h1, by simpa using h2⟩
    have hdisj : U_int ∩ (Tpos ∩ Tneg) = ∅ := by
      ext ⟨r, s⟩
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hr, hs⟩ ⟨h1p, h2p⟩ ⟨h1n, h2n⟩
      obtain ⟨hnz, _⟩ := pointwise_orbit_hodge oc pre hr hs
      rcases hnz with hQ | hS
      · exact hQ (by linarith)
      · exact hS (by linarith)
    have hp1_cont : ContinuousOn (fun p : ℝ × ℝ => p1 x_phys p.1 p.2) U_int :=
      (contDiffOn_p1 hU_int_open hx_phys_cd).continuousOn
    have hp2_cont : ContinuousOn (fun p : ℝ × ℝ => p2 x_phys p.1 p.2) U_int :=
      (contDiffOn_p2 hU_int_open hx_phys_cd).continuousOn
    have hQ_cont : ContinuousOn (fun p : ℝ × ℝ => pre.Q_sm p.1 p.2) U_int :=
      pre.Q_sm_smooth.continuousOn.mono hU_int_sub
    have hS_cont : ContinuousOn (fun p : ℝ × ℝ => pre.Sform_sm p.1 p.2) U_int :=
      pre.Sform_sm_smooth.continuousOn.mono hU_int_sub
    have hTpos_open : IsOpen (U_int ∩ Tpos) := by
      have heq : U_int ∩ Tpos = U_int ∩ {p | p1 x_phys p.1 p.2 - (-pre.Q_sm p.1 p.2) ≠ 0 ∨
          p2 x_phys p.1 p.2 - (-pre.Sform_sm p.1 p.2) ≠ 0} := by
        ext p; constructor
        · rintro ⟨hp, h1, h2⟩
          refine ⟨hp, ?_⟩
          by_contra h
          rcases not_or.mp h with ⟨h1', h2'⟩
          rw [not_ne_iff] at h1' h2'
          have hmem : p ∈ U_int ∩ (Tpos ∩ Tneg) :=
            ⟨hp, ⟨h1, h2⟩, ⟨by linarith [h1'], by linarith [h2']⟩⟩
          rw [hdisj] at hmem; exact hmem
        · rintro ⟨hp, hne⟩
          refine ⟨hp, ?_⟩
          rcases hcover hp with h | h
          · exact h
          · exfalso; rcases hne with h1 | h2 <;> [exact h1 (by linarith [h.1]); exact h2 (by linarith [h.2])]
      rw [heq, isOpen_iff_mem_nhds]
      intro p ⟨hp, hne⟩
      rcases hne with h1 | h2
      · have hc : ContinuousAt (fun q : ℝ × ℝ => p1 x_phys q.1 q.2 - (-pre.Q_sm q.1 q.2)) p :=
          (hp1_cont.sub hQ_cont.neg).continuousAt (hU_int_open.mem_nhds hp)
        filter_upwards [hU_int_open.mem_nhds hp, hc.preimage_mem_nhds (isOpen_ne.mem_nhds h1)]
          with q hq hq1
        exact ⟨hq, Or.inl hq1⟩
      · have hc : ContinuousAt (fun q : ℝ × ℝ => p2 x_phys q.1 q.2 - (-pre.Sform_sm q.1 q.2)) p :=
          (hp2_cont.sub hS_cont.neg).continuousAt (hU_int_open.mem_nhds hp)
        filter_upwards [hU_int_open.mem_nhds hp, hc.preimage_mem_nhds (isOpen_ne.mem_nhds h2)]
          with q hq hq2
        exact ⟨hq, Or.inr hq2⟩
    have hTneg_open : IsOpen (U_int ∩ Tneg) := by
      have heq : U_int ∩ Tneg = U_int ∩ {p | p1 x_phys p.1 p.2 - pre.Q_sm p.1 p.2 ≠ 0 ∨
          p2 x_phys p.1 p.2 - pre.Sform_sm p.1 p.2 ≠ 0} := by
        ext p; constructor
        · rintro ⟨hp, h1, h2⟩
          refine ⟨hp, ?_⟩
          by_contra h
          rcases not_or.mp h with ⟨h1', h2'⟩
          rw [not_ne_iff] at h1' h2'
          have hmem : p ∈ U_int ∩ (Tpos ∩ Tneg) :=
            ⟨hp, ⟨by linarith [h1'], by linarith [h2']⟩, ⟨h1, h2⟩⟩
          rw [hdisj] at hmem; exact hmem
        · rintro ⟨hp, hne⟩
          refine ⟨hp, ?_⟩
          rcases hcover hp with h | h
          · exfalso; rcases hne with h1 | h2 <;> [exact h1 (by linarith [h.1]); exact h2 (by linarith [h.2])]
          · exact h
      rw [heq, isOpen_iff_mem_nhds]
      intro p ⟨hp, hne⟩
      rcases hne with h1 | h2
      · have hc : ContinuousAt (fun q : ℝ × ℝ => p1 x_phys q.1 q.2 - pre.Q_sm q.1 q.2) p :=
          (hp1_cont.sub hQ_cont).continuousAt (hU_int_open.mem_nhds hp)
        filter_upwards [hU_int_open.mem_nhds hp, hc.preimage_mem_nhds (isOpen_ne.mem_nhds h1)]
          with q hq hq1
        exact ⟨hq, Or.inl hq1⟩
      · have hc : ContinuousAt (fun q : ℝ × ℝ => p2 x_phys q.1 q.2 - pre.Sform_sm q.1 q.2) p :=
          (hp2_cont.sub hS_cont).continuousAt (hU_int_open.mem_nhds hp)
        filter_upwards [hU_int_open.mem_nhds hp, hc.preimage_mem_nhds (isOpen_ne.mem_nhds h2)]
          with q hq hq2
        exact ⟨hq, Or.inr hq2⟩
    have hpreconn : IsPreconnected U_int := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hsub_u : U_int ⊆ (U_int ∩ Tpos) ∪ (U_int ∩ Tneg) := fun p hp => by
      rcases hcover hp with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    have hp_mid : (pre.r₁ / 2, oc.gn.L / 2) ∈ U_int :=
      ⟨⟨half_pos pre.r₁_pos, half_lt_self pre.r₁_pos⟩,
       ⟨half_pos oc.gn.L_pos, half_lt_self oc.gn.L_pos⟩⟩
    rcases hsub_u hp_mid with hp_pos | hp_neg
    · refine ⟨1, Or.inl rfl, fun r hr s hs => ?_⟩
      have hrs : (r, s) ∈ U_int := ⟨hr, hs⟩
      by_contra hnot
      have hmem_neg : (r, s) ∈ U_int ∩ Tneg := by
        rcases hsub_u hrs with ⟨_, h1, h2⟩ | h
        · exfalso; exact hnot ⟨by simpa using h1, by simpa using h2⟩
        · exact h
      obtain ⟨q, hqU, hq1, hq2⟩ := hpreconn _ _ hTpos_open hTneg_open hsub_u
        ⟨(pre.r₁ / 2, oc.gn.L / 2), hp_mid, hp_pos⟩ ⟨(r, s), hrs, hmem_neg⟩
      have hbad : q ∈ U_int ∩ (Tpos ∩ Tneg) := ⟨hqU, hq1.2, hq2.2⟩
      rw [hdisj] at hbad; exact hbad
    · refine ⟨-1, Or.inr rfl, fun r hr s hs => ?_⟩
      have hrs : (r, s) ∈ U_int := ⟨hr, hs⟩
      by_contra hnot
      have hmem_pos : (r, s) ∈ U_int ∩ Tpos := by
        rcases hsub_u hrs with h | ⟨_, h1, h2⟩
        · exact h
        · exfalso; exact hnot ⟨by simpa using h1, by simpa using h2⟩
      obtain ⟨q, hqU, hq1, hq2⟩ := hpreconn _ _ hTpos_open hTneg_open hsub_u
        ⟨(r, s), hrs, hmem_pos⟩ ⟨(pre.r₁ / 2, oc.gn.L / 2), hp_mid, hp_neg⟩
      have hbad : q ∈ U_int ∩ (Tpos ∩ Tneg) := ⟨hqU, hq1.2, hq2.2⟩
      rw [hdisj] at hbad; exact hbad
  obtain ⟨τ, hτ, hx_grad⟩ := hglobal_sign
  have hτ_ne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  -- Closure `p1 Sform_sm = p2 Q_sm` on `U_int` from `p1_p2_eq_p2_p1` on `x_phys`.
  have hclosed : ∀ r ∈ Ioo 0 pre.r₁, ∀ s ∈ Ioo 0 oc.gn.L,
      p1 pre.Sform_sm r s = p2 pre.Q_sm r s := by
    intro r hr s hs
    have hsym := p1_p2_eq_p2_p1 hU_int_open hx_phys_cd ⟨hr, hs⟩
    have hp1_eq : p1 (p2 x_phys) r s = τ * p1 pre.Sform_sm r s := by
      have hev : (fun u => p2 x_phys u s) =ᶠ[𝓝 r] fun u => τ * pre.Sform_sm u s := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
        exact (hx_grad u hu s hs).2
      unfold p1
      rw [hev.deriv_eq]
      exact ((hasDerivAt_p1 hU_rs_open pre.Sform_sm_smooth (hU_int_sub ⟨hr, hs⟩)).const_mul τ).deriv
    have hp2_eq : p2 (p1 x_phys) r s = τ * p2 pre.Q_sm r s := by
      have hev : (fun t => p1 x_phys r t) =ᶠ[𝓝 s] fun t => τ * pre.Q_sm r t := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact (hx_grad r hr t ht).1
      unfold p2
      rw [hev.deriv_eq]
      exact ((hasDerivAt_p2 hU_rs_open pre.Q_sm_smooth (hU_int_sub ⟨hr, hs⟩)).const_mul τ).deriv
    rw [hp1_eq, hp2_eq] at hsym
    exact mul_left_cancel₀ hτ_ne hsym
  -- Construct `hd : oc.gn.CollarHarmonicData`!
  let hd : oc.gn.CollarHarmonicData :=
    { r₀ := pre.r₁
      r₀_pos := pre.r₁_pos
      Γr_le := pre.Γr_le
      D_pos := fun r hr s hs =>
        have hrs : (r, s) ∈ U_rs := hIcc_sub (show (r, s) ∈ Icc 0 pre.r₁ ×ˢ Icc 0 oc.gn.L from ⟨hr, hs⟩)
        pre.D_pos_box r hrs.1 s hrs.2
      Yr := p1 pre.Y_sm
      Ys := p2 pre.Y_sm
      Yr_cont := (contDiffOn_p1 hU_rs_open pre.Y_sm_smooth).continuousOn.mono hIcc_sub
      Ys_cont := (contDiffOn_p2 hU_rs_open pre.Y_sm_smooth).continuousOn.mono hIcc_sub
      Y_hasDeriv_r := fun r hr s hs => by
        have h1 := (hasDerivAt_p1 hU_rs_open pre.Y_sm_smooth (hIcc_sub ⟨hr, hs⟩)).hasDerivWithinAt
          (s := Icc 0 pre.r₁)
        exact h1.congr (fun u hu => (pre.Y_sm_eq u hu s hs).symm) (pre.Y_sm_eq r hr s hs).symm
      Y_hasDeriv_s := fun r hr s hs => by
        have h1 := (hasDerivAt_p2 hU_rs_open pre.Y_sm_smooth (hIcc_sub ⟨hr, hs⟩)).hasDerivWithinAt
          (s := Icc 0 oc.gn.L)
        exact h1.congr (fun t ht => (pre.Y_sm_eq r hr t ht).symm) (pre.Y_sm_eq r hr s hs).symm
      Qs := p2 pre.Q_sm
      Sform_r := p1 pre.Sform_sm
      Qs_cont := (contDiffOn_p2 hU_rs_open pre.Q_sm_smooth).continuousOn.mono hIcc_sub
      Sform_r_cont := (contDiffOn_p1 hU_rs_open pre.Sform_sm_smooth).continuousOn.mono hIcc_sub
      Q_hasDeriv_s := fun r hr s hs => by
        have h1 := (hasDerivAt_p2 hU_rs_open pre.Q_sm_smooth (hIcc_sub ⟨hr, hs⟩)).hasDerivWithinAt
          (s := Icc 0 oc.gn.L)
        refine h1.congr (fun t ht => ?_) ?_
        · dsimp only
          rw [pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def, pre.Y_sm_eq r hr t ht]
        · dsimp only
          rw [pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def, pre.Y_sm_eq r hr s hs]
      Sform_hasDeriv_r := fun r hr s hs => by
        have h1 := (hasDerivAt_p1 hU_rs_open pre.Sform_sm_smooth (hIcc_sub ⟨hr, hs⟩)).hasDerivWithinAt
          (s := Icc 0 pre.r₁)
        refine h1.congr (fun u hu => ?_) ?_
        · dsimp only
          rw [pre.Sform_sm_def, pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def,
            pre.Y_sm_eq u hu s hs]
        · dsimp only
          rw [pre.Sform_sm_def, pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def,
            pre.Y_sm_eq r hr s hs]
      y_harmonic := fun r hr s hs => by
        have hev_r : (fun u =>
            let D := oc.gn.D (oc.gn.Γ s * u) s
            let B := Real.sqrt (oc.gn.β (oc.gn.Γ s * u) s * D)
            let η := oc.gn.orbitEta u s
            let Y := 2 * oc.gn.Γ s * Real.sqrt (D * (oc.gn.f (oc.gn.Γ s * u) s).det)
            let yr := Y + u * p1 pre.Y_sm u s
            let ys := u * p2 pre.Y_sm u s
            let sqrtDetQ := B / (u * D)
            let q_rr := D * u ^ 2 * (1 + η ^ 2 / B ^ 2)
            let q_rs := -D * u * η / B ^ 2
            sqrtDetQ * (q_rr * yr + q_rs * ys)) =ᶠ[𝓝 r] fun u => -pre.Sform_sm u s := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
          have hus : (u, s) ∈ U_rs := hU_int_sub (show (u, s) ∈ U_int from ⟨hu, hs⟩)
          have hDu := pre.D_pos_box u hus.1 s hus.2
          have hβu := pre.β_pos_box u hus.1 s hus.2
          have hBu : 0 < Real.sqrt (oc.gn.β (oc.gn.Γ s * u) s * oc.gn.D (oc.gn.Γ s * u) s) :=
            Real.sqrt_pos.mpr (mul_pos hβu hDu)
          have hid := (orbit_harmonic_flux_identity hu.1.ne' hDu.ne' hBu.ne'
            (η := oc.gn.orbitEta u s)
            (Y := 2 * oc.gn.Γ s * Real.sqrt (oc.gn.D (oc.gn.Γ s * u) s * (oc.gn.f (oc.gn.Γ s * u) s).det))
            (Yr := p1 pre.Y_sm u s) (Ys := p2 pre.Y_sm u s)).1
          dsimp only at hid ⊢
          rw [hid, pre.Sform_sm_def, pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def,
            pre.Y_sm_eq u (Ioo_subset_Icc_self hu) s (Ioo_subset_Icc_self hs)]
        have hev_s : (fun t =>
            let D := oc.gn.D (oc.gn.Γ t * r) t
            let B := Real.sqrt (oc.gn.β (oc.gn.Γ t * r) t * D)
            let η := oc.gn.orbitEta r t
            let Y := 2 * oc.gn.Γ t * Real.sqrt (D * (oc.gn.f (oc.gn.Γ t * r) t).det)
            let yr := Y + r * p1 pre.Y_sm r t
            let ys := r * p2 pre.Y_sm r t
            let sqrtDetQ := B / (r * D)
            let q_rs := -D * r * η / B ^ 2
            let q_ss := D / B ^ 2
            sqrtDetQ * (q_rs * yr + q_ss * ys)) =ᶠ[𝓝 s] fun t => pre.Q_sm r t := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          have hrt : (r, t) ∈ U_rs := hU_int_sub (show (r, t) ∈ U_int from ⟨hr, ht⟩)
          have hDt := pre.D_pos_box r hrt.1 t hrt.2
          have hβt := pre.β_pos_box r hrt.1 t hrt.2
          have hBt : 0 < Real.sqrt (oc.gn.β (oc.gn.Γ t * r) t * oc.gn.D (oc.gn.Γ t * r) t) :=
            Real.sqrt_pos.mpr (mul_pos hβt hDt)
          have hid := (orbit_harmonic_flux_identity hr.1.ne' hDt.ne' hBt.ne'
            (η := oc.gn.orbitEta r t)
            (Y := 2 * oc.gn.Γ t * Real.sqrt (oc.gn.D (oc.gn.Γ t * r) t * (oc.gn.f (oc.gn.Γ t * r) t).det))
            (Yr := p1 pre.Y_sm r t) (Ys := p2 pre.Y_sm r t)).2
          dsimp only at hid ⊢
          rw [hid, pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def,
            pre.Y_sm_eq r (Ioo_subset_Icc_self hr) t (Ioo_subset_Icc_self ht)]
        dsimp only
        rw [hev_r.deriv_eq, hev_s.deriv_eq, deriv.fun_neg]
        change -p1 pre.Sform_sm r s + p2 pre.Q_sm r s = 0
        linarith [hclosed r hr s hs] }
  let col := oc.gn.toNormalizedCollar hd
  have hQ_col_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L, col.Q r s = pre.Q_sm r s := by
    intro r hr s hs
    dsimp only [col, SmoothGaussianNullCollar.toNormalizedCollar, NormalizedCollar.Q, NormalizedCollar.P]
    rw [pre.Q_sm_def, pre.P_sm_def, pre.B_sm_def, pre.η_sm_def, pre.Y_sm_eq r hr s hs]
  have hX_col_eq : ∀ r ∈ Icc 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L, col.X r s = pre.X_sm r s := by
    intro r hr s hs
    dsimp only [NormalizedCollar.X]
    rw [pre.X_sm_def]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact hQ_col_eq (u * r) ⟨mul_nonneg hu.1 hr.1, by nlinarith [hu.1, hu.2, hr.1, hr.2]⟩ s hs
  -- Identify `x_phys r s = τ * col.x r s` on `U_int`, then on `Ioc 0 hd.r₀ ×ˢ Icc 0 L` by continuity.
  have hx_eq_int : ∀ r ∈ Ioo 0 hd.r₀, ∀ s ∈ Ioo 0 oc.gn.L, x_phys r s = τ * col.x r s := by
    intro r hr s hs
    have hdiff0 : ∀ u ∈ Ioo 0 hd.r₀, HasDerivAt (fun v => x_phys v s - τ * col.x v s) 0 u := by
      intro u hu
      have hd1 : HasDerivAt (fun v => x_phys v s) (τ * pre.Q_sm u s) u := by
        rw [← (hx_grad u hu s hs).1]
        exact hasDerivAt_p1 hU_int_open hx_phys_cd ⟨hu, hs⟩
      have hd2 : HasDerivAt (fun v => τ * col.x v s) (τ * col.Q u s) u :=
        (col.x_hasDeriv_r hu (Ioo_subset_Icc_self hs)).const_mul τ
      have hsub := hd1.sub hd2
      rw [hQ_col_eq u (Ioo_subset_Icc_self hu) s (Ioo_subset_Icc_self hs), sub_self] at hsub
      exact hsub
    obtain ⟨c_val, hc_val⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hdiff0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hdiff0 u hu).deriv)
    -- Show `c_val = 0` by taking `u → 0⁺`.
    have hlim_phys : Tendsto (fun u => x_phys u s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => oc.gn.Γ s * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h1a : Tendsto (fun u : ℝ => oc.gn.Γ s * u) (𝓝[>] (0 : ℝ)) (𝓝 (oc.gn.Γ s * 0)) :=
            ((tendsto_const_nhds (x := oc.gn.Γ s)).mul tendsto_id).mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using h1a
        · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
          exact mul_pos (oc.gn.Γ_pos s) hu
      have h2 := (oc.horizon_tendsto s (Ioo_subset_Icc_self hs)).comp h1
      exact continuous_snd.continuousAt.tendsto.comp h2
    have hlim_col : Tendsto (fun u => τ * col.x u s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont := (col.x_cont_r (Ioo_subset_Icc_self hs) 0 ⟨le_rfl, hd.r₀_pos.le⟩).tendsto
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 hd.r₀] 0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT hd.r₀_pos] with u hu
          exact Ioo_subset_Icc_self hu))
      have h0 : τ * col.x 0 s = 0 := by simp [NormalizedCollar.x]
      simpa only [h0] using (hcont.mono_left hle).const_mul τ
    have hlim_const : Tendsto (fun u => x_phys u s - τ * col.x u s) (𝓝[>] (0 : ℝ)) (𝓝 c_val) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hd.r₀_pos] with u hu
      exact (hc_val u hu).symm
    have hlim_zero : Tendsto (fun u => x_phys u s - τ * col.x u s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hlim_phys.sub hlim_col
    have hc0 : c_val = 0 := tendsto_nhds_unique hlim_const hlim_zero
    have hEq := hc_val r hr
    linarith
  have hx_eq_ext : ∀ r ∈ Ioc 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L, x_phys r s = τ * col.x r s := by
    have hcont_phys : ContinuousOn (fun p : ℝ × ℝ => x_phys p.1 p.2) (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) := by
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (oc.gn.Γ p.2 * p.1, p.2)) (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) :=
        ((pre.Γ_smooth.continuousOn.comp continuousOn_snd
          (fun _ hp => ⟨by linarith [hp.2.1, pre.δ_s_pos], by linarith [hp.2.2, pre.δ_s_pos]⟩)).mul
          continuousOn_fst).prodMk continuousOn_snd
      have hsec : ContinuousOn (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)
          (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) :=
        oc.collarSec_smooth.continuousOn.comp hmap
          (fun p hp => pre.U_rs_maps p
            (hIcc_sub (show p ∈ Icc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L from ⟨Ioc_subset_Icc_self hp.1, hp.2⟩)))
      have hext : MapsTo (fun p : ℝ × ℝ => oc.collarSec (oc.gn.Γ p.2 * p.1) p.2)
          (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) S.exterior := fun p ⟨hr, hs⟩ =>
        oc.collarSec_mem_exterior _ ⟨mul_pos (oc.gn.Γ_pos p.2) hr.1,
          pre.Γr_le p.1 (Ioc_subset_Icc_self hr) p.2 hs⟩ p.2 hs
      exact continuous_snd.comp_continuousOn (c2.orbitMap_continuous.comp hsec hext)
    have hcont_col : ContinuousOn (fun p : ℝ × ℝ => τ * col.x p.1 p.2) (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) := by
      have hsm : ContinuousOn (fun p : ℝ × ℝ => τ * (p.1 * pre.X_sm p.1 p.2))
          (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) :=
        continuousOn_const.mul (continuousOn_fst.mul
          (pre.X_sm_smooth.continuousOn.mono ((Set.prod_mono Ioc_subset_Icc_self Subset.rfl).trans hIcc_sub)))
      exact hsm.congr fun p ⟨hr, hs⟩ => by
        dsimp only [NormalizedCollar.x]
        rw [hX_col_eq p.1 (Ioc_subset_Icc_self hr) p.2 hs]
    have hcl : EqOn (fun p : ℝ × ℝ => x_phys p.1 p.2) (fun p : ℝ × ℝ => τ * col.x p.1 p.2)
        (Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L) := by
      refine Set.EqOn.of_subset_closure (s := Ioo 0 hd.r₀ ×ˢ Ioo 0 oc.gn.L)
        (fun p ⟨hr, hs⟩ => hx_eq_int p.1 hr p.2 hs)
        hcont_phys hcont_col (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Icc_self) ?_
      rw [closure_prod_eq, closure_Ioo hd.r₀_pos.ne, closure_Ioo oc.gn.L_pos.ne]
      exact Set.prod_mono Ioc_subset_Icc_self Subset.rfl
    intro r hr s hs; exact hcl (show (r, s) ∈ Ioc 0 hd.r₀ ×ˢ Icc 0 oc.gn.L from ⟨hr, hs⟩)
  -- Fix `τ = 1` using `col.exists_right_axis_inverse` and `oc.pole_zero_pos_x`.
  have hτ_one : τ = 1 := by
    obtain ⟨rR, hrR, _, _, _, hxR, _, _, _, _, _⟩ := col.exists_right_axis_inverse
    set δ_l := oc.gn.Γ 0 * rR
    have hδ_l : 0 < δ_l := mul_pos (oc.gn.Γ_pos 0) hrR.1
    obtain ⟨l, hl, hpos⟩ := oc.pole_zero_pos_x δ_l hδ_l
    set r := l / oc.gn.Γ 0
    have hr_pos : 0 < r := div_pos hl.1 (oc.gn.Γ_pos 0)
    have hr_lt : r < rR := (div_lt_iff₀ (oc.gn.Γ_pos 0)).mpr
      (by linarith [hl.2.trans_le (min_le_left _ _)])
    have hΓr : oc.gn.Γ 0 * r = l := mul_div_cancel₀ l (oc.gn.Γ_pos 0).ne'
    have hx_eq := hx_eq_ext r ⟨hr_pos, hr_lt.le.trans hrR.2⟩ 0 ⟨le_rfl, oc.gn.L_pos.le⟩
    dsimp only [x_phys] at hx_eq
    rw [hΓr] at hx_eq
    have hcol_pos : 0 < col.x r 0 := (hxR r ⟨hr_pos, hr_lt⟩).1
    rcases hτ with rfl | rfl
    · rfl
    · exfalso; linarith
  -- Identify both coordinates `(y_phys, x_phys) = (col.y, col.x)` on `Ioo 0 hd.r₀ ×ˢ Icc 0 L`, yielding `hg_col`.
  have hg_col : ∀ r ∈ Ioo 0 hd.r₀, ∀ s ∈ Icc 0 oc.gn.L,
      c2.w.g (col.y r s, col.x r s) =
        stationaryGram oc.Ω (oc.gn.Γ s ^ 2 * r ^ 2 * oc.gn.D (oc.gn.Γ s * r) s)
          (fun i => oc.gn.Γ s * r * oc.gn.a (oc.gn.Γ s * r) s i) (oc.gn.f (oc.gn.Γ s * r) s) := by
    intro r hr s hs
    have hl_pos : 0 < oc.gn.Γ s * r := mul_pos (oc.gn.Γ_pos s) hr.1
    have hl_le : oc.gn.Γ s * r ≤ oc.gn.l₀ := pre.Γr_le r (Ioo_subset_Icc_self hr) s hs
    have hx_eq : x_phys r s = col.x r s := by
      have h := hx_eq_ext r (Ioo_subset_Ioc_self hr) s hs
      rwa [hτ_one, one_mul] at h
    have hy_eq : y_phys r s = col.y r s := by
      by_cases hs_oo : s ∈ Ioo 0 oc.gn.L
      · have hreg := (oc.collarSec_regular_iff _ ⟨hl_pos, hl_le⟩ s hs).mpr hs_oo
        have h1 := orbitMap_fst_eq_doubledArea c2 hreg
        have hdet := oc.killingGram_det (oc.gn.Γ s * r) ⟨hl_pos.le, hl_le⟩ s hs
        dsimp only [y_phys, col, NormalizedCollar.y, SmoothGaussianNullCollar.toNormalizedCollar]
        rw [h1, hdet, neg_mul, neg_neg, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl_pos.le]
        ring
      · have hs_end : s = 0 ∨ s = oc.gn.L := by
          rcases eq_or_lt_of_le hs.1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hs.2 with rfl | h2
            · exact Or.inr rfl
            · exact absurd ⟨h1, h2⟩ hs_oo
        have hext := oc.collarSec_mem_exterior _ ⟨hl_pos, hl_le⟩ s hs
        have hnotreg : oc.collarSec (oc.gn.Γ s * r) s ∉ regularExterior S := by
          rw [oc.collarSec_regular_iff _ ⟨hl_pos, hl_le⟩ s hs]; exact hs_oo
        have hy0 : y_phys r s = 0 := by
          have hnn := c2.orbitMap_nonneg _ hext
          by_contra hne
          have hpos : 0 < y_phys r s := lt_of_le_of_ne hnn (Ne.symm hne)
          exact hnotreg ⟨hext, (c2.orbitMap_pos_iff _ hext).mp hpos⟩
        rw [hy0]
        rcases hs_end with rfl | rfl
        · exact (col.y_axis_left (Ioo_subset_Icc_self hr)).symm
        · exact (col.y_axis_right (Ioo_subset_Icc_self hr)).symm
    have hpair : c2.orbitMap (oc.collarSec (oc.gn.Γ s * r) s) = (col.y r s, col.x r s) :=
      Prod.ext hy_eq hx_eq
    have hgram := oc.gram_eq (oc.gn.Γ s * r) ⟨hl_pos, hl_le⟩ s hs
    rw [hpair, mul_pow] at hgram
    exact hgram
  exact ⟨{
    hd := hd
    δ_r := pre.δ_r
    δ_r_pos := pre.δ_r_pos
    δ_s := pre.δ_s
    δ_s_pos := pre.δ_s_pos
    δ_s_lt := pre.δ_s_lt
    δ_s_le := pre.δ_s_le
    Γ_smooth := pre.Γ_smooth
    Γ_even_zero := pre.Γ_even_zero
    Γ_even_L := pre.Γ_even_L
    U_rs_maps := pre.U_rs_maps
    D_pos_box := pre.D_pos_box
    detDivS2_0 := pre.detDivS2_0
    detDivS2_L := pre.detDivS2_L
    detDivS2_0_smooth := pre.detDivS2_0_smooth
    detDivS2_L_smooth := pre.detDivS2_L_smooth
    detDivS2_0_even := pre.detDivS2_0_even
    detDivS2_L_even := pre.detDivS2_L_even
    detDivS2_0_eq := pre.detDivS2_0_eq
    detDivS2_L_eq := pre.detDivS2_L_eq
    detDivS2_0_pos := pre.detDivS2_0_pos
    detDivS2_L_pos := pre.detDivS2_L_pos
    X_sm := pre.X_sm
    X_sm_smooth := pre.X_sm_smooth
    X_sm_even_zero := pre.X_sm_even_zero
    X_sm_even_L := pre.X_sm_even_L
    X_sm_eq := hX_col_eq
    hg_col := hg_col }⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge
