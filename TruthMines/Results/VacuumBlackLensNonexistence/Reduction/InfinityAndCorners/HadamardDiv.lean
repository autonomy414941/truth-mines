module

public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.HarmonicArea
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Parametric Smooth Hadamard Division on Open Rectangles

Provides `C^∞`-preserving parametric differentiation under `∫ t in (0 : ℝ)..1` and smooth
Hadamard division (`f(u, v) = u * g(u, v)`, `f(u, v) = u² * h(u, v)`, and the `v`-analogs)
on symmetric open rectangles `Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂`, together with parity preservation.
Used by both `SmoothCorners` (axis-axis Bochner charts) and `NondegenerateHorizon` (resolved
nondegenerate horizon collars).
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

/-! ## 1. Smoothness of Parametric Interval Integrals over `[0, 1]` -/

private lemma continuousAt_intervalIntegral_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set Plane} (hU : IsOpen U) {z₀ : Plane} (hz₀ : z₀ ∈ U)
    {G : Plane × ℝ → E}
    (hG : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousAt (fun z : Plane => ∫ t in (0 : ℝ)..1, G (z, t)) z₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub : Metric.closedBall z₀ r' ⊆ U := fun z hz =>
    hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr_pos))
  have hK : IsCompact (Metric.closedBall z₀ r' ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ r').prod isCompact_Icc
  have huc : UniformContinuousOn G (Metric.closedBall z₀ r' ×ˢ Icc (0 : ℝ) 1) :=
    hK.uniformContinuousOn_of_continuous (hG.mono (prod_mono hcb_sub Subset.rfl))
  rw [Metric.continuousAt_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min η r', lt_min hη_pos hr'_pos, fun z hz => ?_⟩
  have hz_r' : z ∈ Metric.closedBall z₀ r' :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hz (min_le_right _ _)))
  have hz₀_r' : z₀ ∈ Metric.closedBall z₀ r' := Metric.mem_closedBall_self hr'_pos.le
  have hz_η : dist z z₀ < η := lt_of_lt_of_le hz (min_le_left _ _)
  have hint_z : IntervalIntegrable (fun t => G (z, t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hcb_sub hz_r', ht⟩
  have hint_z₀ : IntervalIntegrable (fun t => G (z₀, t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz₀, ht⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_z hint_z₀]
  have hle : ‖∫ t in (0 : ℝ)..1, (G (z, t) - G (z₀, t))‖ ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hdist : dist (z, t) (z₀, t) < η := by
      simpa [Prod.dist_eq, dist_self] using max_lt hz_η hη_pos
    simpa [dist_eq_norm] using (hη (z, t) ⟨hz_r', ht_icc⟩ (z₀, t) ⟨hz₀_r', ht_icc⟩ hdist).le
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith

private lemma hasFDerivAt_intervalIntegral_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set Plane} (hU : IsOpen U) {z₀ : Plane} (hz₀ : z₀ ∈ U)
    {G : Plane × ℝ → E} {G' : Plane × ℝ → (Plane →L[ℝ] E)}
    (hG_cont : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1))
    (hG'_cont : ContinuousOn G' (U ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w => G (w, t)) (G' (z, t)) z) :
    HasFDerivAt (fun z : Plane => ∫ t in (0 : ℝ)..1, G (z, t))
      (∫ t in (0 : ℝ)..1, G' (z₀, t)) z₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub : Metric.closedBall z₀ r' ⊆ U := fun z hz =>
    hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr_pos))
  have hball_sub_cb : Metric.ball z₀ r' ⊆ Metric.closedBall z₀ r' := Metric.ball_subset_closedBall
  have hK : IsCompact (Metric.closedBall z₀ r' ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ r').prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hG'_cont.mono (prod_mono hcb_sub Subset.rfl))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun z t => G (z, t)) (F' := fun z t => G' (z, t))
    (s := Metric.ball z₀ r') (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ hr'_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Metric.ball_mem_nhds z₀ hr'_pos] with z hz
    have hcz : ContinuousOn (fun t : ℝ => G (z, t)) (uIoc 0 1) := by
      rw [uIoc_of_le zero_le_one]
      exact (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht => ⟨hcb_sub (hball_sub_cb hz), ht⟩).mono Ioc_subset_Icc_self
    exact hcz.aestronglyMeasurable measurableSet_uIoc
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz₀, ht⟩
  · have hcz₀ : ContinuousOn (fun t : ℝ => G' (z₀, t)) (uIoc 0 1) := by
      rw [uIoc_of_le zero_le_one]
      exact (hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht => ⟨hz₀, ht⟩).mono Ioc_subset_Icc_self
    exact hcz₀.aestronglyMeasurable measurableSet_uIoc
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht z hz => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact hB (z, t) ⟨hball_sub_cb hz, ⟨ht.1.le, ht.2⟩⟩
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht z hz => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact hdiff z (hcb_sub (hball_sub_cb hz)) t ⟨ht.1.le, ht.2⟩

/-- Parametric differentiation under `∫ t in (0 : ℝ)..1` preserves `ContDiffOn ℝ n` for all `n : ℕ`. -/
theorem contDiffOn_intervalIntegral_zero_one_nat :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {U : Set Plane}, IsOpen U → ∀ {ε : ℝ}, 0 < ε → ∀ {G : Plane × ℝ → E},
      ContDiffOn ℝ n G (U ×ˢ Ioo (-ε) (1 + ε)) →
      ContDiffOn ℝ n (fun z : Plane => ∫ t in (0 : ℝ)..1, G (z, t)) U := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ U hU ε hε G hG
    have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) :=
      hG.continuousOn.mono (prod_mono Subset.rfl hsub)
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (continuousAt_intervalIntegral_zero_one hU hz hcont).continuousWithinAt
  | succ n ih =>
    intro E _ _ _ U hU ε hε G hG
    have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hopen : IsOpen (U ×ˢ Ioo (-ε) (1 + ε)) := hU.prod isOpen_Ioo
    let postInl : ((Plane × ℝ) →L[ℝ] E) →L[ℝ] (Plane →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) E).flip (ContinuousLinearMap.inl ℝ Plane ℝ)
    let G' : Plane × ℝ → (Plane →L[ℝ] E) := fun p => postInl (fderiv ℝ G p)
    have hfd_sm : ContDiffOn ℝ n (fderiv ℝ G) (U ×ˢ Ioo (-ε) (1 + ε)) :=
      hG.fderiv_of_isOpen hopen (by norm_cast)
    have hG'_sm : ContDiffOn ℝ n G' (U ×ˢ Ioo (-ε) (1 + ε)) :=
      postInl.contDiff.comp_contDiffOn hfd_sm
    have hG_cont : ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) :=
      hG.continuousOn.mono (prod_mono Subset.rfl hsub)
    have hG'_cont : ContinuousOn G' (U ×ˢ Icc (0 : ℝ) 1) :=
      hG'_sm.continuousOn.mono (prod_mono Subset.rfl hsub)
    have hdiff_pt : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (fun w : Plane => G (w, t)) (G' (z, t)) z := by
      intro z hz t ht
      have hmem : (z, t) ∈ U ×ˢ Ioo (-ε) (1 + ε) := ⟨hz, hsub ht⟩
      have hdG : HasFDerivAt G (fderiv ℝ G (z, t)) (z, t) :=
        ((hG.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hinl : HasFDerivAt (fun w : Plane => (w, t)) (ContinuousLinearMap.inl ℝ Plane ℝ) z := by
        simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
      exact hdG.comp z hinl
    have hih : ContDiffOn ℝ n (fun z : Plane => ∫ t in (0 : ℝ)..1, G' (z, t)) U :=
      ih hU hε hG'_sm
    intro z₀ hz₀
    refine (?_ : ContDiffAt ℝ (n + 1 : ℕ) (fun z : Plane => ∫ t in (0 : ℝ)..1, G (z, t)) z₀).contDiffWithinAt
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => ∫ t in (0 : ℝ)..1, G' (z, t), ?_, hih.contDiffAt (hU.mem_nhds hz₀)⟩
    exact ⟨U, hU.mem_nhds hz₀, fun z hz =>
      hasFDerivAt_intervalIntegral_zero_one hU hz hG_cont hG'_cont hdiff_pt⟩

/-- Parametric differentiation under `∫ t in (0 : ℝ)..1` preserves `ContDiffOn ℝ ∞`. -/
theorem contDiffOn_intervalIntegral_zero_one_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set Plane} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) {G : Plane × ℝ → E}
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ Ioo (-ε) (1 + ε))) :
    ContDiffOn ℝ ∞ (fun z : Plane => ∫ t in (0 : ℝ)..1, G (z, t)) U :=
  contDiffOn_infty.mpr fun n =>
    contDiffOn_intervalIntegral_zero_one_nat n hU hε (hG.of_le (by simp))

/-! ## 2. Smooth Hadamard Division on Symmetric Open Rectangles -/

private lemma partialP_contDiffOn_infty {U : Set Plane} (hU : IsOpen U)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a : Fin 2) :
    ContDiffOn ℝ ∞ (partialP a f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (dir a)).contDiff.comp_contDiffOn hfd

/-- Smooth Hadamard division in the first coordinate `u` on a symmetric open rectangle
`R = Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂`: if `f` is `C^∞` on `R` and `f (0, v) = 0`, then
`g (u, v) = ∫ t in 0..1, ∂_u f (t u, v)` is `C^∞` on `R`, satisfies `f (u, v) = u * g (u, v)`,
and `g (0, v) = ∂_u f (0, v)`. -/
theorem hadamard_div_u {δ₁ δ₂ : ℝ} (_hδ₁ : 0 < δ₁) (_hδ₂ : 0 < δ₂)
    {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (h0 : ∀ v ∈ Ioo (-δ₂) δ₂, f (0, v) = 0) :
    let R := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
    let g : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 f (t * z.1, z.2)
    ContDiffOn ℝ ∞ g R ∧
    (∀ z ∈ R, f z = z.1 * g z) ∧
    (∀ v ∈ Ioo (-δ₂) δ₂, g (0, v) = partialP 0 f (0, v)) := by
  dsimp only
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hpf_sm : ContDiffOn ℝ ∞ (partialP 0 f) R := partialP_contDiffOn_infty hR_open hf 0
  refine ⟨?_, ?_, ?_⟩
  · -- Smoothness at every `z₀ ∈ R` by choosing a tiny neighborhood and `ε > 0`
    intro z₀ hz₀
    have hu_lt : |z₀.1| < δ₁ := abs_lt.mpr hz₀.1
    let r₁ : ℝ := (δ₁ - |z₀.1|) / 2
    have hr₁_pos : 0 < r₁ := half_pos (sub_pos.mpr hu_lt)
    let M : ℝ := |z₀.1| + r₁
    have hM_pos : 0 < M := by positivity [abs_nonneg z₀.1]
    have hM_lt : M < δ₁ := by dsimp [M, r₁]; linarith
    let ε : ℝ := (δ₁ / M - 1) / 2
    have hε_pos : 0 < ε := by
      have hgt : 1 < δ₁ / M := (one_lt_div hM_pos).mpr hM_lt
      dsimp only [ε]; linarith
    let U₀ : Set Plane := Ioo (z₀.1 - r₁) (z₀.1 + r₁) ×ˢ Ioo (-δ₂) δ₂
    have hU₀_open : IsOpen U₀ := isOpen_Ioo.prod isOpen_Ioo
    have hz₀_U₀ : z₀ ∈ U₀ := ⟨⟨by linarith, by linarith⟩, hz₀.2⟩
    let φ : Plane × ℝ → Plane := fun p => (p.2 * p.1.1, p.1.2)
    have hφ_sm : ContDiff ℝ ∞ φ :=
      (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)
    have hφ_maps : MapsTo φ (U₀ ×ˢ Ioo (-ε) (1 + ε)) R := by
      rintro ⟨⟨u, v⟩, t⟩ ⟨⟨hu, hv⟩, ht⟩
      refine ⟨abs_lt.mp ?_, hv⟩
      have hu_abs : |u| ≤ M := by
        rw [abs_le]
        have h1 : -|z₀.1| ≤ z₀.1 ∧ z₀.1 ≤ |z₀.1| := abs_le.mp le_rfl
        constructor <;> linarith [hu.1, hu.2]
      have ht_abs : |t| < 1 + ε := by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have h1ε_lt : (1 + ε) * M < δ₁ := by
        have hlt : 1 + ε < δ₁ / M := by
          dsimp [ε]
          have hgt : 1 < δ₁ / M := (one_lt_div hM_pos).mpr hM_lt
          linarith
        exact (lt_div_iff₀ hM_pos).mp hlt
      calc |t * u| = |t| * |u| := abs_mul t u
        _ ≤ |t| * M := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg t)
        _ < (1 + ε) * M := by nlinarith [ht_abs, hM_pos]
        _ < δ₁ := h1ε_lt
    have hG_sm : ContDiffOn ℝ ∞ (fun p : Plane × ℝ => partialP 0 f (φ p))
        (U₀ ×ˢ Ioo (-ε) (1 + ε)) :=
      hpf_sm.comp hφ_sm.contDiffOn hφ_maps
    have hint_sm := contDiffOn_intervalIntegral_zero_one_infty hU₀_open hε_pos hG_sm
    exact (hint_sm.contDiffAt (hU₀_open.mem_nhds hz₀_U₀)).contDiffWithinAt
  · -- FTC identity `f z = z.1 * ∫ t in 0..1, partialP 0 f (t * z.1, z.2)`
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ((t * u, v) : Plane) ∈ R := by
      intro t ht
      refine ⟨abs_lt.mp ?_, hv⟩
      have hu_lt : |u| < δ₁ := abs_lt.mpr hu
      calc |t * u| = |t| * |u| := abs_mul t u
        _ = t * |u| := by rw [abs_of_nonneg ht.1]
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u)
        _ = |u| := one_mul _
        _ < δ₁ := hu_lt
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => f (s * u, v)) (u * partialP 0 f (t * u, v)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hdf : DifferentiableAt ℝ f (t * u, v) :=
        (hf.contDiffAt (hR_open.mem_nhds (hseg t ht))).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => ((s * u, v) : Plane)) (u • dir 0) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * u) u t := by
          simpa using (hasDerivAt_id t).mul_const u
        have h2 : HasDerivAt (fun _ : ℝ => v) 0 t := hasDerivAt_const t v
        rw [hasDerivAt_iff_hasFDerivAt]
        convert h1.hasFDerivAt.prodMk h2.hasFDerivAt using 1
        ext <;> simp [dir]
      have hcomp : HasDerivAt (fun s : ℝ => f (s * u, v))
          ((fderiv ℝ f (t * u, v)) (u • dir 0)) t :=
        hdf.hasFDerivAt.comp_hasDerivAt t hline
      rw [map_smul, smul_eq_mul] at hcomp
      exact hcomp
    have hint : IntervalIntegrable (fun t : ℝ => u * partialP 0 f (t * u, v)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (hpf_sm.continuousOn.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const) hseg)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [one_mul, zero_mul, h0 v hv, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  · intro v _
    simp

/-- Smooth Hadamard division in the second coordinate `v` on `Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂`. -/
theorem hadamard_div_v {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (h0 : ∀ u ∈ Ioo (-δ₁) δ₁, f (u, 0) = 0) :
    let R := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
    let g : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 1 f (z.1, t * z.2)
    ContDiffOn ℝ ∞ g R ∧
    (∀ z ∈ R, f z = z.2 * g z) ∧
    (∀ u ∈ Ioo (-δ₁) δ₁, g (u, 0) = partialP 1 f (u, 0)) := by
  dsimp only
  let swapP : Plane →L[ℝ] Plane := ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hswap_apply : ∀ z : Plane, swapP z = (z.2, z.1) := fun _ => rfl
  let f' : Plane → ℝ := fun z => f (swapP z)
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  let R' : Set Plane := Ioo (-δ₂) δ₂ ×ˢ Ioo (-δ₁) δ₁
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR'_open : IsOpen R' := isOpen_Ioo.prod isOpen_Ioo
  have hf'_sm : ContDiffOn ℝ ∞ f' R' :=
    hf.comp swapP.contDiff.contDiffOn fun z hz => ⟨hz.2, hz.1⟩
  have hf'_0 : ∀ u ∈ Ioo (-δ₁) δ₁, f' (0, u) = 0 := fun u hu => h0 u hu
  have hpart : ∀ z ∈ R', partialP 0 f' z = partialP 1 f (z.2, z.1) := by
    intro z hz
    have hdf : DifferentiableAt ℝ f (swapP z) :=
      (hf.contDiffAt (hR_open.mem_nhds ⟨hz.2, hz.1⟩)).differentiableAt (by simp)
    have hcomp := hdf.hasFDerivAt.comp z swapP.hasFDerivAt
    change fderiv ℝ (f ∘ ⇑swapP) z (dir 0) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hdir : swapP (dir 0) = dir 1 := by ext <;> simp [swapP, dir]
    rw [hdir]; rfl
  obtain ⟨hg'_sm, hg'_eq, hg'_0⟩ := hadamard_div_u hδ₂ hδ₁ hf'_sm hf'_0
  let g' : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 f' (t * z.1, z.2)
  have hgeq : ∀ z ∈ R, (∫ t in (0 : ℝ)..1, partialP 1 f (z.1, t * z.2)) = g' (swapP z) := by
    intro z hz
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htz : ((t * z.2, z.1) : Plane) ∈ R' := by
      refine ⟨abs_lt.mp ?_, hz.1⟩
      calc |t * z.2| = t * |z.2| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |z.2| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < δ₂ := by simpa using abs_lt.mpr hz.2
    exact (hpart (t * z.2, z.1) htz).symm
  refine ⟨?_, ?_, ?_⟩
  · exact (hg'_sm.comp swapP.contDiff.contDiffOn fun z hz => ⟨hz.2, hz.1⟩).congr hgeq
  · intro z hz
    rw [hgeq z hz]
    exact hg'_eq (swapP z) ⟨hz.2, hz.1⟩
  · intro u _
    simp

/-- Partial derivative `∂_u` flips `u`-parity (even → odd, odd → even) on a symmetric rectangle. -/
lemma partialP_0_neg_u {δ₁ δ₂ : ℝ} {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    {s : ℝ} (hpar : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (-u, v) = s * f (u, v))
    {u v : ℝ} (hu : u ∈ Ioo (-δ₁) δ₁) (hv : v ∈ Ioo (-δ₂) δ₂) :
    partialP 0 f (-u, v) = -s * partialP 0 f (u, v) := by
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  let neg1 : Plane →L[ℝ] Plane := ContinuousLinearMap.prod
    (-ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hneg_u : -u ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hfd1 : HasFDerivAt (fun z : Plane => f (neg1 z))
      ((fderiv ℝ f (-u, v)).comp neg1) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hneg_u, hv⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      (u, v) neg1.hasFDerivAt
  have hfd2 : HasFDerivAt (fun z : Plane => s * f z)
      (s • fderiv ℝ f (u, v)) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hu, hv⟩)).differentiableAt (by simp)).hasFDerivAt.const_mul s
  have hev : (fun z : Plane => f (neg1 z)) =ᶠ[𝓝 (u, v)] (fun z : Plane => s * f z) :=
    Filter.mem_of_superset (hR_open.mem_nhds ⟨hu, hv⟩) fun z hz => hpar z.1 hz.1 z.2 hz.2
  have heq := (hfd1.congr_of_eventuallyEq hev.symm).unique hfd2
  have happ := congrArg (fun L : Plane →L[ℝ] ℝ => L (dir 0)) heq
  have hneg_dir : neg1 (dir 0) = -dir 0 := by ext <;> simp [neg1, dir]
  simp only [ContinuousLinearMap.comp_apply, hneg_dir, map_neg, smul_apply,
    smul_eq_mul] at happ
  change partialP 0 f (-u, v) = -s * partialP 0 f (u, v)
  unfold partialP
  linarith

/-- Partial derivative `∂_v` flips `v`-parity on a symmetric rectangle. -/
lemma partialP_1_neg_v {δ₁ δ₂ : ℝ} {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    {s : ℝ} (hpar : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (u, -v) = s * f (u, v))
    {u v : ℝ} (hu : u ∈ Ioo (-δ₁) δ₁) (hv : v ∈ Ioo (-δ₂) δ₂) :
    partialP 1 f (u, -v) = -s * partialP 1 f (u, v) := by
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  let neg2 : Plane →L[ℝ] Plane := ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hneg_v : -v ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hfd1 : HasFDerivAt (fun z : Plane => f (neg2 z))
      ((fderiv ℝ f (u, -v)).comp neg2) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hu, hneg_v⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      (u, v) neg2.hasFDerivAt
  have hfd2 : HasFDerivAt (fun z : Plane => s * f z)
      (s • fderiv ℝ f (u, v)) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hu, hv⟩)).differentiableAt (by simp)).hasFDerivAt.const_mul s
  have hev : (fun z : Plane => f (neg2 z)) =ᶠ[𝓝 (u, v)] (fun z : Plane => s * f z) :=
    Filter.mem_of_superset (hR_open.mem_nhds ⟨hu, hv⟩) fun z hz => hpar z.1 hz.1 z.2 hz.2
  have heq := (hfd1.congr_of_eventuallyEq hev.symm).unique hfd2
  have happ := congrArg (fun L : Plane →L[ℝ] ℝ => L (dir 1)) heq
  have hneg_dir : neg2 (dir 1) = -dir 1 := by ext <;> simp [neg2, dir]
  simp only [ContinuousLinearMap.comp_apply, hneg_dir, map_neg, smul_apply,
    smul_eq_mul] at happ
  change partialP 1 f (u, -v) = -s * partialP 1 f (u, v)
  unfold partialP
  linarith

/-- Partial derivative `∂_u` preserves `v`-parity on a symmetric rectangle. -/
lemma partialP_0_neg_v {δ₁ δ₂ : ℝ} {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    {s : ℝ} (hpar : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (u, -v) = s * f (u, v))
    {u v : ℝ} (hu : u ∈ Ioo (-δ₁) δ₁) (hv : v ∈ Ioo (-δ₂) δ₂) :
    partialP 0 f (u, -v) = s * partialP 0 f (u, v) := by
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  let neg2 : Plane →L[ℝ] Plane := ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hneg_v : -v ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hfd1 : HasFDerivAt (fun z : Plane => f (neg2 z))
      ((fderiv ℝ f (u, -v)).comp neg2) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hu, hneg_v⟩)).differentiableAt (by simp)).hasFDerivAt.comp
      (u, v) neg2.hasFDerivAt
  have hfd2 : HasFDerivAt (fun z : Plane => s * f z)
      (s • fderiv ℝ f (u, v)) (u, v) :=
    ((hf.contDiffAt (hR_open.mem_nhds ⟨hu, hv⟩)).differentiableAt (by simp)).hasFDerivAt.const_mul s
  have hev : (fun z : Plane => f (neg2 z)) =ᶠ[𝓝 (u, v)] (fun z : Plane => s * f z) :=
    Filter.mem_of_superset (hR_open.mem_nhds ⟨hu, hv⟩) fun z hz => hpar z.1 hz.1 z.2 hz.2
  have heq := (hfd1.congr_of_eventuallyEq hev.symm).unique hfd2
  have happ := congrArg (fun L : Plane →L[ℝ] ℝ => L (dir 0)) heq
  have hneg_dir : neg2 (dir 0) = dir 0 := by ext <;> simp [neg2, dir]
  simp only [ContinuousLinearMap.comp_apply, hneg_dir, smul_apply,
    smul_eq_mul] at happ
  exact happ

/-- Smooth double Hadamard division in `u` for a `u`-even `C^∞` function vanishing on `{u = 0}`. -/
theorem hadamard_div_u_sq {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (h0 : ∀ v ∈ Ioo (-δ₂) δ₂, f (0, v) = 0)
    (heven : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (-u, v) = f (u, v)) :
    let R := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
    ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h R ∧
      (∀ z ∈ R, f z = z.1 ^ 2 * h z) ∧
      (∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, h (-u, v) = h (u, v)) := by
  dsimp only
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  obtain ⟨hg_sm, hg_eq, _⟩ := hadamard_div_u hδ₁ hδ₂ hf h0
  let g : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 f (t * z.1, z.2)
  have hg_odd : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, g (-u, v) = -g (u, v) := by
    intro u hu v hv
    dsimp only [g]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htu : t * u ∈ Ioo (-δ₁) δ₁ := by
      refine abs_lt.mp ?_
      calc |t * u| = t * |u| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < δ₁ := by simpa using abs_lt.mpr hu
    have hpar : ∀ u' ∈ Ioo (-δ₁) δ₁, ∀ v' ∈ Ioo (-δ₂) δ₂, f (-u', v') = 1 * f (u', v') :=
      fun u' hu' v' hv' => by rw [one_mul]; exact heven u' hu' v' hv'
    have hp := partialP_0_neg_u hf hpar htu hv
    have hmul : t * -u = -(t * u) := by ring
    rw [hmul, hp]; ring
  have hg_0 : ∀ v ∈ Ioo (-δ₂) δ₂, g (0, v) = 0 := by
    intro v hv
    have h := hg_odd 0 ⟨by linarith, hδ₁⟩ v hv
    rw [neg_zero] at h
    linarith
  obtain ⟨hh_sm, hh_eq, _⟩ := hadamard_div_u hδ₁ hδ₂ hg_sm hg_0
  let h : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 0 g (t * z.1, z.2)
  refine ⟨h, hh_sm, fun z hz => ?_, fun u hu v hv => ?_⟩
  · have h1 := hg_eq z hz
    have h2 := hh_eq z hz
    dsimp only at h1 h2
    change f z = z.1 ^ 2 * h z
    rw [h1, h2]; ring
  · dsimp only [h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htu : t * u ∈ Ioo (-δ₁) δ₁ := by
      refine abs_lt.mp ?_
      calc |t * u| = t * |u| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < δ₁ := by simpa using abs_lt.mpr hu
    have hpar : ∀ u' ∈ Ioo (-δ₁) δ₁, ∀ v' ∈ Ioo (-δ₂) δ₂, g (-u', v') = (-1) * g (u', v') :=
      fun u' hu' v' hv' => by rw [neg_one_mul]; exact hg_odd u' hu' v' hv'
    have hp := partialP_0_neg_u hg_sm hpar htu hv
    have hmul : t * -u = -(t * u) := by ring
    rw [hmul, hp]; ring

/-- Smooth double Hadamard division in `v` for a `v`-even `C^∞` function vanishing on `{v = 0}`. -/
theorem hadamard_div_v_sq {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (h0 : ∀ u ∈ Ioo (-δ₁) δ₁, f (u, 0) = 0)
    (heven : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (u, -v) = f (u, v)) :
    let R := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
    ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h R ∧
      (∀ z ∈ R, f z = z.2 ^ 2 * h z) ∧
      (∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, h (u, -v) = h (u, v)) := by
  dsimp only
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  obtain ⟨hg_sm, hg_eq, _⟩ := hadamard_div_v hδ₁ hδ₂ hf h0
  let g : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 1 f (z.1, t * z.2)
  have hg_odd : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, g (u, -v) = -g (u, v) := by
    intro u hu v hv
    dsimp only [g]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htv : t * v ∈ Ioo (-δ₂) δ₂ := by
      refine abs_lt.mp ?_
      calc |t * v| = t * |v| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < δ₂ := by simpa using abs_lt.mpr hv
    have hpar : ∀ u' ∈ Ioo (-δ₁) δ₁, ∀ v' ∈ Ioo (-δ₂) δ₂, f (u', -v') = 1 * f (u', v') :=
      fun u' hu' v' hv' => by rw [one_mul]; exact heven u' hu' v' hv'
    have hp := partialP_1_neg_v hf hpar hu htv
    have hmul : t * -v = -(t * v) := by ring
    rw [hmul, hp]; ring
  have hg_0 : ∀ u ∈ Ioo (-δ₁) δ₁, g (u, 0) = 0 := by
    intro u hu
    have h := hg_odd u hu 0 ⟨by linarith, hδ₂⟩
    rw [neg_zero] at h
    linarith
  obtain ⟨hh_sm, hh_eq, _⟩ := hadamard_div_v hδ₁ hδ₂ hg_sm hg_0
  let h : Plane → ℝ := fun z => ∫ t in (0 : ℝ)..1, partialP 1 g (z.1, t * z.2)
  refine ⟨h, hh_sm, fun z hz => ?_, fun u hu v hv => ?_⟩
  · have h1 := hg_eq z hz
    have h2 := hh_eq z hz
    dsimp only at h1 h2
    change f z = z.2 ^ 2 * h z
    rw [h1, h2]; ring
  · dsimp only [h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htv : t * v ∈ Ioo (-δ₂) δ₂ := by
      refine abs_lt.mp ?_
      calc |t * v| = t * |v| := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ 1 * |v| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < δ₂ := by simpa using abs_lt.mpr hv
    have hpar : ∀ u' ∈ Ioo (-δ₁) δ₁, ∀ v' ∈ Ioo (-δ₂) δ₂, g (u', -v') = (-1) * g (u', v') :=
      fun u' hu' v' hv' => by rw [neg_one_mul]; exact hg_odd u' hu' v' hv'
    have hp := partialP_1_neg_v hg_sm hpar hu htv
    have hmul : t * -v = -(t * v) := by ring
    rw [hmul, hp]; ring

/-- Smooth double Hadamard division in both `u²` and `v²` for a doubly-even `C^∞` function
vanishing on `{u = 0} ∪ {v = 0}`. -/
theorem hadamard_div_u_sq_v_sq {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂))
    (h0u : ∀ v ∈ Ioo (-δ₂) δ₂, f (0, v) = 0)
    (h0v : ∀ u ∈ Ioo (-δ₁) δ₁, f (u, 0) = 0)
    (heven_u : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (-u, v) = f (u, v))
    (heven_v : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, f (u, -v) = f (u, v)) :
    let R := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
    ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h R ∧
      ∀ z ∈ R, f z = z.1 ^ 2 * z.2 ^ 2 * h z := by
  dsimp only
  let R : Set Plane := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₂) δ₂
  obtain ⟨h₁, hh₁_sm, hh₁_eq, _⟩ := hadamard_div_u_sq hδ₁ hδ₂ hf h0u heven_u
  have hh₁_0v : ∀ u ∈ Ioo (-δ₁) δ₁, h₁ (u, 0) = 0 := by
    intro u hu
    have hopen_u : IsOpen (Ioo (-δ₁) δ₁) := isOpen_Ioo
    have hcont : ContinuousOn (fun s : ℝ => h₁ (s, 0)) (Ioo (-δ₁) δ₁) :=
      hh₁_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨hs, ⟨by linarith, hδ₂⟩⟩
    by_cases hu0 : u = 0
    · subst hu0
      have hseq : ∀ s ∈ Ioo 0 δ₁, h₁ (s, 0) = 0 := fun s hs => by
        have hmem : ((s, 0) : Plane) ∈ R := ⟨⟨by linarith [hs.1], hs.2⟩, ⟨by linarith, hδ₂⟩⟩
        have h1 := hh₁_eq (s, 0) hmem
        rw [h0v s hmem.1] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hs.1.ne')
      have hlim : Tendsto (fun s : ℝ => h₁ (s, 0)) (𝓝[>] 0) (𝓝 (h₁ (0, 0))) :=
        (hcont.continuousAt (hopen_u.mem_nhds ⟨by linarith, hδ₁⟩)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto (fun s : ℝ => h₁ (s, 0)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ₁) fun s hs => (hseq s hs).symm)
      exact tendsto_nhds_unique hlim hlim0
    · have h1 := hh₁_eq (u, 0) ⟨hu, ⟨by linarith, hδ₂⟩⟩
      rw [h0v u hu] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hu0)
  have hh₁_even_v : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (-δ₂) δ₂, h₁ (u, -v) = h₁ (u, v) := by
    intro u hu v hv
    have hneg_v : -v ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    by_cases hu0 : u = 0
    · subst hu0
      have hopen_u : IsOpen (Ioo (-δ₁) δ₁) := isOpen_Ioo
      have hcontL : ContinuousAt (fun s : ℝ => h₁ (s, -v)) 0 :=
        (hh₁_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, hneg_v⟩).continuousAt (hopen_u.mem_nhds ⟨by linarith, hδ₁⟩)
      have hcontR : ContinuousAt (fun s : ℝ => h₁ (s, v)) 0 :=
        (hh₁_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, hv⟩).continuousAt (hopen_u.mem_nhds ⟨by linarith, hδ₁⟩)
      have hev : (fun s : ℝ => h₁ (s, -v)) =ᶠ[𝓝[>] 0] (fun s : ℝ => h₁ (s, v)) := by
        filter_upwards [Ioo_mem_nhdsGT hδ₁] with s hs
        have hs' : s ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hs.1], hs.2⟩
        have h1 := hh₁_eq (s, -v) ⟨hs', hneg_v⟩
        have h2 := hh₁_eq (s, v) ⟨hs', hv⟩
        rw [heven_v s hs' v hv] at h1
        exact mul_left_cancel₀ (pow_ne_zero 2 hs.1.ne') (h1.symm.trans h2)
      exact tendsto_nhds_unique (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcontR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · have h1 := hh₁_eq (u, -v) ⟨hu, hneg_v⟩
      have h2 := hh₁_eq (u, v) ⟨hu, hv⟩
      rw [heven_v u hu v hv] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hu0) (h1.symm.trans h2)
  obtain ⟨h, hh_sm, hh_eq, _⟩ := hadamard_div_v_sq hδ₁ hδ₂ hh₁_sm hh₁_0v hh₁_even_v
  refine ⟨h, hh_sm, fun z hz => ?_⟩
  rw [hh₁_eq z hz, hh_eq z hz]; ring

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
