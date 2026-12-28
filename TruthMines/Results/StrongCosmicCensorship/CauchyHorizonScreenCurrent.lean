module

public import TruthMines.Results.StrongCosmicCensorship.CauchyHorizonScreenCurrentFlux

/-!
# One-Sided Unpolarized Cauchy-Horizon Curvature-Driven `C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`) Inextendibility

Main geometric theorems proving one-sided unpolarized Cauchy-horizon collar and global future
inextendibility in `C⁰ ∩ W^{1,s}_{loc}` for every `1 < s < ∞` (in particular `s = 2`,
`C⁰ ∩ W^{1,2}_{loc}`) from exponentially redshifted polynomial-tail tidal curvature blow-up,
without `L^q` (`q > 1`) integrability bounds on the singular transverse shear/lapse envelope `M_V`
(under uniform `L^∞` bounded torsion `|∂_V b_shift| ≤ C_K` and tangential strip bounds), without
symmetry or polarization, and without any two-sided bifurcate corner:

- `cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp` (**Main Theorem 1A**):
  for every proper `C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`) Lorentzian extension of a spacetime carrying a
  one-sided unpolarized Cauchy-horizon collar with `HasRedshiftCurvatureTailBlowUp4`, the
  neighborhood-confined Cauchy-horizon future boundary `cauchyHorizonFutureBoundary4 g T H g_ext ι`
  (points of `futureBoundary4` admitting an open ambient neighborhood `U_ext` whose pullback
  `ι ⁻¹' U_ext` lies in a compact interior `(u, θ)` sub-strip of `H`) is empty.
- `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon` (**Main Theorem 1B**):
  under single-chart planar-screen global outgoing confinement (`IsGlobalOneSidedCauchyHorizon4`) and
  `HasRedshiftCurvatureTailBlowUp4`, `(M, g, T)` is globally future `C⁰ ∩ W^{1,s}_{loc}`-inextendible
  (`¬ IsFutureC0W1pLocExtendible4 g T s`) for every `1 < s < ∞` (in particular `s = 2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology Metric Set Filter
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness

namespace TruthMines.StrongCosmicCensorship

local notation "I₄" => 𝓘(ℝ, Vec4)

open scoped Classical in
/-- Extending a `ContinuousOn f U` function by `0` outside an open set `U` yields a Borel
measurable function `U.indicator f`. -/
lemma measurable_indicator_of_continuousOn_open
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun O hO => ?_
  have hopen_part : IsOpen (U ∩ f ⁻¹' O) := hf.isOpen_inter_preimage hU hO
  have hpre : U.indicator f ⁻¹' O = (U ∩ f ⁻¹' O) ∪ (if (0 : ℝ) ∈ O then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ O <;> simp [Set.indicator, hx, h0]
  rw [hpre]
  refine hopen_part.measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ O
  · simp only [h0, ↓reduceIte]; exact hU.measurableSet.compl
  · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty

lemma splitSliceVEquiv4_symm_eq_mkNullVec4 (V : ℝ) (x : ℝ × (ℝ × ℝ)) :
    splitSliceVEquiv4.symm (V, x) = mkNullVec4 x.1 V x.2 := by
  obtain ⟨s0, s1, s2, s3⟩ := splitSliceVEquiv4_symm_apply V x.1 x.2.1 x.2.2
  obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 V x.2
  ext i
  fin_cases i
  · exact s0.trans m0.symm
  · exact s1.trans m1.symm
  · exact s2.trans m2.symm
  · exact s3.trans m3.symm

lemma continuous_splitSliceVEquiv4 : Continuous splitSliceVEquiv4 :=
  ((coordCLM4 1).continuous.prodMk
    ((coordCLM4 0).continuous.prodMk
      ((coordCLM4 2).continuous.prodMk (coordCLM4 3).continuous))).congr fun _ => rfl

lemma continuous_splitSliceVEquiv4_symm : Continuous splitSliceVEquiv4.symm :=
  (continuous_mkNullVec4.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun q =>
    (splitSliceVEquiv4_symm_eq_mkNullVec4 q.1 q.2).symm

lemma mkNullVec4_eq_mkVec4 (u V : ℝ) (θ : ℝ × ℝ) :
    mkNullVec4 u V θ = mkVec4 u V θ.1 θ.2 := by
  obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u V θ
  ext i
  fin_cases i
  · simp [mkVec4, m0]
  · simp [mkVec4, m1]
  · simp [mkVec4, m2]
  · simp [mkVec4, m3]

/-- Continuity and nonnegativity of the double-null current fields `Wb`, `dnCoeffXi4`,
`dnLapseBT4`, `dnBoostQ4`, and `mat2NormSq (H.γ_ch ·) (dnShearC4 H ·)` on `Φ '' U_sub`. -/
lemma continuousOn_dnFields_image4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {χ_y : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_y)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ) :
    let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
    (∀ z ∈ Φ '' U_sub,
      0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
      0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
    ContinuousOn Wb (Φ '' U_sub) ∧
    (∀ A : Fin 2, ContinuousOn (fun w => dnCoeffXi4 H Φ Φ_inv w A) (Φ '' U_sub)) ∧
    ContinuousOn (dnLapseBT4 H Φ Φ_inv) (Φ '' U_sub) ∧
    ContinuousOn (dnBoostQ4 H Φ Φ_inv) (Φ '' U_sub) ∧
    ContinuousOn (fun w => mat2NormSq (H.γ_ch w) (dnShearC4 H w)) (Φ '' U_sub) := by
  intro Wb
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hpt : ∀ z ∈ Φ '' U_sub,
      (0 ≤ dnBoostQ4 H Φ Φ_inv z ∧ 0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z)) ∧
      ContinuousAt Wb z ∧
      (∀ A : Fin 2, ContinuousAt (fun w => dnCoeffXi4 H Φ Φ_inv w A) z) ∧
      ContinuousAt (dnLapseBT4 H Φ Φ_inv) z ∧
      ContinuousAt (dnBoostQ4 H Φ Φ_inv) z ∧
      ContinuousAt (fun w => mat2NormSq (H.γ_ch w) (dnShearC4 H w)) z := by
    rintro _ ⟨y, hyU, rfl⟩
    let z := Φ y
    have hz_im : z ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
    have hz_t : z ∈ H.c_ch.target := hΦ_targ hz_im
    have hht := hz_t; rw [H.htarget_eq] at hht
    obtain ⟨Ω_lo_z, _, γ_lo_z, γ_hi_z, _, hΩ_lo_z, _, hγ_lo_z, hγ_lh_z, _, hbd_z⟩ :=
      H.hstrip_bounds {z 0} {(z 2, z 3)}
        isCompact_singleton (Set.singleton_subset_iff.mpr hht.1)
        isCompact_singleton (Set.singleton_subset_iff.mpr hht.2.2)
    obtain ⟨hΩ_z, _, hγ_z, _, _, _, _, _, _⟩ := hbd_z z rfl hht.2.1 rfl
    have hΩ_pos : 0 < H.Ω_ch z := lt_of_lt_of_le hΩ_lo_z hΩ_z
    have hγ_sym : (H.γ_ch z).IsSymm := H.hγ_symm z hz_t
    obtain ⟨_, _, _, hdet_lo, _, _, _, _, _, hquad_z⟩ :=
      mat2Inv_properties hγ_sym hγ_lo_z hγ_lh_z hγ_z
    have hdet_pos : 0 < (H.γ_ch z).det := lt_of_lt_of_le (sq_pos_of_pos hγ_lo_z) hdet_lo
    obtain ⟨hnormC_z, _⟩ := mat2NormSq_and_parseval hγ_sym hγ_lo_z hγ_lh_z hγ_z
    have hN_nn : 0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) :=
      le_trans (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (hnormC_z (dnShearC4 H z)).1
    have hq_nn : 0 ≤ dnBoostQ4 H Φ Φ_inv z :=
      le_trans (by positivity) (hquad_z (dnBoostZ4 H Φ Φ_inv z)).2.2.1
    have hΦ_inv_cd : ContDiffAt ℝ 1 Φ_inv z :=
      (hΦ_inv_smooth.of_le hle1).contDiffAt (hΦ_open.mem_nhds hz_im)
    have hΩ_cd : ContDiffAt ℝ 1 H.Ω_ch z :=
      (H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
    have hγ_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => H.γ_ch w a b) z := fun a b =>
      ((H.hγ_smooth a b).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
    have hb_cd : ∀ a : Fin 2, ContDiffAt ℝ 1 (fun w => H.b_shift w a) z := fun a =>
      ((H.hb_smooth a).of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)
    have hd1γ_cd : ∀ a b : Fin 2,
        ContDiffAt ℝ 1 (fun w => pderiv4 1 (fun r => H.γ_ch r a b) w) z := fun a b =>
      ((contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)).of_le hle1).contDiffAt
        (H.c_ch.open_target.mem_nhds hz_t)
    have hdet_fn : (fun w => (H.γ_ch w).det) =
        fun w => H.γ_ch w 0 0 * H.γ_ch w 1 1 - H.γ_ch w 0 1 * H.γ_ch w 1 0 := by
      ext w; exact Matrix.det_fin_two (H.γ_ch w)
    have hdet_cd : ContDiffAt ℝ 1 (fun w => (H.γ_ch w).det) z := by
      rw [hdet_fn]; exact ((hγ_cd 0 0).mul (hγ_cd 1 1)).sub ((hγ_cd 0 1).mul (hγ_cd 1 0))
    have hmat2Inv_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => mat2Inv (H.γ_ch w) a b) z := by
      intro a b
      have hnum_cd : ContDiffAt ℝ 1 (fun w =>
          if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
          else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) z := by
        fin_cases a <;> fin_cases b <;> dsimp
        · exact hγ_cd 1 1
        · exact (hγ_cd 0 1).neg
        · exact (hγ_cd 1 0).neg
        · exact hγ_cd 0 0
      have heq : (fun w => mat2Inv (H.γ_ch w) a b) =
          fun w => (if a = 0 then (if b = 0 then H.γ_ch w 1 1 else -H.γ_ch w 0 1)
            else (if b = 0 then -H.γ_ch w 1 0 else H.γ_ch w 0 0)) * ((H.γ_ch w).det)⁻¹ := by
        ext w; dsimp [mat2Inv]; ring
      rw [heq]; exact hnum_cd.mul (hdet_cd.inv hdet_pos.ne')
    have hρ_cd : ContDiffAt ℝ 1 (dnDensity4 H) z := by
      unfold dnDensity4
      exact (contDiffAt_const.mul (hΩ_cd.pow 2)).mul (hdet_cd.sqrt hdet_pos.ne')
    have hC_cd : ∀ a b : Fin 2, ContDiffAt ℝ 1 (fun w => dnShearC4 H w a b) z := fun a b => by
      have heq : (fun w => dnShearC4 H w a b) =
          fun w => (4 * (H.Ω_ch w) ^ 2)⁻¹ * pderiv4 1 (fun r => H.γ_ch r a b) w := rfl
      rw [heq]
      exact ((contDiffAt_const.mul (hΩ_cd.pow 2)).inv (by positivity)).mul (hd1γ_cd a b)
    have hN_cd : ContDiffAt ℝ 1 (fun w => mat2NormSq (H.γ_ch w) (dnShearC4 H w)) z := by
      unfold mat2NormSq
      exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
          (((hmat2Inv_cd a c).mul (hmat2Inv_cd b d)).mul (hC_cd a b)).mul (hC_cd c d)
    have h1N_pos : 0 < 1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z) := by linarith only [hN_nn]
    have hQ0_cd : ∀ A C : Fin 2, ContDiffAt ℝ 1 (fun w => dnEndoQ04 H w A C) z := fun A C => by
      unfold dnEndoQ04; simp only [div_eq_mul_inv]
      exact ((ContDiffAt.sum fun B _ => (hmat2Inv_cd A B).mul (hC_cd B C)).neg).mul
        (((contDiffAt_const.add hN_cd).sqrt h1N_pos.ne').inv (Real.sqrt_pos.mpr h1N_pos).ne')
    have hv_cd : ∀ β : Fin 4, ContDiffAt ℝ 1 (fun w => dnVel4 Φ Φ_inv w β) z := fun β => by
      have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pderiv4 0 (fun r => Φ r β) q) U_sub :=
        contDiffOn_pderiv4_top 0 hU_open
          ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffOn hΦ_smooth)
      have hz_inv : Φ_inv z ∈ U_sub := by dsimp [z]; rw [hΦ_left y hyU]; exact hyU
      have hp_cd : ContDiffAt ℝ 1 (fun q => pderiv4 0 (fun r => Φ r β) q) (Φ_inv z) :=
        (hp_sm.of_le hle1).contDiffAt (hU_open.mem_nhds hz_inv)
      exact hp_cd.comp z hΦ_inv_cd
    have hv1_pos : 0 < dnVel4 Φ Φ_inv z 1 := by
      dsimp [dnVel4, z]; rw [hΦ_left y hyU]; exact (hpos_time y hyU).2
    have hbT_pos : 0 < dnLapseBT4 H Φ Φ_inv z := by
      unfold dnLapseBT4; exact mul_pos (mul_pos two_pos (sq_pos_of_pos hΩ_pos)) hv1_pos
    have hbT_cd : ContDiffAt ℝ 1 (dnLapseBT4 H Φ Φ_inv) z := by
      unfold dnLapseBT4; exact (contDiffAt_const.mul (hΩ_cd.pow 2)).mul (hv_cd 1)
    have hw_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnCovW4 H Φ Φ_inv w A) z := fun A => by
      unfold dnCovW4
      exact ContDiffAt.sum fun B _ =>
        (hγ_cd A B).mul ((hv_cd _).sub ((hb_cd B).mul (hv_cd 0)))
    have hZ_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnBoostZ4 H Φ Φ_inv w A) z := fun A => by
      unfold dnBoostZ4; simp only [div_eq_mul_inv]
      exact (hw_cd A).mul (hbT_cd.inv hbT_pos.ne')
    have hq_cd : ContDiffAt ℝ 1 (dnBoostQ4 H Φ Φ_inv) z := by
      unfold dnBoostQ4
      exact ContDiffAt.sum fun A _ => ContDiffAt.sum fun B _ =>
        ((hmat2Inv_cd A B).mul (hZ_cd A)).mul (hZ_cd B)
    have h1q_pos : 0 < 1 + dnBoostQ4 H Φ Φ_inv z := by linarith only [hq_nn]
    have hR_cd : ∀ C : Fin 2, ContDiffAt ℝ 1 (fun w => dnBoostR4 H Φ Φ_inv w C) z := fun C => by
      unfold dnBoostR4; simp only [div_eq_mul_inv]
      exact (ContDiffAt.sum fun D _ => (hmat2Inv_cd C D).mul (hZ_cd D)).mul
        (((contDiffAt_const.add hq_cd).sqrt h1q_pos.ne').inv (Real.sqrt_pos.mpr h1q_pos).ne')
    have hXi_cd : ∀ A : Fin 2, ContDiffAt ℝ 1 (fun w => dnCoeffXi4 H Φ Φ_inv w A) z := fun A => by
      unfold dnCoeffXi4
      exact ContDiffAt.sum fun C _ => (hQ0_cd A C).mul (hR_cd C)
    have hbox_cd : ContDiffAt ℝ 1 (dnBoxCutoffUTheta4 u_0 θ_0 δ_u δ_θ) z :=
      ((dnBoxCutoffUTheta4_properties hδ_u_pos hδ_θ_pos).1.of_le hle1).contDiffAt
    have hχ_inv_cd : ContDiffAt ℝ 1 (fun w => χ_y (Φ_inv w)) z :=
      ((hχ_cd.of_le hle1).contDiffAt).comp z hΦ_inv_cd
    have hcut_cd : ContDiffAt ℝ 1
        (fun w => boostWindowCutoff4 bT_lo bT_hi (dnLapseBT4 H Φ Φ_inv w)) z :=
      (((contDiff_boostWindowCutoff4 bT_lo bT_hi).of_le hle1).contDiffAt).comp z hbT_cd
    have hW_cd : ContDiffAt ℝ 1 Wb z := by
      unfold Wb dnBoxedWeightW4 dnWeightW4
      exact hbox_cd.mul ((hχ_inv_cd.mul hcut_cd).mul hρ_cd)
    exact ⟨⟨hq_nn, hN_nn⟩, hW_cd.continuousAt, fun A => (hXi_cd A).continuousAt,
      hbT_cd.continuousAt, hq_cd.continuousAt, hN_cd.continuousAt⟩
  refine ⟨fun z hz => (hpt z hz).1, ?_, fun A => ?_, ?_, ?_, ?_⟩
  · exact fun z hz => (hpt z hz).2.1.continuousWithinAt
  · exact fun z hz => ((hpt z hz).2.2.1 A).continuousWithinAt
  · exact fun z hz => (hpt z hz).2.2.2.1.continuousWithinAt
  · exact fun z hz => (hpt z hz).2.2.2.2.1.continuousWithinAt
  · exact fun z hz => (hpt z hz).2.2.2.2.2.continuousWithinAt

open scoped Classical in
/-- `L^p` integrability on `U_sub = underGraphCollar4 fc.f r_sub (2 * τ_sub)` (`1 < p ≤ 2`) of the
windowed chart-derivative and `√q` error profile `E_y` appearing in
`dnCurrentU4_boxed_div_lower_bound_2theta4`. -/
lemma integrable_collar_error_Lp4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2)
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ} {δ_u δ_θ bT_lo bT_hi C_bdiv C_χy : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hC_bdiv_pos : 0 < C_bdiv) (hC_χy_nn : 0 ≤ C_χy)
    (hq_bound :
      let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
      let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
      let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
      ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
        Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
        dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
        0 ≤ dnBoostQ4 H Φ Φ_inv (Φ y) ∧
        dnBoostQ4 H Φ Φ_inv (Φ y) ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y) :
    let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
    let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
    let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
    let E_y : Vec4 → ℝ := fun y =>
      if y ∈ U_sub ∧
          Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) then
        (1 + C_χy) * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y)
      else 0
    Measurable E_y ∧
    (∀ y : Vec4, 0 ≤ E_y y) ∧
    Integrable (fun y => (E_y y) ^ p) (volume.restrict U_sub) := by
  intro cp Φ Φ_inv U_sub g_chart E_y
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  let K_col := closedUnderGraphCollar4 fc.f fc.r (2 * fc.τ₀)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith only [h2, hτ_le], h3⟩
  have hUK : U_sub ⊆ K_col :=
    hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))
  have hK_comp : IsCompact K_col :=
    isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous fc.r (2 * fc.τ₀)
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hK_target : K_col ⊆ fc.c.target := fc.hK_ball.trans fc.hball_target
  obtain ⟨hΦ_open, hΦ_targ, _, hΦ_left, _, hΦ_smooth, hΦ_inv_smooth, _, hpos_time⟩ :=
    transition_metric_pullback4 H h_w1p.toC0 fc hU_open hU_sub_col hU_in_H
  have hU_cp : U_sub ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range (hU_sub_col hy)⟩
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_sub :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 fc.c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  have hdg_cont : ContinuousOn (chartMetricDerivSumPub4 g_chart) U_sub := by
    unfold chartMetricDerivSumPub4
    exact continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ =>
          (contDiffOn_pderiv4_top σ hU_open (hg_smooth μ ν)).continuousOn.abs
  obtain ⟨_, _, _, hbT_cont_z, hq_cont_z, _⟩ :=
    continuousOn_dnFields_image4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hpos_time (contDiff_const (c := (1 : ℝ))) (u_0 := u_0) (θ_0 := θ_0)
      (bT_lo := bT_lo) (bT_hi := bT_hi) hδ_u_pos hδ_θ_pos
  have hmap_Φ : U_sub.MapsTo Φ (Φ '' U_sub) := Set.mapsTo_image Φ U_sub
  have hbT_cont : ContinuousOn (fun y => dnLapseBT4 H Φ Φ_inv (Φ y)) U_sub :=
    hbT_cont_z.comp hΦ_smooth.continuousOn hmap_Φ
  have hq_cont : ContinuousOn (fun y => dnBoostQ4 H Φ Φ_inv (Φ y)) U_sub :=
    hq_cont_z.comp hΦ_smooth.continuousOn hmap_Φ
  -- Measurability of E_y via measurable window subset W_sub ⊆ U_sub
  let Φ0_ind := U_sub.indicator (fun y => Φ y 0)
  let Φ2_ind := U_sub.indicator (fun y => Φ y 2)
  let Φ3_ind := U_sub.indicator (fun y => Φ y 3)
  let bT_ind := U_sub.indicator (fun y => dnLapseBT4 H Φ Φ_inv (Φ y))
  have hΦ0_m : Measurable Φ0_ind := measurable_indicator_of_continuousOn_open hU_open
    ((coordCLM4 0).continuous.comp_continuousOn hΦ_smooth.continuousOn)
  have hΦ2_m : Measurable Φ2_ind := measurable_indicator_of_continuousOn_open hU_open
    ((coordCLM4 2).continuous.comp_continuousOn hΦ_smooth.continuousOn)
  have hΦ3_m : Measurable Φ3_ind := measurable_indicator_of_continuousOn_open hU_open
    ((coordCLM4 3).continuous.comp_continuousOn hΦ_smooth.continuousOn)
  have hbT_m : Measurable bT_ind := measurable_indicator_of_continuousOn_open hU_open hbT_cont
  let W_sub : Set Vec4 :=
    U_sub ∩ (Φ0_ind ⁻¹' Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u)) ∩
      ((fun y => (Φ2_ind y, Φ3_ind y)) ⁻¹' Metric.closedBall θ_0 (2 * δ_θ)) ∩
      (bT_ind ⁻¹' Set.Icc (bT_lo / 2) (2 * bT_hi))
  have hW_meas : MeasurableSet W_sub :=
    (((hU_open.measurableSet.inter (hΦ0_m isClosed_Icc.measurableSet)).inter
      ((hΦ2_m.prodMk hΦ3_m) Metric.isClosed_closedBall.measurableSet)).inter
      (hbT_m isClosed_Icc.measurableSet))
  let body_fn : Vec4 → ℝ := fun y =>
    (1 + C_χy) * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y)
  have hbody_cont : ContinuousOn body_fn U_sub :=
    continuousOn_const.mul ((continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hq_cont)).add hdg_cont)
  have hbody_ind_m : Measurable (U_sub.indicator body_fn) :=
    measurable_indicator_of_continuousOn_open hU_open hbody_cont
  have hEy_eq : E_y = W_sub.indicator (U_sub.indicator body_fn) := by
    ext y
    dsimp only [E_y]
    split_ifs with hc
    · obtain ⟨hyU, h0, h23, hbT⟩ := hc
      have hw : y ∈ W_sub := by
        refine ⟨⟨⟨hyU, ?_⟩, ?_⟩, ?_⟩
        · simpa only [Set.mem_preimage, Φ0_ind, Set.indicator_of_mem hyU] using h0
        · simpa only [Set.mem_preimage, Φ2_ind, Φ3_ind, Set.indicator_of_mem hyU] using h23
        · simpa only [Set.mem_preimage, bT_ind, Set.indicator_of_mem hyU] using hbT
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hyU]
    · have hw : y ∉ W_sub := by
        rintro ⟨⟨⟨hyU, h0⟩, h23⟩, hbT⟩
        simp only [Set.mem_preimage, Φ0_ind, Set.indicator_of_mem hyU] at h0
        simp only [Set.mem_preimage, Φ2_ind, Φ3_ind, Set.indicator_of_mem hyU] at h23
        simp only [Set.mem_preimage, bT_ind, Set.indicator_of_mem hyU] at hbT
        exact hc ⟨hyU, h0, h23, hbT⟩
      rw [Set.indicator_of_notMem hw]
  have hEy_meas : Measurable E_y := by
    rw [hEy_eq]; exact hbody_ind_m.indicator hW_meas
  have hEy_nn : ∀ y : Vec4, 0 ≤ E_y y := by
    intro y; dsimp [E_y]
    split_ifs
    · exact mul_nonneg (by linarith only [hC_χy_nn])
        (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
          (chartMetricDerivSumPub4_nonneg g_chart y))
    · exact le_rfl
  -- L^p integrability of chartMetricDerivSumPub4 on U_sub
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p fc.c fc.hc_atlas
  let : IsFiniteMeasure (volume.restrict U_sub) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hdg_entry_lp : ∀ σ μ ν : Fin 4,
      MemLp (fun y => |pderiv4 σ (fun z => g_chart z μ ν) y|) (ENNReal.ofReal p)
        (volume.restrict U_sub) := by
    intro σ μ ν
    have hD_U : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U_sub) :=
      (hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_target)
      ((hg_smooth μ ν).of_le hle1)
      (fun K hKc hKU => by
        let : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hKc.measure_lt_top]⟩
        exact ((hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p))
      (fun φ hφ_sm hφ_supp hφ_ts => hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p)
        (volume.restrict U_sub) := by
      refine (memLp_congr_ae ?_).mp hD_U
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      exact hae
    exact hdg_lp.abs
  have hdg_memLp : MemLp (chartMetricDerivSumPub4 g_chart) (ENNReal.ofReal p)
      (volume.restrict U_sub) := by
    have heq : chartMetricDerivSumPub4 g_chart =
        ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, fun y => |pderiv4 σ (fun z => g_chart z μ ν) y| := by
      ext y; simp [chartMetricDerivSumPub4]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun σ _ =>
      memLp_finsetSum' Finset.univ fun μ _ =>
        memLp_finsetSum' Finset.univ fun ν _ => hdg_entry_lp σ μ ν
  have hdg_rpow_int : Integrable (fun y => (chartMetricDerivSumPub4 g_chart y) ^ p)
      (volume.restrict U_sub) := by
    have hnorm := hdg_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hnorm
    refine hnorm.congr (Eventually.of_forall fun y => ?_)
    change ‖chartMetricDerivSumPub4 g_chart y‖ ^ p = (chartMetricDerivSumPub4 g_chart y) ^ p
    rw [Real.norm_eq_abs, abs_of_nonneg (chartMetricDerivSumPub4_nonneg g_chart y)]
  have hgu_int := integrableOn_pderiv0_u_box_collar4 fc.hf_lip hr_pos hτ_pos
    hΦ_smooth (fun q hq => (hpos_time q hq).1) u_0 hδ_u_pos
  let C_dom : ℝ := (1 + C_χy) ^ p * 4
  let dom_fn : Vec4 → ℝ := fun y =>
    C_dom * (2 + 2 * C_bdiv *
      (if Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) then
        pderiv4 0 (fun w => Φ w 0) y else 0) +
      (chartMetricDerivSumPub4 g_chart y) ^ p)
  have hdom_int : Integrable dom_fn (volume.restrict U_sub) :=
    (((integrable_const (2 : ℝ)).add (hgu_int.const_mul (2 * C_bdiv))).add hdg_rpow_int).const_mul C_dom
  refine ⟨hEy_meas, hEy_nn, hdom_int.mono' ((hEy_meas.pow_const p).aestronglyMeasurable) ?_⟩
  rw [ae_restrict_iff' hU_open.measurableSet]
  refine Eventually.of_forall fun y hyU => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hEy_nn y) p)]
  have hgu_nn : 0 ≤ (if Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) then
      pderiv4 0 (fun w => Φ w 0) y else 0) := by
    split_ifs
    · exact (hpos_time y hyU).1.le
    · exact le_rfl
  have hdom_nn : 0 ≤ dom_fn y := by
    dsimp [dom_fn, C_dom]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p) (by norm_num))
      (add_nonneg (add_nonneg zero_le_two (mul_nonneg (by positivity) hgu_nn))
        (Real.rpow_nonneg (chartMetricDerivSumPub4_nonneg g_chart y) p))
  dsimp [E_y]
  split_ifs with hcond
  · obtain ⟨_, h0, h23, hbT⟩ := hcond
    obtain ⟨hq_nn, hq_le⟩ := hq_bound y hyU h0 h23 hbT
    let u_a : ℝ := 1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y))
    let v_b : ℝ := chartMetricDerivSumPub4 g_chart y
    have hu_ge1 : 1 ≤ u_a := by dsimp [u_a]; linarith [Real.sqrt_nonneg (dnBoostQ4 H Φ Φ_inv (Φ y))]
    have hv_nn : 0 ≤ v_b := chartMetricDerivSumPub4_nonneg g_chart y
    have huv_rpow : (u_a + v_b) ^ p ≤ 4 * (u_a ^ p + v_b ^ p) := by
      let m := max u_a v_b
      have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (hu_ge1.trans (le_max_left _ _))
      have hle_2m : u_a + v_b ≤ 2 * m := by
        have h1 : u_a ≤ m := le_max_left _ _
        have h2 : v_b ≤ m := le_max_right _ _
        linarith only [h1, h2]
      have h2p_le4 : (2 : ℝ) ^ p ≤ 4 := by
        calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
          _ = 4 := by norm_num
      have hmp_le : m ^ p ≤ u_a ^ p + v_b ^ p := by
        dsimp [m]
        rcases le_total u_a v_b with huv | huv
        · rw [max_eq_right huv]; linarith [Real.rpow_nonneg (zero_le_one.trans hu_ge1) p]
        · rw [max_eq_left huv]; linarith [Real.rpow_nonneg hv_nn p]
      calc (u_a + v_b) ^ p ≤ (2 * m) ^ p :=
            Real.rpow_le_rpow (by linarith only [hu_ge1, hv_nn]) hle_2m hp_pos.le
        _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow zero_le_two hm_pos.le
        _ ≤ 4 * (u_a ^ p + v_b ^ p) :=
            mul_le_mul h2p_le4 hmp_le (Real.rpow_nonneg hm_pos.le p) (by norm_num)
    have hup_le : u_a ^ p ≤ 2 + 2 * C_bdiv *
        (if Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) then
          pderiv4 0 (fun w => Φ w 0) y else 0) := by
      simp only [h0, ↓reduceIte]
      have hsq : u_a ^ (2 : ℝ) = u_a ^ 2 := Real.rpow_two u_a
      have hexp : u_a ^ p ≤ u_a ^ 2 :=
        (Real.rpow_le_rpow_of_exponent_le hu_ge1 hp2).trans_eq hsq
      have h2sq : u_a ^ 2 ≤ 2 + 2 * dnBoostQ4 H Φ Φ_inv (Φ y) := by
        dsimp [u_a]
        have hsq_q : (Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y))) ^ 2 = dnBoostQ4 H Φ Φ_inv (Φ y) :=
          Real.sq_sqrt hq_nn
        have ham : 2 * Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) ≤ 1 + dnBoostQ4 H Φ Φ_inv (Φ y) := by
          nlinarith [sq_nonneg (Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) - 1), hsq_q]
        nlinarith only [hsq_q, ham]
      linarith only [hexp, h2sq, hq_le]
    calc ((1 + C_χy) * (u_a + v_b)) ^ p
        = (1 + C_χy) ^ p * (u_a + v_b) ^ p :=
          Real.mul_rpow (by linarith only [hC_χy_nn]) (by linarith only [hu_ge1, hv_nn])
      _ ≤ (1 + C_χy) ^ p * (4 * (u_a ^ p + v_b ^ p)) :=
          mul_le_mul_of_nonneg_left huv_rpow (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p)
      _ = C_dom * (u_a ^ p + v_b ^ p) := by dsimp [C_dom]; ring
      _ ≤ dom_fn y :=
          mul_le_mul_of_nonneg_left (add_le_add hup_le le_rfl)
            (mul_nonneg (Real.rpow_nonneg (by linarith only [hC_χy_nn]) p) (by norm_num))
  · rw [Real.zero_rpow hp_pos.ne']
    exact hdom_nn


open scoped Classical in
/-- Extending any `ContinuousOn f U` map into a Borel space `Y` by a constant `y₀` outside an open
set `U` yields a globally Borel measurable map `X → Y`. -/
lemma measurable_pw_of_continuousOn_open
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (y₀ : Y) {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) :
    Measurable (fun x => if x ∈ U then f x else y₀) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun O hO => ?_
  have hopen_part : IsOpen (U ∩ f ⁻¹' O) := hf.isOpen_inter_preimage hU hO
  have hpre : (fun x => if x ∈ U then f x else y₀) ⁻¹' O =
      (U ∩ f ⁻¹' O) ∪ (if y₀ ∈ O then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases h0 : y₀ ∈ O <;> simp [hx, h0]
  rw [hpre]
  refine hopen_part.measurableSet.union ?_
  by_cases h0 : y₀ ∈ O
  · simp only [h0, ↓reduceIte]; exact hU.measurableSet.compl
  · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty

/-- Global domination `angularCone2 J (Λ * M) F₀ η ≤ F₀ η` whenever `F₀` is nonnegative and globally
`(c₀ * M)`-Lipschitz on `ℝ × ℝ` with `c₀ ≤ Λ` and `0 ≤ M`. -/
lemma angularCone2_le_self_of_global_lip
    {J : Set (ℝ × ℝ)} (hJ_ne : J.Nonempty)
    {c₀ Λ M : ℝ} (hc₀_le : c₀ ≤ Λ) (hM_nn : 0 ≤ M)
    {F₀ : (ℝ × ℝ) → ℝ} (hF₀_nn : ∀ y, 0 ≤ F₀ y)
    (hF₀_lip : ∀ y₁ y₂ : ℝ × ℝ, |F₀ y₁ - F₀ y₂| ≤ c₀ * M * dist y₁ y₂)
    (η : ℝ × ℝ) :
    angularCone2 J (Λ * M) F₀ η ≤ F₀ η := by
  have _ : Nonempty ↥J := hJ_ne.to_subtype
  unfold angularCone2
  refine ciSup_le fun a => max_le ?_ (hF₀_nn η)
  have hlip := (abs_le.mp (hF₀_lip (a : ℝ × ℝ) η)).2
  have hslope : c₀ * M * dist (a : ℝ × ℝ) η ≤ Λ * M * dist (a : ℝ × ℝ) η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₀_le hM_nn) dist_nonneg
  linarith only [hlip, hslope]

/-- Pure `Vec4` Tonelli slicing identity across `V ∈ (-V_top, -ε)` via `splitSliceVEquiv4`. -/
lemma slab_tonelli_splitSliceVEquiv4
    {W_img : Set Vec4} (hW_open : IsOpen W_img)
    (V_top ε : ℝ) {F_z : Vec4 → ℝ≥0∞} (hFz_m : Measurable F_z) :
    (∫⁻ z in {z ∈ W_img | z 1 ∈ Set.Ioo (-V_top) (-ε)}, F_z z) =
    ∫⁻ V in Set.Ioo (-V_top) (-ε),
      ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ W_img},
        F_z (mkNullVec4 x.1 V x.2) := by
  let S_slab : Set Vec4 := {z ∈ W_img | z 1 ∈ Set.Ioo (-V_top) (-ε)}
  have hS_open : IsOpen S_slab :=
    hW_open.inter (isOpen_Ioo.preimage (coordCLM4 1).continuous)
  let T_slab : Set (ℝ × (ℝ × (ℝ × ℝ))) := splitSliceVEquiv4.symm ⁻¹' S_slab
  have hT_open : IsOpen T_slab := hS_open.preimage continuous_splitSliceVEquiv4_symm
  have hmp_symm : MeasurePreserving splitSliceVEquiv4.symm volume volume :=
    measurePreserving_splitSliceVEquiv4.symm
  have himg_T : splitSliceVEquiv4.symm '' T_slab = S_slab :=
    Set.image_preimage_eq S_slab splitSliceVEquiv4.symm.surjective
  change (∫⁻ z in S_slab, F_z z) = _
  rw [← himg_T,
    ← hmp_symm.setLIntegral_comp_emb splitSliceVEquiv4.symm.measurableEmbedding F_z T_slab,
    ← lintegral_indicator hT_open.measurableSet]
  have hT_m : Measurable (T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r))) :=
    (hFz_m.comp splitSliceVEquiv4.symm.measurable).indicator hT_open.measurableSet
  have hprod :
      (∫⁻ q : ℝ × (ℝ × (ℝ × ℝ)), T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) q) =
      ∫⁻ V : ℝ, ∫⁻ x : ℝ × (ℝ × ℝ),
        T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) (V, x) := by
    change (∫⁻ q, _ ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × ℝ))))) = _
    exact lintegral_prod _ hT_m.aemeasurable
  rw [hprod]
  symm
  let g_V : ℝ → ℝ≥0∞ := fun V =>
    ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ W_img}, F_z (mkNullVec4 x.1 V x.2)
  change (∫⁻ V in Set.Ioo (-V_top) (-ε), g_V V) = _
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun V => ?_
  dsimp only [g_V]
  let O_V : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 V x.2 ∈ W_img}
  have hOV_open : IsOpen O_V :=
    hW_open.preimage (continuous_mkNullVec4.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  by_cases hV : V ∈ Set.Ioo (-V_top) (-ε)
  · rw [Set.indicator_of_mem hV, ← lintegral_indicator hOV_open.measurableSet]
    refine lintegral_congr fun x => ?_
    have hiff : (V, x) ∈ T_slab ↔ x ∈ O_V := by
      change splitSliceVEquiv4.symm (V, x) ∈ S_slab ↔ x ∈ O_V
      rw [splitSliceVEquiv4_symm_eq_mkNullVec4]
      constructor
      · exact fun h => h.1
      · intro hx
        have hm1 : (mkNullVec4 x.1 V x.2).ofLp 1 = V := (mkNullVec4_apply x.1 V x.2).2.1
        exact ⟨hx, hm1.symm ▸ hV⟩
    by_cases hx : x ∈ O_V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx),
        splitSliceVEquiv4_symm_eq_mkNullVec4]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.mp h))]
  · rw [Set.indicator_of_notMem hV]
    have h0 : ∀ x : ℝ × (ℝ × ℝ),
        T_slab.indicator (fun r => F_z (splitSliceVEquiv4.symm r)) (V, x) = 0 := by
      intro x
      have hnot : (V, x) ∉ T_slab := by
        intro hm
        change splitSliceVEquiv4.symm (V, x) ∈ S_slab at hm
        rw [splitSliceVEquiv4_symm_eq_mkNullVec4] at hm
        have hm2 : (mkNullVec4 x.1 V x.2) 1 ∈ Set.Ioo (-V_top) (-ε) := hm.2
        rw [(mkNullVec4_apply x.1 V x.2).2.1] at hm2
        exact hV hm2
      exact Set.indicator_of_notMem hnot _
    simp [h0]

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- Single-slice Rademacher IBP + Young balance on `O_V = {x | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub}`
parameterized by abstract `{Φ Φ_inv : Vec4 → Vec4}` (no `pullbackChart4` unfolding). -/
lemma slice_ibp_young_balance4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {g_chart : Sym2Field4}
    {χ_y : Vec4 → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_y)
    {C_χy : ℝ} (hχ_deriv_U : ∀ y ∈ U_sub, ∑ μ : Fin 4, |pderiv4 μ χ_y y| ≤ C_χy)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_θ Ω_hi γ_hi C_K bT_lo bT_hi C_bdiv C_Q0 : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hΩ_hi_pos : 0 < Ω_hi) (hγ_hi_pos : 0 < γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hC_bdiv_pos : 0 < C_bdiv) (hC_Q0_pos : 0 < C_Q0)
    (hQ0_on_win : ∀ z ∈ Φ '' U_sub,
      z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
        0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
        1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
          C_Q0 * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)))
    (hdiv_on_U : ∀ y ∈ U_sub,
      let z := Φ y
      let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
      let inWin2 : Prop :=
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
        dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
      0 ≤ Wb z ∧ Wb z ≤ 4 * Ω_hi ^ 2 * γ_hi ∧
      (Wb z ≠ 0 → ∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_bdiv) ∧
      (Wb z *
          (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
          ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
        C_bdiv *
          (if inWin2 then
            (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
              (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
            H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
          else 0) ≤
      pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
        pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
        pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z))
    {E_y : Vec4 → ℝ} (hEy_meas : Measurable E_y) (hEy_nn : ∀ y, 0 ≤ E_y y)
    (hEy_def : ∀ y ∈ U_sub,
      Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
      (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
      dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
      (1 + C_χy) * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y) ≤
        E_y y)
    {Φ_inv_safe : Vec4 → Vec4} (hΦ_inv_safe_meas : Measurable Φ_inv_safe)
    (hΦ_inv_safe_eq : ∀ y ∈ U_sub, Φ_inv_safe (Φ y) = y)
    {Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)}
    (hY_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      LipschitzWith (Real.toNNReal (2 * (1 + C_K))) (Y_ext V))
    (hY_drift : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u : ℝ, ∀ θ : ℝ × ℝ,
      dist (Y_ext V (u, θ)) θ ≤ δ_θ)
    (hY_colip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ₁ θ₂ : ℝ × ℝ,
        (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)))
    (hY_P_inv : ∀ {C_Ψ : ℝ≥0} {Ψ : ℝ × ℝ → ℝ}, LipschitzWith C_Ψ Ψ →
      ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        lineDeriv ℝ (fun x : ℝ × (ℝ × ℝ) => Ψ (Y_ext V x)) (u, θ)
          (1, (H.b_shift z 0, H.b_shift z 1)) = 0)
    (hY_shear : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        let z₀ := mkNullVec4 u_0 V (Y_ext V (u, θ))
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀) ≤
          1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z))
    {F₀ : ℝ → (ℝ × ℝ) → ℝ} {c₀ Λ : ℝ} {J : Set (ℝ × ℝ)}
    (hc₀_pos : 0 < c₀) (hc₀_le_Λ : c₀ ≤ Λ)
    (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    (hF₀_nn : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ V y)
    (hF₀_bdd : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, F₀ V y ≤ c₀ * H.M_V V)
    (hF₀_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y₁ y₂ : ℝ × ℝ,
      |F₀ V y₁ - F₀ V y₂| ≤ c₀ * H.M_V V * dist y₁ y₂)
    (hF₀_eq : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y ∈ Metric.closedBall θ_0 (3 * δ_θ),
      F₀ V y = screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkNullVec4 u_0 V y)))
    {δ_Y V : ℝ} (hδ_Y_pos : 0 < δ_Y) (hV : V ∈ Set.Ioo (-H.V_0) 0)
    {K_supp : Set (ℝ × (ℝ × ℝ))} (hK_comp : IsCompact K_supp)
    (hK_sub_O : K_supp ⊆ {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub})
    (hK_sub_B : K_supp ⊆ Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ
      Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ))
    (hWb_zero_out : ∀ x ∈ {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
      x ∉ K_supp →
      dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi (mkNullVec4 x.1 V x.2) = 0) :
    let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
    let φ_V : (ℝ × ℝ) → ℝ := angularCone2 J (Λ * H.M_V V) (F₀ V)
    let O_V : Set (ℝ × (ℝ × ℝ)) := {x | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub}
    let C_ibp : ℝ := (4 * (1 + C_K) * Λ) * (8 * Ω_hi ^ 2 * γ_hi * C_bdiv) * (36 * δ_u * δ_θ ^ 2)
    let C_err2 : ℝ := (2 * C_bdiv * C_Q0) * (96 * δ_u * δ_θ ^ 2)
    (∫⁻ x in O_V,
      ENNReal.ofReal
        ((Wb (mkNullVec4 x.1 V x.2) *
            (Real.sqrt (1 + mat2NormSq (H.γ_ch (mkNullVec4 x.1 V x.2))
              (dnShearC4 H (mkNullVec4 x.1 V x.2))) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv (mkNullVec4 x.1 V x.2)) *
              Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (mkNullVec4 x.1 V x.2)))) *
          screenWeightAp p (φ_V (Y_ext V x)))) ≤
      ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) +
      (∫⁻ x in O_V,
        ENNReal.ofReal
          (δ_Y ^ (-(p - 1)) * (C_bdiv * E_y (Φ_inv_safe (mkNullVec4 x.1 V x.2))) ^ p)) +
      ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
        (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ_V η)) ∂volume) := by
  intro Wb φ_V O_V C_ibp C_err2
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hc₀_pos hc₀_le_Λ
  have hMV_ge1 : 1 ≤ H.M_V V := H.hM_V_ge_one V hV
  have hMV_pos : 0 < H.M_V V := lt_of_lt_of_le zero_lt_one hMV_ge1
  let ι_V : (ℝ × (ℝ × ℝ)) → Vec4 := fun x => mkNullVec4 x.1 V x.2
  have hι_cont : Continuous ι_V :=
    continuous_mkNullVec4.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hOV_open : IsOpen O_V := hΦ_open.preimage hι_cont
  have hmap_OV : O_V.MapsTo ι_V (Φ '' U_sub) := fun _ hx => hx
  obtain ⟨hqN_nn, hWb_cont, hXi_cont, _, hq_cont, hN_cont⟩ :=
    continuousOn_dnFields_image4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hpos_time hχ_cd (u_0 := u_0) (θ_0 := θ_0) (bT_lo := bT_lo) (bT_hi := bT_hi)
      hδ_u_pos hδ_θ_pos
  obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  obtain ⟨hφV_nn, _, _, _, _, hφV_lip⟩ :=
    angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hMV_pos)
      (hF₀_nn V hV) (fun y _ => hF₀_bdd V hV y)
  let Ψ_V : (ℝ × ℝ) → ℝ := fun η => screenWeightAp p (φ_V η)
  have hΨ_lip : LipschitzWith ((1 : ℝ≥0) * Real.toNNReal (Λ * H.M_V V)) Ψ_V :=
    hAp_lip.comp hφV_lip
  let f_V : (ℝ × (ℝ × ℝ)) → ℝ := fun x => Ψ_V (Y_ext V x)
  let C_fV : ℝ≥0 := ((1 : ℝ≥0) * Real.toNNReal (Λ * H.M_V V)) *
    Real.toNNReal (2 * (1 + C_K))
  have hfV_lip : LipschitzWith C_fV f_V := hΨ_lip.comp (hY_lip V hV)
  have hCfV_le : (C_fV : ℝ) ≤ (4 * (1 + C_K) * Λ) * H.M_V V := by
    dsimp [C_fV]
    rw [max_eq_left (by positivity), max_eq_left (by positivity)]
    have h1 : 0 ≤ (1 + C_K) * Λ * H.M_V V := by positivity
    linarith only [h1]
  have hWU_cd : ∀ α : Fin 4, ∀ x ∈ O_V,
      ContDiffAt ℝ 1 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w α) (ι_V x) := by
    intro α x hx
    obtain ⟨y, hyU, hy_eq⟩ := hx
    have h := contDiffAt_dnBoxedWeightW4_mul_dnCurrentU4 H hU_open hΦ_open hΦ_targ hΦ_left
      hΦ_smooth hΦ_inv_smooth hpos_time hχ_cd
      (u_0 := u_0) (θ_0 := θ_0) (bT_lo := bT_lo) (bT_hi := bT_hi)
      hδ_u_pos hδ_θ_pos hyU α
    rwa [hy_eq] at h
  have hP_inv : ∀ x ∈ K_supp,
      let z := mkNullVec4 x.1 V x.2
      lineDeriv ℝ f_V x (1, (H.b_shift z 0, H.b_shift z 1)) = 0 := by
    intro x hxK
    have hxB := hK_sub_B hxK
    have hu3 : x.1 ∈ Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) :=
      ⟨by linarith only [hxB.1.1, hδ_u_pos], by linarith only [hxB.1.2, hδ_u_pos]⟩
    have hθ2 : x.2 ∈ Metric.closedBall θ_0 (2 * δ_θ) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hxB.2
    exact hY_P_inv hΨ_lip V hV x.1 hu3 x.2 hθ2
  obtain ⟨hDV_int, hDV_abs⟩ :=
    slice_rademacher_ibp_null_cancel3 H Φ Φ_inv Wb V hOV_open hK_comp hK_sub_O
      hfV_lip hWU_cd (hWb_cont.comp hι_cont.continuousOn hmap_OV)
      (fun A => (hXi_cont A).comp hι_cont.continuousOn hmap_OV)
      hWb_zero_out hP_inv
  let B_box : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (u_0 - 2 * δ_u) (u_0 + 2 * δ_u) ×ˢ Metric.closedBall θ_0 ((3 / 2 : ℝ) * δ_θ)
  let B_slice : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ×ˢ Metric.closedBall θ_0 (2 * δ_θ)
  have hB_box_vol : volume B_box = ENNReal.ofReal (36 * δ_u * δ_θ ^ 2) := by
    dsimp [B_box]
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) _ = _
    rw [Measure.prod_prod, Real.volume_Icc,
      volume_closedBall_plane θ_0 (by positivity : 0 ≤ (3 / 2 : ℝ) * δ_θ),
      ← ENNReal.ofReal_mul (by linarith only [hδ_u_pos])]
    ring_nf
  have hB_slice_vol : volume B_slice = ENNReal.ofReal (96 * δ_u * δ_θ ^ 2) := by
    dsimp [B_slice]
    change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) _ = _
    rw [Measure.prod_prod, Real.volume_Icc,
      volume_closedBall_plane θ_0 (by positivity : 0 ≤ 2 * δ_θ),
      ← ENNReal.ofReal_mul (by linarith only [hδ_u_pos])]
    ring_nf
  have hDV_le_ibp : (∫ x in O_V,
      (pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) (ι_V x) +
       pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) (ι_V x) +
       pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) (ι_V x)) * f_V x) ≤
      C_ibp * H.M_V V := by
    refine (le_abs_self _).trans (hDV_abs.trans ?_)
    let g_xi : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
      |Wb (ι_V x)| * (|dnCoeffXi4 H Φ Φ_inv (ι_V x) 0| + |dnCoeffXi4 H Φ Φ_inv (ι_V x) 1|)
    let c_xi : ℝ := 8 * Ω_hi ^ 2 * γ_hi * C_bdiv
    have hg_xi_le : ∀ x ∈ O_V, g_xi x ≤ B_box.indicator (fun _ => c_xi) x := by
      intro x hxO
      by_cases hxK : x ∈ K_supp
      · rw [Set.indicator_of_mem (hK_sub_B hxK)]
        obtain ⟨y, hyU, hy_eq⟩ := hxO
        have hy_eq' : Φ y = ι_V x := hy_eq
        obtain ⟨hWb_nn, hWb_hi, hWb_xi, _⟩ := hdiv_on_U y hyU
        dsimp only [g_xi]
        rw [← hy_eq']
        by_cases hne : Wb (Φ y) = 0
        · rw [hne, abs_zero, zero_mul]; dsimp [c_xi]; positivity
        · have hxi_b := hWb_xi hne
          rw [abs_of_nonneg hWb_nn]
          have h01 : |dnCoeffXi4 H Φ Φ_inv (Φ y) 0| + |dnCoeffXi4 H Φ Φ_inv (Φ y) 1| ≤
              2 * C_bdiv := by linarith [hxi_b 0, hxi_b 1]
          calc Wb (Φ y) * (|dnCoeffXi4 H Φ Φ_inv (Φ y) 0| + |dnCoeffXi4 H Φ Φ_inv (Φ y) 1|)
              ≤ (4 * Ω_hi ^ 2 * γ_hi) * (2 * C_bdiv) :=
                mul_le_mul hWb_hi h01 (by positivity) (by positivity)
            _ = c_xi := by dsimp [c_xi]; ring
      · have h0 : Wb (ι_V x) = 0 := hWb_zero_out x hxO hxK
        dsimp only [g_xi]; rw [h0, abs_zero, zero_mul]
        exact Set.indicator_apply_nonneg fun _ => by dsimp [c_xi]; positivity
    have hB_box_meas : MeasurableSet B_box :=
      isClosed_Icc.measurableSet.prod Metric.isClosed_closedBall.measurableSet
    have hdom_xi_all : Integrable (B_box.indicator fun _ => c_xi) volume :=
      (integrable_indicator_iff hB_box_meas).mpr
        (integrableOn_const (hs := by rw [hB_box_vol]; exact ENNReal.ofReal_ne_top))
    have hdom_xi_int : IntegrableOn (B_box.indicator fun _ => c_xi) O_V := hdom_xi_all.integrableOn
    have hg_xi_cont : ContinuousOn g_xi O_V :=
      ((hWb_cont.comp hι_cont.continuousOn hmap_OV).abs).mul
        (((hXi_cont 0).comp hι_cont.continuousOn hmap_OV).abs.add
          ((hXi_cont 1).comp hι_cont.continuousOn hmap_OV).abs)
    have hg_xi_int : IntegrableOn g_xi O_V :=
      hdom_xi_int.mono' (hg_xi_cont.aestronglyMeasurable hOV_open.measurableSet)
        ((ae_restrict_iff' hOV_open.measurableSet).mpr
          (Eventually.of_forall fun x hx => by
            rw [Real.norm_of_nonneg (by dsimp [g_xi]; positivity)]
            exact hg_xi_le x hx))
    have hint_le : (∫ x in O_V, g_xi x) ≤ c_xi * (36 * δ_u * δ_θ ^ 2) := by
      calc (∫ x in O_V, g_xi x)
          ≤ ∫ x in O_V, B_box.indicator (fun _ => c_xi) x :=
            setIntegral_mono_on hg_xi_int hdom_xi_int hOV_open.measurableSet hg_xi_le
        _ ≤ ∫ x : ℝ × (ℝ × ℝ), B_box.indicator (fun _ => c_xi) x :=
            setIntegral_le_integral hdom_xi_all
              (Eventually.of_forall fun x =>
                Set.indicator_apply_nonneg fun _ => by dsimp [c_xi]; positivity)
        _ = ∫ _ in B_box, c_xi := integral_indicator hB_box_meas
        _ = c_xi * (36 * δ_u * δ_θ ^ 2) := by
            rw [setIntegral_const, Measure.real, hB_box_vol,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    have hg_int_nn : 0 ≤ ∫ x in O_V, g_xi x :=
      setIntegral_nonneg hOV_open.measurableSet fun _ _ => by dsimp [g_xi]; positivity
    calc (C_fV : ℝ) * ∫ x in O_V, g_xi x
        ≤ ((4 * (1 + C_K) * Λ) * H.M_V V) * (c_xi * (36 * δ_u * δ_θ ^ 2)) :=
          mul_le_mul hCfV_le hint_le hg_int_nn (by positivity)
      _ = C_ibp * H.M_V V := by dsimp [C_ibp, c_xi]; ring
  let L_V : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
    (Wb (ι_V x) *
      (Real.sqrt (1 + mat2NormSq (H.γ_ch (ι_V x)) (dnShearC4 H (ι_V x))) - 1) /
      ((1 + dnBoostQ4 H Φ Φ_inv (ι_V x)) *
        Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (ι_V x)))) * f_V x
  let D_V : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
    (pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) (ι_V x) +
     pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) (ι_V x) +
     pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) (ι_V x)) * f_V x
  have hLV_nn : ∀ x ∈ O_V, 0 ≤ L_V x := by
    intro x hxO
    obtain ⟨y, hyU, hy_eq⟩ := hxO
    have hy_eq' : Φ y = ι_V x := hy_eq
    have hWb_nn := (hdiv_on_U y hyU).1
    obtain ⟨hq0, hN0⟩ := hqN_nn (ι_V x) ⟨y, hyU, hy_eq⟩
    have hsqrt1 : 1 ≤ Real.sqrt (1 + mat2NormSq (H.γ_ch (ι_V x)) (dnShearC4 H (ι_V x))) :=
      Real.one_le_sqrt.mpr (by linarith only [hN0])
    have hWb_x : 0 ≤ Wb (ι_V x) := by rwa [← hy_eq']
    exact mul_nonneg
      (div_nonneg (mul_nonneg hWb_x (sub_nonneg.mpr hsqrt1))
        (mul_nonneg (by linarith only [hq0]) (Real.sqrt_nonneg _)))
      (screenWeightAp_nonneg _ _)
  have hLV_cont : ContinuousOn L_V O_V := by
    have hden_ne : ∀ x ∈ O_V,
        (1 + dnBoostQ4 H Φ Φ_inv (ι_V x)) *
          Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (ι_V x)) ≠ 0 := by
      intro x hxO
      have hq0 := (hqN_nn (ι_V x) hxO).1
      have h1 : 0 < 1 + dnBoostQ4 H Φ Φ_inv (ι_V x) := by linarith only [hq0]
      exact (mul_pos h1 (Real.sqrt_pos.mpr h1)).ne'
    have hnum_c : ContinuousOn (fun x =>
        Wb (ι_V x) *
          (Real.sqrt (1 + mat2NormSq (H.γ_ch (ι_V x)) (dnShearC4 H (ι_V x))) - 1)) O_V :=
      (hWb_cont.comp hι_cont.continuousOn hmap_OV).mul
        ((Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (hN_cont.comp hι_cont.continuousOn hmap_OV))).sub
          continuousOn_const)
    have hden_c : ContinuousOn (fun x =>
        (1 + dnBoostQ4 H Φ Φ_inv (ι_V x)) *
          Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (ι_V x))) O_V :=
      (continuousOn_const.add (hq_cont.comp hι_cont.continuousOn hmap_OV)).mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (hq_cont.comp hι_cont.continuousOn hmap_OV)))
    exact (hnum_c.div hden_c hden_ne).mul hfV_lip.continuous.continuousOn
  have hLV_int : IntegrableOn L_V O_V := by
    obtain ⟨M_L, hM_L⟩ := hK_comp.exists_bound_of_continuousOn (hLV_cont.mono hK_sub_O)
    let B_L := max M_L 0
    have hdom_K : IntegrableOn (K_supp.indicator fun _ => B_L) O_V :=
      ((integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
        (integrableOn_const (hs := hK_comp.measure_lt_top.ne))).integrableOn
    refine hdom_K.mono' (hLV_cont.aestronglyMeasurable hOV_open.measurableSet)
      ((ae_restrict_iff' hOV_open.measurableSet).mpr (Eventually.of_forall fun x hxO => ?_))
    by_cases hxK : x ∈ K_supp
    · rw [Set.indicator_of_mem hxK]
      exact (hM_L x hxK).trans (le_max_left _ _)
    · have h0 : Wb (ι_V x) = 0 := hWb_zero_out x hxO hxK
      have hL0 : L_V x = 0 := by dsimp only [L_V]; rw [h0]; ring
      rw [hL0, norm_zero, Set.indicator_of_notMem hxK]
  let R1a_V : (ℝ × (ℝ × ℝ)) → ℝ := fun x =>
    δ_Y ^ (-(p - 1)) * (C_bdiv * E_y (Φ_inv_safe (ι_V x))) ^ p
  let R1b_V : (ℝ × (ℝ × ℝ)) → ℝ :=
    B_slice.indicator fun x => δ_Y * (f_V x) ^ (p / (p - 1))
  let R2_dom : (ℝ × (ℝ × ℝ)) → ℝ :=
    B_slice.indicator fun _ => (2 * C_bdiv * C_Q0) * H.M_V V
  have hR1a_nn : ∀ x, 0 ≤ R1a_V x := fun _ =>
    mul_nonneg (Real.rpow_nonneg hδ_Y_pos.le _)
      (Real.rpow_nonneg (mul_nonneg hC_bdiv_pos.le (hEy_nn _)) p)
  have hR1b_nn : ∀ x, 0 ≤ R1b_V x := fun _ =>
    Set.indicator_apply_nonneg fun _ =>
      mul_nonneg hδ_Y_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _)
  have hR2_nn : ∀ x, 0 ≤ R2_dom x := fun _ =>
    Set.indicator_apply_nonneg fun _ => by positivity
  have hpt_slice : ∀ x ∈ O_V,
      max (L_V x - D_V x) 0 ≤ R1a_V x + R1b_V x + R2_dom x := by
    intro x hxO
    have hfV_nn : 0 ≤ f_V x := screenWeightAp_nonneg _ _
    refine max_le ?_ (add_nonneg (add_nonneg (hR1a_nn x) (hR1b_nn x)) (hR2_nn x))
    obtain ⟨y, hyU, hy_eq⟩ := hxO
    have hy_inv : Φ_inv_safe (ι_V x) = y := by
      have h1 := hΦ_inv_safe_eq y hyU
      rwa [hy_eq] at h1
    have hdiv_pt := (hdiv_on_U y hyU).2.2.2
    have hmult := mul_le_mul_of_nonneg_right hdiv_pt hfV_nn
    have hLD_le : L_V x - D_V x ≤
        C_bdiv *
          (if (Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
              (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
              dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) then
            (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
              (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y) +
            H.M_V (Φ y 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y)))
          else 0) * f_V x := by
      have hy_eq' : Φ y = ι_V x := hy_eq
      dsimp only [L_V, D_V]
      rw [← hy_eq']
      linarith only [hmult]
    by_cases hwin : Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
        dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
    · simp only [hwin, and_self, ↓reduceIte] at hLD_le
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 V x.2
      have hz_eq : Φ y = mkNullVec4 x.1 V x.2 := hy_eq
      have hx_Bs : x ∈ B_slice := by
        have h0 := hwin.1; have h23 := hwin.2.1
        rw [hz_eq, m0] at h0
        rw [hz_eq, m2, m3, Prod.mk.eta] at h23
        exact ⟨h0, h23⟩
      have hΦ1 : Φ y 1 = V := by rw [hz_eq, m1]
      have hEy_ge : (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
          (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y) ≤
          E_y y :=
        (mul_le_mul_of_nonneg_right (by linarith [hχ_deriv_U y hyU])
          (add_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
            (chartMetricDerivSumPub4_nonneg g_chart y))).trans
          (hEy_def y hyU hwin.1 hwin.2.1 hwin.2.2)
      have hyoung := young_ineq_conjugate_p hp1 hδ_Y_pos
        (mul_nonneg hC_bdiv_pos.le (hEy_nn y)) hfV_nn
      have hR1_piece : C_bdiv *
          ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
            (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y)) *
          f_V x ≤ R1a_V x + R1b_V x := by
        have hm1 : C_bdiv *
            ((1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
              (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y)) *
            f_V x ≤ (C_bdiv * E_y y) * f_V x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEy_ge hC_bdiv_pos.le) hfV_nn
        refine hm1.trans (hyoung.trans ?_)
        dsimp only [R1a_V, R1b_V]
        rw [hy_inv, Set.indicator_of_mem hx_Bs]
      have hR2_piece : C_bdiv *
          (H.M_V (Φ y 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y)))) *
          f_V x ≤ R2_dom x := by
        dsimp only [R2_dom]
        rw [Set.indicator_of_mem hx_Bs, hΦ1]
        obtain ⟨hN_nn_y, hsh_Q0⟩ := hQ0_on_win (Φ y) ⟨y, hyU, rfl⟩ hwin.1 hwin.2.1
        have hη_3 : Y_ext V x ∈ Metric.closedBall θ_0 (3 * δ_θ) := by
          rw [Metric.mem_closedBall]
          calc dist (Y_ext V x) θ_0
              ≤ dist (Y_ext V (x.1, x.2)) x.2 + dist x.2 θ_0 := dist_triangle _ _ _
            _ ≤ δ_θ + 2 * δ_θ := add_le_add (hY_drift V hV x.1 x.2)
                (Metric.mem_closedBall.mp hx_Bs.2)
            _ = 3 * δ_θ := by ring
        have hfV_le_F0 : f_V x ≤ F₀ V (Y_ext V x) :=
          (screenWeightAp_le_self hp2 (hφV_nn (Y_ext V x))).trans
            (angularCone2_le_self_of_global_lip hJ_ne hc₀_le_Λ hMV_pos.le
              (hF₀_nn V hV) (hF₀_lip V hV) (Y_ext V x))
        have hF0_le_Q0 : F₀ V (Y_ext V x) ≤
            2 * C_Q0 * Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) := by
          rw [hF₀_eq V hV (Y_ext V x) hη_3]
          have hsh_u := hY_shear V hV x.1 hx_Bs.1 x.2 hx_Bs.2
          have hmk_eq : mkNullVec4 x.1 V x.2 = Φ y := hy_eq.symm
          dsimp only at hsh_u
          rw [hmk_eq] at hsh_u
          have hs_nn : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (Φ y)) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith only [hsh_u, hs_nn, hsh_Q0]
        have hsqrt_pos : 0 < Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) :=
          Real.sqrt_pos.mpr (by linarith only [hN_nn_y])
        calc C_bdiv *
              (H.M_V V / Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y)))) * f_V x
            ≤ C_bdiv *
              (H.M_V V / Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y)))) *
              (2 * C_Q0 * Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y)))) :=
              mul_le_mul_of_nonneg_left (hfV_le_F0.trans hF0_le_Q0)
                (mul_nonneg hC_bdiv_pos.le (div_nonneg hMV_pos.le hsqrt_pos.le))
          _ = (2 * C_bdiv * C_Q0) * H.M_V V := by
              field_simp [hsqrt_pos.ne']
      linarith only [hLD_le, hR1_piece, hR2_piece]
    · simp only [hwin, ↓reduceIte, mul_zero, zero_mul] at hLD_le
      linarith only [hLD_le, hR1a_nn x, hR1b_nn x, hR2_nn x]
  have hsub_int : IntegrableOn (fun x => L_V x - D_V x) O_V := hLV_int.sub hDV_int
  have hmax_int : IntegrableOn (fun x => max (L_V x - D_V x) 0) O_V :=
    hsub_int.sup integrableOn_zero
  have hLV_real_le : (∫ x in O_V, L_V x) ≤
      C_ibp * H.M_V V + ∫ x in O_V, max (L_V x - D_V x) 0 := by
    have hdecomp : (∫ x in O_V, L_V x) =
        (∫ x in O_V, (L_V x - D_V x)) + (∫ x in O_V, D_V x) := by
      rw [← integral_add hsub_int hDV_int]
      exact setIntegral_congr_fun hOV_open.measurableSet fun x _ => by ring
    have hle_max : (∫ x in O_V, (L_V x - D_V x)) ≤ ∫ x in O_V, max (L_V x - D_V x) 0 :=
      setIntegral_mono hsub_int hmax_int fun x => le_max_left _ _
    linarith only [hdecomp, hle_max, hDV_le_ibp]
  have hLV_lint_eq : (∫⁻ x in O_V, ENNReal.ofReal (L_V x)) =
      ENNReal.ofReal (∫ x in O_V, L_V x) :=
    (ofReal_integral_eq_lintegral_ofReal hLV_int
      ((ae_restrict_iff' hOV_open.measurableSet).mpr (Eventually.of_forall hLV_nn))).symm
  have hmax_lint_eq : ENNReal.ofReal (∫ x in O_V, max (L_V x - D_V x) 0) =
      ∫⁻ x in O_V, ENNReal.ofReal (max (L_V x - D_V x) 0) :=
    ofReal_integral_eq_lintegral_ofReal hmax_int
      (Eventually.of_forall fun x => le_max_right _ _)
  have hB_slice_meas : MeasurableSet B_slice :=
    isClosed_Icc.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hR1a_m : Measurable (fun x => ENNReal.ofReal (R1a_V x)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul
        ((measurable_const.mul (hEy_meas.comp (hΦ_inv_safe_meas.comp hι_cont.measurable))).pow_const p))
  have hR1b_m : Measurable (fun x => ENNReal.ofReal (R1b_V x)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (hfV_lip.continuous.measurable.pow_const _)).indicator hB_slice_meas)
  have hR1b_le : (∫⁻ x in O_V, ENNReal.ofReal (R1b_V x)) ≤
      ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
        (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ_V η)) ∂volume) := by
    have hpush := slice_pushforward_Y_ext_measure_le_volume2 (θ_0 := θ_0)
      hδ_u_pos hδ_θ_pos (hY_lip V hV).continuous.measurable (hY_colip V hV)
    let g_conj : (ℝ × ℝ) → ℝ≥0∞ := fun η =>
      ENNReal.ofReal ((screenWeightAp p (φ_V η)) ^ (p / (p - 1)))
    have hg_conj_m : Measurable g_conj :=
      ENNReal.measurable_ofReal.comp ((hΨ_lip.continuous.measurable).pow_const _)
    calc (∫⁻ x in O_V, ENNReal.ofReal (R1b_V x))
        ≤ ∫⁻ x : ℝ × (ℝ × ℝ), ENNReal.ofReal (R1b_V x) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x in B_slice, ENNReal.ofReal (δ_Y * (f_V x) ^ (p / (p - 1))) := by
          rw [← lintegral_indicator hB_slice_meas]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ B_slice <;> simp [R1b_V, hx]
      _ = ∫⁻ x in B_slice, ENNReal.ofReal δ_Y * g_conj (Y_ext V x) := by
          refine setLIntegral_congr_fun hB_slice_meas fun x _ => ?_
          dsimp only [g_conj, f_V, Ψ_V]; rw [ENNReal.ofReal_mul hδ_Y_pos.le]
      _ = ENNReal.ofReal δ_Y * ∫⁻ x in B_slice, g_conj (Y_ext V x) :=
          (lintegral_const_mul _ (hg_conj_m.comp (hY_lip V hV).continuous.measurable))
      _ = ENNReal.ofReal δ_Y *
            ∫⁻ η, g_conj η ∂(((volume : Measure (ℝ × (ℝ × ℝ))).restrict B_slice).map (Y_ext V)) := by
          rw [lintegral_map hg_conj_m (hY_lip V hV).continuous.measurable]
      _ ≤ ENNReal.ofReal δ_Y *
            ∫⁻ η, g_conj η ∂(ENNReal.ofReal (9600 * δ_u) • (volume : Measure (ℝ × ℝ))) :=
          mul_le_mul_right (lintegral_mono' hpush le_rfl) _
      _ = ENNReal.ofReal (δ_Y * (9600 * δ_u)) * ∫⁻ η : ℝ × ℝ, g_conj η ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hδ_Y_pos.le]
      _ ≤ ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
            ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ_V η)) ∂volume :=
          mul_le_mul_right
            (lintegral_mono fun η =>
              ENNReal.ofReal_le_ofReal (screenWeightAp_rpow_conj_le_Gp hp1 hp2 (hφV_nn η)))
            _
  have hR2_le : (∫⁻ x in O_V, ENNReal.ofReal (R2_dom x)) ≤
      ENNReal.ofReal (C_err2 * H.M_V V) := by
    calc (∫⁻ x in O_V, ENNReal.ofReal (R2_dom x))
        ≤ ∫⁻ x : ℝ × (ℝ × ℝ), ENNReal.ofReal (R2_dom x) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ _ in B_slice, ENNReal.ofReal ((2 * C_bdiv * C_Q0) * H.M_V V) := by
          rw [← lintegral_indicator hB_slice_meas]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ B_slice <;> simp [R2_dom, hx]
      _ = ENNReal.ofReal (C_err2 * H.M_V V) := by
          rw [setLIntegral_const, hB_slice_vol, ← ENNReal.ofReal_mul (by positivity)]
          dsimp [C_err2]; ring_nf
  have hmax_le_sum : (∫⁻ x in O_V, ENNReal.ofReal (max (L_V x - D_V x) 0)) ≤
      (∫⁻ x in O_V, ENNReal.ofReal (R1a_V x)) +
      (∫⁻ x in O_V, ENNReal.ofReal (R1b_V x)) +
      (∫⁻ x in O_V, ENNReal.ofReal (R2_dom x)) := by
    calc (∫⁻ x in O_V, ENNReal.ofReal (max (L_V x - D_V x) 0))
        ≤ ∫⁻ x in O_V, (ENNReal.ofReal (R1a_V x) + ENNReal.ofReal (R1b_V x) +
            ENNReal.ofReal (R2_dom x)) := by
          refine setLIntegral_mono' hOV_open.measurableSet fun x hx => ?_
          have hpt := ENNReal.ofReal_le_ofReal (hpt_slice x hx)
          rwa [ENNReal.ofReal_add (add_nonneg (hR1a_nn x) (hR1b_nn x)) (hR2_nn x),
            ENNReal.ofReal_add (hR1a_nn x) (hR1b_nn x)] at hpt
      _ = (∫⁻ x in O_V, ENNReal.ofReal (R1a_V x)) +
            (∫⁻ x in O_V, ENNReal.ofReal (R1b_V x)) +
            (∫⁻ x in O_V, ENNReal.ofReal (R2_dom x)) := by
          have h12_m : Measurable (fun x => ENNReal.ofReal (R1a_V x) + ENNReal.ofReal (R1b_V x)) :=
            hR1a_m.add hR1b_m
          rw [lintegral_add_left h12_m, lintegral_add_left hR1a_m]
  calc (∫⁻ x in O_V, ENNReal.ofReal (L_V x))
      = ENNReal.ofReal (∫ x in O_V, L_V x) := hLV_lint_eq
    _ ≤ ENNReal.ofReal (C_ibp * H.M_V V + ∫ x in O_V, max (L_V x - D_V x) 0) :=
        ENNReal.ofReal_le_ofReal hLV_real_le
    _ = ENNReal.ofReal (C_ibp * H.M_V V) +
          ∫⁻ x in O_V, ENNReal.ofReal (max (L_V x - D_V x) 0) := by
        rw [ENNReal.ofReal_add (by dsimp [C_ibp]; positivity)
          (setIntegral_nonneg hOV_open.measurableSet fun _ _ => le_max_right _ _),
          hmax_lint_eq]
    _ ≤ ENNReal.ofReal (C_ibp * H.M_V V) +
          ((∫⁻ x in O_V, ENNReal.ofReal (R1a_V x)) +
            ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
              (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ_V η)) ∂volume) +
            ENNReal.ofReal (C_err2 * H.M_V V)) :=
        add_le_add le_rfl
          (hmax_le_sum.trans (add_le_add (add_le_add le_rfl hR1b_le) hR2_le))
    _ = ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) +
          (∫⁻ x in O_V, ENNReal.ofReal (R1a_V x)) +
          ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
            (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ_V η)) ∂volume) := by
        have hMV_pos_loc : 0 ≤ H.M_V V := (lt_of_lt_of_le zero_lt_one hMV_ge1).le
        have h1_nn : 0 ≤ C_ibp * H.M_V V := mul_nonneg (by dsimp [C_ibp]; positivity) hMV_pos_loc
        have h2_nn : 0 ≤ C_err2 * H.M_V V := mul_nonneg (by dsimp [C_err2]; positivity) hMV_pos_loc
        have hrearr : ∀ (a b c d : ℝ≥0∞), a + (b + c + d) = (a + d) + b + c := by
          intro a b c d; ring
        rw [hrearr, ← ENNReal.ofReal_add h1_nn h2_nn]
        have hadd_eq : C_ibp * H.M_V V + C_err2 * H.M_V V = (C_ibp + C_err2) * H.M_V V := by ring
        rw [hadd_eq]

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **4D Slab Slice-IBP & Jacobian Upper Bound (`slab_slice_to_collar_jacobian_balance4`):**
Combines `slab_tonelli_splitSliceVEquiv4`, `slice_compact_support_in_OV4`, and
`slice_ibp_young_balance4` across `V ∈ (-V_top, -ε)` and pulls back the `L^p` collar error via
`transition_fderiv_det_upper_bound4`. -/
lemma slab_slice_to_collar_jacobian_balance4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext} {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2)
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀) (hr_small : r_sub ≤ τ_sub / 16)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_θ Ω_lo Ω_hi γ_lo γ_hi C_K bT_lo bT_hi : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hu4_sub : Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) ⊆ H.I_u)
    (hθ4_sub : Metric.closedBall θ_0 (4 * δ_θ) ⊆ H.W_ang)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi) (hC_K_nn : 0 ≤ C_K)
    (hbT_lo_pos : 0 < bT_lo) (hbT_lh : bT_lo ≤ bT_hi)
    (hstrip_full : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)) ∧
        (|H.b_shift z 0| + |H.b_shift z 1| ≤ C_K) ∧
        (|pderiv4 0 H.Ω_ch z| + |pderiv4 2 H.Ω_ch z| + |pderiv4 3 H.Ω_ch z| ≤ C_K) ∧
        (screenMatAbsSum2 (pderivScreenMat4 0 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 3 H.γ_ch z) ≤ C_K) ∧
        ((∑ a : Fin 2, (|pderiv4 1 (fun w => H.b_shift w a) z| +
            |pderiv4 2 (fun w => H.b_shift w a) z| +
            |pderiv4 3 (fun w => H.b_shift w a) z|)) ≤ C_K) ∧
        (|pderiv4 1 H.Ω_ch z| +
          screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) +
          screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) +
          screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
            C_K * H.M_V (z 1)) ∧
        (screenMatAbsSum2
          (pderivScreenMat4 0 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 0 • pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z +
            H.b_shift z 1 • pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) ≤
          C_K * (1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z))))
    {Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)}
    (hY_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ))
    (hY_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      LipschitzWith (Real.toNNReal (2 * (1 + C_K))) (Y_ext V))
    (hY_drift : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u : ℝ, ∀ θ : ℝ × ℝ,
      dist (Y_ext V (u, θ)) θ ≤ δ_θ)
    (hY_colip : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ₁ θ₂ : ℝ × ℝ,
        (1 / 2 : ℝ) * dist θ₁ θ₂ ≤ dist (Y_ext V (u, θ₁)) (Y_ext V (u, θ₂)))
    (hY_P_inv : ∀ {C_Ψ : ℝ≥0} {Ψ : ℝ × ℝ → ℝ}, LipschitzWith C_Ψ Ψ →
      ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Ioo (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        lineDeriv ℝ (fun x : ℝ × (ℝ × ℝ) => Ψ (Y_ext V x)) (u, θ)
          (1, (H.b_shift z 0, H.b_shift z 1)) = 0)
    (hY_shear : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        let z₀ := mkNullVec4 u_0 V (Y_ext V (u, θ))
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀) ≤
          1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z))
    {F₀ : ℝ → (ℝ × ℝ) → ℝ} {c₀ Λ : ℝ} {J : Set (ℝ × ℝ)}
    (hc₀_pos : 0 < c₀) (hc₀_le_Λ : c₀ ≤ Λ)
    (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    (hF₀_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F₀ q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ))
    (hF₀_nn : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ V y)
    (hF₀_bdd : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, F₀ V y ≤ c₀ * H.M_V V)
    (hF₀_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y₁ y₂ : ℝ × ℝ,
      |F₀ V y₁ - F₀ V y₂| ≤ c₀ * H.M_V V * dist y₁ y₂)
    (hF₀_eq : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y ∈ Metric.closedBall θ_0 (3 * δ_θ),
      F₀ V y = screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkNullVec4 u_0 V y))) :
    let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
    let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
    let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
    let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
    let χ_y := yCollarCutoff4 τ_sub r_sub
    ∃ C_bdiv : ℝ, 0 < C_bdiv ∧
      (∀ y ∈ U_sub,
        let z := Φ y
        let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
        (Wb z ≠ 0 →
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_bdiv * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))) ∧
        (χ_y y = 1 →
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ →
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
          2 * Ω_lo ^ 2 * γ_lo ≤ Wb z ∧
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          dnBoostQ4 H Φ Φ_inv z ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y)) ∧
      (∀ δ_Y : ℝ, 0 < δ_Y →
        ∃ B_slab : ℝ, 0 ≤ B_slab ∧
          ∀ {V_top ε : ℝ}, 0 < ε → ε < V_top → V_top < H.V_0 →
            let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
            let φ : ℝ → (ℝ × ℝ) → ℝ := fun V y => angularCone2 J (Λ * H.M_V V) (F₀ V) y
            let U_slab : Set Vec4 := {y ∈ U_sub | Φ y 1 ∈ Set.Ioo (-V_top) (-ε)}
            (∫⁻ y in U_slab,
              ENNReal.ofReal |(fderiv ℝ Φ y).det| *
                ENNReal.ofReal
                  ((Wb (Φ y) *
                      (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
                      ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
                        Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
                    screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3)))))) ≤
            ENNReal.ofReal B_slab +
            ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
              (∫⁻ V in Set.Ioo (-V_top) (-ε),
                ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume)) := by
  intro cp Φ Φ_inv U_sub χ_y
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hc₀_pos hc₀_le_Λ
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith only [h2, hτ_le], h3⟩
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ :=
    (hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))).trans fc.hK_ball
  obtain ⟨hΦ_open, hΦ_targ, hΦ_inj, hΦ_left, _, hΦ_smooth, hΦ_inv_smooth,
      hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H h_w1p.toC0 fc hU_open hU_sub_col hU_in_H
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
  have hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ) :=
    fun a b q hq => fc.hM_near q (hU_ball hq) a b
  obtain ⟨hχ_cd, hχ_Icc, _, _, ⟨C_χy, hC_χy_nn, hχ_deriv⟩⟩ :=
    yCollarCutoff4_properties hτ_pos hr_pos
  have hχ_deriv_U : ∀ y ∈ U_sub, ∑ μ : Fin 4, |pderiv4 μ χ_y y| ≤ C_χy := by
    intro y hyU
    have hy'_norm : ‖spatialProj4 y‖ ≤ r_sub := by simpa [dist_zero_right] using hyU.1.le
    have hlip := fc.hf_lip.dist_le_mul (spatialProj4 y) 0
    rw [fc.hf_zero, Real.dist_eq, sub_zero, dist_zero_right, NNReal.coe_two] at hlip
    have hf_le : fc.f (spatialProj4 y) ≤ τ_sub / 8 := by
      linarith [(abs_le.mp hlip).2, hy'_norm, hr_small, hr_pos]
    exact hχ_deriv y (by linarith only [hyU.2.2, hf_le, hτ_pos])
  obtain ⟨C_bdiv, hC_bdiv_pos, hdiv2⟩ := dnCurrentU4_boxed_div_lower_bound_2theta4 H hU_open
    hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth hM_near hpull_metric hpos_time
    hδ_u_pos hδ_θ_pos hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn hbT_lo_pos hbT_lh hstrip_full
  obtain ⟨C_Q0, hC_Q0_pos, hQ0_strip⟩ := dnEndoQ04_bounds_and_dirDeriv4 H
    hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
  refine ⟨C_bdiv, hC_bdiv_pos, ?_, ?_⟩
  · intro y hyU
    obtain ⟨_, _, hsupp, hlo, hwin, _⟩ :=
      hdiv2 χ_y y hχ_cd hyU (hχ_Icc y).1 (hχ_Icc y).2
    refine ⟨fun hne => (hsupp hne).2.2.2.2.1, fun hχ1 h0 h23 hbT => ?_⟩
    have hw2 : Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
        (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
        dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) :=
      ⟨⟨by linarith only [h0.1, hδ_u_pos], by linarith only [h0.2, hδ_u_pos]⟩,
       Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) h23,
       ⟨by linarith only [hbT.1, hbT_lo_pos], by linarith only [hbT.2, hbT_lo_pos, hbT_lh]⟩⟩
    exact ⟨hlo hχ1 h0 h23 hbT, (hwin hw2).1, (hwin hw2).2⟩
  · intro δ_Y hδ_Y_pos
    have hq_for_Ey : ∀ y ∈ U_sub,
        Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
        dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
        0 ≤ dnBoostQ4 H Φ Φ_inv (Φ y) ∧
        dnBoostQ4 H Φ Φ_inv (Φ y) ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y := fun y hyU h0 h23 hbT =>
      (hdiv2 χ_y y hχ_cd hyU (hχ_Icc y).1 (hχ_Icc y).2).2.2.2.2.1 ⟨h0, h23, hbT⟩
    obtain ⟨hEy_meas, hEy_nn, hEy_int⟩ :=
      integrable_collar_error_Lp4 H hp1 hp2 h_w1p fc hr_pos hr_le hτ_pos hτ_le hU_in_H
        (bT_lo := bT_lo) (bT_hi := bT_hi) hδ_u_pos hδ_θ_pos hC_bdiv_pos hC_χy_nn hq_for_Ey
    let E_y : Vec4 → ℝ := fun y =>
      if y ∈ U_sub ∧
          Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) then
        (1 + C_χy) * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y)
      else 0
    have hEy_def : ∀ y ∈ U_sub,
        Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
        dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) →
        (1 + C_χy) * (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv (Φ y)) + chartMetricDerivSumPub4 g_chart y) ≤
          E_y y := by
      intro y hyU h0 h23 hbT
      have hc : y ∈ U_sub ∧ Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) := ⟨hyU, h0, h23, hbT⟩
      dsimp only [E_y]; simp only [hc, and_self, ↓reduceIte]; exact le_rfl
    let Φ_inv_safe : Vec4 → Vec4 := fun z => if z ∈ Φ '' U_sub then Φ_inv z else 0
    have hΦ_inv_safe_meas : Measurable Φ_inv_safe :=
      measurable_pw_of_continuousOn_open 0 hΦ_open hΦ_inv_smooth.continuousOn
    have hΦ_inv_safe_eq : ∀ y ∈ U_sub, Φ_inv_safe (Φ y) = y := by
      intro y hyU
      have hin : Φ y ∈ Φ '' U_sub := ⟨y, hyU, rfl⟩
      dsimp only [Φ_inv_safe]; simp only [hin, ↓reduceIte]; exact hΦ_left y hyU
    obtain ⟨hqN_nn, hWb_cont, _, _, hq_cont, hN_cont⟩ :=
      continuousOn_dnFields_image4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
        hpos_time hχ_cd (u_0 := u_0) (θ_0 := θ_0) (bT_lo := bT_lo) (bT_hi := bT_hi)
        hδ_u_pos hδ_θ_pos
    obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
    let C_ibp : ℝ := (4 * (1 + C_K) * Λ) * (8 * Ω_hi ^ 2 * γ_hi * C_bdiv) * (36 * δ_u * δ_θ ^ 2)
    let C_err2 : ℝ := (2 * C_bdiv * C_Q0) * (96 * δ_u * δ_θ ^ 2)
    let I_MV : ℝ := ∫ V in Set.Ioo (-H.V_0) 0, H.M_V V
    let I_Ey : ℝ := ∫ y in U_sub, (E_y y) ^ p
    have hIMV_nn : 0 ≤ I_MV :=
      setIntegral_nonneg measurableSet_Ioo fun V hV => by linarith [H.hM_V_ge_one V hV]
    have hIEy_nn : 0 ≤ I_Ey :=
      setIntegral_nonneg hU_open.measurableSet fun y _ => Real.rpow_nonneg (hEy_nn y) p
    let B_slab : ℝ :=
      (C_ibp + C_err2) * I_MV +
        (Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ey
    refine ⟨B_slab, add_nonneg (mul_nonneg (by dsimp [C_ibp, C_err2]; positivity) hIMV_nn)
      (mul_nonneg (by positivity) hIEy_nn), ?_⟩
    intro V_top ε hε_pos hε_lt hV_top_lt Wb φ U_slab
    have hIoo_sub : Set.Ioo (-V_top) (-ε) ⊆ Set.Ioo (-H.V_0) 0 := fun V hV =>
      ⟨lt_trans (neg_lt_neg hV_top_lt) hV.1, lt_trans hV.2 (neg_lt_zero.mpr hε_pos)⟩
    have hU_slab_open : IsOpen U_slab :=
      hΦ_smooth.continuousOn.isOpen_inter_preimage hU_open
        (isOpen_Ioo.preimage (coordCLM4 1).continuous)
    have hU_slab_sub : U_slab ⊆ U_sub := fun _ h => h.1
    have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2)
        (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) :=
      continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos H.hM_V_cont
        (fun V hV => lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV))
        (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
    have hAp_Y_cont : ContinuousOn
        (fun q : ℝ × (ℝ × (ℝ × ℝ)) => screenWeightAp p (φ q.1 (Y_ext q.1 q.2)))
        (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) :=
      hAp_lip.continuous.comp_continuousOn
        (hφ_joint_cont.comp (continuousOn_fst.prodMk hY_joint_cont) fun q hq => ⟨hq.1, trivial⟩)
    let S_slab : Set Vec4 := {z ∈ Φ '' U_sub | z 1 ∈ Set.Ioo (-V_top) (-ε)}
    have hΦ_img_slab : Φ '' U_slab = S_slab := by
      ext z; constructor
      · rintro ⟨y, ⟨hyU, hy1⟩, rfl⟩; exact ⟨⟨y, hyU, rfl⟩, hy1⟩
      · rintro ⟨⟨y, hyU, rfl⟩, hy1⟩; exact ⟨y, ⟨hyU, hy1⟩, rfl⟩
    have hS_slab_open : IsOpen S_slab :=
      hΦ_open.inter (isOpen_Ioo.preimage (coordCLM4 1).continuous)
    let coerc_z : Vec4 → ℝ := fun z =>
      (Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
        ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z))) *
      screenWeightAp p (φ (z 1) (Y_ext (z 1) (z 0, (z 2, z 3))))
    have hcoerc_cont : ContinuousOn coerc_z S_slab := by
      have hsub_Φ : S_slab ⊆ Φ '' U_sub := fun _ h => h.1
      have hden_ne : ∀ z ∈ S_slab,
          (1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z) ≠ 0 := by
        intro z hz
        have h1 : 0 < 1 + dnBoostQ4 H Φ Φ_inv z := by linarith only [(hqN_nn z (hsub_Φ hz)).1]
        exact (mul_pos h1 (Real.sqrt_pos.mpr h1)).ne'
      have hnum_c : ContinuousOn (fun z =>
          Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1)) S_slab :=
        (hWb_cont.mono hsub_Φ).mul
          ((Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.add (hN_cont.mono hsub_Φ))).sub continuousOn_const)
      have hden_c : ContinuousOn (fun z =>
          (1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) S_slab :=
        (continuousOn_const.add (hq_cont.mono hsub_Φ)).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (hq_cont.mono hsub_Φ)))
      exact (hnum_c.div hden_c hden_ne).mul
        (hAp_Y_cont.comp continuous_splitSliceVEquiv4.continuousOn
          fun _ hz => ⟨hIoo_sub hz.2, trivial⟩)
    have hΦ_fd_slab : ∀ q ∈ U_slab, HasFDerivWithinAt Φ (fderiv ℝ Φ q) U_slab q := fun q hq =>
      (((hΦ_smooth.of_le hle1).contDiffAt
        (hU_open.mem_nhds (hU_slab_sub hq))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hjac_lhs :
        (∫⁻ y in U_slab,
          ENNReal.ofReal |(fderiv ℝ Φ y).det| * ENNReal.ofReal (coerc_z (Φ y))) =
        ∫⁻ V in Set.Ioo (-V_top) (-ε),
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
            ENNReal.ofReal (coerc_z (mkNullVec4 x.1 V x.2)) := by
      rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_slab_open.measurableSet
        hΦ_fd_slab (hΦ_inj.mono hU_slab_sub) (fun z => ENNReal.ofReal (coerc_z z)),
        hΦ_img_slab]
      have hcoerc_m : Measurable (fun z => ENNReal.ofReal (S_slab.indicator coerc_z z)) :=
        ENNReal.measurable_ofReal.comp
          (measurable_indicator_of_continuousOn_open hS_slab_open hcoerc_cont)
      have heq1 : (∫⁻ z in S_slab, ENNReal.ofReal (coerc_z z)) =
          ∫⁻ z in S_slab, ENNReal.ofReal (S_slab.indicator coerc_z z) :=
        setLIntegral_congr_fun hS_slab_open.measurableSet fun z hz => by
          rw [Set.indicator_of_mem hz]
      rw [heq1, slab_tonelli_splitSliceVEquiv4 hΦ_open V_top ε hcoerc_m]
      refine setLIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
      have hOV_open : IsOpen {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub} :=
        hΦ_open.preimage (continuous_mkNullVec4.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
      refine setLIntegral_congr_fun hOV_open.measurableSet fun x hx => ?_
      obtain ⟨_, m1, _, _⟩ := mkNullVec4_apply x.1 V x.2
      have hz_S : mkNullVec4 x.1 V x.2 ∈ S_slab := ⟨hx, by rwa [m1]⟩
      rw [Set.indicator_of_mem hz_S]
    let R1a_z : Vec4 → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (δ_Y ^ (-(p - 1)) * (C_bdiv * E_y (Φ_inv_safe z)) ^ p)
    have hR1a_z_meas : Measurable R1a_z :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.mul (hEy_meas.comp hΦ_inv_safe_meas)).pow_const p))
    have hQ0_on_win : ∀ z ∈ Φ '' U_sub,
        z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) →
        (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) →
          0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) ∧
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_Q0 * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) := by
      intro z hz h0 h23
      have hz_t : z ∈ H.c_ch.target := hΦ_targ hz
      have hht := hz_t; rw [H.htarget_eq] at hht
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := hstrip_full z
        ⟨by linarith only [h0.1, hδ_u_pos], by linarith only [h0.2, hδ_u_pos]⟩
        hht.2.1
        (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) h23)
      obtain ⟨_, hN0, hsh, _, _, _⟩ := hQ0_strip z hz_t h1 h2 h3 h4 h5 h6 h8 h9
      exact ⟨hN0, hsh⟩
    have hdiv_on_U : ∀ y ∈ U_sub,
        let z := Φ y
        let inWin2 : Prop :=
          z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
          (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)
        0 ≤ Wb z ∧ Wb z ≤ 4 * Ω_hi ^ 2 * γ_hi ∧
        (Wb z ≠ 0 → ∀ A : Fin 2, |dnCoeffXi4 H Φ Φ_inv z A| ≤ C_bdiv) ∧
        (Wb z *
            (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) -
          C_bdiv *
            (if inWin2 then
              (1 + ∑ μ : Fin 4, |pderiv4 μ χ_y y|) *
                (1 + Real.sqrt (dnBoostQ4 H Φ Φ_inv z) + chartMetricDerivSumPub4 g_chart y) +
              H.M_V (z 1) / Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))
            else 0) ≤
        pderiv4 0 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 0) z +
          pderiv4 2 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 2) z +
          pderiv4 3 (fun w => Wb w * dnCurrentU4 H Φ Φ_inv w 3) z) := by
      intro y hyU
      obtain ⟨h1, h2, h3, _, _, h6⟩ := hdiv2 χ_y y hχ_cd hyU (hχ_Icc y).1 (hχ_Icc y).2
      exact ⟨h1, h2, fun hne => (h3 hne).2.2.2.2.2, h6⟩
    have hslice_le : ∀ V ∈ Set.Ioo (-V_top) (-ε),
        (∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
          ENNReal.ofReal (coerc_z (mkNullVec4 x.1 V x.2))) ≤
        ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) +
        (∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
          R1a_z (mkNullVec4 x.1 V x.2)) +
        ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
          (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) := by
      intro V hV_sl
      have hV : V ∈ Set.Ioo (-H.V_0) 0 := hIoo_sub hV_sl
      obtain ⟨_, K_supp, hK_comp, hK_sub_O, hK_sub_B, hWb_zero_out⟩ :=
        slice_compact_support_in_OV4 H h_w1p.toC0 fc hr_pos hr_le hτ_pos hτ_le hr_small hU_in_H
          (bT_lo := bT_lo) (bT_hi := bT_hi) hδ_u_pos hδ_θ_pos hu4_sub hθ4_sub hV
      have hibp := slice_ibp_young_balance4 H hp1 hp2 hU_open hΦ_open hΦ_targ hΦ_left
        hΦ_smooth hΦ_inv_smooth hpos_time hχ_cd hχ_deriv_U
        (u_0 := u_0) (θ_0 := θ_0) (bT_lo := bT_lo) (bT_hi := bT_hi)
        hδ_u_pos hδ_θ_pos hΩ_hi_pos hγ_hi_pos hC_K_nn hC_bdiv_pos hC_Q0_pos
        hQ0_on_win hdiv_on_U hEy_meas hEy_nn hEy_def hΦ_inv_safe_meas hΦ_inv_safe_eq
        hY_lip hY_drift hY_colip hY_P_inv hY_shear hc₀_pos hc₀_le_Λ hJ_comp hJ_ne
        hF₀_nn hF₀_bdd hF₀_lip hF₀_eq hδ_Y_pos hV hK_comp hK_sub_O hK_sub_B hWb_zero_out
      have hcongr_L : ∀ x : ℝ × (ℝ × ℝ),
          coerc_z (mkNullVec4 x.1 V x.2) =
          (Wb (mkNullVec4 x.1 V x.2) *
            (Real.sqrt (1 + mat2NormSq (H.γ_ch (mkNullVec4 x.1 V x.2))
              (dnShearC4 H (mkNullVec4 x.1 V x.2))) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv (mkNullVec4 x.1 V x.2)) *
              Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (mkNullVec4 x.1 V x.2)))) *
          screenWeightAp p (φ V (Y_ext V x)) := by
        intro x
        obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply x.1 V x.2
        dsimp only [coerc_z]
        rw [m0, m1, m2, m3, Prod.mk.eta]
      refine (lintegral_congr fun x => by rw [hcongr_L x]).trans_le hibp
    have hMV_int_le :
        (∫⁻ V in Set.Ioo (-V_top) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V)) ≤
        ENNReal.ofReal ((C_ibp + C_err2) * I_MV) := by
      calc (∫⁻ V in Set.Ioo (-V_top) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V))
          ≤ ∫⁻ V in Set.Ioo (-H.V_0) 0, ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) :=
            lintegral_mono_set hIoo_sub
        _ = ENNReal.ofReal (∫ V in Set.Ioo (-H.V_0) 0, (C_ibp + C_err2) * H.M_V V) := by
            symm
            exact ofReal_integral_eq_lintegral_ofReal
              (H.hM_V_l1.const_mul (C_ibp + C_err2))
              ((ae_restrict_iff' measurableSet_Ioo).mpr
                (Eventually.of_forall fun V hV =>
                  mul_nonneg (by dsimp [C_ibp, C_err2]; positivity)
                    (by linarith [H.hM_V_ge_one V hV])))
        _ = ENNReal.ofReal ((C_ibp + C_err2) * I_MV) := by rw [integral_const_mul]
    have hR1a_pull_le :
        (∫⁻ V in Set.Ioo (-V_top) (-ε),
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
            R1a_z (mkNullVec4 x.1 V x.2)) ≤
        ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ey) := by
      rw [← slab_tonelli_splitSliceVEquiv4 hΦ_open V_top ε hR1a_z_meas]
      change (∫⁻ z in S_slab, R1a_z z) ≤ _
      rw [← hΦ_img_slab,
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_slab_open.measurableSet
          hΦ_fd_slab (hΦ_inj.mono hU_slab_sub) R1a_z]
      have hpt_y : ∀ y ∈ U_slab,
          ENNReal.ofReal |(fderiv ℝ Φ y).det| * R1a_z (Φ y) ≤
          ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_y y) ^ p) := by
        intro y hy_sl
        have hyU : y ∈ U_sub := hy_sl.1
        dsimp only [R1a_z]
        rw [hΦ_inv_safe_eq y hyU]
        by_cases hE0 : E_y y = 0
        · simp [hE0, Real.zero_rpow hp_pos.ne']
        · have hwin : Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
              (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
              dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi) := by
            by_contra hnw
            apply hE0
            dsimp only [E_y]
            have hnot : ¬(y ∈ U_sub ∧ Φ y 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) ∧
                (Φ y 2, Φ y 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) ∧
                dnLapseBT4 H Φ Φ_inv (Φ y) ∈ Set.Icc (bT_lo / 2) (2 * bT_hi)) := fun h => hnw h.2
            simp only [hnot, ↓reduceIte]
          obtain ⟨h1, _, h3, _, _, _, _, _, _⟩ := hstrip_full (Φ y)
            ⟨by linarith only [hwin.1.1, hδ_u_pos], by linarith only [hwin.1.2, hδ_u_pos]⟩
            (hIoo_sub hy_sl.2)
            (Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hwin.2.1)
          have hdet_up := transition_fderiv_det_upper_bound4 H hU_open hΦ_targ hΦ_smooth
            hM_near hpull_metric hΩ_lo_pos hγ_lo_pos hγ_lh hyU h1 h3
          rw [← ENNReal.ofReal_mul (abs_nonneg _), Real.mul_rpow hC_bdiv_pos.le (hEy_nn y)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrhs_eq : |(fderiv ℝ Φ y).det| * (δ_Y ^ (-(p - 1)) * (C_bdiv ^ p * (E_y y) ^ p)) ≤
              (Ω_lo ^ 2 * γ_lo)⁻¹ * (δ_Y ^ (-(p - 1)) * (C_bdiv ^ p * (E_y y) ^ p)) :=
            mul_le_mul_of_nonneg_right hdet_up (mul_nonneg (Real.rpow_nonneg hδ_Y_pos.le _) (mul_nonneg (Real.rpow_nonneg hC_bdiv_pos.le p) (Real.rpow_nonneg (hEy_nn y) p)))
          linarith only [hrhs_eq]
      calc (∫⁻ y in U_slab, ENNReal.ofReal |(fderiv ℝ Φ y).det| * R1a_z (Φ y))
          ≤ ∫⁻ y in U_slab,
              ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_y y) ^ p) :=
            setLIntegral_mono' hU_slab_open.measurableSet hpt_y
        _ ≤ ∫⁻ y in U_sub,
              ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_y y) ^ p) :=
            lintegral_mono_set hU_slab_sub
        _ = ENNReal.ofReal
              (∫ y in U_sub, (Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * (E_y y) ^ p) := by
            symm
            exact ofReal_integral_eq_lintegral_ofReal
              (hEy_int.const_mul _)
              (Eventually.of_forall fun y =>
                mul_nonneg (by positivity) (Real.rpow_nonneg (hEy_nn y) p))
        _ = ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ey) := by
            rw [integral_const_mul]
    have hV2_m : Measurable (fun V : ℝ =>
        ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
          R1a_z (mkNullVec4 x.1 V x.2)) := by
      let U_mk : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
        (fun q : ℝ × (ℝ × (ℝ × ℝ)) => mkNullVec4 q.2.1 q.1 q.2.2) ⁻¹' (Φ '' U_sub)
      have hU_mk_open : IsOpen U_mk :=
        hΦ_open.preimage (continuous_mkNullVec4.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      have hjoint_m : Measurable (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
          U_mk.indicator (fun r => R1a_z (mkNullVec4 r.2.1 r.1 r.2.2)) q) :=
        (hR1a_z_meas.comp (continuous_mkNullVec4.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).measurable).indicator
          hU_mk_open.measurableSet
      have heq_fn : (fun V : ℝ =>
          ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
            R1a_z (mkNullVec4 x.1 V x.2)) =
          fun V : ℝ => ∫⁻ x : ℝ × (ℝ × ℝ),
            U_mk.indicator (fun r => R1a_z (mkNullVec4 r.2.1 r.1 r.2.2)) (V, x) := by
        ext V
        have hOV_open : IsOpen {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub} :=
          hΦ_open.preimage (continuous_mkNullVec4.comp
            (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        rw [← lintegral_indicator hOV_open.measurableSet]
        refine lintegral_congr fun x => ?_
        let O_V_set : Set (ℝ × (ℝ × ℝ)) := {y | mkNullVec4 y.1 V y.2 ∈ Φ '' U_sub}
        by_cases hx : x ∈ O_V_set
        · have hm : (V, x) ∈ U_mk := hx
          change O_V_set.indicator _ x = _
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hm]
        · have hm : (V, x) ∉ U_mk := hx
          change O_V_set.indicator _ x = _
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hm]
      rw [heq_fn]
      exact hjoint_m.lintegral_prod_right'
    have hV1_ind_eq : ∀ V ∈ Set.Ioo (-V_top) (-ε),
        ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) =
        ENNReal.ofReal ((C_ibp + C_err2) * (Set.Ioo (-H.V_0) 0).indicator H.M_V V) := by
      intro V hV; rw [Set.indicator_of_mem (hIoo_sub hV)]
    have hMV_ind_m : Measurable (fun V : ℝ =>
        ENNReal.ofReal ((C_ibp + C_err2) * (Set.Ioo (-H.V_0) 0).indicator H.M_V V)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_indicator_of_continuousOn_open isOpen_Ioo H.hM_V_cont))
    let f1_V : ℝ → ℝ≥0∞ := fun V =>
      ENNReal.ofReal ((C_ibp + C_err2) * (Set.Ioo (-H.V_0) 0).indicator H.M_V V)
    let f2_V : ℝ → ℝ≥0∞ := fun V =>
      ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
        R1a_z (mkNullVec4 x.1 V x.2)
    let f3_V : ℝ → ℝ≥0∞ := fun V =>
      ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
        (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume)
    rw [hjac_lhs]
    calc (∫⁻ V in Set.Ioo (-V_top) (-ε),
            ∫⁻ x in {x : ℝ × (ℝ × ℝ) | mkNullVec4 x.1 V x.2 ∈ Φ '' U_sub},
              ENNReal.ofReal (coerc_z (mkNullVec4 x.1 V x.2)))
        ≤ ∫⁻ V in Set.Ioo (-V_top) (-ε), (f1_V V + f2_V V + f3_V V) := by
          refine setLIntegral_mono' measurableSet_Ioo fun V hV => ?_
          dsimp only [f1_V, f2_V, f3_V]
          rw [← hV1_ind_eq V hV]
          exact hslice_le V hV
      _ = (∫⁻ V in Set.Ioo (-V_top) (-ε), f1_V V) +
          (∫⁻ V in Set.Ioo (-V_top) (-ε), f2_V V) +
          (∫⁻ V in Set.Ioo (-V_top) (-ε), f3_V V) := by
          have h12_Vm : Measurable (fun V => f1_V V + f2_V V) := hMV_ind_m.add hV2_m
          rw [lintegral_add_left h12_Vm, lintegral_add_left hMV_ind_m]
      _ ≤ ENNReal.ofReal ((C_ibp + C_err2) * I_MV) +
          ENNReal.ofReal ((Ω_lo ^ 2 * γ_lo)⁻¹ * δ_Y ^ (-(p - 1)) * C_bdiv ^ p * I_Ey) +
          ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
            (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) := by
          have h1 : (∫⁻ V in Set.Ioo (-V_top) (-ε), f1_V V) =
              ∫⁻ V in Set.Ioo (-V_top) (-ε), ENNReal.ofReal ((C_ibp + C_err2) * H.M_V V) :=
            setLIntegral_congr_fun measurableSet_Ioo fun V hV => (hV1_ind_eq V hV).symm
          have hGp_V_m : Measurable (fun V : ℝ =>
              ∫⁻ η : ℝ × ℝ,
                ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                  (fun q => screenWeightGp p (φ q.1 q.2)) (V, η)) ∂volume) := by
            have hGp_m : Measurable (screenWeightGp p) :=
              (screenWeightGp_properties hp1 hp2).1.measurable
            have hφ_ind_m : Measurable
                ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                  (fun q => φ q.1 q.2)) :=
              measurable_indicator_of_continuousOn_open (isOpen_Ioo.prod isOpen_univ) hφ_joint_cont
            have hind_eq :
                (fun q : ℝ × (ℝ × ℝ) =>
                  ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                    (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
                fun q => ENNReal.ofReal (screenWeightGp p
                  ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                    (fun r => φ r.1 r.2) q)) := by
              ext q
              by_cases hq : q ∈ Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))
              · simp [Set.indicator_of_mem hq]
              · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
                simp [Set.indicator_of_notMem hq, h0]
            have hjoint_Gp_m : Measurable (fun q : ℝ × (ℝ × (ℝ × ℝ)) => q) := measurable_id
            have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
                ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                  (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
              rw [hind_eq]
              exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
            exact hm_q.lintegral_prod_right'
          have h3 : (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume)) =
              ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                (∫⁻ V in Set.Ioo (-V_top) (-ε),
                  ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) := by
            have hcongr : ∀ V ∈ Set.Ioo (-V_top) (-ε),
                (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) =
                (∫⁻ η : ℝ × ℝ,
                  ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                    (fun q => screenWeightGp p (φ q.1 q.2)) (V, η)) ∂volume) := by
              intro V hV
              refine lintegral_congr fun η => ?_
              have hmem_q : (V, η) ∈ Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ)) := ⟨hIoo_sub hV, trivial⟩
              rw [Set.indicator_of_mem hmem_q]
            calc (∫⁻ V in Set.Ioo (-V_top) (-ε),
                  ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                    (∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume))
                = ∫⁻ V in Set.Ioo (-V_top) (-ε),
                  ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                    (∫⁻ η : ℝ × ℝ,
                      ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                        (fun q => screenWeightGp p (φ q.1 q.2)) (V, η)) ∂volume) :=
                  setLIntegral_congr_fun measurableSet_Ioo fun V hV => by rw [hcongr V hV]
              _ = ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                  (∫⁻ V in Set.Ioo (-V_top) (-ε),
                    ∫⁻ η : ℝ × ℝ,
                      ENNReal.ofReal ((Set.Ioo (-H.V_0) 0 ×ˢ (Set.univ : Set (ℝ × ℝ))).indicator
                        (fun q => screenWeightGp p (φ q.1 q.2)) (V, η)) ∂volume) :=
                  lintegral_const_mul _ hGp_V_m
              _ = ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
                  (∫⁻ V in Set.Ioo (-V_top) (-ε),
                    ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) := by
                  congr 1
                  exact setLIntegral_congr_fun measurableSet_Ioo fun V hV => (hcongr V hV).symm
          rw [h1, h3]
          exact add_le_add (add_le_add hMV_int_le hR1a_pull_le) le_rfl
      _ = ENNReal.ofReal B_slab +
          ENNReal.ofReal (δ_Y * (9600 * δ_u)) *
            (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ∫⁻ η : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V η)) ∂volume) := by
          dsimp [B_slab]
          rw [ENNReal.ofReal_add
            (mul_nonneg (by dsimp [C_ibp, C_err2]; positivity) hIMV_nn)
            (mul_nonneg (by positivity) hIEy_nn)]

/-- 1D IVT surjectivity along a vertical boundary ray: if `ψ` is continuous on `(0, 2 * τ_sub)`
with `Tendsto ψ (𝓝[>] 0) (𝓝 0)` and `ψ τ_small ≤ -V_top` (`0 < τ_small ≤ τ_sub / 2`), then
`Ioo (-V_top) (-ε) ⊆ ψ '' Ioo 0 τ_small` for every `0 < ε < V_top`. -/
lemma ray_ivt_slab_subset_image
    {τ_sub τ_small V_top ε : ℝ} (hτ_pos : 0 < τ_sub)
    (hτ_small_pos : 0 < τ_small) (hτ_small_le : τ_small ≤ τ_sub / 2)
    (hε_pos : 0 < ε) (_hε_lt : ε < V_top)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ioo (0 : ℝ) (2 * τ_sub)))
    (hψ_bot : ψ τ_small ≤ -V_top)
    (hψ_lim0 : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) :
    Set.Ioo (-V_top) (-ε) ⊆ ψ '' Set.Ioo (0 : ℝ) τ_small := by
  let ψ0 : ℝ → ℝ := fun s => if s ≤ 0 then 0 else ψ s
  have hψ0_cont : ContinuousOn ψ0 (Set.Icc (0 : ℝ) τ_small) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [Metric.continuousWithinAt_iff]
      intro δ hδ
      rw [Metric.tendsto_nhdsWithin_nhds] at hψ_lim0
      obtain ⟨r, hr_pos, hr_ball⟩ := hψ_lim0 δ hδ
      refine ⟨r, hr_pos, fun t ht_Icc ht_dist => ?_⟩
      have h0 : ψ0 0 = 0 := by simp [ψ0]
      rw [h0]
      by_cases ht0 : t ≤ 0
      · have heq0 : ψ0 t = 0 := by simp [ψ0, ht0]
        rw [heq0, dist_self]; exact hδ
      · push Not at ht0
        have heq_t : ψ0 t = ψ t := by simp [ψ0, not_le.mpr ht0]
        rw [heq_t]
        exact hr_ball ht0 ht_dist
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs_in : s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub) :=
        ⟨hs_pos, by linarith only [hs.2, hτ_small_le, hτ_pos]⟩
      have hψ_at : ContinuousAt ψ s := hψ_cont.continuousAt (isOpen_Ioo.mem_nhds hs_in)
      have hev : ψ0 =ᶠ[𝓝 s] ψ := by
        filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with t (ht : 0 < t)
        simp [ψ0, not_le.mpr ht]
      exact (hψ_at.congr hev.symm).continuousWithinAt
  have hivt := intermediate_value_Ioo' hτ_small_pos.le hψ0_cont
  have h0_eq : ψ0 0 = 0 := by simp [ψ0]
  have htop_eq : ψ0 τ_small = ψ τ_small := by simp [ψ0, not_le.mpr hτ_small_pos]
  rw [h0_eq, htop_eq] at hivt
  intro V hV
  have hV_in : V ∈ Set.Ioo (ψ τ_small) 0 :=
    ⟨lt_of_le_of_lt hψ_bot hV.1, lt_trans hV.2 (neg_lt_zero.mpr hε_pos)⟩
  obtain ⟨s, hs, hs_eq⟩ := hivt hV_in
  have hs_val : ψ0 s = ψ s := by simp [ψ0, not_le.mpr hs.1]
  exact ⟨s, hs, hs_val ▸ hs_eq⟩

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **Ray-Tube Pullback & Vitali Transfer Lower Bound (`ray_tube_to_vitali_lower_bound4`):**
Bounds `∫⁻_{(-V_top, -ε)} ∫⁻_{ℝ²} G_p(φ(V, y)) dy dV` from above by a constant multiple of the
4D coercive slab integral on `U_slab = {y ∈ U_sub | Φ y 1 ∈ (-V_top, -ε)}` plus the `L¹` first-moment
drift error `∫ (-V) M_V(V)² dV`, a constant error, and an absorbable `δ_2`-fraction of itself. -/
lemma ray_tube_to_vitali_lower_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : Vec3 → ℝ} (hf_zero : f 0 = 0) (hf_lip : LipschitzWith 2 f)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hτ_pos : 0 < τ_sub) (hr_small : r_sub ≤ τ_sub / 16)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' underGraphCollar4 f r_sub (2 * τ_sub)))
    (hΦ_targ : Φ '' underGraphCollar4 f r_sub (2 * τ_sub) ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ underGraphCollar4 f r_sub (2 * τ_sub), Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ (underGraphCollar4 f r_sub (2 * τ_sub)))
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' underGraphCollar4 f r_sub (2 * τ_sub)))
    {g_chart : Sym2Field4}
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ underGraphCollar4 f r_sub (2 * τ_sub),
      |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ underGraphCollar4 f r_sub (2 * τ_sub), ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ underGraphCollar4 f r_sub (2 * τ_sub),
      0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {u_0 : ℝ} {θ_0 : ℝ × ℝ}
    {δ_u δ_θ τ_small V_top b_min b_max b_bar_max Ω_lo Ω_hi γ_lo γ_hi C_bdiv : ℝ}
    (hδ_u_pos : 0 < δ_u) (hδ_θ_pos : 0 < δ_θ)
    (hτ_small_pos : 0 < τ_small) (hτ_small_le : τ_small ≤ τ_sub / 2)
    (hV_top_pos : 0 < V_top) (hV_top_lt : V_top < H.V_0)
    (hΩ_lo_pos : 0 < Ω_lo) (hΩ_lh : Ω_lo ≤ Ω_hi)
    (hγ_lo_pos : 0 < γ_lo) (hγ_lh : γ_lo ≤ γ_hi)
    (hb_min_pos : 0 < b_min) (hb_lh : b_min ≤ b_max) (hb_bar_max_pos : 0 < b_bar_max)
    (hC_bdiv_pos : 0 < C_bdiv)
    (hstrip_box : ∀ z : Vec4,
      z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) →
      z 1 ∈ Set.Ioo (-H.V_0) 0 →
      (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) →
        Ω_lo ≤ H.Ω_ch z ∧ H.Ω_ch z ≤ Ω_hi ∧
        (∀ v : Fin 2 → ℝ,
          γ_lo * (v 0 ^ 2 + v 1 ^ 2) ≤ ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ∧
          ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch z a b * v a * v b ≤ γ_hi * (v 0 ^ 2 + v 1 ^ 2)))
    (hWb_coerc :
      let U_sub := underGraphCollar4 f r_sub (2 * τ_sub)
      let χ_y := yCollarCutoff4 τ_sub r_sub
      let bT_lo := 2 * Ω_lo ^ 2 * b_min
      let bT_hi := 2 * Ω_hi ^ 2 * b_max
      ∀ y ∈ U_sub,
        let z := Φ y
        let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
        (Wb z ≠ 0 →
          1 + screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) ≤
            C_bdiv * Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z))) ∧
        (χ_y y = 1 →
          z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) →
          (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ →
          dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi →
          2 * Ω_lo ^ 2 * γ_lo ≤ Wb z ∧
          0 ≤ dnBoostQ4 H Φ Φ_inv z ∧
          dnBoostQ4 H Φ Φ_inv z ≤ C_bdiv * pderiv4 0 (fun w => Φ w 0) y))
    {E₃ : Set Vec3} (hE₃_meas : MeasurableSet E₃)
    (hE₃_sub_B : E₃ ⊆ Metric.ball (0 : Vec3) (r_sub / 2))
    (hE₃_fin : volume E₃ < ⊤)
    (hray_E₃ : ∀ y' ∈ E₃,
      (∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
        let y := joinTimeSpatial4 (f y' - s) y'
        let z := Φ y
        z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ ∧
        b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
        2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max) ∧
      Φ (joinTimeSpatial4 (f y' - τ_small) y') 1 ≤ -V_top ∧
      Tendsto (fun s : ℝ => Φ (joinTimeSpatial4 (f y' - s) y') 1) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    {Y_ext : ℝ → (ℝ × (ℝ × ℝ)) → (ℝ × ℝ)}
    (hY_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × (ℝ × ℝ)) => Y_ext q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ))
    (hY_drift : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ u : ℝ, ∀ θ : ℝ × ℝ,
      dist (Y_ext V (u, θ)) θ ≤ δ_θ)
    (hY_shear : ∀ V ∈ Set.Ioo (-H.V_0) 0,
      ∀ u ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u),
      ∀ θ ∈ Metric.closedBall θ_0 (2 * δ_θ),
        let z := mkNullVec4 u V θ
        let z₀ := mkNullVec4 u_0 V (Y_ext V (u, θ))
        screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z₀) ≤
          1 + 2 * screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z))
    {Y_inf : Vec3 → ℝ × ℝ} {C_drift C_ν : ℝ}
    (hY_inf_meas : Measurable Y_inf) (hC_drift_pos : 0 < C_drift) (_hC_ν_nn : 0 ≤ C_ν)
    (hY_inf_drift : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
      let z := Φ (joinTimeSpatial4 (f y' - s) y')
      dist (Y_ext (z 1) (z 0, (z 2, z 3))) (Y_inf y') ≤ C_drift * (-z 1))
    (hν_fin : ((volume.restrict E₃).map Y_inf) Set.univ < ⊤)
    (hν_le : (volume.restrict E₃).map Y_inf ≤ ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ)))
    {J : Set (ℝ × ℝ)} {d₀ r₀ : ℝ}
    (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty)
    (hd₀_pos : 0 < d₀) (hr₀_pos : 0 < r₀)
    (hdens : ∀ x ∈ J, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      ENNReal.ofReal d₀ * volume (Metric.closedBall x r) ≤
        ((volume.restrict E₃).map Y_inf) (Metric.closedBall x r))
    {F₀ : ℝ → (ℝ × ℝ) → ℝ} {c₀ Λ : ℝ}
    (hc₀_pos : 0 < c₀) (hΛ_10 : 10 * c₀ ≤ Λ) (hΛ_r0 : 10 * c₀ / r₀ ≤ Λ)
    (hF₀_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F₀ q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ))
    (hF₀_meas : ∀ V ∈ Set.Ioo (-H.V_0) 0, Measurable (F₀ V))
    (hF₀_nn : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, 0 ≤ F₀ V y)
    (hF₀_bdd : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y : ℝ × ℝ, F₀ V y ≤ c₀ * H.M_V V)
    (hF₀_lip : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y₁ y₂ : ℝ × ℝ,
      |F₀ V y₁ - F₀ V y₂| ≤ c₀ * H.M_V V * dist y₁ y₂)
    (hF₀_eq : ∀ V ∈ Set.Ioo (-H.V_0) 0, ∀ y ∈ Metric.closedBall θ_0 (3 * δ_θ),
      F₀ V y = screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkNullVec4 u_0 V y))) :
    let U_sub := underGraphCollar4 f r_sub (2 * τ_sub)
    let χ_y := yCollarCutoff4 τ_sub r_sub
    let bT_lo := 2 * Ω_lo ^ 2 * b_min
    let bT_hi := 2 * Ω_hi ^ 2 * b_max
    let Wb := dnBoxedWeightW4 H Φ Φ_inv χ_y u_0 θ_0 δ_u δ_θ bT_lo bT_hi
    let φ : ℝ → (ℝ × ℝ) → ℝ := fun V y => angularCone2 J (Λ * H.M_V V) (F₀ V) y
    ∃ K_coerc : ℝ, 0 < K_coerc ∧
      ∀ δ_2 : ℝ, 0 < δ_2 →
        ∃ B_ray : ℝ, 0 ≤ B_ray ∧
          ∀ {ε : ℝ}, 0 < ε → ε < V_top →
            let U_slab : Set Vec4 := {y ∈ U_sub | Φ y 1 ∈ Set.Ioo (-V_top) (-ε)}
            (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) ≤
            ENNReal.ofReal K_coerc *
              (∫⁻ y in U_slab,
                ENNReal.ofReal |(fderiv ℝ Φ y).det| *
                  ENNReal.ofReal
                    ((Wb (Φ y) *
                        (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
                        ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
                          Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
                      screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3)))))) +
            ENNReal.ofReal B_ray +
            ENNReal.ofReal ((1600 / d₀) * δ_2 * C_ν) *
              (∫⁻ V in Set.Ioo (-V_top) (-ε),
                ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
  intro U_sub χ_y bT_lo bT_hi Wb φ
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_10
  have hΩ_hi_pos : 0 < Ω_hi := lt_of_lt_of_le hΩ_lo_pos hΩ_lh
  have hγ_hi_pos : 0 < γ_hi := lt_of_lt_of_le hγ_lo_pos hγ_lh
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hb_min_pos hb_lh
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 hf_lip.continuous r_sub (2 * τ_sub)
  obtain ⟨hχ_cd, _, hχ_one, _, _⟩ := yCollarCutoff4_properties hτ_pos hr_pos
  obtain ⟨_, hAp_lip⟩ := screenWeightAp_mono_and_lipschitz hp1 hp2
  obtain ⟨hqN_nn, hWb_cont, _, _, hq_cont, hN_cont⟩ :=
    continuousOn_dnFields_image4 H hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth
      hpos_time hχ_cd (u_0 := u_0) (θ_0 := θ_0) (bT_lo := bT_lo) (bT_hi := bT_hi)
      hδ_u_pos hδ_θ_pos
  let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
  let : IsFiniteMeasure ν := ⟨hν_fin⟩
  let Q_hi : ℝ := C_bdiv * (b_bar_max / (2 * Ω_lo ^ 2))
  have hQ_hi_pos : 0 < Q_hi := by dsimp [Q_hi]; positivity
  let c_coerc : ℝ :=
    (4 * Ω_hi ^ 2 * γ_hi)⁻¹ * (2 * Ω_lo ^ 2 * γ_lo) /
      ((1 + Q_hi) * Real.sqrt (1 + Q_hi) * b_max * (2 * C_bdiv))
  have hc_coerc_pos : 0 < c_coerc := by dsimp [c_coerc]; positivity
  let K_coerc : ℝ := (1600 / d₀) * c_coerc⁻¹
  have hK_coerc_pos : 0 < K_coerc := by dsimp [K_coerc]; positivity
  refine ⟨K_coerc, hK_coerc_pos, ?_⟩
  intro δ_2 hδ_2_pos
  let C_mom : ℝ :=
    2 * c₀ * Λ * C_drift + c₀ ^ 2 * C_drift + 4 * C_bdiv * Λ * C_drift
  have hC_mom_nn : 0 ≤ C_mom := by dsimp [C_mom]; positivity
  let I_mom : ℝ := ∫ V in Set.Ioo (-H.V_0) 0, (-V) * (H.M_V V) ^ 2
  have hI_mom_nn : 0 ≤ I_mom :=
    setIntegral_nonneg measurableSet_Ioo fun V hV =>
      mul_nonneg (by linarith [hV.2]) (sq_nonneg _)
  let B_ray : ℝ :=
    (1600 / d₀) * (volume E₃).toReal *
      (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)
  have hB_ray_nn : 0 ≤ B_ray := by dsimp [B_ray]; positivity
  refine ⟨B_ray, hB_ray_nn, ?_⟩
  intro ε hε_pos hε_lt U_slab
  have hIoo_sub : Set.Ioo (-V_top) (-ε) ⊆ Set.Ioo (-H.V_0) 0 := fun V hV =>
    ⟨lt_trans (neg_lt_neg hV_top_lt) hV.1, lt_trans hV.2 (neg_lt_zero.mpr hε_pos)⟩
  -- Ray membership in U_sub for all y' ∈ E₃ and s ∈ Ioo 0 (2 * τ_sub)
  have hray_in_U_all : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub),
      joinTimeSpatial4 (f y' - s) y' ∈ U_sub := by
    intro y' hy' s hs
    have hyB := hE₃_sub_B hy'
    rw [Metric.mem_ball, dist_zero_right] at hyB
    refine ⟨?_, ?_, ?_⟩
    · simp [dist_zero_right]; linarith only [hyB, hr_pos]
    · simp; linarith only [hs.2]
    · simp; linarith only [hs.1]
  have hf_abs_E₃ : ∀ y' ∈ E₃, |f y'| ≤ τ_sub / 8 := by
    intro y' hy'
    have hyB := hE₃_sub_B hy'
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hlip := hf_lip.dist_le_mul y' 0
    rw [hf_zero, Real.dist_eq, sub_zero, dist_zero_right, NNReal.coe_two] at hlip
    linarith only [hlip, hyB, hr_small, hr_pos]
  -- Pointwise lower bound along every ray point (s, y') ∈ Ioo 0 τ_small ×ˢ E₃
  let coerc_y : Vec4 → ℝ := fun y =>
    |(fderiv ℝ Φ y).det| *
      ((Wb (Φ y) *
          (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
          ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
            Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
        screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3)))))
  have hcoerc_y_nn : ∀ y ∈ U_slab, 0 ≤ coerc_y y := by
    intro y hy
    obtain ⟨hq0, hN0⟩ := hqN_nn (Φ y) ⟨y, hy.1, rfl⟩
    have hsqrt1 : 1 ≤ Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) :=
      Real.one_le_sqrt.mpr (by linarith only [hN0])
    have hWb_nn : 0 ≤ Wb (Φ y) := by
      unfold Wb dnBoxedWeightW4 dnWeightW4 dnDensity4
      have hb_nn := (dnBoxCutoffUTheta4_properties (u_0 := u_0) (θ_0 := θ_0) hδ_u_pos hδ_θ_pos).2.1 (Φ y)
      have hχ_nn := (yCollarCutoff4_properties hτ_pos hr_pos).2.1 (Φ_inv (Φ y))
      have hcut_nn := (boostWindowCutoff4_mem_Icc bT_lo bT_hi
        (dnLapseBT4 H Φ Φ_inv (Φ y))).1
      exact mul_nonneg hb_nn.1
        (mul_nonneg (mul_nonneg hχ_nn.1 hcut_nn)
          (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg
        (div_nonneg (mul_nonneg hWb_nn (sub_nonneg.mpr hsqrt1))
          (mul_nonneg (by linarith only [hq0]) (Real.sqrt_nonneg _)))
        (screenWeightAp_nonneg _ _))
  have hpt_ray : ∀ y' ∈ E₃, ∀ s ∈ Set.Ioo (0 : ℝ) τ_small,
      let y := joinTimeSpatial4 (f y' - s) y'
      let V := Φ y 1
      F₀ V (Y_inf y') * screenWeightAp p (φ V (Y_inf y')) * pderiv4 0 (fun w => Φ w 1) y ≤
        c_coerc⁻¹ * coerc_y y +
        (C_mom * ((-V) * (H.M_V V) ^ 2) +
          δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p +
          δ_2 * (screenWeightAp p (φ V (Y_inf y'))) ^ (p / (p - 1))) *
          pderiv4 0 (fun w => Φ w 1) y := by
    intro y' hy' s hs
    have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) τ_small := ⟨hs.1, hs.2.le⟩
    have hyU : joinTimeSpatial4 (f y' - s) y' ∈ U_sub :=
      hray_in_U_all y' hy' s ⟨hs.1, by linarith only [hs.2, hτ_small_le, hτ_pos]⟩
    intro y V
    let z := Φ y
    have hz_t : z ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
    have hht := hz_t; rw [H.htarget_eq] at hht
    have hV : V ∈ Set.Ioo (-H.V_0) 0 := hht.2.1
    have hMV_ge1 : 1 ≤ H.M_V V := H.hM_V_ge_one V hV
    have hMV_pos : 0 < H.M_V V := lt_of_lt_of_le zero_lt_one hMV_ge1
    obtain ⟨hz0_1, hz23_1, hb_lo, hb_hi, hbb_hi⟩ := (hray_E₃ y' hy').1 s hs_Ioc
    have hz0_4 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) :=
      ⟨by linarith only [hz0_1.1, hδ_u_pos], by linarith only [hz0_1.2, hδ_u_pos]⟩
    have hz23_4 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hz23_1
    obtain ⟨hΩ_lo_z, hΩ_hi_z, hγ_z⟩ := hstrip_box z hz0_4 hV hz23_4
    have hχ1 : χ_y y = 1 := by
      apply hχ_one
      · have hf_ge : -(τ_sub / 8) ≤ f y' := by linarith [(abs_le.mp (hf_abs_E₃ y' hy')).1]
        have hy0_eq : y 0 = f y' - s := by simp [y, joinTimeSpatial4]
        rw [hy0_eq]; linarith only [hf_ge, hs.2, hτ_small_le, hτ_pos]
      · have hsp_eq : spatialProj4 y = y' := by simp [y, spatialProj4_joinTimeSpatial4]
        rw [hsp_eq]; exact hE₃_sub_B hy'
    have hbT_mem : dnLapseBT4 H Φ Φ_inv z ∈ Set.Icc bT_lo bT_hi := by
      have hv1_eq : dnVel4 Φ Φ_inv z 1 = pderiv4 0 (fun w => Φ w 1) y := by
        dsimp [dnVel4, z]; rw [hΦ_left y hyU]
      unfold dnLapseBT4
      rw [hv1_eq]
      have hΩ_sq_lo : Ω_lo ^ 2 ≤ (H.Ω_ch z) ^ 2 := pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo_z 2
      have hΩ_sq_hi : (H.Ω_ch z) ^ 2 ≤ Ω_hi ^ 2 :=
        pow_le_pow_left₀ (hΩ_lo_pos.le.trans hΩ_lo_z) hΩ_hi_z 2
      refine ⟨?_, ?_⟩
      · dsimp [bT_lo]
        calc 2 * Ω_lo ^ 2 * b_min ≤ 2 * (H.Ω_ch z) ^ 2 * b_min :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_sq_lo zero_le_two) hb_min_pos.le
          _ ≤ 2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 1) y :=
              mul_le_mul_of_nonneg_left hb_lo (by positivity)
      · dsimp [bT_hi]
        calc 2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 1) y
            ≤ 2 * Ω_hi ^ 2 * pderiv4 0 (fun w => Φ w 1) y :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ_sq_hi zero_le_two)
                (hb_min_pos.le.trans hb_lo)
          _ ≤ 2 * Ω_hi ^ 2 * b_max :=
              mul_le_mul_of_nonneg_left hb_hi (by positivity)
    obtain ⟨hWb_sh, hWb_lo_fn⟩ := hWb_coerc y hyU
    obtain ⟨hWb_lo, hq_nn, hq_le_pd⟩ := hWb_lo_fn hχ1 hz0_1 hz23_1 hbT_mem
    have hWb_ne : Wb z ≠ 0 := (lt_of_lt_of_le (by positivity) hWb_lo).ne'
    have hsh_N := hWb_sh hWb_ne
    have hpd0_le : pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max / (2 * Ω_lo ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hΩ_sq_lo : 2 * Ω_lo ^ 2 ≤ 2 * (H.Ω_ch z) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lo_z 2) zero_le_two
      calc pderiv4 0 (fun w => Φ w 0) y * (2 * Ω_lo ^ 2)
          ≤ pderiv4 0 (fun w => Φ w 0) y * (2 * (H.Ω_ch z) ^ 2) :=
            mul_le_mul_of_nonneg_left hΩ_sq_lo (hpos_time y hyU).1.le
        _ = 2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y := by ring
        _ ≤ b_bar_max := hbb_hi
    have hq_le_Qhi : dnBoostQ4 H Φ Φ_inv z ≤ Q_hi :=
      hq_le_pd.trans (mul_le_mul_of_nonneg_left hpd0_le hC_bdiv_pos.le)
    have hdet_lo := transition_fderiv_det_lower_bound4 H hU_open hΦ_targ hΦ_smooth
      hM_near hpull_metric hΩ_hi_pos hγ_lo_pos hγ_lh hyU hΩ_hi_z hγ_z
    -- Drift inequalities between η_V := Y_ext V (z 0, (z 2, z 3)) and y_∞ := Y_inf y'
    let η_V : ℝ × ℝ := Y_ext V (z 0, (z 2, z 3))
    let y_inf : ℝ × ℝ := Y_inf y'
    let a_η : ℝ := screenWeightAp p (φ V η_V)
    let a_inf : ℝ := screenWeightAp p (φ V y_inf)
    have ha_η_nn : 0 ≤ a_η := screenWeightAp_nonneg _ _
    have ha_inf_nn : 0 ≤ a_inf := screenWeightAp_nonneg _ _
    obtain ⟨hφV_nn, hφV_bdd, _, _, _, hφV_lip⟩ :=
      angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hMV_pos)
        (hF₀_nn V hV) (fun w _ => hF₀_bdd V hV w)
    have hdr : dist η_V y_inf ≤ C_drift * (-V) := hY_inf_drift y' hy' s hs_Ioc
    have hV_neg_nn : 0 ≤ -V := by linarith [hV.2]
    have ha_diff : |a_inf - a_η| ≤ (2 * Λ * C_drift) * ((-V) * H.M_V V) := by
      have h1 := (hAp_lip.comp hφV_lip).dist_le_mul y_inf η_V
      have h1' : |a_inf - a_η| ≤ (1 * max (Λ * H.M_V V) 0) * dist η_V y_inf := by
        simpa [Real.dist_eq, dist_comm, a_inf, a_η] using h1
      rw [max_eq_left (by positivity), one_mul] at h1'
      have h2 : Λ * H.M_V V * dist η_V y_inf ≤ Λ * H.M_V V * (C_drift * (-V)) :=
        mul_le_mul_of_nonneg_left hdr (by positivity)
      have h3 : Λ * H.M_V V * (C_drift * (-V)) ≤ (2 * Λ * C_drift) * ((-V) * H.M_V V) := by
        have hpos : 0 ≤ Λ * C_drift * (-V) * H.M_V V := by positivity
        linarith only [hpos]
      exact h1'.trans (h2.trans h3)
    have hF0_diff : |F₀ V y_inf - F₀ V η_V| ≤ (c₀ * C_drift) * ((-V) * H.M_V V) := by
      have hdr' : dist y_inf η_V ≤ C_drift * (-V) := by rwa [dist_comm]
      have h1 := (hF₀_lip V hV y_inf η_V).trans
        (mul_le_mul_of_nonneg_left hdr' (by positivity))
      have heq_mul : c₀ * H.M_V V * (C_drift * (-V)) = (c₀ * C_drift) * ((-V) * H.M_V V) := by ring
      rwa [heq_mul] at h1
    have ha_η_bdd : a_η ≤ c₀ * H.M_V V :=
      (screenWeightAp_le_self hp2 (hφV_nn η_V)).trans
        ((angularCone2_le_self_of_global_lip hJ_ne (by linarith only [hc₀_pos, hΛ_10]) hMV_pos.le
          (hF₀_nn V hV) (hF₀_lip V hV) η_V).trans (hF₀_bdd V hV η_V))
    -- Relate F₀ V η_V to 2 * C_bdiv * (√(1 + N_C z) - 1) + 2 * C_bdiv
    have hη_3 : η_V ∈ Metric.closedBall θ_0 (3 * δ_θ) := by
      rw [Metric.mem_closedBall]
      calc dist η_V θ_0
          ≤ dist (Y_ext V (z 0, (z 2, z 3))) (z 2, z 3) + dist (z 2, z 3) θ_0 :=
            dist_triangle _ _ _
        _ ≤ δ_θ + δ_θ := add_le_add (hY_drift V hV (z 0) (z 2, z 3))
            (Metric.mem_closedBall.mp hz23_1)
        _ ≤ 3 * δ_θ := by linarith only [hδ_θ_pos]
    have hF0_η_le : F₀ V η_V ≤
        2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) +
          2 * C_bdiv := by
      rw [hF₀_eq V hV η_V hη_3]
      have hu3 : z 0 ∈ Set.Icc (u_0 - 3 * δ_u) (u_0 + 3 * δ_u) :=
        ⟨by linarith only [hz0_1.1, hδ_u_pos], by linarith only [hz0_1.2, hδ_u_pos]⟩
      have h2 : (z 2, z 3) ∈ Metric.closedBall θ_0 (2 * δ_θ) := Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) hz23_1
      have hsh_u := hY_shear V hV (z 0) hu3 (z 2, z 3) h2
      have hmk_z : mkNullVec4 (z 0) V (z 2, z 3) = z := by dsimp [V, z]; exact mkNullVec4_eq_self (Φ y)
      dsimp only at hsh_u
      rw [hmk_z] at hsh_u
      have hs_nn : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [hsh_u, hs_nn, hsh_N]
    -- Lower bound coerc_y y in terms of (√(1 + N_C z) - 1) * a_η * ∂_0 Φ^1 y
    have hN_nn : 0 ≤ mat2NormSq (H.γ_ch z) (dnShearC4 H z) := (hqN_nn z ⟨y, hyU, rfl⟩).2
    have hsqrt1 : 1 ≤ Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) :=
      Real.one_le_sqrt.mpr (by linarith only [hN_nn])
    have hcoerc_pt :
        (2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) * a_η) *
          pderiv4 0 (fun w => Φ w 1) y ≤
        c_coerc⁻¹ * coerc_y y := by
      have hden_le :
          (1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z) ≤
          (1 + Q_hi) * Real.sqrt (1 + Q_hi) :=
        mul_le_mul (by linarith only [hq_le_Qhi])
          (Real.sqrt_le_sqrt (by linarith only [hq_le_Qhi]))
          (Real.sqrt_nonneg _) (by positivity)
      have hden_pos : 0 < (1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z) :=
        mul_pos (by linarith only [hq_nn]) (Real.sqrt_pos.mpr (by linarith only [hq_nn]))
      have hden_hi_pos : 0 < (1 + Q_hi) * Real.sqrt (1 + Q_hi) := by positivity
      have hfrac_ge :
          (2 * Ω_lo ^ 2 * γ_lo) * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + Q_hi) * Real.sqrt (1 + Q_hi)) ≤
          Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
            ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) := by
        calc (2 * Ω_lo ^ 2 * γ_lo) *
                (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                ((1 + Q_hi) * Real.sqrt (1 + Q_hi))
            ≤ Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                ((1 + Q_hi) * Real.sqrt (1 + Q_hi)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hWb_lo (sub_nonneg.mpr hsqrt1)) hden_hi_pos.le
          _ ≤ Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (lt_of_lt_of_le (by positivity) hWb_lo).le (sub_nonneg.mpr hsqrt1))
                hden_pos hden_le
      have hprod_ge :
          c_coerc *
            ((2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) * a_η) *
              pderiv4 0 (fun w => Φ w 1) y) ≤
          coerc_y y := by
        have hpd1_nn : 0 ≤ pderiv4 0 (fun w => Φ w 1) y := hb_min_pos.le.trans hb_lo
        have h1 : pderiv4 0 (fun w => Φ w 1) y / b_max ≤ 1 := (div_le_one hb_max_pos).mpr hb_hi
        have hrew : c_coerc *
            ((2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) * a_η) *
              pderiv4 0 (fun w => Φ w 1) y) =
            ((4 * Ω_hi ^ 2 * γ_hi)⁻¹ *
              (((2 * Ω_lo ^ 2 * γ_lo) *
                (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                ((1 + Q_hi) * Real.sqrt (1 + Q_hi))) * a_η)) *
              (pderiv4 0 (fun w => Φ w 1) y / b_max) := by
          dsimp [c_coerc]
          field_simp [hb_max_pos.ne', hC_bdiv_pos.ne', hden_hi_pos.ne']
        rw [hrew]
        calc ((4 * Ω_hi ^ 2 * γ_hi)⁻¹ *
                (((2 * Ω_lo ^ 2 * γ_lo) *
                  (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                  ((1 + Q_hi) * Real.sqrt (1 + Q_hi))) * a_η)) *
                (pderiv4 0 (fun w => Φ w 1) y / b_max)
            ≤ ((4 * Ω_hi ^ 2 * γ_hi)⁻¹ *
                (((2 * Ω_lo ^ 2 * γ_lo) *
                  (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                  ((1 + Q_hi) * Real.sqrt (1 + Q_hi))) * a_η)) * 1 :=
              mul_le_mul_of_nonneg_left h1
                (mul_nonneg (by positivity)
                  (mul_nonneg
                    (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt1)) hden_hi_pos.le)
                    ha_η_nn))
          _ ≤ |(fderiv ℝ Φ y).det| *
                ((Wb z * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) /
                  ((1 + dnBoostQ4 H Φ Φ_inv z) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv z))) * a_η) := by
              rw [mul_one]
              exact mul_le_mul hdet_lo (mul_le_mul_of_nonneg_right hfrac_ge ha_η_nn)
                (mul_nonneg
                  (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt1)) hden_hi_pos.le)
                  ha_η_nn)
                (abs_nonneg _)
          _ = coerc_y y := rfl
      exact (le_inv_mul_iff₀ hc_coerc_pos).mpr hprod_ge
    -- Combine the 4 algebraic pieces
    have hp1_F0 : F₀ V y_inf * (a_inf - a_η) ≤
        (2 * c₀ * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2) := by
      have h1 : F₀ V y_inf * (a_inf - a_η) ≤ (c₀ * H.M_V V) * |a_inf - a_η| := by
        calc F₀ V y_inf * (a_inf - a_η)
            ≤ F₀ V y_inf * |a_inf - a_η| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hF₀_nn V hV y_inf)
          _ ≤ (c₀ * H.M_V V) * |a_inf - a_η| :=
              mul_le_mul_of_nonneg_right (hF₀_bdd V hV y_inf) (abs_nonneg _)
      have h2 : (c₀ * H.M_V V) * |a_inf - a_η| ≤
          (c₀ * H.M_V V) * ((2 * Λ * C_drift) * ((-V) * H.M_V V)) :=
        mul_le_mul_of_nonneg_left ha_diff (by positivity)
      linarith [h1.trans h2, show (c₀ * H.M_V V) * ((2 * Λ * C_drift) * ((-V) * H.M_V V)) =
        (2 * c₀ * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2) by ring]
    have hp2_F0 : (F₀ V y_inf - F₀ V η_V) * a_η ≤
        (c₀ ^ 2 * C_drift) * ((-V) * (H.M_V V) ^ 2) := by
      have h1 : (F₀ V y_inf - F₀ V η_V) * a_η ≤ |F₀ V y_inf - F₀ V η_V| * (c₀ * H.M_V V) :=
        mul_le_mul (le_abs_self _) ha_η_bdd ha_η_nn (abs_nonneg _)
      have h2 : |F₀ V y_inf - F₀ V η_V| * (c₀ * H.M_V V) ≤
          ((c₀ * C_drift) * ((-V) * H.M_V V)) * (c₀ * H.M_V V) :=
        mul_le_mul_of_nonneg_right hF0_diff (by positivity)
      linarith [h1.trans h2, show ((c₀ * C_drift) * ((-V) * H.M_V V)) * (c₀ * H.M_V V) =
        (c₀ ^ 2 * C_drift) * ((-V) * (H.M_V V) ^ 2) by ring]
    have hp3_aη : 2 * C_bdiv * a_η ≤
        (4 * C_bdiv * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2) +
          δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p +
          δ_2 * a_inf ^ (p / (p - 1)) := by
      have hdiff_le : a_η - a_inf ≤ (2 * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2) := by
        have h1 : a_η - a_inf ≤ |a_inf - a_η| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : ((-V) * H.M_V V) ≤ (-V) * (H.M_V V) ^ 2 := by
          have hm : H.M_V V ≤ (H.M_V V) ^ 2 := by nlinarith only [hMV_ge1]
          exact mul_le_mul_of_nonneg_left hm hV_neg_nn
        exact h1.trans (ha_diff.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      have hyoung := young_ineq_conjugate_p hp1 hδ_2_pos (by positivity : 0 ≤ 2 * C_bdiv) ha_inf_nn
      have hlin1 : 2 * C_bdiv * (a_η - a_inf) ≤
          2 * C_bdiv * ((2 * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      linarith [hlin1, hyoung, show 2 * C_bdiv * ((2 * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2)) =
        (4 * C_bdiv * Λ * C_drift) * ((-V) * (H.M_V V) ^ 2) by ring]
    have htot_V : F₀ V y_inf * a_inf ≤
        2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) * a_η +
        (C_mom * ((-V) * (H.M_V V) ^ 2) +
          δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p +
          δ_2 * a_inf ^ (p / (p - 1))) := by
      have hid : F₀ V y_inf * a_inf =
          F₀ V y_inf * (a_inf - a_η) + (F₀ V y_inf - F₀ V η_V) * a_η + F₀ V η_V * a_η := by ring
      have h3 : F₀ V η_V * a_η ≤
          2 * C_bdiv * (Real.sqrt (1 + mat2NormSq (H.γ_ch z) (dnShearC4 H z)) - 1) * a_η +
            2 * C_bdiv * a_η := by
        have hm := mul_le_mul_of_nonneg_right hF0_η_le ha_η_nn
        linarith only [hm]
      dsimp only [C_mom]
      linarith only [hid, hp1_F0, hp2_F0, h3, hp3_aη]
    have hpd1_nn : 0 ≤ pderiv4 0 (fun w => Φ w 1) y := hb_min_pos.le.trans hb_lo
    have hmul_pd := mul_le_mul_of_nonneg_right htot_V hpd1_nn
    linarith only [hmul_pd, hcoerc_pt]
  -- 1D ray change of variables for each fixed y' ∈ E₃, then integrate over y' ∈ E₃
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 f hf_meas
  have hmp_sh := measurePreserving_graphShearEquiv4 f hf_meas
  have he_sh_cont : Continuous e_sh := by
    refine (continuous_joinTimeSpatial4.comp
      (((hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)).congr
      fun q => (graphShearEquiv4_apply f hf_meas q).symm
  have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) :=
    continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos H.hM_V_cont
      (fun V hV => lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV))
      (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
  -- Measurability of joint (V, y') functions via open-set indicator
  let U_V2 : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-H.V_0) 0 ×ˢ Set.univ
  have hU_V2_open : IsOpen U_V2 := isOpen_Ioo.prod isOpen_univ
  let lhs_joint : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (U_V2.indicator (fun r => F₀ r.1 r.2 * screenWeightAp p (φ r.1 r.2)) q)
  have hlhs_joint_m : Measurable lhs_joint :=
    ENNReal.measurable_ofReal.comp
      (measurable_indicator_of_continuousOn_open hU_V2_open
        (hF₀_cont.mul (hAp_lip.continuous.comp_continuousOn hφ_joint_cont)))
  let err_joint : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (U_V2.indicator (fun r =>
      C_mom * ((-r.1) * (H.M_V r.1) ^ 2) +
      δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p +
      δ_2 * (screenWeightAp p (φ r.1 r.2)) ^ (p / (p - 1))) q)
  have herr_joint_m : Measurable err_joint := by
    have h1 : ContinuousOn (fun r : ℝ × (ℝ × ℝ) =>
        C_mom * ((-r.1) * (H.M_V r.1) ^ 2) + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p) U_V2 :=
      (continuousOn_const.mul ((continuousOn_fst.neg).mul
        ((H.hM_V_cont.comp continuousOn_fst fun q hq => hq.1).pow 2))).add continuousOn_const
    have h2 : ContinuousOn (fun r : ℝ × (ℝ × ℝ) =>
        δ_2 * (screenWeightAp p (φ r.1 r.2)) ^ (p / (p - 1))) U_V2 :=
      continuousOn_const.mul
        ((hAp_lip.continuous.comp_continuousOn hφ_joint_cont).rpow_const fun r _ =>
          Or.inr (div_pos (lt_trans zero_lt_one hp1) (sub_pos.mpr hp1)).le)
    exact ENNReal.measurable_ofReal.comp
      (measurable_indicator_of_continuousOn_open hU_V2_open (h1.add h2))
  let S_ray_prod : Set (ℝ × Vec3) :=
    {q ∈ Set.Ioo (0 : ℝ) τ_small ×ˢ E₃ | Φ (e_sh q) 1 ∈ Set.Ioo (-V_top) (-ε)}
  have hU_slab_open : IsOpen U_slab :=
    hΦ_smooth.continuousOn.isOpen_inter_preimage hU_open
      (isOpen_Ioo.preimage (coordCLM4 1).continuous)
  have hS_ray_meas : MeasurableSet S_ray_prod := by
    have h1 : S_ray_prod = (Set.Ioo (0 : ℝ) τ_small ×ˢ E₃) ∩ e_sh ⁻¹' U_slab := by
      ext ⟨s, y'⟩
      simp only [S_ray_prod, Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_preimage, U_slab]
      constructor
      · rintro ⟨⟨hs, hy'⟩, hV⟩
        have hyU : e_sh (s, y') ∈ U_sub := by
          rw [graphShearEquiv4_apply]
          exact hray_in_U_all y' hy' s ⟨hs.1, by linarith only [hs.2, hτ_small_le, hτ_pos]⟩
        exact ⟨⟨hs, hy'⟩, ⟨hyU, hV⟩⟩
      · rintro ⟨⟨hs, hy'⟩, ⟨_, hV⟩⟩
        exact ⟨⟨hs, hy'⟩, hV⟩
    rw [h1]
    exact (measurableSet_Ioo.prod hE₃_meas).inter (he_sh_cont.measurable hU_slab_open.measurableSet)
  -- Measurability of coerc_y on U_slab
  have hcoerc_y_cont : ContinuousOn coerc_y U_slab := by
    have hsub : U_slab ⊆ U_sub := fun _ h => h.1
    have hdet_c : ContinuousOn (fun y => |(fderiv ℝ Φ y).det|) U_slab := by
      have hfd_c : ContinuousOn (fderiv ℝ Φ) U_sub :=
        (hΦ_smooth.continuousOn_fderiv_of_isOpen hU_open hle1)
      exact ((ContinuousLinearMap.det : (Vec4 →L[ℝ] Vec4) → ℝ) |> fun _ =>
        (ContinuousLinearMap.continuous_det.comp_continuousOn hfd_c).abs).mono hsub
    have hmap : U_slab.MapsTo Φ (Φ '' U_sub) := fun y hy => ⟨y, hy.1, rfl⟩
    have hden_ne : ∀ y ∈ U_slab,
        (1 + dnBoostQ4 H Φ Φ_inv (Φ y)) * Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)) ≠ 0 := by
      intro y hy
      have h1 : 0 < 1 + dnBoostQ4 H Φ Φ_inv (Φ y) := by
        linarith only [(hqN_nn (Φ y) ⟨y, hy.1, rfl⟩).1]
      exact (mul_pos h1 (Real.sqrt_pos.mpr h1)).ne'
    have hAp_c : ContinuousOn
        (fun y => screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3))))) U_slab := by
      have hsp : ContinuousOn (fun z : Vec4 => (z 1, Y_ext (z 1) (z 0, (z 2, z 3))))
          {z ∈ Φ '' U_sub | z 1 ∈ Set.Ioo (-V_top) (-ε)} := by
        have h1 : ContinuousOn (fun q : ℝ × (ℝ × (ℝ × ℝ)) => (q.1, Y_ext q.1 q.2))
            (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) := continuousOn_fst.prodMk hY_joint_cont
        exact h1.comp continuous_splitSliceVEquiv4.continuousOn
          fun z hz => ⟨hIoo_sub hz.2, trivial⟩
      exact (hAp_lip.continuous.comp_continuousOn
        (hφ_joint_cont.comp hsp fun z hz => ⟨hIoo_sub hz.2, trivial⟩)).comp
        (hΦ_smooth.continuousOn.mono hsub) fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    exact hdet_c.mul
      ((((hWb_cont.comp (hΦ_smooth.continuousOn.mono hsub) hmap).mul
          ((Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.add (hN_cont.comp (hΦ_smooth.continuousOn.mono hsub) hmap))).sub
            continuousOn_const)).div
        ((continuousOn_const.add (hq_cont.comp (hΦ_smooth.continuousOn.mono hsub) hmap)).mul
          (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.add (hq_cont.comp (hΦ_smooth.continuousOn.mono hsub) hmap))))
        hden_ne).mul hAp_c)
  -- For each fixed y' ∈ E₃, 1D ray change of variables over V ∈ Ioo (-V_top) (-ε)
  have h1d_ray : ∀ y' ∈ E₃,
      (∫⁻ V in Set.Ioo (-V_top) (-ε), lhs_joint (V, Y_inf y')) ≤
        ENNReal.ofReal c_coerc⁻¹ *
          (∫⁻ s : ℝ,
            S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) +
        (∫⁻ V in Set.Ioo (-V_top) (-ε), err_joint (V, Y_inf y')) := by
    intro y' hy'
    let ψ : ℝ → ℝ := fun s => Φ (joinTimeSpatial4 (f y' - s) y') 1
    have hΦ1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Φ w 1) U_sub :=
      (coordCLM4 1).contDiff.comp_contDiffOn hΦ_smooth
    have hψ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ_sub),
        HasDerivAt ψ (-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')) s := by
      intro s hs
      have hd : DifferentiableAt ℝ (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y') :=
        ((hΦ1_sm.of_le hle1).contDiffAt
          (hU_open.mem_nhds (hray_in_U_all y' hy' s hs))).differentiableAt one_ne_zero
      exact hasDerivAt_shifted_time hd
    have hψ_cont2 : ContinuousOn ψ (Set.Ioo (0 : ℝ) (2 * τ_sub)) :=
      fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
    have hψ_anti : StrictAntiOn ψ (Set.Ioo (0 : ℝ) (2 * τ_sub)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ_sub)) hψ_cont2 ?_
      intro s hs
      rw [interior_Ioo] at hs
      rw [(hψ_deriv s hs).deriv]
      linarith [(hpos_time _ (hray_in_U_all y' hy' s hs)).2]
    have hIoo_small_sub : Set.Ioo (0 : ℝ) τ_small ⊆ Set.Ioo (0 : ℝ) (2 * τ_sub) :=
      fun s hs => ⟨hs.1, by linarith only [hs.2, hτ_small_le, hτ_pos]⟩
    have hivt : Set.Ioo (-V_top) (-ε) ⊆ ψ '' Set.Ioo (0 : ℝ) τ_small :=
      ray_ivt_slab_subset_image hτ_pos hτ_small_pos hτ_small_le hε_pos hε_lt hψ_cont2
        (hray_E₃ y' hy').2.1 (hray_E₃ y' hy').2.2
    let J_s : Set ℝ := Set.Ioo (0 : ℝ) τ_small ∩ ψ ⁻¹' Set.Ioo (-V_top) (-ε)
    have hJs_open : IsOpen J_s :=
      (hψ_cont2.mono hIoo_small_sub).isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
    have hψ_img_Js : ψ '' J_s = Set.Ioo (-V_top) (-ε) := by
      ext V; constructor
      · rintro ⟨s, ⟨_, hsV⟩, rfl⟩; exact hsV
      · intro hV
        obtain ⟨s, hs, rfl⟩ := hivt hV
        exact ⟨s, ⟨hs, hV⟩, rfl⟩
    have hcov_1d : ∀ g_V : ℝ → ℝ≥0∞,
        (∫⁻ V in Set.Ioo (-V_top) (-ε), g_V V) =
        ∫⁻ s in J_s,
          ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
            g_V (ψ s) := by
      intro g_V
      rw [← hψ_img_Js]
      exact lintegral_image_eq_lintegral_abs_deriv_mul hJs_open.measurableSet
        (fun s hs => (hψ_deriv s (hIoo_small_sub hs.1)).hasDerivWithinAt)
        (hψ_anti.injOn.mono fun s hs => hIoo_small_sub hs.1) g_V
    rw [hcov_1d (fun V => lhs_joint (V, Y_inf y')),
      hcov_1d (fun V => err_joint (V, Y_inf y'))]
    have hpt_Js : ∀ s ∈ J_s,
        ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
          lhs_joint (ψ s, Y_inf y') ≤
        ENNReal.ofReal c_coerc⁻¹ *
          S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y') +
        ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
          err_joint (ψ s, Y_inf y') := by
      intro s ⟨hs, hsV⟩
      have hyU := hray_in_U_all y' hy' s (hIoo_small_sub hs)
      have hpd_pos : 0 < pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y') :=
        (hpos_time _ hyU).2
      have habs_eq : |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| =
          pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y') := by
        rw [abs_neg, abs_of_pos hpd_pos]
      have hV_col : ψ s ∈ Set.Ioo (-H.V_0) 0 := hIoo_sub hsV
      have hmem_UV2 : (ψ s, Y_inf y') ∈ U_V2 := ⟨hV_col, trivial⟩
      have he_eq : e_sh (s, y') = joinTimeSpatial4 (f y' - s) y' :=
        graphShearEquiv4_apply f hf_meas (s, y')
      have hmem_Sray : (s, y') ∈ S_ray_prod := by
        refine ⟨⟨hs, hy'⟩, ?_⟩
        rw [he_eq]; exact hsV
      dsimp only [lhs_joint, err_joint]
      rw [habs_eq, Set.indicator_of_mem hmem_UV2, Set.indicator_of_mem hmem_UV2,
        Set.indicator_of_mem hmem_Sray, he_eq,
        ← ENNReal.ofReal_mul hpd_pos.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_coerc_pos.le),
        ← ENNReal.ofReal_mul hpd_pos.le,
        ← ENNReal.ofReal_add
          (mul_nonneg (inv_nonneg.mpr hc_coerc_pos.le)
            (hcoerc_y_nn _ ⟨hyU, hsV⟩))
          (mul_nonneg hpd_pos.le
            (add_nonneg
              (add_nonneg
                (mul_nonneg hC_mom_nn (mul_nonneg (by linarith [hV_col.2]) (sq_nonneg _)))
                (mul_nonneg (Real.rpow_nonneg hδ_2_pos.le _) (by positivity)))
              (mul_nonneg hδ_2_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _))))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hray := hpt_ray y' hy' s hs
      dsimp only [ψ] at *
      linarith only [hray]
    have hcoerc_s_m : Measurable (fun s : ℝ =>
        ENNReal.ofReal c_coerc⁻¹ *
          S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) := by
      have h1 : Measurable (fun q : ℝ × Vec3 =>
          S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r))) q) :=
        ((ENNReal.measurable_ofReal.comp
          (measurable_indicator_of_continuousOn_open hU_slab_open hcoerc_y_cont)).comp
          he_sh_cont.measurable).indicator hS_ray_meas
      have heq : (fun s : ℝ =>
          S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) =
          fun s : ℝ =>
            S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r)))
              (s, y') := by
        ext s
        by_cases hq : (s, y') ∈ S_ray_prod
        · have hy_sl : e_sh (s, y') ∈ U_slab := by
            refine ⟨?_, hq.2⟩
            rw [graphShearEquiv4_apply]
            exact hray_in_U_all y' hy' s (hIoo_small_sub hq.1.1)
          rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hy_sl]
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      refine measurable_const.mul ?_
      rw [heq]
      exact h1.comp (measurable_id.prodMk measurable_const)
    calc (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
              lhs_joint (ψ s, Y_inf y'))
        ≤ ∫⁻ s in J_s,
            (ENNReal.ofReal c_coerc⁻¹ *
              S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y') +
            ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
              err_joint (ψ s, Y_inf y')) :=
          setLIntegral_mono' hJs_open.measurableSet hpt_Js
      _ = (∫⁻ s in J_s,
            ENNReal.ofReal c_coerc⁻¹ *
              S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) +
          (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
              err_joint (ψ s, Y_inf y')) :=
          lintegral_add_left hcoerc_s_m _
      _ ≤ ENNReal.ofReal c_coerc⁻¹ *
            (∫⁻ s : ℝ,
              S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) +
          (∫⁻ s in J_s,
            ENNReal.ofReal |-pderiv4 0 (fun w => Φ w 1) (joinTimeSpatial4 (f y' - s) y')| *
              err_joint (ψ s, Y_inf y')) := by
          refine add_le_add ?_ le_rfl
          calc (∫⁻ s in J_s,
                  ENNReal.ofReal c_coerc⁻¹ *
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y'))
              ≤ ∫⁻ s : ℝ,
                  ENNReal.ofReal c_coerc⁻¹ *
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y') :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal c_coerc⁻¹ *
                  (∫⁻ s : ℝ,
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) := by
                have hsm : Measurable (fun s : ℝ =>
                    S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) := by
                  have h1 : Measurable (fun q : ℝ × Vec3 =>
                      S_ray_prod.indicator
                        (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r))) q) :=
                    ((ENNReal.measurable_ofReal.comp
                      (measurable_indicator_of_continuousOn_open hU_slab_open hcoerc_y_cont)).comp
                      he_sh_cont.measurable).indicator hS_ray_meas
                  have heq_s : (fun s : ℝ =>
                      S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) =
                      fun s : ℝ => S_ray_prod.indicator
                        (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r))) (s, y') := by
                    ext s
                    by_cases hq : (s, y') ∈ S_ray_prod
                    · have hy_sl : e_sh (s, y') ∈ U_slab := by
                        refine ⟨?_, hq.2⟩
                        rw [graphShearEquiv4_apply]
                        exact hray_in_U_all y' hy' s (hIoo_small_sub hq.1.1)
                      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hy_sl]
                    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
                  rw [heq_s]
                  exact h1.comp (measurable_id.prodMk measurable_const)
                exact lintegral_const_mul _ hsm
  -- Integrate h1d_ray over y' ∈ E₃ and apply Tonelli on both sides
  have hF_coerc_q_m : Measurable (fun q : ℝ × Vec3 =>
      S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_y (e_sh r))) q) := by
    have h1 : Measurable (fun q : ℝ × Vec3 =>
        S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r))) q) :=
      ((ENNReal.measurable_ofReal.comp
        (measurable_indicator_of_continuousOn_open hU_slab_open hcoerc_y_cont)).comp
        he_sh_cont.measurable).indicator hS_ray_meas
    have heq_q : (fun q : ℝ × Vec3 =>
        S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_y (e_sh r))) q) =
        fun q : ℝ × Vec3 =>
          S_ray_prod.indicator (fun r => ENNReal.ofReal (U_slab.indicator coerc_y (e_sh r))) q := by
      ext ⟨s, y'⟩
      by_cases hq : (s, y') ∈ S_ray_prod
      · have hy_sl : e_sh (s, y') ∈ U_slab := by
          refine ⟨?_, hq.2⟩
          rw [graphShearEquiv4_apply]
          exact hray_in_U_all y' hq.1.2 s ⟨hq.1.1.1, by linarith only [hq.1.1.2, hτ_small_le, hτ_pos]⟩
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Set.indicator_of_mem hy_sl]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
    rw [heq_q]; exact h1
  have hpull_coerc :
      (∫⁻ y' in E₃,
        ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) ≤
      ∫⁻ y in U_slab, ENNReal.ofReal (coerc_y y) := by
    have hton :
        (∫⁻ y' in E₃,
          ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) ≤
        ∫⁻ q : ℝ × Vec3, S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_y (e_sh r))) q := by
      calc (∫⁻ y' in E₃,
              ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y'))
          ≤ ∫⁻ y' : Vec3,
              ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y') :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ q : ℝ × Vec3,
              S_ray_prod.indicator (fun r => ENNReal.ofReal (coerc_y (e_sh r))) q := by
            symm
            change (∫⁻ q, _ ∂((volume : Measure ℝ).prod (volume : Measure Vec3))) = _
            exact lintegral_prod_symm _ hF_coerc_q_m.aemeasurable
    have himg_sub : e_sh '' S_ray_prod ⊆ U_slab := by
      rintro _ ⟨⟨s, y'⟩, hq, rfl⟩
      refine ⟨?_, hq.2⟩
      rw [graphShearEquiv4_apply]
      exact hray_in_U_all y' hq.1.2 s ⟨hq.1.1.1, by linarith only [hq.1.1.2, hτ_small_le, hτ_pos]⟩
    calc (∫⁻ y' in E₃,
            ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y'))
        ≤ ∫⁻ q in S_ray_prod, ENNReal.ofReal (coerc_y (e_sh q)) := by
            rw [← lintegral_indicator hS_ray_meas]; exact hton
      _ = ∫⁻ y in e_sh '' S_ray_prod, ENNReal.ofReal (coerc_y y) :=
            hmp_sh.setLIntegral_comp_emb e_sh.measurableEmbedding
              (fun y => ENNReal.ofReal (coerc_y y)) S_ray_prod
      _ ≤ ∫⁻ y in U_slab, ENNReal.ofReal (coerc_y y) :=
            lintegral_mono_set himg_sub
  -- Swap (y', V) on LHS and error integrals via lintegral_prod_symm
  have hlhs_swap :
      (∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, lhs_joint (V, Y_inf y')) =
      ∫⁻ y' in E₃, ∫⁻ V in Set.Ioo (-V_top) (-ε), lhs_joint (V, Y_inf y') := by
    have hm : Measurable (fun q : ℝ × Vec3 => lhs_joint (q.1, Y_inf q.2)) :=
      hlhs_joint_m.comp (measurable_fst.prodMk (hY_inf_meas.comp measurable_snd))
    exact lintegral_lintegral_swap hm.aemeasurable
  have herr_swap :
      (∫⁻ y' in E₃, ∫⁻ V in Set.Ioo (-V_top) (-ε), err_joint (V, Y_inf y')) =
      ∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, err_joint (V, Y_inf y') := by
    have hm : Measurable (fun q : ℝ × Vec3 => err_joint (q.1, Y_inf q.2)) :=
      herr_joint_m.comp (measurable_fst.prodMk (hY_inf_meas.comp measurable_snd))
    exact lintegral_lintegral_swap (hm.comp MeasurableEquiv.prodComm.measurable).aemeasurable
  -- Vitali transfer on each V ∈ Ioo (-V_top) (-ε)
  have hvitali_V : ∀ V ∈ Set.Ioo (-V_top) (-ε),
      (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) ≤
      ENNReal.ofReal (1600 / d₀) * ∫⁻ y' in E₃, lhs_joint (V, Y_inf y') := by
    intro V hV_sl
    have hV : V ∈ Set.Ioo (-H.V_0) 0 := hIoo_sub hV_sl
    obtain ⟨_, _, hGp_int, hFAp_int, _, hvit⟩ :=
      angularCone2_vitali_transfer_le hp1 hp2 ν hJ_comp hJ_ne hd₀_pos hr₀_pos hc₀_pos
        (H.hM_V_ge_one V hV) hΛ_10 hΛ_r0 hdens (hF₀_meas V hV) (hF₀_nn V hV) (hF₀_bdd V hV)
        (fun x _ y _ => (abs_le.mp (hF₀_lip V hV x y)).2)
    have hGp_lint :
        (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) =
        ENNReal.ofReal (∫ y : ℝ × ℝ, screenWeightGp p (φ V y)) :=
      (ofReal_integral_eq_lintegral_ofReal hGp_int
        (Eventually.of_forall fun y => screenWeightGp_nonneg p (φ V y))).symm
    have hν_lint :
        ENNReal.ofReal (∫ y : ℝ × ℝ, F₀ V y * screenWeightAp p (φ V y) ∂ν) =
        ∫⁻ y' in E₃, lhs_joint (V, Y_inf y') := by
      rw [ofReal_integral_eq_lintegral_ofReal hFAp_int
        (Eventually.of_forall fun y =>
          mul_nonneg (hF₀_nn V hV y) (screenWeightAp_nonneg p (φ V y)))]
      have hfn_m : Measurable (fun y : ℝ × ℝ =>
          ENNReal.ofReal (F₀ V y * screenWeightAp p (φ V y))) := by
        obtain ⟨_, _, _, _, _, hφV_lip⟩ :=
          angularCone2_properties hJ_comp hJ_ne
            (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV)))
            (hF₀_nn V hV) (fun w _ => hF₀_bdd V hV w)
        exact ENNReal.measurable_ofReal.comp
          ((hF₀_meas V hV).mul (hAp_lip.comp hφV_lip).continuous.measurable)
      rw [lintegral_map hfn_m hY_inf_meas]
      refine setLIntegral_congr_fun hE₃_meas fun y' _ => ?_
      dsimp only [lhs_joint]
      have hm : (V, Y_inf y') ∈ U_V2 := ⟨hV, trivial⟩
      rw [Set.indicator_of_mem hm]
    rw [hGp_lint, ← hν_lint, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hvit
  -- Bound ∫⁻_{(-V_top, -ε)} ∫⁻_{E₃} err_joint (V, Y_inf y')
  have herr_total :
      (∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, err_joint (V, Y_inf y')) ≤
      ENNReal.ofReal ((volume E₃).toReal *
        (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) +
      ENNReal.ofReal (δ_2 * C_ν) *
        (∫⁻ V in Set.Ioo (-V_top) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
    have hslice_err : ∀ V ∈ Set.Ioo (-V_top) (-ε),
        (∫⁻ y' in E₃, err_joint (V, Y_inf y')) ≤
        ENNReal.ofReal ((volume E₃).toReal *
          (C_mom * ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2) V) +
            δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p)) +
        ENNReal.ofReal (δ_2 * C_ν) *
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
      intro V hV_sl
      have hV : V ∈ Set.Ioo (-H.V_0) 0 := hIoo_sub hV_sl
      let c_V : ℝ := C_mom * ((-V) * (H.M_V V) ^ 2) + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p
      have hc_V_nn : 0 ≤ c_V :=
        add_nonneg (mul_nonneg hC_mom_nn (mul_nonneg (by linarith [hV.2]) (sq_nonneg _)))
          (mul_nonneg (Real.rpow_nonneg hδ_2_pos.le _) (by positivity))
      obtain ⟨hφV_nn, _, _, _, _, hφV_lip⟩ :=
        angularCone2_properties hJ_comp hJ_ne
          (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV)))
          (hF₀_nn V hV) (fun w _ => hF₀_bdd V hV w)
      let g_ap : (ℝ × ℝ) → ℝ≥0∞ := fun y =>
        ENNReal.ofReal ((screenWeightAp p (φ V y)) ^ (p / (p - 1)))
      have hg_ap_m : Measurable g_ap :=
        ENNReal.measurable_ofReal.comp
          (((hAp_lip.comp hφV_lip).continuous.measurable).pow_const _)
      have hsplit : ∀ y' ∈ E₃,
          err_joint (V, Y_inf y') =
          ENNReal.ofReal c_V + ENNReal.ofReal δ_2 * g_ap (Y_inf y') := by
        intro y' _
        dsimp only [err_joint, g_ap, c_V]
        have hm : (V, Y_inf y') ∈ U_V2 := ⟨hV, trivial⟩
        rw [Set.indicator_of_mem hm,
          ENNReal.ofReal_add hc_V_nn
            (mul_nonneg hδ_2_pos.le (Real.rpow_nonneg (screenWeightAp_nonneg _ _) _)),
          ENNReal.ofReal_mul hδ_2_pos.le]
      have h2_le :
          (∫⁻ y' in E₃, ENNReal.ofReal δ_2 * g_ap (Y_inf y')) ≤
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
        have hgy_m : Measurable (fun y' => g_ap (Y_inf y')) := hg_ap_m.comp hY_inf_meas
        rw [lintegral_const_mul _ hgy_m]
        have hmap_eq : (∫⁻ y' in E₃, g_ap (Y_inf y')) = ∫⁻ y, g_ap y ∂ν :=
          (lintegral_map hg_ap_m hY_inf_meas).symm
        rw [hmap_eq]
        calc ENNReal.ofReal δ_2 * ∫⁻ y, g_ap y ∂ν
            ≤ ENNReal.ofReal δ_2 *
                ∫⁻ y, g_ap y ∂(ENNReal.ofReal C_ν • (volume : Measure (ℝ × ℝ))) :=
              mul_le_mul_right (lintegral_mono' hν_le le_rfl) _
          _ = ENNReal.ofReal (δ_2 * C_ν) * ∫⁻ y : ℝ × ℝ, g_ap y ∂volume := by
              rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_mul hδ_2_pos.le]
          _ ≤ ENNReal.ofReal (δ_2 * C_ν) *
                ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume :=
              mul_le_mul_right
                (lintegral_mono fun y =>
                  ENNReal.ofReal_le_ofReal (screenWeightAp_rpow_conj_le_Gp hp1 hp2 (hφV_nn y)))
                _
      calc (∫⁻ y' in E₃, err_joint (V, Y_inf y'))
          = ∫⁻ y' in E₃, (ENNReal.ofReal c_V + ENNReal.ofReal δ_2 * g_ap (Y_inf y')) :=
            setLIntegral_congr_fun hE₃_meas hsplit
        _ = (∫⁻ _ in E₃, ENNReal.ofReal c_V) +
              (∫⁻ y' in E₃, ENNReal.ofReal δ_2 * g_ap (Y_inf y')) :=
            lintegral_add_left measurable_const _
        _ ≤ ENNReal.ofReal ((volume E₃).toReal * c_V) +
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
            refine add_le_add (le_of_eq ?_) h2_le
            rw [setLIntegral_const, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hE₃_fin.ne, mul_comm]
        _ = ENNReal.ofReal ((volume E₃).toReal *
              (C_mom * ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2) V) +
                δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p)) +
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
            rw [Set.indicator_of_mem hV]
    let e1_V : ℝ → ℝ≥0∞ := fun V =>
      ENNReal.ofReal ((volume E₃).toReal *
        (C_mom * ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2) V) +
          δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p))
    have he1_m : Measurable e1_V := by
      have hind_m : Measurable ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2)) :=
        measurable_indicator_of_continuousOn_open isOpen_Ioo
          (continuousOn_id.neg.mul (H.hM_V_cont.pow 2))
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.mul hind_m).add measurable_const))
    have he1_int :
        (∫⁻ V in Set.Ioo (-V_top) (-ε), e1_V V) ≤
        ENNReal.ofReal ((volume E₃).toReal *
          (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) := by
      let m_part : ℝ → ℝ≥0∞ := fun V =>
        ENNReal.ofReal ((volume E₃).toReal * C_mom *
          ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2) V))
      let c_part : ℝ → ℝ≥0∞ := fun _ =>
        ENNReal.ofReal ((volume E₃).toReal * (δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p))
      have hm_part_m : Measurable m_part := by
        have hind_m : Measurable ((Set.Ioo (-H.V_0) 0).indicator (fun r => (-r) * (H.M_V r) ^ 2)) :=
          measurable_indicator_of_continuousOn_open isOpen_Ioo
            (continuousOn_id.neg.mul (H.hM_V_cont.pow 2))
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul hind_m)
      have he1_split : ∀ V ∈ Set.Ioo (-V_top) (-ε), e1_V V = m_part V + c_part V := by
        intro V hV_sl
        have hV := hIoo_sub hV_sl
        dsimp only [e1_V, m_part, c_part]
        rw [Set.indicator_of_mem hV]
        have h1 : 0 ≤ (volume E₃).toReal * C_mom * ((-V) * (H.M_V V) ^ 2) :=
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_mom_nn)
            (mul_nonneg (by linarith [hV.2]) (sq_nonneg _))
        have h2 : 0 ≤ (volume E₃).toReal * (δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p) := by positivity
        rw [← ENNReal.ofReal_add h1 h2]
        congr 1; ring
      have hm_le : (∫⁻ V in Set.Ioo (-V_top) (-ε), m_part V) ≤
          ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) := by
        calc (∫⁻ V in Set.Ioo (-V_top) (-ε), m_part V)
            ≤ ∫⁻ V in Set.Ioo (-H.V_0) 0, m_part V := lintegral_mono_set hIoo_sub
          _ = ∫⁻ V in Set.Ioo (-H.V_0) 0,
                ENNReal.ofReal ((volume E₃).toReal * C_mom * ((-V) * (H.M_V V) ^ 2)) :=
              setLIntegral_congr_fun measurableSet_Ioo fun V hV => by
                dsimp only [m_part]; rw [Set.indicator_of_mem hV]
          _ = ENNReal.ofReal
                (∫ V in Set.Ioo (-H.V_0) 0,
                  ((volume E₃).toReal * C_mom) * ((-V) * (H.M_V V) ^ 2)) := by
              symm
              exact ofReal_integral_eq_lintegral_ofReal
                (H.hM_V_moment.const_mul _)
                ((ae_restrict_iff' measurableSet_Ioo).mpr
                  (Eventually.of_forall fun V hV =>
                    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC_mom_nn)
                      (mul_nonneg (by linarith [hV.2]) (sq_nonneg _))))
          _ = ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) := by
              rw [integral_const_mul]
      have hc_le : (∫⁻ V in Set.Ioo (-V_top) (-ε), c_part V) ≤
          ENNReal.ofReal ((volume E₃).toReal * (δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p) * V_top) := by
        dsimp only [c_part]
        rw [setLIntegral_const, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left (by linarith only [hε_pos]) (by positivity)
      calc (∫⁻ V in Set.Ioo (-V_top) (-ε), e1_V V)
          = ∫⁻ V in Set.Ioo (-V_top) (-ε), (m_part V + c_part V) :=
            setLIntegral_congr_fun measurableSet_Ioo he1_split
        _ = (∫⁻ V in Set.Ioo (-V_top) (-ε), m_part V) +
              (∫⁻ V in Set.Ioo (-V_top) (-ε), c_part V) :=
            lintegral_add_left hm_part_m _
        _ ≤ ENNReal.ofReal ((volume E₃).toReal * C_mom * I_mom) +
              ENNReal.ofReal ((volume E₃).toReal *
                (δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p) * V_top) :=
            add_le_add hm_le hc_le
        _ = ENNReal.ofReal ((volume E₃).toReal *
              (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hGp_V_m : Measurable (fun V : ℝ =>
        ∫⁻ η : ℝ × ℝ,
          ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, η)) ∂volume) := by
      have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
      have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
        measurable_indicator_of_continuousOn_open hU_V2_open hφ_joint_cont
      have hind_eq :
          (fun q : ℝ × (ℝ × ℝ) =>
            ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
          fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
        ext q
        by_cases hq : q ∈ U_V2
        · simp [Set.indicator_of_mem hq]
        · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
          simp [Set.indicator_of_notMem hq, h0]
      have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
        rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
      exact hm_q.lintegral_prod_right'
    have hGp_pull_c :
        (∫⁻ V in Set.Ioo (-V_top) (-ε),
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)) =
        ENNReal.ofReal (δ_2 * C_ν) *
          (∫⁻ V in Set.Ioo (-V_top) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
      have hcongr : ∀ V ∈ Set.Ioo (-V_top) (-ε),
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) =
          (∫⁻ y : ℝ × ℝ,
            ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) ∂volume) := by
        intro V hV
        refine lintegral_congr fun y => ?_
        have hm : (V, y) ∈ U_V2 := ⟨hIoo_sub hV, trivial⟩
        rw [Set.indicator_of_mem hm]
      calc (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume))
          = ∫⁻ V in Set.Ioo (-V_top) (-ε),
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ,
                  ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) ∂volume) :=
            setLIntegral_congr_fun measurableSet_Ioo fun V hV => by rw [hcongr V hV]
        _ = ENNReal.ofReal (δ_2 * C_ν) *
              (∫⁻ V in Set.Ioo (-V_top) (-ε),
                ∫⁻ y : ℝ × ℝ,
                  ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) ∂volume) :=
            lintegral_const_mul _ hGp_V_m
        _ = ENNReal.ofReal (δ_2 * C_ν) *
              (∫⁻ V in Set.Ioo (-V_top) (-ε),
                ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
            congr 1
            exact setLIntegral_congr_fun measurableSet_Ioo fun V hV => (hcongr V hV).symm
    calc (∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, err_joint (V, Y_inf y'))
        ≤ ∫⁻ V in Set.Ioo (-V_top) (-ε),
            (e1_V V + ENNReal.ofReal (δ_2 * C_ν) *
              (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)) :=
          setLIntegral_mono' measurableSet_Ioo hslice_err
      _ = (∫⁻ V in Set.Ioo (-V_top) (-ε), e1_V V) +
            (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)) :=
          lintegral_add_left he1_m _
      _ ≤ ENNReal.ofReal ((volume E₃).toReal *
            (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) +
          ENNReal.ofReal (δ_2 * C_ν) *
            (∫⁻ V in Set.Ioo (-V_top) (-ε),
              ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
          rw [hGp_pull_c]
          exact add_le_add he1_int le_rfl
  -- Final assembly
  have hlhs_V_m : Measurable (fun V : ℝ => ∫⁻ y' in E₃, lhs_joint (V, Y_inf y')) :=
    (hlhs_joint_m.comp (measurable_fst.prodMk (hY_inf_meas.comp measurable_snd))).lintegral_prod_right'
  have hcoerc_y'_m : Measurable (fun y' : Vec3 =>
      ENNReal.ofReal c_coerc⁻¹ *
        (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y'))) :=
    measurable_const.mul (hF_coerc_q_m.lintegral_prod_left')
  have hcoerc_split_eq : ∀ y ∈ U_slab,
      ENNReal.ofReal (coerc_y y) =
      ENNReal.ofReal |(fderiv ℝ Φ y).det| *
        ENNReal.ofReal
          ((Wb (Φ y) *
              (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
              ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
                Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
            screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3))))) := by
    intro y _
    dsimp only [coerc_y]
    exact ENNReal.ofReal_mul (abs_nonneg _)
  calc (∫⁻ V in Set.Ioo (-V_top) (-ε),
          ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)
      ≤ ∫⁻ V in Set.Ioo (-V_top) (-ε),
          ENNReal.ofReal (1600 / d₀) * ∫⁻ y' in E₃, lhs_joint (V, Y_inf y') :=
        setLIntegral_mono' measurableSet_Ioo hvitali_V
    _ = ENNReal.ofReal (1600 / d₀) *
          (∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, lhs_joint (V, Y_inf y')) :=
        lintegral_const_mul _ hlhs_V_m
    _ = ENNReal.ofReal (1600 / d₀) *
          (∫⁻ y' in E₃, ∫⁻ V in Set.Ioo (-V_top) (-ε), lhs_joint (V, Y_inf y')) := by
        rw [hlhs_swap]
    _ ≤ ENNReal.ofReal (1600 / d₀) *
          (∫⁻ y' in E₃,
            (ENNReal.ofReal c_coerc⁻¹ *
              (∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) +
            (∫⁻ V in Set.Ioo (-V_top) (-ε), err_joint (V, Y_inf y')))) :=
        mul_le_mul_right (setLIntegral_mono' hE₃_meas h1d_ray) _
    _ = ENNReal.ofReal (1600 / d₀) *
          ((ENNReal.ofReal c_coerc⁻¹ *
              ∫⁻ y' in E₃,
                ∫⁻ s : ℝ, S_ray_prod.indicator (fun q => ENNReal.ofReal (coerc_y (e_sh q))) (s, y')) +
            (∫⁻ V in Set.Ioo (-V_top) (-ε), ∫⁻ y' in E₃, err_joint (V, Y_inf y'))) := by
        rw [lintegral_add_left hcoerc_y'_m,
          lintegral_const_mul _ hF_coerc_q_m.lintegral_prod_left', herr_swap]
    _ ≤ ENNReal.ofReal (1600 / d₀) *
          ((ENNReal.ofReal c_coerc⁻¹ * ∫⁻ y in U_slab, ENNReal.ofReal (coerc_y y)) +
            (ENNReal.ofReal ((volume E₃).toReal *
              (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) +
              ENNReal.ofReal (δ_2 * C_ν) *
                (∫⁻ V in Set.Ioo (-V_top) (-ε),
                  ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume))) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right hpull_coerc _) herr_total) _
    _ = ENNReal.ofReal K_coerc *
          (∫⁻ y in U_slab,
            ENNReal.ofReal |(fderiv ℝ Φ y).det| *
              ENNReal.ofReal
                ((Wb (Φ y) *
                    (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
                    ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
                      Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
                  screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3)))))) +
        ENNReal.ofReal B_ray +
        ENNReal.ofReal ((1600 / d₀) * δ_2 * C_ν) *
          (∫⁻ V in Set.Ioo (-V_top) (-ε),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) := by
        have hcongr_U :
            (∫⁻ y in U_slab, ENNReal.ofReal (coerc_y y)) =
            ∫⁻ y in U_slab,
              ENNReal.ofReal |(fderiv ℝ Φ y).det| *
                ENNReal.ofReal
                  ((Wb (Φ y) *
                      (Real.sqrt (1 + mat2NormSq (H.γ_ch (Φ y)) (dnShearC4 H (Φ y))) - 1) /
                      ((1 + dnBoostQ4 H Φ Φ_inv (Φ y)) *
                        Real.sqrt (1 + dnBoostQ4 H Φ Φ_inv (Φ y)))) *
                    screenWeightAp p (φ (Φ y 1) (Y_ext (Φ y 1) (Φ y 0, (Φ y 2, Φ y 3))))) :=
          setLIntegral_congr_fun hU_slab_open.measurableSet hcoerc_split_eq
        rw [hcongr_U, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← add_assoc]
        dsimp only [K_coerc, B_ray]
        have h1 : (1600 / d₀) * ((volume E₃).toReal *
            (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top)) =
            (1600 / d₀) * (volume E₃).toReal *
              (C_mom * I_mom + δ_2 ^ (-(p - 1)) * (2 * C_bdiv) ^ p * V_top) := by ring
        have h2 : (1600 / d₀) * (δ_2 * C_ν) = (1600 / d₀) * δ_2 * C_ν := by ring
        rw [h1, h2]


set_option maxHeartbeats 600000 in
open scoped Classical in
/-- **Core Contradiction Theorem (`no_localized_crossing_family_of_curvatureBlowUp4`):**
Under `HasRedshiftCurvatureTailBlowUp4 H` and `IsProperC0W1pLocExtension4 g p g_ext ι` (`1 < p ≤ 2`),
there cannot exist a positive-measure vertical boundary ray family `E₀ ⊆ ball 0 (r_sub / 2)`
(`r_sub ≤ τ_sub / 16`) whose pullbacks on `(0, τ_sub / 2]` remain in a compact interior `(u, θ)`
sub-strip `K_u × K_ang ⊆ H.I_u × H.W_ang`. -/
theorem no_localized_crossing_family_of_curvatureBlowUp4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {r_sub τ_sub : ℝ} (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ fc.r)
    (hτ_pos : 0 < τ_sub) (hτ_le : τ_sub ≤ fc.τ₀) (hr_small : r_sub ≤ τ_sub / 16)
    (hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source)
    {K_u : Set ℝ} (hKu_comp : IsCompact K_u) (hKu_sub : K_u ⊆ H.I_u)
    {K_ang : Set (ℝ × ℝ)} (hKang_comp : IsCompact K_ang) (hKang_sub : K_ang ⊆ H.W_ang)
    {E₀ : Set Vec3} (hE₀_meas : MeasurableSet E₀)
    (hE₀_sub : E₀ ⊆ Metric.ball (0 : Vec3) (r_sub / 2))
    (hE₀_pos : 0 < volume E₀)
    (hE₀_strip : ∀ y' ∈ E₀, ∀ s ∈ Set.Ioc (0 : ℝ) (τ_sub / 2),
      let z := H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - s) y'))
      z 0 ∈ K_u ∧ (z 2, z 3) ∈ K_ang) :
    False := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp1
  -- 1. Extract localized crossing tube at half-depth τ_half := τ_sub / 2 so τ_small ≤ τ_sub / 2
  have hU_half_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * (τ_sub / 2)),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source :=
    fun y hy => hU_in_H y ⟨hy.1, by linarith only [hy.2.1, hτ_pos], hy.2.2⟩
  obtain ⟨u_0, θ_0, δ_u, δ_θ, τ_small, V_late, b_min, b_max, b_bar_min, b_bar_max,
      Ω_lo, Ω_hi, γ_lo, γ_hi, C_K, E₃,
      hδ_u_pos, hδ_θ_pos, hτ_small_pos, hτ_small_le_half,
      hV_late_pos, hV_late_lt, hu4_sub, hθ4_sub,
      hΩ_lo_pos, hΩ_lh, hγ_lo_pos, hγ_lh, hC_K_nn, hsmall_δu,
      hstrip_full, hb_min_pos, hb_lh, hb_bar_min_pos, hbb_lh,
      hE₃_meas, hE₃_sub_E₀, hE₃_pos, hE₃_fin, hray_E₃_full⟩ :=
    exists_localized_crossing_tube4 H h_w1p fc hr_pos hr_le (half_pos hτ_pos)
      ((half_le_self hτ_pos.le).trans hτ_le) hU_half_in_H hKu_comp hKu_sub
      hKang_comp hKang_sub hE₀_meas hE₀_sub hE₀_pos hE₀_strip
  have hb_bar_max_pos : 0 < b_bar_max := lt_of_lt_of_le hb_bar_min_pos hbb_lh
  have hE₃_sub_B : E₃ ⊆ Metric.ball (0 : Vec3) (r_sub / 2) := hE₃_sub_E₀.trans hE₀_sub
  -- 2. Volterra null-shift rectification (Y_ext, Y_0)
  obtain ⟨Y_ext, Y_0, hY_joint_cont, hY_lip, _, _, hY_drift, _, hY_to_Y0,
      hY_bilip, hY_P_inv, hY_shear⟩ :=
    exists_volterra_nullShiftFlow_box2 H hδ_u_pos hδ_θ_pos hC_K_nn hsmall_δu hu4_sub hθ4_sub
      (fun z h0 h1 h23 =>
        ⟨(hstrip_full z h0 h1 h23).2.2.2.1,
         (hstrip_full z h0 h1 h23).2.2.2.2.2.2.1,
         (hstrip_full z h0 h1 h23).2.2.2.2.2.2.2.2⟩)
  -- 3. Terminal label pushforward Y_inf and 2D Lebesgue measure domination ν ≤ C_ν • volume
  have hray_for_push : ∀ y' ∈ E₃,
      (∀ s ∈ Set.Ioc (0 : ℝ) τ_small,
        let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
        let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
        let y := joinTimeSpatial4 (fc.f y' - s) y'
        let z := Φ y
        z 0 ∈ Set.Icc (u_0 - δ_u) (u_0 + δ_u) ∧
        (z 2, z 3) ∈ Metric.closedBall θ_0 δ_θ ∧
        b_min ≤ pderiv4 0 (fun w => Φ w 1) y ∧ pderiv4 0 (fun w => Φ w 1) y ≤ b_max ∧
        2 * (H.Ω_ch z) ^ 2 * pderiv4 0 (fun w => Φ w 0) y ≤ b_bar_max) ∧
      (H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - τ_small) y'))) 1 ≤ -V_late ∧
      Tendsto
        (fun s : ℝ => (H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
          (joinTimeSpatial4 (fc.f y' - s) y'))) 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    intro y' hy'
    obtain ⟨hr1, hr2, hr3⟩ := hray_E₃_full y' hy'
    refine ⟨fun s hs => ?_, hr2, hr3⟩
    obtain ⟨c1, c2, c3, c4, _, c6⟩ := hr1 s hs
    exact ⟨c1, c2, c3, c4, c6⟩
  obtain ⟨Y_inf, C_drift, C_ν, hY_inf_meas, hC_drift_pos, hC_ν_nn,
      _, hY_inf_drift, hν_fin, hν_pos, hν_le⟩ :=
    exists_pushed_crossing_measure_domination4 H h_w1p.toC0 fc hr_pos hr_le hτ_pos hτ_le hU_in_H
      hδ_u_pos hδ_θ_pos hτ_small_pos (hτ_small_le_half.trans (half_le_self hτ_pos.le))
      hV_late_pos hV_late_lt hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn
      hb_min_pos hb_lh hb_bar_max_pos
      (fun z h0 h1 h23 =>
        ⟨(hstrip_full z h0 h1 h23).1, (hstrip_full z h0 h1 h23).2.1,
         (hstrip_full z h0 h1 h23).2.2.1, (hstrip_full z h0 h1 h23).2.2.2.1⟩)
      hE₃_meas hE₃_sub_B hE₃_pos hE₃_fin hray_for_push
      hY_joint_cont hY_lip hY_drift hY_to_Y0
      (fun V hV u hu θ₁ θ₂ => (hY_bilip V hV u hu θ₁ θ₂).1)
  -- 4. Compact positive-measure lower-density subset J ⊆ closedBall θ_0 (2 * δ_θ)
  let ν : Measure (ℝ × ℝ) := (volume.restrict E₃).map Y_inf
  let : IsFiniteMeasure ν := ⟨hν_fin⟩
  obtain ⟨J, d₀, r₀, hJ_comp, hJ_sub_2θ, hJ_vol_pos, hd₀_pos, hr₀_pos, hdens⟩ :=
    exists_compact_lower_density_subset_plane ν (isCompact_closedBall θ_0 (2 * δ_θ)) hν_le hν_pos
  have hJ_ne : J.Nonempty := nonempty_of_measure_ne_zero hJ_vol_pos.ne'
  -- 5. Clamped base-generator shear profile F₀(V, y) and angular cone φ(V, y)
  let c₀ : ℝ := 2 * (C_K + 1)
  obtain ⟨F₀, hc₀_pos, hF₀_cont, hF₀_meas, hF₀_nn, hF₀_bdd, hF₀_lip, hF₀_eq⟩ :=
    clampedBaseShearF0_properties4 H (u_0 := u_0) (θ_0 := θ_0)
      hδ_u_pos hδ_θ_pos hC_K_nn hu4_sub hθ4_sub
      (fun z h0 h1 h23 => by
        have h := (hstrip_full z h0 h1 h23).2.2.2.2.2.2.2.1
        linarith [abs_nonneg (pderiv4 1 H.Ω_ch z)])
  let Λ : ℝ := max (10 * c₀) (10 * c₀ / r₀)
  have hΛ_10 : 10 * c₀ ≤ Λ := le_max_left _ _
  have hΛ_r0 : 10 * c₀ / r₀ ≤ Λ := le_max_right _ _
  have hc₀_le_Λ : c₀ ≤ Λ := (by linarith only [hc₀_pos] : c₀ ≤ 10 * c₀).trans hΛ_10
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hc₀_pos hc₀_le_Λ
  -- 6. Combine 4D slab slice-IBP upper bound with ray-tube Vitali lower bound
  let bT_lo : ℝ := 2 * Ω_lo ^ 2 * b_min
  let bT_hi : ℝ := 2 * Ω_hi ^ 2 * b_max
  have hbT_lo_pos : 0 < bT_lo := by dsimp [bT_lo]; positivity
  have hbT_lh : bT_lo ≤ bT_hi := by
    dsimp [bT_lo, bT_hi]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΩ_lo_pos.le hΩ_lh 2) zero_le_two)
      hb_lh hb_min_pos.le (by positivity)
  obtain ⟨C_bdiv, hC_bdiv_pos, hWb_coerc, hB_slab_fn⟩ :=
    slab_slice_to_collar_jacobian_balance4 H hp1 hp2 h_w1p fc hr_pos hr_le hτ_pos hτ_le hr_small
      hU_in_H (bT_lo := bT_lo) (bT_hi := bT_hi) hδ_u_pos hδ_θ_pos hu4_sub hθ4_sub
      hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hC_K_nn hbT_lo_pos hbT_lh hstrip_full
      hY_joint_cont hY_lip hY_drift
      (fun V hV u hu θ₁ θ₂ => (hY_bilip V hV u hu θ₁ θ₂).1)
      hY_P_inv hY_shear hc₀_pos hc₀_le_Λ hJ_comp hJ_ne
      hF₀_cont hF₀_nn hF₀_bdd hF₀_lip hF₀_eq
  let U_sub := underGraphCollar4 fc.f r_sub (2 * τ_sub)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := fun y hy =>
    ⟨lt_of_lt_of_le hy.1 hr_le, by linarith only [hy.2.1, hτ_le], hy.2.2⟩
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ :=
    (hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))).trans fc.hK_ball
  obtain ⟨hΦ_open, hΦ_targ, _, hΦ_left, _, hΦ_smooth, hΦ_inv_smooth, hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H h_w1p.toC0 fc hU_open hU_sub_col hU_in_H
  have hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub,
      |cMetricInChart4 g_ext fc.c q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ) :=
    fun a b q hq => fc.hM_near q (hU_ball hq) a b
  obtain ⟨K_coerc, hK_coerc_pos, hB_ray_fn⟩ :=
    ray_tube_to_vitali_lower_bound4 H hp1 hp2 fc.hf_zero fc.hf_lip hr_pos hτ_pos hr_small
      hΦ_open hΦ_targ hΦ_left hΦ_smooth hΦ_inv_smooth hM_near hpull_metric hpos_time
      hδ_u_pos hδ_θ_pos hτ_small_pos hτ_small_le_half hV_late_pos hV_late_lt
      hΩ_lo_pos hΩ_lh hγ_lo_pos hγ_lh hb_min_pos hb_lh hb_bar_max_pos hC_bdiv_pos
      (fun z h0 h1 h23 =>
        ⟨(hstrip_full z h0 h1 h23).1, (hstrip_full z h0 h1 h23).2.1,
         (hstrip_full z h0 h1 h23).2.2.1⟩)
      hWb_coerc hE₃_meas hE₃_sub_B hE₃_fin hray_for_push
      hY_joint_cont hY_drift hY_shear hY_inf_meas hC_drift_pos hC_ν_nn hY_inf_drift
      hν_fin hν_le hJ_comp hJ_ne hd₀_pos hr₀_pos hdens hc₀_pos hΛ_10 hΛ_r0
      hF₀_cont hF₀_meas hF₀_nn hF₀_bdd hF₀_lip hF₀_eq
  -- 7. Choose small absorption parameters δ_Y and δ_2
  let δ_Y : ℝ := 1 / (4 * K_coerc * (9600 * δ_u) + 1)
  have hδ_Y_pos : 0 < δ_Y := by dsimp [δ_Y]; positivity
  have hδ_Y_quarter : K_coerc * (δ_Y * (9600 * δ_u)) ≤ (1 / 4 : ℝ) := by
    dsimp [δ_Y]
    rw [show K_coerc * ((1 / (4 * K_coerc * (9600 * δ_u) + 1)) * (9600 * δ_u)) =
      (K_coerc * (9600 * δ_u)) / (4 * K_coerc * (9600 * δ_u) + 1) by ring]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let δ_2 : ℝ := 1 / (4 * (1600 / d₀) * (C_ν + 1))
  have hδ_2_pos : 0 < δ_2 := by dsimp [δ_2]; positivity
  have hδ_2_quarter : (1600 / d₀) * δ_2 * C_ν ≤ (1 / 4 : ℝ) := by
    dsimp [δ_2]
    rw [show (1600 / d₀) * (1 / (4 * (1600 / d₀) * (C_ν + 1))) * C_ν =
      ((1600 / d₀) * C_ν) / (4 * (1600 / d₀) * (C_ν + 1)) by ring]
    rw [div_le_iff₀ (by positivity)]
    have hpos16 : 0 < 1600 / d₀ := by positivity
    nlinarith only [hpos16, hC_ν_nn]
  obtain ⟨B_slab, hB_slab_nn, h_up⟩ := hB_slab_fn δ_Y hδ_Y_pos
  obtain ⟨B_ray, hB_ray_nn, h_lo⟩ := hB_ray_fn δ_2 hδ_2_pos
  let B_tot : ℝ := K_coerc * B_slab + B_ray
  have hB_tot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
  let φ : ℝ → (ℝ × ℝ) → ℝ := fun V y => angularCone2 J (Λ * H.M_V V) (F₀ V) y
  -- 8. Uniform ε-independent bound on I_Gp(ε) for all ε ∈ (0, V_late)
  have hIGp_unif : ∀ {ε : ℝ}, 0 < ε → ε < V_late →
      (∫⁻ V in Set.Ioo (-V_late) (-ε),
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) ≤
      ENNReal.ofReal (2 * B_tot) := by
    intro ε hε_pos hε_lt
    let I_ε : ℝ≥0∞ :=
      ∫⁻ V in Set.Ioo (-V_late) (-ε),
        ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume
    have hIoo_sub : Set.Ioo (-V_late) (-ε) ⊆ Set.Ioo (-H.V_0) 0 := fun V hV =>
      ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, lt_trans hV.2 (neg_lt_zero.mpr hε_pos)⟩
    have hIcc_sub : Set.Icc (-V_late) (-ε) ⊆ Set.Ioo (-H.V_0) 0 := fun V hV =>
      ⟨lt_of_lt_of_le (neg_lt_neg hV_late_lt) hV.1, lt_of_le_of_lt hV.2 (neg_lt_zero.mpr hε_pos)⟩
    -- Prove I_ε < ⊤ on the compact V-subinterval [-V_late, -ε]
    have hIε_lt_top : I_ε < ⊤ := by
      obtain ⟨M_ε, hM_ε_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (H.hM_V_cont.mono hIcc_sub)
      let M_hi : ℝ := max M_ε 1
      have hM_hi_pos : 0 < M_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let R_big : ℝ := 2 * δ_θ + c₀ / Λ
      have hR_big_pos : 0 < R_big := by dsimp [R_big]; positivity
      let B_big : Set (ℝ × ℝ) := Metric.closedBall θ_0 R_big
      have hB_big_meas : MeasurableSet B_big := Metric.isClosed_closedBall.measurableSet
      have hB_big_vol : volume B_big = ENNReal.ofReal (4 * R_big ^ 2) :=
        volume_closedBall_plane θ_0 hR_big_pos.le
      obtain ⟨hGp_mono, _, _, _⟩ := screenWeightGp_properties hp1 hp2
      have hslice_fin : ∀ V ∈ Set.Ioo (-V_late) (-ε),
          (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) ≤
          ENNReal.ofReal (screenWeightGp p (c₀ * M_hi)) * volume B_big := by
        intro V hV_sl
        have hV := hIoo_sub hV_sl
        have hMV_le : H.M_V V ≤ M_hi := by
          have h1 := hM_ε_bd V ⟨hV_sl.1.le, hV_sl.2.le⟩
          rw [Real.norm_of_nonneg (by linarith [H.hM_V_ge_one V hV])] at h1
          exact h1.trans (le_max_left _ _)
        have hpt_y : ∀ y : ℝ × ℝ,
            ENNReal.ofReal (screenWeightGp p (φ V y)) ≤
            B_big.indicator (fun _ => ENNReal.ofReal (screenWeightGp p (c₀ * M_hi))) y := by
          intro y
          by_cases hy : y ∈ B_big
          · rw [Set.indicator_of_mem hy]
            have hφ_le : φ V y ≤ c₀ * M_hi :=
              (angularCone2_le_self_of_global_lip hJ_ne hc₀_le_Λ
                (by linarith [H.hM_V_ge_one V hV]) (hF₀_nn V hV) (hF₀_lip V hV) y).trans
                ((hF₀_bdd V hV y).trans (mul_le_mul_of_nonneg_left hMV_le hc₀_pos.le))
            exact ENNReal.ofReal_le_ofReal (hGp_mono hφ_le)
          · rw [Set.indicator_of_notMem hy]
            have hφ0 : φ V y = 0 := by
              have hMV_pos : 0 < H.M_V V := lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV)
              have hφ_nn_y : 0 ≤ φ V y :=
                (angularCone2_properties hJ_comp hJ_ne (mul_pos hΛ_pos hMV_pos)
                  (hF₀_nn V hV) (fun w _ => hF₀_bdd V hV w)).1 y
              have _ : Nonempty ↥J := hJ_ne.to_subtype
              refine le_antisymm ?_ hφ_nn_y
              dsimp [φ, angularCone2]
              refine ciSup_le fun a => max_le ?_ le_rfl
              have ha_2θ : dist (a : ℝ × ℝ) θ_0 ≤ 2 * δ_θ :=
                Metric.mem_closedBall.mp (hJ_sub_2θ a.2)
              have hy_gt : R_big < dist y θ_0 := not_le.mp (Metric.mem_closedBall.not.mp hy)
              have hdist_ay : c₀ / Λ < dist (a : ℝ × ℝ) y := by
                have htri := dist_triangle y (a : ℝ × ℝ) θ_0
                have hcomm : dist y (a : ℝ × ℝ) = dist (a : ℝ × ℝ) y := dist_comm _ _
                dsimp [R_big] at hy_gt
                linarith only [htri, hcomm, ha_2θ, hy_gt]
              have hFa : F₀ V (a : ℝ × ℝ) ≤ c₀ * H.M_V V := hF₀_bdd V hV (a : ℝ × ℝ)
              have h1 : c₀ ≤ Λ * dist (a : ℝ × ℝ) y := by
                have h' : c₀ < dist (a : ℝ × ℝ) y * Λ := (div_lt_iff₀ hΛ_pos).mp hdist_ay
                linarith only [h', show dist (a : ℝ × ℝ) y * Λ = Λ * dist (a : ℝ × ℝ) y by ring]
              have hmul : c₀ * H.M_V V ≤ Λ * H.M_V V * dist (a : ℝ × ℝ) y := by
                calc c₀ * H.M_V V ≤ (Λ * dist (a : ℝ × ℝ) y) * H.M_V V :=
                      mul_le_mul_of_nonneg_right h1 hMV_pos.le
                  _ = Λ * H.M_V V * dist (a : ℝ × ℝ) y := by ring
              linarith only [hFa, hmul]
            have hGp0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
            rw [hφ0, hGp0, ENNReal.ofReal_zero]
        calc (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)
            ≤ ∫⁻ y : ℝ × ℝ,
                B_big.indicator (fun _ => ENNReal.ofReal (screenWeightGp p (c₀ * M_hi))) y :=
              lintegral_mono hpt_y
          _ = ENNReal.ofReal (screenWeightGp p (c₀ * M_hi)) * volume B_big := by
              rw [lintegral_indicator hB_big_meas, setLIntegral_const]
      calc I_ε
          ≤ ∫⁻ _ in Set.Ioo (-V_late) (-ε),
              (ENNReal.ofReal (screenWeightGp p (c₀ * M_hi)) * volume B_big) :=
            setLIntegral_mono' measurableSet_Ioo hslice_fin
        _ = (ENNReal.ofReal (screenWeightGp p (c₀ * M_hi)) * volume B_big) *
              volume (Set.Ioo (-V_late) (-ε)) :=
            setLIntegral_const _ _
        _ < ⊤ := by
            rw [hB_big_vol, Real.volume_Ioo]
            exact ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
              ENNReal.ofReal_lt_top
    -- Combine h_lo and h_up to absorb (1/4 + 1/4) * I_ε
    have hcomb : I_ε ≤ ENNReal.ofReal B_tot + ENNReal.ofReal (1 / 2 : ℝ) * I_ε := by
      have h1 := h_lo hε_pos hε_lt
      have h2 := h_up hε_pos hε_lt hV_late_lt
      calc I_ε
          ≤ ENNReal.ofReal K_coerc *
              (ENNReal.ofReal B_slab + ENNReal.ofReal (δ_Y * (9600 * δ_u)) * I_ε) +
            ENNReal.ofReal B_ray +
            ENNReal.ofReal ((1600 / d₀) * δ_2 * C_ν) * I_ε :=
            (h1.trans (add_le_add (add_le_add (mul_le_mul_right h2 _) le_rfl) le_rfl))
        _ ≤ (ENNReal.ofReal (K_coerc * B_slab) + ENNReal.ofReal B_ray) +
              (ENNReal.ofReal (1 / 4 : ℝ) * I_ε + ENNReal.ofReal (1 / 4 : ℝ) * I_ε) := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK_coerc_pos.le]
            have hq1 : ENNReal.ofReal (K_coerc * (δ_Y * (9600 * δ_u))) * I_ε ≤
                ENNReal.ofReal (1 / 4 : ℝ) * I_ε := by
              have hle := ENNReal.ofReal_le_ofReal hδ_Y_quarter
              gcongr
            have hq2 : ENNReal.ofReal ((1600 / d₀) * δ_2 * C_ν) * I_ε ≤
                ENNReal.ofReal (1 / 4 : ℝ) * I_ε := by
              have hle := ENNReal.ofReal_le_ofReal hδ_2_quarter
              gcongr
            have hmul_K : ENNReal.ofReal K_coerc * ENNReal.ofReal (δ_Y * (9600 * δ_u)) =
                ENNReal.ofReal (K_coerc * (δ_Y * (9600 * δ_u))) :=
              (ENNReal.ofReal_mul hK_coerc_pos.le).symm
            rw [hmul_K]
            have hre : ∀ (a b c d : ℝ≥0∞), a + b + c + d = (a + c) + (b + d) := by
              intro a b c d; ring
            rw [hre]
            exact add_le_add le_rfl (add_le_add hq1 hq2)
        _ = ENNReal.ofReal B_tot + ENNReal.ofReal (1 / 2 : ℝ) * I_ε := by
            dsimp [B_tot]
            rw [← ENNReal.ofReal_add (mul_nonneg hK_coerc_pos.le hB_slab_nn) hB_ray_nn,
              ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hfin_rhs : ENNReal.ofReal B_tot + ENNReal.ofReal (1 / 2 : ℝ) * I_ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIε_lt_top.ne⟩
    have hreal := ENNReal.toReal_mono hfin_rhs hcomb
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIε_lt_top.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hB_tot_nn,
        ENNReal.toReal_ofReal (by norm_num)] at hreal
    have htoReal_le : I_ε.toReal ≤ 2 * B_tot := by linarith only [hreal]
    change I_ε ≤ ENNReal.ofReal (2 * B_tot)
    rw [← ENNReal.ofReal_toReal hIε_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  -- 9. Monotone convergence ε_n = V_late / (n + 2) → 0 on Ioo (-V_late) 0
  have hφ_joint_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2)
      (Set.Ioo (-H.V_0) 0 ×ˢ Set.univ) :=
    continuousOn_angularCone2_joint hJ_comp hJ_ne hΛ_pos H.hM_V_cont
      (fun V hV => lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV))
      (hF₀_cont.mono (Set.prod_mono_right (Set.subset_univ J)))
  let U_V2 : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-H.V_0) 0 ×ˢ Set.univ
  have hU_V2_open : IsOpen U_V2 := isOpen_Ioo.prod isOpen_univ
  have hGp_V_m : Measurable (fun V : ℝ =>
      ∫⁻ y : ℝ × ℝ,
        ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) ∂volume) := by
    have hGp_m : Measurable (screenWeightGp p) := (screenWeightGp_properties hp1 hp2).1.measurable
    have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
      measurable_indicator_of_continuousOn_open hU_V2_open hφ_joint_cont
    have hind_eq :
        (fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
        fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
      ext q
      by_cases hq : q ∈ U_V2
      · simp [Set.indicator_of_mem hq]
      · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
        simp [Set.indicator_of_notMem hq, h0]
    have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
      rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
    exact hm_q.lintegral_prod_right'
  let g_Gp : ℝ → ℝ≥0∞ := fun V =>
    ∫⁻ y : ℝ × ℝ,
      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) ∂volume
  let ε_seq : ℕ → ℝ := fun n => V_late / ((n : ℝ) + 2)
  have hε_pos_seq : ∀ n : ℕ, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
  have hε_lt_seq : ∀ n : ℕ, ε_seq n < V_late := fun n => by
    dsimp [ε_seq]
    rw [div_lt_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hV_late_pos, hn0]
  let f_seq : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp
  have hseq_mono : Monotone f_seq := by
    intro m n hmn V
    dsimp only [f_seq]
    have hsub_mn : Set.Ioo (-V_late) (-ε_seq m) ⊆ Set.Ioo (-V_late) (-ε_seq n) := by
      intro w hw
      refine ⟨hw.1, lt_of_lt_of_le hw.2 (neg_le_neg ?_)⟩
      dsimp [ε_seq]
      exact div_le_div_of_nonneg_left hV_late_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)
    by_cases hVm : V ∈ Set.Ioo (-V_late) (-ε_seq m)
    · rw [Set.indicator_of_mem hVm, Set.indicator_of_mem (hsub_mn hVm)]
    · rw [Set.indicator_of_notMem hVm]; exact zero_le
  have hseq_iSup_pt : ∀ V : ℝ, (⨆ n : ℕ, f_seq n V) = (Set.Ioo (-V_late) 0).indicator g_Gp V := by
    intro V
    dsimp only [f_seq]
    by_cases hV0 : V ∈ Set.Ioo (-V_late) 0
    · rw [Set.indicator_of_mem hV0]
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · by_cases hn : V ∈ Set.Ioo (-V_late) (-ε_seq n)
        · rw [Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hn]; exact zero_le
      · obtain ⟨N, hN⟩ := exists_nat_gt (V_late / (-V))
        have hV_neg_pos : 0 < -V := neg_pos.mpr hV0.2
        have hVN : V < -ε_seq N := by
          have h1 : V_late / ((N : ℝ) + 2) < -V := by
            rw [div_lt_iff₀ (by positivity)]
            have h' := (div_lt_iff₀ hV_neg_pos).mp hN
            linarith only [h', hV_neg_pos]
          dsimp [ε_seq]; linarith only [h1]
        have hmemN : V ∈ Set.Ioo (-V_late) (-ε_seq N) := ⟨hV0.1, hVN⟩
        calc g_Gp V
            = (Set.Ioo (-V_late) (-ε_seq N)).indicator g_Gp V :=
              (by rw [Set.indicator_of_mem hmemN])
          _ ≤ ⨆ n : ℕ, (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp V :=
              le_iSup (fun n : ℕ => (Set.Ioo (-V_late) (-ε_seq n)).indicator g_Gp V) N
    · rw [Set.indicator_of_notMem hV0]
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      have hnot : V ∉ Set.Ioo (-V_late) (-ε_seq n) := fun h =>
        hV0 ⟨h.1, lt_trans h.2 (neg_lt_zero.mpr (hε_pos_seq n))⟩
      rw [Set.indicator_of_notMem hnot]
  have hIGp_full :
      (∫⁻ V in Set.Ioo (-V_late) 0,
        ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume) ≤
      ENNReal.ofReal (2 * B_tot) := by
    have h1 : (∫⁻ V in Set.Ioo (-V_late) 0, g_Gp V) ≤ ENNReal.ofReal (2 * B_tot) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have heq_sup : (∫⁻ V : ℝ, (Set.Ioo (-V_late) 0).indicator g_Gp V) =
          ∫⁻ V : ℝ, ⨆ n : ℕ, f_seq n V :=
        lintegral_congr fun V => (hseq_iSup_pt V).symm
      rw [heq_sup, lintegral_iSup (fun n => hGp_V_m.indicator measurableSet_Ioo) hseq_mono]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Ioo]
      have hcongr_n : (∫⁻ V in Set.Ioo (-V_late) (-ε_seq n), g_Gp V) =
          ∫⁻ V in Set.Ioo (-V_late) (-ε_seq n),
            ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
        dsimp only [g_Gp]
        refine lintegral_congr fun y => ?_
        have hm : (V, y) ∈ U_V2 :=
          ⟨⟨lt_trans (neg_lt_neg hV_late_lt) hV.1,
            lt_trans hV.2 (neg_lt_zero.mpr (hε_pos_seq n))⟩, trivial⟩
        rw [Set.indicator_of_mem hm]
      rw [hcongr_n]
      exact hIGp_unif (hε_pos_seq n) (hε_lt_seq n)
    refine le_trans ?_ h1
    refine setLIntegral_mono' measurableSet_Ioo fun V hV => ?_
    have hV_col : V ∈ Set.Ioo (-H.V_0) 0 :=
      ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩
    calc (∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume)
        ≤ ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (screenWeightGp p (φ V y)) ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = g_Gp V := by
          dsimp only [g_Gp]
          refine lintegral_congr fun y => ?_
          have hm : (V, y) ∈ U_V2 := ⟨hV_col, trivial⟩
          rw [Set.indicator_of_mem hm]
  -- 10. Deduce ∫⁻_{y ∈ J} ∫⁻_{V ∈ (-V_late, 0)} (F₀ V y)^p < ⊤ and contradict curvature blow-up
  have hF0_J_fin :
      (∫⁻ y in J, ∫⁻ V in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ V y) ^ p)) < ⊤ := by
    have hF0_m : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) q) ^ p)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_indicator_of_continuousOn_open hU_V2_open hF₀_cont).pow_const p)
    have hswap :
        (∫⁻ y in J, ∫⁻ V in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ V y) ^ p)) =
        ∫⁻ V in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ V y) ^ p) := by
      have h1 : (∫⁻ y in J, ∫⁻ V in Set.Ioo (-V_late) 0, ENNReal.ofReal ((F₀ V y) ^ p)) =
          ∫⁻ y in J, ∫⁻ V in Set.Ioo (-V_late) 0,
            ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (V, y)) ^ p) :=
        setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ =>
          setLIntegral_congr_fun measurableSet_Ioo fun V hV => by
            have hm : (V, y) ∈ U_V2 := ⟨⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩, trivial⟩
            rw [Set.indicator_of_mem hm]
      have h2 : (∫⁻ V in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ V y) ^ p)) =
          ∫⁻ V in Set.Ioo (-V_late) 0, ∫⁻ y in J,
            ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (V, y)) ^ p) :=
        setLIntegral_congr_fun measurableSet_Ioo fun V hV =>
          setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ => by
            have hm : (V, y) ∈ U_V2 := ⟨⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩, trivial⟩
            rw [Set.indicator_of_mem hm]
      rw [h1, h2]
      exact lintegral_lintegral_swap (hF0_m.comp MeasurableEquiv.prodComm.measurable).aemeasurable
    rw [hswap]
    have hpt_J : ∀ V ∈ Set.Ioo (-V_late) 0, ∀ y ∈ J,
        ENNReal.ofReal ((F₀ V y) ^ p) ≤
        ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ V y)) := by
      intro V hV y hyJ
      have hV_col : V ∈ Set.Ioo (-H.V_0) 0 := ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩
      obtain ⟨hφV_nn, _, hφV_ge_J, _, _, _⟩ :=
        angularCone2_properties hJ_comp hJ_ne
          (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV_col)))
          (hF₀_nn V hV_col) (fun w _ => hF₀_bdd V hV_col w)
      have hrp : (F₀ V y) ^ p ≤ 2 * (1 + screenWeightGp p (φ V y)) :=
        (Real.rpow_le_rpow (hF₀_nn V hV_col y) (hφV_ge_J y hyJ) hp_pos.le).trans
          (rpow_le_two_mul_one_add_screenWeightGp hp1 hp2 (hφV_nn y))
      have hGp_nn := screenWeightGp_nonneg p (φ V y)
      calc ENNReal.ofReal ((F₀ V y) ^ p)
          ≤ ENNReal.ofReal (2 + 2 * screenWeightGp p (φ V y)) :=
            ENNReal.ofReal_le_ofReal (by linarith only [hrp])
        _ = ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ V y)) := by
            rw [ENNReal.ofReal_add zero_le_two (mul_nonneg zero_le_two hGp_nn),
              ENNReal.ofReal_mul zero_le_two]
    calc (∫⁻ V in Set.Ioo (-V_late) 0, ∫⁻ y in J, ENNReal.ofReal ((F₀ V y) ^ p))
        ≤ ∫⁻ V in Set.Ioo (-V_late) 0,
            (ENNReal.ofReal 2 * volume J +
              ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y))) := by
          refine setLIntegral_mono' measurableSet_Ioo fun V hV => ?_
          have hV_col : V ∈ Set.Ioo (-H.V_0) 0 := ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩
          obtain ⟨_, _, _, _, _, hφV_lip⟩ :=
            angularCone2_properties hJ_comp hJ_ne
              (mul_pos hΛ_pos (lt_of_lt_of_le zero_lt_one (H.hM_V_ge_one V hV_col)))
              (hF₀_nn V hV_col) (fun w _ => hF₀_bdd V hV_col w)
          have hGp_y_m : Measurable (fun y : ℝ × ℝ => ENNReal.ofReal (screenWeightGp p (φ V y))) :=
            ENNReal.measurable_ofReal.comp
              ((screenWeightGp_properties hp1 hp2).1.measurable.comp hφV_lip.continuous.measurable)
          calc (∫⁻ y in J, ENNReal.ofReal ((F₀ V y) ^ p))
              ≤ ∫⁻ y in J,
                  (ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal (screenWeightGp p (φ V y))) :=
                setLIntegral_mono' hJ_comp.isClosed.measurableSet (hpt_J V hV)
            _ = ENNReal.ofReal 2 * volume J +
                  ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y)) := by
                rw [lintegral_add_left measurable_const, setLIntegral_const,
                  lintegral_const_mul _ hGp_y_m]
      _ = (ENNReal.ofReal 2 * volume J) * volume (Set.Ioo (-V_late) 0) +
            ENNReal.ofReal 2 *
              (∫⁻ V in Set.Ioo (-V_late) 0,
                ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y))) := by
          have hGp_J_V_m : Measurable (fun V : ℝ =>
              ∫⁻ y in J,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y))) := by
            have hGp_m : Measurable (screenWeightGp p) :=
              (screenWeightGp_properties hp1 hp2).1.measurable
            have hφ_ind_m : Measurable (U_V2.indicator (fun q => φ q.1 q.2)) :=
              measurable_indicator_of_continuousOn_open hU_V2_open hφ_joint_cont
            have hind_eq :
                (fun q : ℝ × (ℝ × ℝ) =>
                  ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) =
                fun q => ENNReal.ofReal (screenWeightGp p (U_V2.indicator (fun r => φ r.1 r.2) q)) := by
              ext q
              by_cases hq : q ∈ U_V2
              · simp [Set.indicator_of_mem hq]
              · have h0 : screenWeightGp p 0 = 0 := by simp [screenWeightGp, screenWeightAp]
                simp [Set.indicator_of_notMem hq, h0]
            have hm_q : Measurable (fun q : ℝ × (ℝ × ℝ) =>
                ENNReal.ofReal (U_V2.indicator (fun r => screenWeightGp p (φ r.1 r.2)) q)) := by
              rw [hind_eq]; exact ENNReal.measurable_ofReal.comp (hGp_m.comp hφ_ind_m)
            exact hm_q.lintegral_prod_right'
          rw [lintegral_add_left measurable_const, setLIntegral_const]
          congr 1
          have hcongr_J : ∀ V ∈ Set.Ioo (-V_late) 0,
              (∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y))) =
              ∫⁻ y in J,
                ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) := by
            intro V hV
            refine setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun y _ => ?_
            have hm : (V, y) ∈ U_V2 :=
              ⟨⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩, trivial⟩
            rw [Set.indicator_of_mem hm]
          calc (∫⁻ V in Set.Ioo (-V_late) 0,
                  ENNReal.ofReal 2 * ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y)))
              = ∫⁻ V in Set.Ioo (-V_late) 0,
                  ENNReal.ofReal 2 *
                    ∫⁻ y in J,
                      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) :=
                setLIntegral_congr_fun measurableSet_Ioo fun V hV => by rw [hcongr_J V hV]
            _ = ENNReal.ofReal 2 *
                  ∫⁻ V in Set.Ioo (-V_late) 0,
                    ∫⁻ y in J,
                      ENNReal.ofReal (U_V2.indicator (fun q => screenWeightGp p (φ q.1 q.2)) (V, y)) :=
                lintegral_const_mul _ hGp_J_V_m
            _ = ENNReal.ofReal 2 *
                  ∫⁻ V in Set.Ioo (-V_late) 0,
                    ∫⁻ y in J, ENNReal.ofReal (screenWeightGp p (φ V y)) := by
                congr 1
                exact setLIntegral_congr_fun measurableSet_Ioo fun V hV => (hcongr_J V hV).symm
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ_comp.measure_lt_top)
              ENNReal.ofReal_lt_top,
             ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt hIGp_full ENNReal.ofReal_lt_top)⟩
  -- Extract a generator θ_star ∈ J with finite L^p shear on (-V_late, 0) AND curvature blow-up
  have hu0_mem : u_0 ∈ H.I_u :=
    hu4_sub ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
  have hJ_sub_W : J ⊆ H.W_ang :=
    hJ_sub_2θ.trans ((Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos] : 2 * δ_θ ≤ 4 * δ_θ)).trans hθ4_sub)
  have hae_blow_J : ∀ᵐ θ ∂(volume.restrict J),
      ¬ IntegrableOn
          (fun V : ℝ =>
            (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u_0 V θ.1 θ.2))) ^ p)
          (Set.Ioo (-H.V_0) 0) :=
    ae_mono (Measure.restrict_mono hJ_sub_W le_rfl)
      (collar_shear_Lp_blowup_of_curvatureBlowUp H hblow hu0_mem hp1)
  have hfn_y_m : Measurable (fun θ : ℝ × ℝ =>
      ∫⁻ V in Set.Ioo (-V_late) 0,
        ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (V, θ)) ^ p)) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_indicator_of_continuousOn_open hU_V2_open hF₀_cont).pow_const p)).lintegral_prod_left'
  have hF0_J_fin' :
      (∫⁻ θ in J,
        ∫⁻ V in Set.Ioo (-V_late) 0,
          ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (V, θ)) ^ p)) < ⊤ := by
    refine lt_of_eq_of_lt ?_ hF0_J_fin
    refine setLIntegral_congr_fun hJ_comp.isClosed.measurableSet fun θ _ =>
      setLIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
    have hm : (V, θ) ∈ U_V2 := ⟨⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩, trivial⟩
    rw [Set.indicator_of_mem hm]
  have hae_fin_J : ∀ᵐ θ ∂(volume.restrict J),
      (∫⁻ V in Set.Ioo (-V_late) 0,
        ENNReal.ofReal ((U_V2.indicator (fun r => F₀ r.1 r.2) (V, θ)) ^ p)) < ⊤ :=
    ae_lt_top hfn_y_m hF0_J_fin'.ne
  have hae_J_mem : ∀ᵐ θ ∂(volume.restrict J), θ ∈ J :=
    ae_restrict_mem hJ_comp.isClosed.measurableSet
  have hae_all := hae_J_mem.and (hae_blow_J.and hae_fin_J)
  have hpos_meas : volume.restrict J Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]; exact hJ_vol_pos.ne'
  have : (ae (volume.restrict J)).NeBot := ae_neBot.mpr (fun h => hpos_meas (by simp [h]))
  obtain ⟨θ_star, hθ_J, ⟨hθ_not_int, hθ_fin⟩⟩ := hae_all.exists
  -- Show IntegrableOn on (-H.V_0, 0) = Ioc (-H.V_0) (-V_late) ∪ Ioo (-V_late) 0
  let g_sh : ℝ → ℝ := fun V =>
    (screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u_0 V θ_star.1 θ_star.2))) ^ p
  have hg_sh_cont : ContinuousOn g_sh (Set.Ioo (-H.V_0) 0) := by
    have hmk_c : Continuous (fun V : ℝ => mkVec4 u_0 V θ_star.1 θ_star.2) := by
      have heq : (fun V : ℝ => mkVec4 u_0 V θ_star.1 θ_star.2) =
          fun V : ℝ => mkNullVec4 u_0 V θ_star := by
        funext V; exact (mkNullVec4_eq_mkVec4 u_0 V θ_star).symm
      rw [heq]
      exact continuous_mkNullVec4.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hmap_t : (Set.Ioo (-H.V_0) 0).MapsTo
        (fun V : ℝ => mkVec4 u_0 V θ_star.1 θ_star.2) H.c_ch.target := by
      intro V hV
      change mkVec4 u_0 V θ_star.1 θ_star.2 ∈ H.c_ch.target
      rw [← mkNullVec4_eq_mkVec4 u_0 V θ_star, H.htarget_eq, Set.mem_ofPred]
      obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_0 V θ_star
      rw [m0, m1, m2, m3, Prod.mk.eta]
      exact ⟨hu0_mem, hV, hJ_sub_W hθ_J⟩
    have hsum_c : ContinuousOn
        (fun V : ℝ => screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u_0 V θ_star.1 θ_star.2)))
        (Set.Ioo (-H.V_0) 0) :=
      continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((contDiffOn_pderiv4_top 1 H.c_ch.open_target (H.hγ_smooth a b)).continuousOn.comp
            hmk_c.continuousOn hmap_t).abs
    exact hsum_c.rpow_const fun _ _ => Or.inr hp_pos.le
  have hint_top : IntegrableOn g_sh (Set.Ioo (-V_late) 0) := by
    refine ⟨(hg_sh_cont.mono fun V hV =>
        ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩).aestronglyMeasurable measurableSet_Ioo, ?_⟩
    change (∫⁻ V in Set.Ioo (-V_late) 0, ‖g_sh V‖ₑ) < ⊤
    have hθ_3 : θ_star ∈ Metric.closedBall θ_0 (3 * δ_θ) :=
      Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) (hJ_sub_2θ hθ_J)
    refine lt_of_eq_of_lt ?_ hθ_fin
    refine setLIntegral_congr_fun measurableSet_Ioo fun V hV => ?_
    have hV_col : V ∈ Set.Ioo (-H.V_0) 0 := ⟨lt_trans (neg_lt_neg hV_late_lt) hV.1, hV.2⟩
    have hm : (V, θ_star) ∈ U_V2 := ⟨hV_col, trivial⟩
    dsimp only [g_sh]
    rw [Set.indicator_of_mem hm, hF₀_eq V hV_col θ_star hθ_3, mkNullVec4_eq_mkVec4]
    have hnn : 0 ≤ g_sh V :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) p
    exact Real.enorm_eq_ofReal hnn
  have hint_bot : IntegrableOn g_sh (Set.Ioc (-H.V_0) (-V_late)) := by
    have hsub_Ioc : Set.Ioc (-H.V_0) (-V_late) ⊆ Set.Ioo (-H.V_0) 0 := fun V hV =>
      ⟨hV.1, lt_of_le_of_lt hV.2 (neg_lt_zero.mpr hV_late_pos)⟩
    have hdom_bot : IntegrableOn
        (fun V : ℝ => ((C_K + 1) ^ p / V_late) * ((-V) * (H.M_V V) ^ 2))
        (Set.Ioc (-H.V_0) (-V_late)) :=
      (H.hM_V_moment.mono_set hsub_Ioc).const_mul _
    refine hdom_bot.mono'
      ((hg_sh_cont.mono hsub_Ioc).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun V hV_oc => ?_))
    have hV := hsub_Ioc hV_oc
    have hnn : 0 ≤ g_sh V :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) p
    rw [Real.norm_of_nonneg hnn]
    let z := mkNullVec4 u_0 V θ_star
    obtain ⟨m0, m1, m2, m3⟩ := mkNullVec4_apply u_0 V θ_star
    have hz0 : z 0 ∈ Set.Icc (u_0 - 4 * δ_u) (u_0 + 4 * δ_u) := by
      change (mkNullVec4 u_0 V θ_star) 0 ∈ _; rw [m0]
      exact ⟨by linarith only [hδ_u_pos], by linarith only [hδ_u_pos]⟩
    have hz1 : z 1 ∈ Set.Ioo (-H.V_0) 0 := by
      change (mkNullVec4 u_0 V θ_star) 1 ∈ _; rwa [m1]
    have hz23 : (z 2, z 3) ∈ Metric.closedBall θ_0 (4 * δ_θ) := by
      change ((mkNullVec4 u_0 V θ_star) 2, (mkNullVec4 u_0 V θ_star) 3) ∈ _
      rw [m2, m3, Prod.mk.eta]
      exact Metric.closedBall_subset_closedBall (by linarith only [hδ_θ_pos]) (hJ_sub_2θ hθ_J)
    have hbd := (hstrip_full z hz0 hz1 hz23).2.2.2.2.2.2.2.1
    have hm1_eq : z 1 = V := m1
    rw [hm1_eq] at hbd
    have hsh_le : screenMatAbsSum2 (pderivScreenMat4 1 H.γ_ch (mkVec4 u_0 V θ_star.1 θ_star.2)) ≤
        (C_K + 1) * H.M_V V := by
      rw [← mkNullVec4_eq_mkVec4 u_0 V θ_star]
      have hMV_nn : 0 ≤ H.M_V V := by linarith [H.hM_V_ge_one V hV]
      have hs2 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 2 (pderivScreenMat4 1 H.γ_ch) z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs3 : 0 ≤ screenMatAbsSum2 (pderivScreenMat4 3 (pderivScreenMat4 1 H.γ_ch) z) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h0 : 0 ≤ |pderiv4 1 H.Ω_ch z| := abs_nonneg _
      dsimp [z] at hbd
      nlinarith only [hbd, h0, hs2, hs3, hMV_nn]
    have hMV_ge1 : 1 ≤ H.M_V V := H.hM_V_ge_one V hV
    have hMV_p_le : (H.M_V V) ^ p ≤ (H.M_V V) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hMV_ge1 hp2).trans_eq (Real.rpow_two _)
    have hV_ge : V_late ≤ -V := by linarith only [hV_oc.2]
    calc g_sh V
        ≤ ((C_K + 1) * H.M_V V) ^ p :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            hsh_le hp_pos.le
      _ = (C_K + 1) ^ p * (H.M_V V) ^ p :=
          Real.mul_rpow (by positivity) (by linarith only [hMV_ge1])
      _ ≤ (C_K + 1) ^ p * (H.M_V V) ^ 2 :=
          mul_le_mul_of_nonneg_left hMV_p_le (by positivity)
      _ ≤ (C_K + 1) ^ p * ((-V / V_late) * (H.M_V V) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (sq_nonneg _) (by rw [one_le_div hV_late_pos]; exact hV_ge))
            (by positivity)
      _ = ((C_K + 1) ^ p / V_late) * ((-V) * (H.M_V V) ^ 2) := by ring
  have hunion : Set.Ioc (-H.V_0) (-V_late) ∪ Set.Ioo (-V_late) 0 = Set.Ioo (-H.V_0) 0 :=
    Set.Ioc_union_Ioo_eq_Ioo (neg_lt_neg hV_late_lt).le (neg_lt_zero.mpr hV_late_pos)
  apply hθ_not_int; rw [← hunion]; exact hint_bot.union hint_top

/-- **Main Theorem 1A (One-Sided Unpolarized Cauchy-Horizon Curvature-Driven `C⁰ ∩ W^{1,s}_{loc}`
Neighborhood-Confined Collar Boundary Obstruction for Every `1 < s < ∞`, Including `s = 2`):**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Hausdorff Lorentzian manifold satisfying
`HasCompactCausalDiamonds4 g T` and equipped with a one-sided unpolarized Cauchy-horizon collar
`H : OneSidedCauchyHorizonCollar4 g T` satisfying `HasRedshiftCurvatureTailBlowUp4 H`. Then for
every finite `s > 1` (in particular `s = 2`, `C⁰ ∩ W^{1,2}_{loc}`) and every proper `C⁰ ∩ W^{1,s}_{loc}`
Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into any connected Hausdorff smooth
four-manifold `(M_ext, g_ext)` (with no symmetry and no field equation imposed on `(M_ext, g_ext)`),
no point of `futureBoundary4 g T g_ext ι` admits an open ambient neighborhood `U_ext` whose entire
pullback `ι ⁻¹' U_ext` lies in a compact longitudinal-angular sub-strip `K_u × (-H.V_0, 0) × K_ang`
of `H` (`cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅`). -/
theorem cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hext : IsProperC0W1pLocExtension4 g s g_ext ι) :
    cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p_ext ⟨hp_fb, U_ext, K_u, K_ang, hU_ext_open, hp_in_U,
    hKu_comp, hKu_sub, hKang_comp, hKang_sub, hpull_strip⟩
  let p : ℝ := min s 2
  have hp1 : 1 < p := lt_min hs_gt1 one_lt_two
  have hp2 : p ≤ 2 := min_le_right s 2
  have h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι :=
    hext.mono_exponent hp1.le (min_le_left s 2)
  obtain ⟨fc⟩ := exists_firstExitGraphChart4 h_w1p.toC0 hdiam hp_fb
  -- Find R_U ∈ (0, fc.R₀] so ball 0 R_U ⊆ fc.c.symm ⁻¹' U_ext
  have h0_targ : (0 : Vec4) ∈ fc.c.target :=
    fc.hball_target (Metric.mem_ball_self fc.hR₀_pos)
  have hcsymm_0 : fc.c.symm (0 : Vec4) = p_ext := by
    rw [← fc.hc_zero, fc.c.left_inv fc.hp_src]
  have hopen_pre : IsOpen (fc.c.target ∩ fc.c.symm ⁻¹' U_ext) :=
    fc.c.continuousOn_symm.isOpen_inter_preimage fc.c.open_target hU_ext_open
  have h0_pre : (0 : Vec4) ∈ fc.c.target ∩ fc.c.symm ⁻¹' U_ext := by
    refine ⟨h0_targ, ?_⟩
    change fc.c.symm 0 ∈ U_ext
    rwa [hcsymm_0]
  obtain ⟨R_0, hR_0_pos, hR_0_sub⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_pre
  let R_U : ℝ := min fc.R₀ R_0
  have hR_U_pos : 0 < R_U := lt_min fc.hR₀_pos hR_0_pos
  let τ_sub : ℝ := min fc.τ₀ (R_U / 6)
  have hτ_pos : 0 < τ_sub := lt_min fc.hτ₀_pos (by positivity)
  have hτ_le : τ_sub ≤ fc.τ₀ := min_le_left _ _
  have hτ_RU : τ_sub ≤ R_U / 6 := min_le_right _ _
  let r_sub : ℝ := min fc.r (τ_sub / 16)
  have hr_pos : 0 < r_sub := lt_min fc.hr_pos (by positivity)
  have hr_le : r_sub ≤ fc.r := min_le_left _ _
  have hr_small : r_sub ≤ τ_sub / 16 := min_le_right _ _
  have hsub_in_Uext : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      fc.c.symm y ∈ U_ext ∧ y ∈ (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).target := by
    intro y hy
    have hy'_lt : ‖spatialProj4 y‖ < r_sub := by simpa [dist_zero_right] using hy.1
    have hlip := fc.hf_lip.dist_le_mul (spatialProj4 y) 0
    rw [fc.hf_zero, Real.dist_eq, sub_zero, dist_zero_right, NNReal.coe_two] at hlip
    have hf_abs : |fc.f (spatialProj4 y)| ≤ τ_sub / 8 := by
      linarith [hlip, hy'_lt, hr_small, hr_pos]
    have hy0_abs : |y 0| < 2 * τ_sub + τ_sub / 8 := by
      rw [abs_lt]
      have hf1 := (abs_le.mp hf_abs).1
      have hf2 := (abs_le.mp hf_abs).2
      exact ⟨by linarith only [hy.2.1, hf1, hτ_pos], by linarith only [hy.2.2, hf2, hτ_pos]⟩
    have hy_norm : ‖y‖ < R_U := by
      have hdecomp : y = joinTimeSpatial4 (y 0) (spatialProj4 y) :=
        (joinTimeSpatial4_spatialProj4 y).symm
      have h1 : ‖joinTimeSpatial4 (y 0) (spatialProj4 y)‖ ≤ |y 0| + ‖spatialProj4 y‖ := by
        have heq_add : joinTimeSpatial4 (y 0) (spatialProj4 y) =
            (y 0) • basisVec4 0 + joinTimeSpatial4 0 (spatialProj4 y) := by
          ext i; fin_cases i <;> simp [joinTimeSpatial4, basisVec4_apply]
        have hsp_norm : ‖joinTimeSpatial4 0 (spatialProj4 y)‖ = ‖spatialProj4 y‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_four, Fin.sum_univ_three, joinTimeSpatial4, spatialProj4]
        calc ‖joinTimeSpatial4 (y 0) (spatialProj4 y)‖
            ≤ ‖(y 0) • basisVec4 0‖ + ‖joinTimeSpatial4 0 (spatialProj4 y)‖ := by
              rw [heq_add]; exact norm_add_le _ _
          _ ≤ |y 0| + ‖spatialProj4 y‖ := by
              rw [hsp_norm, norm_smul, Real.norm_eq_abs]
              have hb0 : ‖basisVec4 0‖ = 1 := by
                rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
                simp [basisVec4]
              rw [hb0, mul_one]
      rw [← hdecomp] at h1
      linarith only [h1, hy0_abs, hy'_lt, hr_small, hτ_RU, hτ_pos]
    have hy_ball0 : y ∈ Metric.ball (0 : Vec4) R_0 :=
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using lt_of_lt_of_le hy_norm (min_le_right _ _))
    have hy_Uext : fc.c.symm y ∈ U_ext := (hR_0_sub hy_ball0).2
    have hy_col_big : y ∈ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) :=
      ⟨lt_of_lt_of_le hy.1 hr_le, by linarith only [hy.2.1, hτ_le], hy.2.2⟩
    have hy_cp : y ∈ (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).target :=
      ⟨(hR_0_sub hy_ball0).1, fc.hU_range hy_col_big⟩
    exact ⟨hy_Uext, hy_cp⟩
  have hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source := by
    intro y hy
    obtain ⟨hy_Uext, hy_cp⟩ := hsub_in_Uext y hy
    have hι_eq := pullbackChart4_symm_ι h_w1p.toC0 fc.c fc.hc_atlas fc.x_def hy_cp
    exact (hpull_strip _ (hι_eq.symm ▸ hy_Uext)).1
  let E₀ : Set Vec3 := Metric.ball (0 : Vec3) (r_sub / 2)
  have hE₀_pos : 0 < volume E₀ := Metric.measure_ball_pos volume 0 (half_pos hr_pos)
  have hE₀_strip : ∀ y' ∈ E₀, ∀ s ∈ Set.Ioc (0 : ℝ) (τ_sub / 2),
      let z := H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - s) y'))
      z 0 ∈ K_u ∧ (z 2, z 3) ∈ K_ang := by
    intro y' hy' s hs
    let y := joinTimeSpatial4 (fc.f y' - s) y'
    have hy_sub : y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub) := by
      have hyB : ‖y'‖ < r_sub / 2 := by simpa [E₀, Metric.mem_ball, dist_zero_right] using hy'
      refine ⟨?_, ?_, ?_⟩
      · simp [y, dist_zero_right]; linarith only [hyB, hr_pos]
      · simp [y]; linarith only [hs.2, hτ_pos]
      · simp [y]; linarith only [hs.1]
    obtain ⟨hy_Uext, hy_cp⟩ := hsub_in_Uext y hy_sub
    have hι_eq := pullbackChart4_symm_ι h_w1p.toC0 fc.c fc.hc_atlas fc.x_def hy_cp
    have hp_st := hpull_strip _ (hι_eq.symm ▸ hy_Uext)
    exact ⟨hp_st.2.1, hp_st.2.2⟩
  exact no_localized_crossing_family_of_curvatureBlowUp4 H hblow hp1 hp2 h_w1p fc
    hr_pos hr_le hτ_pos hτ_le hr_small hU_in_H hKu_comp hKu_sub hKang_comp hKang_sub
    Metric.isOpen_ball.measurableSet Subset.rfl hE₀_pos hE₀_strip

private lemma c2_Ioi_deriv_props {u_min : ℝ} {U_aff : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U_aff (Set.Ioi u_min)) :
    (∀ u > u_min, DifferentiableAt ℝ U_aff u) ∧
    (∀ u > u_min, DifferentiableAt ℝ (deriv U_aff) u) ∧
    ContinuousOn U_aff (Set.Ioi u_min) ∧
    ContinuousOn (deriv U_aff) (Set.Ioi u_min) ∧
    ContinuousOn (deriv (deriv U_aff)) (Set.Ioi u_min) := by
  have hd1 : ContDiffOn ℝ 1 (deriv U_aff) (Set.Ioi u_min) := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ U_aff) (Set.Ioi u_min) :=
      hU.fderiv_of_isOpen isOpen_Ioi (by norm_num)
    exact hf1.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have hd2 : ContDiffOn ℝ 0 (deriv (deriv U_aff)) (Set.Ioi u_min) := by
    have hf2 : ContDiffOn ℝ 0 (fderiv ℝ (deriv U_aff)) (Set.Ioi u_min) :=
      hd1.fderiv_of_isOpen isOpen_Ioi (by norm_num)
    exact hf2.clm_apply (contDiffOn_const (c := (1 : ℝ)))
  refine ⟨?_, ?_, hU.continuousOn, hd1.continuousOn, hd2.continuousOn⟩
  · intro u hu
    exact ((hU.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (isOpen_Ioi.mem_nhds hu)).differentiableAt one_ne_zero
  · intro u hu
    exact (hd1.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt one_ne_zero

private lemma pderiv4_zero_comp_real {g_fn : ℝ → ℝ} {u_fn : Vec4 → ℝ} {y : Vec4}
    (hg : DifferentiableAt ℝ g_fn (u_fn y)) (hu : DifferentiableAt ℝ u_fn y) :
    pderiv4 0 (fun q => g_fn (u_fn q)) y = deriv g_fn (u_fn y) * pderiv4 0 u_fn y := by
  change (fderiv ℝ (g_fn ∘ u_fn) y) (basisVec4 0) = _
  rw [fderiv_comp y hg hu, ContinuousLinearMap.comp_apply]
  have h1 : (fderiv ℝ u_fn y) (basisVec4 0) = (pderiv4 0 u_fn y) • (1 : ℝ) := by
    simp [pderiv4]
  rw [h1, map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma pderiv4_mul_any {f₁ f₂ : Vec4 → ℝ} {y : Vec4}
    (h1 : DifferentiableAt ℝ f₁ y) (h2 : DifferentiableAt ℝ f₂ y) (α : Fin 4) :
    pderiv4 α (fun q => f₁ q * f₂ q) y =
      pderiv4 α f₁ y * f₂ y + f₁ y * pderiv4 α f₂ y := by
  unfold pderiv4
  rw [(h1.hasFDerivAt.fun_mul h2.hasFDerivAt).fderiv]
  simp
  ring

private lemma chartMetricDerivSumPub4_row0_bounds (g_chart : Sym2Field4) (y : Vec4) :
    (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) ≤ chartMetricDerivSumPub4 g_chart y ∧
    (∑ σ : Fin 4, |pderiv4 σ (fun q => g_chart q 0 0) y|) ≤ chartMetricDerivSumPub4 g_chart y := by
  dsimp [chartMetricDerivSumPub4]
  refine ⟨?_, ?_⟩
  · have hA : (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) ≤
        ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q μ ν) y| :=
      Finset.single_le_sum
        (f := fun μ : Fin 4 => ∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q μ ν) y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    exact hA.trans (Finset.single_le_sum
      (f := fun σ : Fin 4 => ∑ μ : Fin 4, ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q μ ν) y|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ 0))
  · refine Finset.sum_le_sum fun σ _ => ?_
    have hA : |pderiv4 σ (fun q => g_chart q 0 0) y| ≤
        ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q 0 ν) y| :=
      Finset.single_le_sum
        (f := fun ν : Fin 4 => |pderiv4 σ (fun q => g_chart q 0 ν) y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
    exact hA.trans (Finset.single_le_sum
      (f := fun μ : Fin 4 => ∑ ν : Fin 4, |pderiv4 σ (fun q => g_chart q μ ν) y|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0))

set_option maxHeartbeats 400000 in
/-- Pointwise incoming-Koszul log-derivative and angular-velocity bounds for
`B_fn(q) = U_aff'(Φ(q)_0) * ∂_0(Φ_0)(q)` under `IsGlobalOneSidedCauchyHorizon4 H`. -/
lemma global_ray_logDeriv_bound4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hglob : IsGlobalOneSidedCauchyHorizon4 H)
    {U_sub : Set Vec4} (hU_open : IsOpen U_sub)
    {Φ Φ_inv : Vec4 → Vec4}
    (hΦ_open : IsOpen (Φ '' U_sub))
    (hΦ_targ : Φ '' U_sub ⊆ H.c_ch.target)
    (hΦ_left : ∀ q ∈ U_sub, Φ_inv (Φ q) = q)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_sub)
    (hΦ_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_inv (Φ '' U_sub))
    {g_chart : Sym2Field4}
    (hg_symm : ∀ q μ ν, g_chart q μ ν = g_chart q ν μ)
    (hM_near : ∀ a b : Fin 4, ∀ q ∈ U_sub, |g_chart q a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hpull_metric : ∀ q ∈ U_sub, ∀ a b : Fin 4,
      g_chart q a b = ∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 a (fun w => Φ w α) q *
          oneSidedDoubleNullMetricMat4 (H.Ω_ch (Φ q)) (H.γ_ch (Φ q)) (H.b_shift (Φ q)) α β *
          pderiv4 b (fun w => Φ w β) q)
    (hpos_time : ∀ q ∈ U_sub, 0 < pderiv4 0 (fun w => Φ w 0) q ∧ 0 < pderiv4 0 (fun w => Φ w 1) q)
    {y : Vec4} (hyU : y ∈ U_sub) :
    let B_fn : Vec4 → ℝ := fun q => deriv hglob.U_aff (Φ q 0) * pderiv4 0 (fun w => Φ w 0) q
    let C_glob : ℝ := 3 * hglob.C_global + 2 * hglob.C_global ^ 5 + 5
    0 < B_fn y ∧
    DifferentiableAt ℝ B_fn y ∧
    pderiv4 0 B_fn y =
      deriv (deriv hglob.U_aff) (Φ y 0) * (pderiv4 0 (fun w => Φ w 0) y) ^ 2 +
        deriv hglob.U_aff (Φ y 0) * pderiv4 0 (fun q => pderiv4 0 (fun w => Φ w 0) q) y ∧
    |pderiv4 0 B_fn y| / B_fn y ≤
      C_glob * (deriv hglob.U_aff (Φ y 0) * pderiv4 0 (fun w => Φ w 0) y /
          (hglob.U_aff (Φ y 0)) ^ 2 +
        H.M_V (Φ y 1) * pderiv4 0 (fun w => Φ w 1) y +
        chartMetricDerivSumPub4 g_chart y) ∧
    |pderiv4 0 (fun w => Φ w 2) y| ≤
      (hglob.C_global + 2 * hglob.C_global ^ 3) * pderiv4 0 (fun w => Φ w 0) y +
        pderiv4 0 (fun w => Φ w 1) y ∧
    |pderiv4 0 (fun w => Φ w 3) y| ≤
      (hglob.C_global + 2 * hglob.C_global ^ 3) * pderiv4 0 (fun w => Φ w 0) y +
        pderiv4 0 (fun w => Φ w 1) y := by
  intro B_fn C_glob
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hle2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨hU_diff, hdU_diff, _, _, _⟩ := c2_Ioi_deriv_props hglob.hU_smooth
  let G_DN : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    oneSidedDoubleNullMetricMat4 (H.Ω_ch q) (H.γ_ch q) (H.b_shift q)
  have hz_t : Φ y ∈ H.c_ch.target := hΦ_targ ⟨y, hyU, rfl⟩
  have hz_prod := H.htarget_eq ▸ hz_t
  have hz0 : hglob.u_min < Φ y 0 := by
    have hmem : Φ y 0 ∈ H.I_u := hz_prod.1
    rwa [hglob.hI_u_eq, Set.mem_Ioi] at hmem
  have hz1 : Φ y 1 ∈ Set.Ioo (-H.V_0) 0 := hz_prod.2.1
  let v : Fin 4 → ℝ := fun β => pderiv4 0 (fun w => Φ w β) y
  let w_scr : Fin 2 → ℝ := fun a => v (if a = 0 then 2 else 3) - H.b_shift (Φ y) a * v 0
  have hv0_pos : 0 < v 0 := (hpos_time y hyU).1
  have hv1_pos : 0 < v 1 := (hpos_time y hyU).2
  have hΩ_pos : 0 < H.Ω_ch (Φ y) := H.Ω_ch_pos hz_t
  have hU_pos : 0 < hglob.U_aff (Φ y 0) := hglob.hU_pos _ hz0
  have hdU_pos : 0 < deriv hglob.U_aff (Φ y 0) := hglob.hdU_pos _ hz0
  have hC_nn : 0 ≤ hglob.C_global := hglob.hC_global_nn
  have hMV_ge1 : 1 ≤ H.M_V (Φ y 1) := H.hM_V_ge_one _ hz1
  have hB_pos : 0 < B_fn y := mul_pos hdU_pos hv0_pos
  have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ y := hΦ_smooth.contDiffAt (hU_open.mem_nhds hyU)
  have hΦ0_c2 : ContDiffAt ℝ 2 (fun r => Φ r 0) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff (n := 2)).contDiffAt.comp y
      (hΦ_at.of_le hle2)
  have hu_fn_d : DifferentiableAt ℝ (fun r => Φ r 0) y :=
    (hΦ0_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hΦ0_d : DifferentiableAt ℝ (fun q => pderiv4 0 (fun r => Φ r 0) q) y :=
    (contDiffAt_pderiv4 (n := 1) 0 hΦ0_c2 (by norm_num)).differentiableAt one_ne_zero
  have hdU_comp_d : DifferentiableAt ℝ (fun q => deriv hglob.U_aff (Φ q 0)) y := by
    simpa only [Function.comp_def] using (hdU_diff (Φ y 0) hz0).comp y hu_fn_d
  have hB_diff : DifferentiableAt ℝ B_fn y := hdU_comp_d.fun_mul hΦ0_d
  have hp0_B : pderiv4 0 B_fn y =
      deriv (deriv hglob.U_aff) (Φ y 0) * (v 0) ^ 2 +
        deriv hglob.U_aff (Φ y 0) * pderiv4 0 (fun q => pderiv4 0 (fun w => Φ w 0) q) y := by
    dsimp only [B_fn, v]
    rw [pderiv4_mul_any hdU_comp_d hΦ0_d 0,
      pderiv4_zero_comp_real (hdU_diff (Φ y 0) hz0) hu_fn_d]
    ring
  -- Null/screen bounds from g_{00} < 0
  have hg00_lt : g_chart y 0 0 < 0 := by
    have h0 := (abs_le.mp (hM_near 0 0 y hyU)).2
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    linarith
  have hg00_eq : g_chart y 0 0 =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1 +
        ∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a * w_scr b := by
    rw [hpull_metric y hyU 0 0]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, oneSidedDoubleNullMetricMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.isValue, one_ne_zero]
    dsimp only [v, w_scr]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    ring
  have hγw_le : (∑ a : Fin 2, ∑ b : Fin 2, H.γ_ch (Φ y) a b * w_scr a * w_scr b) ≤
      4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1 := by linarith only [hg00_lt, hg00_eq]
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, _hc7, hc8⟩ := hglob.hglobal_ray (Φ y) hz_t
  have hw_sq_le : w_scr 0 ^ 2 + w_scr 1 ^ 2 ≤ 4 * hglob.C_global ^ 3 * v 0 * v 1 := by
    have h1 : w_scr 0 ^ 2 + w_scr 1 ^ 2 ≤
        hglob.C_global * (4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1) :=
      (hc5 w_scr).trans (mul_le_mul_of_nonneg_left hγw_le hC_nn)
    have hΩ_sq : (H.Ω_ch (Φ y)) ^ 2 ≤ hglob.C_global ^ 2 := by nlinarith only [hΩ_pos, hc6]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΩ_sq hC_nn) (by positivity : 0 ≤ 4 * v 0 * v 1)
    linarith only [h1, show hglob.C_global * (4 * (H.Ω_ch (Φ y)) ^ 2 * v 0 * v 1) ≤
      4 * hglob.C_global ^ 3 * v 0 * v 1 by linarith only [hm]]
  have hw_lin : ∀ a : Fin 2, |w_scr a| ≤ 2 * hglob.C_global ^ 3 * v 0 + v 1 := by
    intro a
    have ha_sq : (w_scr a) ^ 2 ≤ w_scr 0 ^ 2 + w_scr 1 ^ 2 := by
      fin_cases a <;> simp <;> positivity
    have hsq : (w_scr a) ^ 2 ≤ (2 * hglob.C_global ^ 3 * v 0 + v 1) ^ 2 := by
      have hdiff : 0 ≤ (2 * hglob.C_global ^ 3 * v 0) ^ 2 + (v 1) ^ 2 := by positivity
      linarith only [ha_sq, hw_sq_le,
        show (2 * hglob.C_global ^ 3 * v 0 + v 1) ^ 2 =
          4 * hglob.C_global ^ 3 * v 0 * v 1 +
            ((2 * hglob.C_global ^ 3 * v 0) ^ 2 + (v 1) ^ 2) by ring, hdiff]
    exact abs_le_of_sq_le4 (by positivity) hsq
  have hv2_bd : |v 2| ≤ (hglob.C_global + 2 * hglob.C_global ^ 3) * v 0 + v 1 := by
    have hdec : v 2 = H.b_shift (Φ y) 0 * v 0 + w_scr 0 := by dsimp [w_scr]; ring
    have hb0 : |H.b_shift (Φ y) 0| ≤ hglob.C_global :=
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) hc4
    rw [hdec]
    calc |H.b_shift (Φ y) 0 * v 0 + w_scr 0|
        ≤ |H.b_shift (Φ y) 0 * v 0| + |w_scr 0| := abs_add_le _ _
      _ = |H.b_shift (Φ y) 0| * v 0 + |w_scr 0| := by rw [abs_mul, abs_of_pos hv0_pos]
      _ ≤ hglob.C_global * v 0 + (2 * hglob.C_global ^ 3 * v 0 + v 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hb0 hv0_pos.le) (hw_lin 0)
      _ = (hglob.C_global + 2 * hglob.C_global ^ 3) * v 0 + v 1 := by ring
  have hv3_bd : |v 3| ≤ (hglob.C_global + 2 * hglob.C_global ^ 3) * v 0 + v 1 := by
    have hdec : v 3 = H.b_shift (Φ y) 1 * v 0 + w_scr 1 := by dsimp [w_scr]; ring
    have hb1 : |H.b_shift (Φ y) 1| ≤ hglob.C_global :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hc4
    rw [hdec]
    calc |H.b_shift (Φ y) 1 * v 0 + w_scr 1|
        ≤ |H.b_shift (Φ y) 1 * v 0| + |w_scr 1| := abs_add_le _ _
      _ = |H.b_shift (Φ y) 1| * v 0 + |w_scr 1| := by rw [abs_mul, abs_of_pos hv0_pos]
      _ ≤ hglob.C_global * v 0 + (2 * hglob.C_global ^ 3 * v 0 + v 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hb1 hv0_pos.le) (hw_lin 1)
      _ = (hglob.C_global + 2 * hglob.C_global ^ 3) * v 0 + v 1 := by ring
  -- Incoming null vector w_V and Koszul identity for 4 * Ω^2 * pderiv4 0 (pderiv4 0 Φ_0)
  let bbar_y : ℝ := 2 * (H.Ω_ch (Φ y)) ^ 2 * v 0
  have hbbar_pos : 0 < bbar_y := by dsimp [bbar_y]; positivity
  let w_V : Fin 4 → ℝ := fun ν => pderiv4 1 (fun q => Φ_inv q ν) (Φ y)
  have hw_V_push : ∀ γ : Fin 4,
      (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) = if γ = 1 then 1 else 0 :=
    fun γ => pderiv4_comp_inv_eq_delta4 hU_open hΦ_open (hΦ_smooth.of_le hle1)
      (hΦ_inv_smooth.of_le hle1) (fun q hq => ⟨q, hq, rfl⟩) hΦ_left hyU γ 1
  have hw_V_null : ∑ a : Fin 4, ∑ b : Fin 4, g_chart y a b * w_V a * w_V b = 0 := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ a : Fin 4, ∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) *
        w_V a * w_V b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (∑ a : Fin 4, pderiv4 a (fun q => Φ q α) y * w_V a) * G_DN (Φ y) α β *
        (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_V b) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_V_push, G_DN, oneSidedDoubleNullMetricMat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq,
      Fin.isValue, one_ne_zero]
    ring
  have hw_V_row0 : ∑ b : Fin 4, g_chart y 0 b * w_V b = -bbar_y := by
    simp_rw [hpull_metric y hyU]
    have hrew : (∑ b : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 0 (fun q => Φ q α) y * G_DN (Φ y) α β * pderiv4 b (fun q => Φ q β) y) * w_V b) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        v α * G_DN (Φ y) α β * (∑ b : Fin 4, pderiv4 b (fun q => Φ q β) y * w_V b) := by
      simp only [Fin.sum_univ_four, v]; ring
    rw [hrew]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hw_V_push, G_DN, oneSidedDoubleNullMetricMat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq,
      Fin.isValue, one_ne_zero]
    dsimp only [bbar_y, v]
    ring
  have hw_V_norm : ∀ ν : Fin 4, |w_V ν| ≤ 3 * bbar_y := by
    intro ν
    have hsq_all := null_vec_norm_le4 (fun a b => hM_near a b y hyU) hw_V_null
    rw [hw_V_row0, neg_sq] at hsq_all
    have hν_sq : (w_V ν) ^ 2 ≤ (3 * bbar_y) ^ 2 := by
      have h1 : (w_V ν) ^ 2 ≤ ∑ a : Fin 4, (w_V a) ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin 4 => (w_V a) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ν)
      nlinarith only [h1, hsq_all]
    exact abs_le_of_sq_le4 (by positivity) hν_sq
  have hG_DN_c1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => G_DN z α β) H.c_ch.target := by
    intro α β
    have hΩ1 := H.hΩ_smooth.of_le hle1
    have hγ1 := fun a b => (H.hγ_smooth a b).of_le hle1
    have hb1 := fun a => (H.hb_smooth a).of_le hle1
    have hθ_c1 : ∀ (A : Fin 2) (i : Fin 4),
        ContDiffOn ℝ 1 (fun z =>
          (if A = 0 then ![-H.b_shift z 0, 0, 1, 0] else ![-H.b_shift z 1, 0, 0, 1] :
            Fin 4 → ℝ) i) H.c_ch.target := by
      intro A i; fin_cases A <;> fin_cases i <;> simp
      · exact (hb1 0).neg
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact (hb1 1).neg
      · exact contDiffOn_const
      · exact contDiffOn_const
      · exact contDiffOn_const
    dsimp [G_DN, oneSidedDoubleNullMetricMat4]
    refine ContDiffOn.add ((contDiffOn_const.mul (hΩ1.pow 2)).mul contDiffOn_const) ?_
    exact ContDiffOn.sum fun A _ => ContDiffOn.sum fun B _ =>
      ((hγ1 A B).mul (hθ_c1 A α)).mul (hθ_c1 B β)
  have hG_DN_symm : ∀ q ∈ H.c_ch.target, (G_DN q).IsSymm := fun q hq =>
    oneSidedDoubleNullMetricMat4_isSymm (H.Ω_ch q) (H.hγ_symm q hq) (H.b_shift q)
  have hkosz_V := koszul_pullback_identity4 (G := G_DN) hU_open H.c_ch.open_target
    (hΦ_smooth.of_le hle2) (fun q hq => hΦ_targ ⟨q, hq, rfl⟩)
    hG_DN_c1 hG_DN_symm (fun q hq a b => hpull_metric q hq a b) hyU (basisVec4 0) w_V
  have hb0_apply : ∀ μ : Fin 4, basisVec4 0 μ = if μ = 0 then 1 else 0 := fun μ => by
    fin_cases μ <;> simp [basisVec4]
  have hu_ch_pt : ∀ α : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) = v α := fun α => by
    simp [hb0_apply, v]
  have hΩ_at : DifferentiableAt ℝ H.Ω_ch (Φ y) :=
    ((H.hΩ_smooth.of_le hle1).contDiffAt (H.c_ch.open_target.mem_nhds hz_t)).differentiableAt
      one_ne_zero
  have hG_col1 : ∀ α : Fin 4,
      pderiv4 α (fun q => G_DN q 1 0) (Φ y) = -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) ∧
      pderiv4 α (fun q => G_DN q 0 1) (Φ y) = -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) ∧
      (∀ β : Fin 4, β ≠ 0 → pderiv4 α (fun q => G_DN q 1 β) (Φ y) = 0) ∧
      (∀ β : Fin 4, β ≠ 0 → pderiv4 α (fun q => G_DN q β 1) (Φ y) = 0) := by
    intro α
    have hdΩ2 : pderiv4 α (fun q => -2 * (H.Ω_ch q) ^ 2) (Φ y) =
        -4 * H.Ω_ch (Φ y) * pderiv4 α H.Ω_ch (Φ y) := by
      have heq : (fun q => -2 * (H.Ω_ch q) ^ 2) = fun q => (-2 * H.Ω_ch q) * H.Ω_ch q := by
        ext q; ring
      rw [heq, pderiv4_mul_any (hΩ_at.const_mul (-2)) hΩ_at α]
      unfold pderiv4; rw [(hΩ_at.hasFDerivAt.const_mul (-2 : ℝ)).fderiv]; simp; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : (fun q => G_DN q 1 0) = fun q => -2 * (H.Ω_ch q) ^ 2 := by
        ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq, hdΩ2]
    · have heq : (fun q => G_DN q 0 1) = fun q => -2 * (H.Ω_ch q) ^ 2 := by
        ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq, hdΩ2]
    · intro β hβ
      have heq : (fun q => G_DN q 1 β) = fun _ => (0 : ℝ) := by
        fin_cases β
        · exact (hβ rfl).elim
        all_goals ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
    · intro β hβ
      have heq : (fun q => G_DN q β 1) = fun _ => (0 : ℝ) := by
        fin_cases β
        · exact (hβ rfl).elim
        all_goals ext q; simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
      rw [heq]; unfold pderiv4; simp
  have hG_entry1 : G_DN (Φ y) 0 1 = -2 * (H.Ω_ch (Φ y)) ^ 2 ∧ G_DN (Φ y) 1 1 = 0 ∧
      G_DN (Φ y) 2 1 = 0 ∧ G_DN (Φ y) 3 1 = 0 := by
    simp [G_DN, oneSidedDoubleNullMetricMat4, Fin.sum_univ_two]
  have hlhs1 : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
      (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
        G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν)) =
      -4 * (H.Ω_ch (Φ y)) ^ 2 * pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y := by
    simp_rw [hw_V_push]
    simp [Fin.sum_univ_four, hb0_apply, hG_entry1.1, hG_entry1.2.1, hG_entry1.2.2.1,
      hG_entry1.2.2.2]; ring
  have hlhs2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
        (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) *
        (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
          pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
      -8 * H.Ω_ch (Φ y) * (∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y)) * v 0 -
        (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)) := by
    simp_rw [hu_ch_pt, hw_V_push]
    have hstep : ∀ α β : Fin 4,
        (∑ γ : Fin 4, v α * v β * (if γ = 1 then 1 else 0) *
          (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
            pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
        v α * v β * (pderiv4 α (fun q => G_DN q 1 β) (Φ y) + pderiv4 β (fun q => G_DN q α 1) (Φ y)) -
          v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y) := by
      intro α β; simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, Fin.isValue]; ring
    simp_rw [hstep, Finset.sum_sub_distrib]
    congr 1
    simp only [Fin.sum_univ_four,
      (hG_col1 _).1, (hG_col1 _).2.1,
      (hG_col1 _).2.2.1 1 (by decide), (hG_col1 _).2.2.1 2 (by decide),
      (hG_col1 _).2.2.1 3 (by decide),
      (hG_col1 _).2.2.2 2 (by decide), (hG_col1 _).2.2.2 3 (by decide)]
    ring
  have hrhs_V : (∑ μ : Fin 4, ∑ ν : Fin 4,
      basisVec4 0 μ * w_V ν *
        (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
          pderiv4 ν (fun q => g_chart q μ 0) y)) =
      ∑ ν : Fin 4, w_V ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y) := by
    have hsym0 : ∀ ν : Fin 4, (fun q => g_chart q ν 0) = (fun q => g_chart q 0 ν) :=
      fun ν => funext fun q => hg_symm q ν 0
    simp [Fin.sum_univ_four, hb0_apply, hsym0]; ring
  have hk : 2 * (∑ α : Fin 4, ∑ γ : Fin 4,
      (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun q => pderiv4 0 (fun r => Φ r α) q) y) *
        G_DN (Φ y) α γ * (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν)) +
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      (∑ μ : Fin 4, pderiv4 μ (fun q => Φ q α) y * basisVec4 0 μ) * v β *
        (∑ ν : Fin 4, pderiv4 ν (fun q => Φ q γ) y * w_V ν) *
        (pderiv4 α (fun q => G_DN q γ β) (Φ y) + pderiv4 β (fun q => G_DN q α γ) (Φ y) -
          pderiv4 γ (fun q => G_DN q α β) (Φ y))) =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      basisVec4 0 μ * w_V ν *
        (pderiv4 μ (fun q => g_chart q 0 ν) y + pderiv4 0 (fun q => g_chart q μ ν) y -
          pderiv4 ν (fun q => g_chart q μ 0) y) := hkosz_V
  rw [hlhs1, hlhs2, hrhs_V] at hk
  have hpV_quad := pderiv_V_doubleNull_quad4 H.c_ch.open_target
    (H.hΩ_smooth.of_le hle1) (fun a b => (H.hγ_smooth a b).of_le hle1)
    (fun a => (H.hb_smooth a).of_le hle1) H.hγ_symm hz_t v
  dsimp only at hpV_quad
  change (∑ α : Fin 4, ∑ β : Fin 4, v α * v β * pderiv4 1 (fun q => G_DN q α β) (Φ y)) =
    -8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1 +
    (∑ a : Fin 2, ∑ b : Fin 2, pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b) -
    2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
      H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b) at hpV_quad
  -- Master identity for 4 * Ω^2 * pderiv4 0 B_fn y (noting exact cancellation of ∂_1 Ω!)
  let dU_z : ℝ := deriv hglob.U_aff (Φ y 0)
  let ddU_z : ℝ := deriv (deriv hglob.U_aff) (Φ y 0)
  let Ω_z : ℝ := H.Ω_ch (Φ y)
  have hB_master : 4 * Ω_z ^ 2 * pderiv4 0 B_fn y =
      4 * Ω_z ^ 2 *
        (ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
          H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
          H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z) * (v 0) ^ 2 +
      (-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
          w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
        2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)) -
      dU_z * (∑ a : Fin 2, ∑ b : Fin 2,
        pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b) -
      dU_z * (∑ ν : Fin 4, w_V ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)) := by
    have hv2_eq : v 2 = H.b_shift (Φ y) 0 * v 0 + w_scr 0 := by dsimp [w_scr]; ring
    have hv3_eq : v 3 = H.b_shift (Φ y) 1 * v 0 + w_scr 1 := by dsimp [w_scr]; ring
    have hΩ_ne : Ω_z ≠ 0 := hΩ_pos.ne'
    have hsum_Ω : ∑ α : Fin 4, v α * pderiv4 α H.Ω_ch (Φ y) =
        v 0 * pderiv4 0 H.Ω_ch (Φ y) + v 1 * pderiv4 1 H.Ω_ch (Φ y) +
        (H.b_shift (Φ y) 0 * v 0 + w_scr 0) * pderiv4 2 H.Ω_ch (Φ y) +
        (H.b_shift (Φ y) 1 * v 0 + w_scr 1) * pderiv4 3 H.Ω_ch (Φ y) := by
      simp only [Fin.sum_univ_four, hv2_eq, hv3_eq]
    have hp_scr : (∑ a : Fin 2, ∑ b : Fin 2,
        pderiv4 1 (fun q => H.γ_ch q a b) (Φ y) * w_scr a * w_scr b) =
        ∑ a : Fin 2, ∑ b : Fin 2, pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b := rfl
    rw [hsum_Ω, hpV_quad, hp_scr] at hk
    have hdd_eq : 4 * (H.Ω_ch (Φ y)) ^ 2 *
        pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y =
        (-8 * H.Ω_ch (Φ y) *
          (v 0 * pderiv4 0 H.Ω_ch (Φ y) + v 1 * pderiv4 1 H.Ω_ch (Φ y) +
            (H.b_shift (Φ y) 0 * v 0 + w_scr 0) * pderiv4 2 H.Ω_ch (Φ y) +
            (H.b_shift (Φ y) 1 * v 0 + w_scr 1) * pderiv4 3 H.Ω_ch (Φ y)) * v 0 -
        (-8 * H.Ω_ch (Φ y) * pderiv4 1 H.Ω_ch (Φ y) * v 0 * v 1 +
          (∑ a : Fin 2, ∑ b : Fin 2,
            pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b) -
          2 * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b))) -
        (∑ ν : Fin 4, w_V ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)) := by
      linarith only [hk]
    have hmul_B : 4 * Ω_z ^ 2 * pderiv4 0 B_fn y =
        4 * Ω_z ^ 2 * ddU_z * (v 0) ^ 2 +
          dU_z * (4 * (H.Ω_ch (Φ y)) ^ 2 *
            pderiv4 0 (fun q => pderiv4 0 (fun r => Φ r 0) q) y) := by
      rw [hp0_B]; dsimp only [dU_z, ddU_z, Ω_z]; ring
    have hcancel_Ω : ∀ K : ℝ, 4 * Ω_z ^ 2 * (ddU_z - 2 * (K / Ω_z) * dU_z) * (v 0) ^ 2 =
        4 * Ω_z ^ 2 * ddU_z * (v 0) ^ 2 - 8 * Ω_z * K * dU_z * (v 0) ^ 2 := by
      intro K
      have h1 : Ω_z ^ 2 * (K / Ω_z) = Ω_z * K := by
        rw [sq, mul_assoc, mul_div_cancel₀ K hΩ_ne]
      calc 4 * Ω_z ^ 2 * (ddU_z - 2 * (K / Ω_z) * dU_z) * (v 0) ^ 2
          = 4 * Ω_z ^ 2 * ddU_z * (v 0) ^ 2 - 8 * (Ω_z ^ 2 * (K / Ω_z)) * dU_z * (v 0) ^ 2 := by
            ring
        _ = 4 * Ω_z ^ 2 * ddU_z * (v 0) ^ 2 - 8 * Ω_z * K * dU_z * (v 0) ^ 2 := by
            rw [h1]; ring
    rw [hcancel_Ω, hmul_B, hdd_eq]
    dsimp only [dU_z, ddU_z, Ω_z]
    ring
  -- Bound each of the 4 grouped pieces
  let A_term : ℝ := dU_z * v 0 / (hglob.U_aff (Φ y 0)) ^ 2
  have hA_pos : 0 < A_term := by dsimp [A_term, dU_z]; positivity
  -- Piece 1: outgoing geodesic term
  have hp1_bd : |4 * Ω_z ^ 2 *
      (ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
        H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
        H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z) * (v 0) ^ 2| ≤
      (4 * Ω_z ^ 2 * B_fn y) * (hglob.C_global * A_term) := by
    have hc1' : |ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
        H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
        H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z| ≤
        hglob.C_global / (hglob.U_aff (Φ y 0)) ^ 2 * dU_z ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hdU_pos)).mp hc1
    rw [abs_mul, abs_mul, abs_of_pos (by dsimp [Ω_z]; positivity),
      abs_of_pos (sq_pos_of_pos hv0_pos)]
    calc 4 * Ω_z ^ 2 * |ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z| * (v 0) ^ 2
        ≤ 4 * Ω_z ^ 2 * (hglob.C_global / (hglob.U_aff (Φ y 0)) ^ 2 * dU_z ^ 2) * (v 0) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc1' (by dsimp [Ω_z]; positivity)) (sq_nonneg _)
      _ = (4 * Ω_z ^ 2 * B_fn y) * (hglob.C_global * A_term) := by
          dsimp [B_fn, A_term, dU_z, v]; ring
  -- Piece 2+4: cross w_scr terms
  let M_w : ℝ := max |w_scr 0| |w_scr 1|
  have hMw_nn : 0 ≤ M_w := le_trans (abs_nonneg _) (le_max_left _ _)
  have hMw_sq : M_w ^ 2 ≤ 4 * hglob.C_global ^ 3 * v 0 * v 1 := by
    have h1 : M_w ^ 2 ≤ w_scr 0 ^ 2 + w_scr 1 ^ 2 := by
      dsimp only [M_w]
      rcases max_choice |w_scr 0| |w_scr 1| with h | h <;> rw [h, sq_abs]
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    exact h1.trans hw_sq_le
  have hXMw_bd : (dU_z / hglob.U_aff (Φ y 0)) * M_w ≤ A_term + hglob.C_global ^ 4 * v 1 := by
    let X : ℝ := dU_z / hglob.U_aff (Φ y 0)
    let B_t : ℝ := hglob.C_global ^ 4 * v 1
    have hX_pos : 0 < X := div_pos hdU_pos hU_pos
    have hBt_nn : 0 ≤ B_t := by dsimp [B_t]; positivity
    have hsq : (X * M_w) ^ 2 ≤ (A_term + B_t) ^ 2 := by
      have hdU_Mw : dU_z * M_w ^ 2 ≤ hglob.C_global * (4 * hglob.C_global ^ 3 * v 0 * v 1) :=
        mul_le_mul hc2 hMw_sq (sq_nonneg _) hC_nn
      have hdiv_pos : 0 ≤ dU_z / (hglob.U_aff (Φ y 0)) ^ 2 := by dsimp [dU_z]; positivity
      have hm := mul_le_mul_of_nonneg_left hdU_Mw hdiv_pos
      have hid1 : (X * M_w) ^ 2 = (dU_z / (hglob.U_aff (Φ y 0)) ^ 2) * (dU_z * M_w ^ 2) := by
        dsimp [X]; ring
      have hid2 : (dU_z / (hglob.U_aff (Φ y 0)) ^ 2) *
          (hglob.C_global * (4 * hglob.C_global ^ 3 * v 0 * v 1)) = 4 * A_term * B_t := by
        dsimp [A_term, B_t]; ring
      have hamgm : 4 * A_term * B_t ≤ (A_term + B_t) ^ 2 := by
        have hsq_nn : 0 ≤ (A_term - B_t) ^ 2 := sq_nonneg _
        have hid_ab : (A_term + B_t) ^ 2 - 4 * A_term * B_t = (A_term - B_t) ^ 2 := by ring
        linarith only [hsq_nn, hid_ab]
      linarith only [hid1, hm, hid2, hamgm]
    have habs := abs_le_of_sq_le4 (add_nonneg hA_pos.le hBt_nn) hsq
    rwa [abs_of_nonneg (mul_nonneg hX_pos.le hMw_nn)] at habs
  have hp24_bd : |-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
        w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
      2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
        H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| ≤
      (4 * Ω_z ^ 2 * B_fn y) *
        (2 * hglob.C_global * A_term + 2 * hglob.C_global ^ 5 * (H.M_V (Φ y 1) * v 1)) := by
    have hw0_le : |w_scr 0| ≤ M_w := le_max_left _ _
    have hw1_le : |w_scr 1| ≤ M_w := le_max_right _ _
    have hsub1 : |w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) + w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)| ≤
        (|pderiv4 2 H.Ω_ch (Φ y)| + |pderiv4 3 H.Ω_ch (Φ y)|) * M_w := by
      calc |w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) + w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)|
          ≤ |w_scr 0 * pderiv4 2 H.Ω_ch (Φ y)| + |w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)| :=
            abs_add_le _ _
        _ = |w_scr 0| * |pderiv4 2 H.Ω_ch (Φ y)| + |w_scr 1| * |pderiv4 3 H.Ω_ch (Φ y)| := by
            rw [abs_mul, abs_mul]
        _ ≤ M_w * |pderiv4 2 H.Ω_ch (Φ y)| + M_w * |pderiv4 3 H.Ω_ch (Φ y)| :=
            add_le_add (mul_le_mul_of_nonneg_right hw0_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hw1_le (abs_nonneg _))
        _ = (|pderiv4 2 H.Ω_ch (Φ y)| + |pderiv4 3 H.Ω_ch (Φ y)|) * M_w := by ring
    have hsub2 : |∑ a : Fin 2, ∑ b : Fin 2,
        H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b| ≤
        (∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch (Φ y) a b|) *
          (∑ a : Fin 2, |pderiv4 1 (fun q => H.b_shift q a) (Φ y)|) * M_w := by
      have hw_fin : ∀ b : Fin 2, |w_scr b| ≤ M_w := by
        intro b; fin_cases b; exact hw0_le; exact hw1_le
      calc |∑ a : Fin 2, ∑ b : Fin 2,
              H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b|
          ≤ ∑ a : Fin 2, ∑ b : Fin 2,
              |H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : Fin 2, ∑ b : Fin 2,
              |H.γ_ch (Φ y) a b| * |pderiv4 1 (fun q => H.b_shift q a) (Φ y)| * M_w := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hw_fin b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ (∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch (Φ y) a b|) *
              (∑ a : Fin 2, |pderiv4 1 (fun q => H.b_shift q a) (Φ y)|) * M_w := by
            simp only [Fin.sum_univ_two]
            have hextra : 0 ≤
                ((|H.γ_ch (Φ y) 0 0| + |H.γ_ch (Φ y) 0 1|) *
                    |pderiv4 1 (fun q => H.b_shift q 1) (Φ y)| +
                  (|H.γ_ch (Φ y) 1 0| + |H.γ_ch (Φ y) 1 1|) *
                    |pderiv4 1 (fun q => H.b_shift q 0) (Φ y)|) * M_w := by positivity
            have hid_g :
                ((|H.γ_ch (Φ y) 0 0| + |H.γ_ch (Φ y) 0 1|) +
                  (|H.γ_ch (Φ y) 1 0| + |H.γ_ch (Φ y) 1 1|)) *
                (|pderiv4 1 (fun q => H.b_shift q 0) (Φ y)| +
                  |pderiv4 1 (fun q => H.b_shift q 1) (Φ y)|) * M_w -
                ((|H.γ_ch (Φ y) 0 0| * |pderiv4 1 (fun q => H.b_shift q 0) (Φ y)| * M_w +
                  |H.γ_ch (Φ y) 0 1| * |pderiv4 1 (fun q => H.b_shift q 0) (Φ y)| * M_w) +
                (|H.γ_ch (Φ y) 1 0| * |pderiv4 1 (fun q => H.b_shift q 1) (Φ y)| * M_w +
                  |H.γ_ch (Φ y) 1 1| * |pderiv4 1 (fun q => H.b_shift q 1) (Φ y)| * M_w)) =
                ((|H.γ_ch (Φ y) 0 0| + |H.γ_ch (Φ y) 0 1|) *
                    |pderiv4 1 (fun q => H.b_shift q 1) (Φ y)| +
                  (|H.γ_ch (Φ y) 1 0| + |H.γ_ch (Φ y) 1 1|) *
                    |pderiv4 1 (fun q => H.b_shift q 0) (Φ y)|) * M_w := by ring
            linarith only [hextra, hid_g]
    have hcomb1 : |-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
          w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
        2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| ≤
        8 * dU_z * v 0 * (((|pderiv4 2 H.Ω_ch (Φ y)| + |pderiv4 3 H.Ω_ch (Φ y)|) * Ω_z +
          (∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch (Φ y) a b|) *
            (∑ a : Fin 2, |pderiv4 1 (fun q => H.b_shift q a) (Φ y)|)) * M_w) := by
      have ht := abs_add_le
        (-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
          w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)))
        (2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b))
      have ha1 : |-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
          w_scr 1 * pderiv4 3 H.Ω_ch (Φ y))| =
          8 * Ω_z * dU_z * v 0 * |w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
            w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)| := by
        have hneg : -8 * Ω_z * dU_z * v 0 = -(8 * Ω_z * dU_z * v 0) := by ring
        rw [hneg, neg_mul, abs_neg, abs_mul, abs_of_pos (by dsimp [Ω_z, dU_z]; positivity)]
      have ha2 : |2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
          H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)| =
          2 * dU_z * v 0 * |∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b| := by
        rw [abs_mul, abs_of_pos (by dsimp [dU_z]; positivity)]
      have hm1 := mul_le_mul_of_nonneg_left hsub1 (by dsimp [Ω_z, dU_z]; positivity : 0 ≤ 8 * Ω_z * dU_z * v 0)
      have hm2 := mul_le_mul_of_nonneg_left hsub2 (by dsimp [dU_z]; positivity : 0 ≤ 2 * dU_z * v 0)
      have hpos_nn : 0 ≤ 2 * dU_z * v 0 *
          ((∑ a : Fin 2, ∑ b : Fin 2, |H.γ_ch (Φ y) a b|) *
            (∑ a : Fin 2, |pderiv4 1 (fun q => H.b_shift q a) (Φ y)|) * M_w) :=
        mul_nonneg (by dsimp [dU_z]; positivity)
          (mul_nonneg (mul_nonneg
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hMw_nn)
      linarith only [ht, ha1, ha2, hm1, hm2, hpos_nn]
    have hm_c3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc3 hMw_nn)
      (by dsimp [dU_z]; positivity : 0 ≤ 8 * dU_z * v 0)
    have hrew_c3 : 8 * dU_z * v 0 * ((hglob.C_global * Ω_z ^ 2 * dU_z / hglob.U_aff (Φ y 0)) * M_w) =
        (4 * Ω_z ^ 2 * B_fn y) * (2 * hglob.C_global * ((dU_z / hglob.U_aff (Φ y 0)) * M_w)) := by
      dsimp [B_fn, Ω_z, dU_z, v]; ring
    have hm_xm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hXMw_bd (by positivity : 0 ≤ 2 * hglob.C_global))
      (by dsimp [Ω_z]; positivity : 0 ≤ 4 * Ω_z ^ 2 * B_fn y)
    have hm_mv : v 1 ≤ H.M_V (Φ y 1) * v 1 := le_mul_of_one_le_left hv1_pos.le hMV_ge1
    have hm_mv2 := mul_le_mul_of_nonneg_left hm_mv
      (by dsimp [Ω_z]; positivity : 0 ≤ (4 * Ω_z ^ 2 * B_fn y) * (2 * hglob.C_global ^ 5))
    linarith only [hcomb1, hm_c3, hrew_c3, hm_xm, hm_mv2]
  -- Piece 3: transverse shear ∂_1 γ term
  have hp3_bd : |dU_z * (∑ a : Fin 2, ∑ b : Fin 2,
      pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b)| ≤
      (4 * Ω_z ^ 2 * B_fn y) * (hglob.C_global * (H.M_V (Φ y 1) * v 1)) := by
    rw [abs_mul, abs_of_pos hdU_pos]
    have hsh : |∑ a : Fin 2, ∑ b : Fin 2,
        pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b| ≤
        hglob.C_global * H.M_V (Φ y 1) * (4 * Ω_z ^ 2 * v 0 * v 1) :=
      (hc8 w_scr).trans (mul_le_mul_of_nonneg_left hγw_le
        (mul_nonneg hC_nn (le_trans zero_le_one hMV_ge1)))
    calc dU_z * |∑ a : Fin 2, ∑ b : Fin 2,
            pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b|
        ≤ dU_z * (hglob.C_global * H.M_V (Φ y 1) * (4 * Ω_z ^ 2 * v 0 * v 1)) :=
          mul_le_mul_of_nonneg_left hsh hdU_pos.le
      _ = (4 * Ω_z ^ 2 * B_fn y) * (hglob.C_global * (H.M_V (Φ y 1) * v 1)) := by
          dsimp [B_fn, Ω_z, dU_z, v]; ring
  -- Piece 5: chart-metric derivative term
  have hp5_bd : |dU_z * (∑ ν : Fin 4, w_V ν *
      (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y))| ≤
      (4 * Ω_z ^ 2 * B_fn y) * (5 * chartMetricDerivSumPub4 g_chart y) := by
    rw [abs_mul, abs_of_pos hdU_pos]
    obtain ⟨hs1, hs2⟩ := chartMetricDerivSumPub4_row0_bounds g_chart y
    have hsum_dg : |∑ ν : Fin 4, w_V ν *
        (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)| ≤
        9 * bbar_y * chartMetricDerivSumPub4 g_chart y := by
      calc |∑ ν : Fin 4, w_V ν *
              (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)|
          ≤ ∑ ν : Fin 4, |w_V ν *
              (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ν : Fin 4, (3 * bbar_y) *
              (2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y|) := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul]
            have hsub : |2 * pderiv4 0 (fun q => g_chart q 0 ν) y -
                pderiv4 ν (fun q => g_chart q 0 0) y| ≤
                2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| + |pderiv4 ν (fun q => g_chart q 0 0) y| := by
              have h1 := abs_sub (2 * pderiv4 0 (fun q => g_chart q 0 ν) y)
                (pderiv4 ν (fun q => g_chart q 0 0) y)
              have h2 : |2 * pderiv4 0 (fun q => g_chart q 0 ν) y| =
                  2 * |pderiv4 0 (fun q => g_chart q 0 ν) y| := by
                rw [abs_mul, abs_of_pos zero_lt_two]
              linarith only [h1, h2]
            exact mul_le_mul (hw_V_norm ν) hsub (abs_nonneg _) (by positivity)
        _ = (3 * bbar_y) * (2 * (∑ ν : Fin 4, |pderiv4 0 (fun q => g_chart q 0 ν) y|) +
              ∑ ν : Fin 4, |pderiv4 ν (fun q => g_chart q 0 0) y|) := by
            simp only [Fin.sum_univ_four]; ring
        _ ≤ (3 * bbar_y) * (2 * chartMetricDerivSumPub4 g_chart y +
              chartMetricDerivSumPub4 g_chart y) :=
            mul_le_mul_of_nonneg_left (by linarith only [hs1, hs2]) (by positivity)
        _ = 9 * bbar_y * chartMetricDerivSumPub4 g_chart y := by ring
    have hdU_dg := mul_le_mul_of_nonneg_left hsum_dg hdU_pos.le
    have h9_10 : dU_z * (9 * bbar_y * chartMetricDerivSumPub4 g_chart y) ≤
        (4 * Ω_z ^ 2 * B_fn y) * (5 * chartMetricDerivSumPub4 g_chart y) := by
      have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
      have heq : 4 * Ω_z ^ 2 * B_fn y = 2 * dU_z * bbar_y := by
        dsimp [B_fn, bbar_y, Ω_z, dU_z, v]; ring
      rw [heq]
      have hdb_nn : 0 ≤ dU_z * bbar_y * chartMetricDerivSumPub4 g_chart y :=
        mul_nonneg (mul_nonneg hdU_pos.le hbbar_pos.le) hdg_nn
      linarith only [hdb_nn]
    exact hdU_dg.trans h9_10
  -- Combine all 4 pieces and divide by 4 * Ω_z ^ 2 * B_fn y > 0
  have hlog_bd : |pderiv4 0 B_fn y| / B_fn y ≤
      C_glob * (A_term + H.M_V (Φ y 1) * v 1 + chartMetricDerivSumPub4 g_chart y) := by
    have hdenom_pos : 0 < 4 * Ω_z ^ 2 * B_fn y := by dsimp [Ω_z]; positivity
    rw [div_le_iff₀ hB_pos]
    have hmul_le : 4 * Ω_z ^ 2 * |pderiv4 0 B_fn y| ≤
        (4 * Ω_z ^ 2 * B_fn y) *
          (C_glob * (A_term + H.M_V (Φ y 1) * v 1 + chartMetricDerivSumPub4 g_chart y)) := by
      have habs_lhs : 4 * Ω_z ^ 2 * |pderiv4 0 B_fn y| = |4 * Ω_z ^ 2 * pderiv4 0 B_fn y| := by
        rw [abs_mul (4 * Ω_z ^ 2) (pderiv4 0 B_fn y), abs_of_pos (by dsimp [Ω_z]; positivity : 0 < 4 * Ω_z ^ 2)]
      rw [habs_lhs, hB_master]
      have htri1 := abs_sub
        (4 * Ω_z ^ 2 *
          (ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z) * (v 0) ^ 2 +
        (-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
            w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
          2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)) -
        dU_z * (∑ a : Fin 2, ∑ b : Fin 2,
          pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b))
        (dU_z * (∑ ν : Fin 4, w_V ν *
          (2 * pderiv4 0 (fun q => g_chart q 0 ν) y - pderiv4 ν (fun q => g_chart q 0 0) y)))
      have htri2 := abs_sub
        (4 * Ω_z ^ 2 *
          (ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z) * (v 0) ^ 2 +
        (-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
            w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
          2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b)))
        (dU_z * (∑ a : Fin 2, ∑ b : Fin 2,
          pderivScreenMat4 1 H.γ_ch (Φ y) a b * w_scr a * w_scr b))
      have htri3 := abs_add_le
        (4 * Ω_z ^ 2 *
          (ddU_z - 2 * ((pderiv4 0 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 0 * pderiv4 2 H.Ω_ch (Φ y) +
            H.b_shift (Φ y) 1 * pderiv4 3 H.Ω_ch (Φ y)) / Ω_z) * dU_z) * (v 0) ^ 2)
        (-8 * Ω_z * dU_z * v 0 * (w_scr 0 * pderiv4 2 H.Ω_ch (Φ y) +
            w_scr 1 * pderiv4 3 H.Ω_ch (Φ y)) +
          2 * dU_z * v 0 * (∑ a : Fin 2, ∑ b : Fin 2,
            H.γ_ch (Φ y) a b * pderiv4 1 (fun q => H.b_shift q a) (Φ y) * w_scr b))
      have hsum_coeff :
          hglob.C_global * A_term +
          (2 * hglob.C_global * A_term + 2 * hglob.C_global ^ 5 * (H.M_V (Φ y 1) * v 1)) +
          hglob.C_global * (H.M_V (Φ y 1) * v 1) +
          5 * chartMetricDerivSumPub4 g_chart y ≤
          C_glob * (A_term + H.M_V (Φ y 1) * v 1 + chartMetricDerivSumPub4 g_chart y) := by
        have hMV_v1_pos : 0 < H.M_V (Φ y 1) * v 1 :=
          mul_pos (lt_of_lt_of_le zero_lt_one hMV_ge1) hv1_pos
        have hdg_nn := chartMetricDerivSumPub4_nonneg g_chart y
        have hC5_nn : 0 ≤ hglob.C_global ^ 5 := pow_nonneg hC_nn 5
        dsimp [C_glob]
        nlinarith only [hA_pos, hMV_v1_pos, hdg_nn, hC_nn, hC5_nn]
      have hm_coeff := mul_le_mul_of_nonneg_left hsum_coeff hdenom_pos.le
      linarith only [htri1, htri2, htri3, hp1_bd, hp24_bd, hp3_bd, hp5_bd, hm_coeff]
    have h4Ω_pos : 0 < 4 * Ω_z ^ 2 := by dsimp [Ω_z]; positivity
    exact le_of_mul_le_mul_left
      (by simpa [mul_assoc, mul_comm (B_fn y)] using hmul_le) h4Ω_pos
  exact ⟨hB_pos, hB_diff, hp0_B, hlog_bd, hv2_bd, hv3_bd⟩

set_option maxHeartbeats 400000 in
/-- **Main Theorem 1B (Single-Chart Planar-Screen Global One-Sided Cauchy-Horizon Curvature-Driven
Future `C⁰ ∩ W^{1,s}_{loc}` Inextendibility for Every `1 < s < ∞`, Including `s = 2`):**
If `H : OneSidedCauchyHorizonCollar4 g T` satisfies `HasRedshiftCurvatureTailBlowUp4 H` and
single-chart planar-screen global outgoing confinement `IsGlobalOneSidedCauchyHorizon4 H`
(`H.c_ch.source = Set.univ`, `H.I_u = Set.Ioi u_min`, `H.W_ang = Set.univ`, `U_aff(u) → ∞`, and
`hglobal_ray`) on a Hausdorff smooth four-manifold `(M, g, T)` with `HasCompactCausalDiamonds4 g T`,
then `(M, g, T)` is future `C⁰ ∩ W^{1,s}_{loc}`-inextendible (`¬ IsFutureC0W1pLocExtendible4 g T s`)
for every finite `s > 1` (in particular at `s = 2`, `¬ IsFutureC0W1pLocExtendible4 g T 2`). -/
theorem not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hglob : IsGlobalOneSidedCauchyHorizon4 H)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s) :
    ¬ IsFutureC0W1pLocExtendible4 g T s := by
  rintro ⟨M_ext, ts, hT2, cs, hMan, hConn, g_ext, ι, hext, ⟨p_ext, hp_fb⟩⟩
  let : TopologicalSpace M_ext := ts
  let : ChartedSpace Vec4 M_ext := cs
  let p : ℝ := min s 2
  have hp1 : 1 < p := lt_min hs_gt1 one_lt_two
  have hp2 : p ≤ 2 := min_le_right s 2
  have h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι :=
    hext.mono_exponent hp1.le (min_le_left s 2)
  obtain ⟨fc⟩ := exists_firstExitGraphChart4 h_w1p.toC0 hdiam hp_fb
  let τ_sub : ℝ := fc.τ₀
  have hτ_pos : 0 < τ_sub := fc.hτ₀_pos
  have hτ_le : τ_sub ≤ fc.τ₀ := le_rfl
  let r_sub : ℝ := min fc.r (τ_sub / 16)
  have hr_pos : 0 < r_sub := lt_min fc.hr_pos (by positivity)
  have hr_le : r_sub ≤ fc.r := min_le_left _ _
  have hr_small : r_sub ≤ τ_sub / 16 := min_le_right _ _
  have hU_in_H : ∀ y ∈ underGraphCollar4 fc.f r_sub (2 * τ_sub),
      (pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm y ∈ H.c_ch.source := by
    intro y _; simp [hglob.hsource_univ]
  let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
  let Φ : Vec4 → Vec4 := H.c_ch ∘ cp.symm
  let Φ_inv : Vec4 → Vec4 := cp ∘ H.c_ch.symm
  let U_sub : Set Vec4 := underGraphCollar4 fc.f r_sub (2 * τ_sub)
  let K_col : Set Vec4 := closedUnderGraphCollar4 fc.f fc.r (2 * fc.τ₀)
  have hU_open : IsOpen U_sub := isOpen_underGraphCollar4 fc.hf_lip.continuous r_sub (2 * τ_sub)
  have hU_sub_col : U_sub ⊆ underGraphCollar4 fc.f fc.r (2 * fc.τ₀) := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨lt_of_lt_of_le h1 hr_le, by linarith only [h2, hτ_le], h3⟩
  have hUK : U_sub ⊆ K_col :=
    hU_sub_col.trans (underGraphCollar4_subset_closed fc.f fc.r (2 * fc.τ₀))
  have hK_comp : IsCompact K_col :=
    isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous fc.r (2 * fc.τ₀)
  have hU_ball : U_sub ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hK_target : K_col ⊆ fc.c.target := fc.hK_ball.trans fc.hball_target
  have hU_cp : U_sub ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range (hU_sub_col hy)⟩
  obtain ⟨hΦ_open, hΦ_targ, _hΦ_inj, hΦ_left, _hΦ_right,
      hΦ_smooth, hΦ_inv_smooth, hpull_metric, hpos_time⟩ :=
    transition_metric_pullback4 H h_w1p.toC0 fc hU_open hU_sub_col hU_in_H
  -- Tonelli sublevel set E₁ ⊆ ball 0 (r_sub / 2) for chartMetricDerivSumPub4
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext fc.c
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_sub :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
      hU_open hU_cp μ ν
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p fc.c fc.hc_atlas
  let : IsFiniteMeasure (volume.restrict U_sub) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hle1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hdg_l1 : ∀ σ μ ν : Fin 4,
      Integrable (pderiv4 σ (fun z => g_chart z μ ν)) (volume.restrict U_sub) := by
    intro σ μ ν
    have hD_U : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U_sub) :=
      (hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_target)
      ((hg_smooth μ ν).of_le hle1)
      (fun K hKc hKU => by
        let : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hKc.measure_lt_top]⟩
        exact ((hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p))
      (fun φ hφ_sm hφ_supp hφ_ts => hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p)
        (volume.restrict U_sub) := by
      refine (memLp_congr_ae ?_).mp hD_U
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      exact hae
    exact hdg_lp.integrable (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p)
  let G_dg : Vec4 → ℝ := chartMetricDerivSumPub4 g_chart
  have hG_dg_cont : ContinuousOn G_dg U_sub :=
    continuousOn_finsetSum Finset.univ fun σ _ =>
      continuousOn_finsetSum Finset.univ fun μ _ =>
        continuousOn_finsetSum Finset.univ fun ν _ =>
          (contDiffOn_pderiv4_top σ hU_open (hg_smooth μ ν)).continuousOn.abs
  have hG_dg_int : Integrable G_dg (volume.restrict U_sub) :=
    integrable_finsetSum Finset.univ fun σ _ =>
      integrable_finsetSum Finset.univ fun μ _ =>
        integrable_finsetSum Finset.univ fun ν _ => (hdg_l1 σ μ ν).norm
  have hf_meas : Measurable fc.f := fc.hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 fc.f hf_meas
  let s_0 : ℝ := τ_sub / 2
  have hs0_pos : 0 < s_0 := half_pos hτ_pos
  let B_half : Set Vec3 := Metric.ball (0 : Vec3) (r_sub / 2)
  have hB_half_pos : 0 < volume B_half := Metric.measure_ball_pos volume 0 (half_pos hr_pos)
  let S_half : Set (ℝ × Vec3) := Set.Ioc (0 : ℝ) s_0 ×ˢ B_half
  have hS_half_meas : MeasurableSet S_half := measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hsub_half : e_sh '' S_half ⊆ U_sub := by
    rintro _ ⟨⟨t, y'⟩, ⟨ht, hy'⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [e_sh, graphShearEquiv4_apply, dist_zero_right]; linarith only [hy', hr_pos]
    · simp [e_sh, graphShearEquiv4_apply]; linarith only [ht.2, show s_0 = τ_sub / 2 from rfl, hτ_pos]
    · simp [e_sh, graphShearEquiv4_apply]; linarith only [ht.1]
  have hG_pull_l1 : Integrable (G_dg ∘ e_sh) (volume.restrict S_half) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_comp_graphShearEquiv4 hf_meas hS_half_meas hU_open.measurableSet hsub_half
      (memLp_one_iff_integrable.mpr hG_dg_int)
  let S_open_half : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) τ_sub ×ˢ B_half
  have hS_oh_open : IsOpen S_open_half := isOpen_Ioo.prod Metric.isOpen_ball
  have hsub_oh : ∀ p_pair ∈ S_open_half,
      joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2 ∈ U_sub := by
    rintro ⟨t, y'⟩ ⟨ht, hy'⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [dist_zero_right]; linarith only [hy', hr_pos]
    · simp; linarith only [ht.2, hτ_pos]
    · simp; linarith only [ht.1]
  have hcont_oh : ContinuousOn
      (fun p_pair : ℝ × Vec3 => G_dg (joinTimeSpatial4 (fc.f p_pair.2 - p_pair.1) p_pair.2))
      S_open_half :=
    hG_dg_cont.comp
      (continuous_joinTimeSpatial4.comp
        (((fc.hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk
          continuous_snd)).continuousOn
      hsub_oh
  let G_borel : ℝ × Vec3 → ℝ≥0∞ := fun p_pair =>
    ENNReal.ofReal (S_open_half.indicator
      (fun q => G_dg (joinTimeSpatial4 (fc.f q.2 - q.1) q.2)) p_pair)
  have hG_borel_meas : Measurable G_borel :=
    ENNReal.measurable_ofReal.comp
      (measurable_indicator_of_continuousOn_open hS_oh_open hcont_oh)
  let I_borel : Vec3 → ℝ≥0∞ := fun y' => ∫⁻ t in Set.Ioc (0 : ℝ) s_0, G_borel (t, y')
  have hI_borel_meas : Measurable I_borel := hG_borel_meas.lintegral_prod_left'
  have hI_borel_lt : (∫⁻ y' in B_half, I_borel y') < ⊤ := by
    rw [← lintegral_prod_symm _ hG_borel_meas.aemeasurable, Measure.prod_restrict]
    calc ∫⁻ p_pair in S_half, G_borel p_pair
        = ∫⁻ p_pair in S_half, ‖(G_dg ∘ e_sh) p_pair‖ₑ := by
          refine setLIntegral_congr_fun hS_half_meas fun p_pair hp => ?_
          rcases p_pair with ⟨t, y'⟩
          have hp_oh : (t, y') ∈ S_open_half :=
            ⟨⟨hp.1.1, by linarith only [hp.1.2, show s_0 = τ_sub / 2 from rfl, hτ_pos]⟩, hp.2⟩
          rw [show G_borel (t, y') = ENNReal.ofReal (G_dg (joinTimeSpatial4 (fc.f y' - t) y')) by
            simp only [G_borel, Set.indicator_of_mem hp_oh]]
          change _ = ‖G_dg (e_sh (t, y'))‖ₑ
          rw [graphShearEquiv4_apply, Real.enorm_eq_ofReal (chartMetricDerivSumPub4_nonneg g_chart _)]
      _ < ⊤ := hG_pull_l1.2
  have hae_fin : ∀ᵐ y' ∂(volume.restrict B_half), I_borel y' < ⊤ :=
    ae_lt_top hI_borel_meas hI_borel_lt.ne
  have hfin_pos : 0 < volume (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) := by
    have hnull : volume (B_half \ {y' : Vec3 | I_borel y' < ⊤}) = 0 := by
      rw [ae_iff, Measure.restrict_apply'] at hae_fin
      · have hset : B_half \ {y' : Vec3 | I_borel y' < ⊤} =
            {a : Vec3 | ¬ I_borel a < ⊤} ∩ B_half := by ext a; simp [and_comm]
        rw [hset]; simpa [lt_top_iff_ne_top] using hae_fin
      · exact Metric.isOpen_ball.measurableSet
    have hunion : B_half = (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) ∪
        (B_half \ {y' : Vec3 | I_borel y' < ⊤}) := (Set.inter_union_sdiff _ _).symm
    have hle : volume B_half ≤ volume (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) +
        volume (B_half \ {y' : Vec3 | I_borel y' < ⊤}) :=
      (congrArg volume hunion).le.trans (measure_union_le _ _)
    rw [hnull, add_zero] at hle
    exact lt_of_lt_of_le hB_half_pos hle
  have hex_N : ∃ N : ℕ, 0 < volume (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
    by_contra hall0
    push Not at hall0
    have hcov : B_half ∩ {y' : Vec3 | I_borel y' < ⊤} ⊆
        ⋃ N : ℕ, (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
      rintro y' ⟨hyB, hy_lt⟩
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hy_lt.ne
      exact Set.mem_iUnion.mpr ⟨N, hyB, hN.le⟩
    have hzero : volume (⋃ N : ℕ, (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)})) = 0 :=
      measure_iUnion_null fun N => le_antisymm (hall0 N) zero_le
    exact hfin_pos.ne' (le_antisymm ((measure_mono hcov).trans hzero.le) zero_le)
  obtain ⟨N_dg, hN_pos⟩ := hex_N
  let E₁ : Set Vec3 := B_half ∩ {y' : Vec3 | I_borel y' ≤ (N_dg : ℝ≥0∞)}
  have hE₁_meas : MeasurableSet E₁ :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le hI_borel_meas measurable_const)
  have hE₁_sub : E₁ ⊆ B_half := Set.inter_subset_left
  -- Uniform initial bounds on compact slice K_sp = closedBall 0 (r_sub / 2) at depth s_0
  obtain ⟨hU_diff, _hdU_diff, hU_cont, hdU_cont, hddU_cont⟩ := c2_Ioi_deriv_props hglob.hU_smooth
  have hΦ0_in_Ioi : ∀ y ∈ U_sub, Φ y 0 ∈ Set.Ioi hglob.u_min := by
    intro y hy
    have hp := H.htarget_eq ▸ hΦ_targ ⟨y, hy, rfl⟩
    have hm : Φ y 0 ∈ H.I_u := hp.1
    rwa [hglob.hI_u_eq] at hm
  let B_fn : Vec4 → ℝ := fun q => deriv hglob.U_aff (Φ q 0) * pderiv4 0 (fun w => Φ w 0) q
  have hΦ_coord_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Φ w α) U_sub :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hΦ_smooth
  have hdΦ_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => pderiv4 0 (fun w => Φ w α) y) U_sub :=
    fun α => contDiffOn_pderiv4_top 0 hU_open (hΦ_coord_sm α)
  have hddΦ0_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => pderiv4 0 (fun q => pderiv4 0 (fun w => Φ w 0) q) y) U_sub :=
    contDiffOn_pderiv4_top 0 hU_open (hdΦ_sm 0)
  have hB_cont : ContinuousOn B_fn U_sub :=
    (hdU_cont.comp (hΦ_coord_sm 0).continuousOn hΦ0_in_Ioi).mul (hdΦ_sm 0).continuousOn
  have hp0B_cont : ContinuousOn (fun y => pderiv4 0 B_fn y) U_sub := by
    have hform_cont : ContinuousOn
        (fun y => deriv (deriv hglob.U_aff) (Φ y 0) * (pderiv4 0 (fun w => Φ w 0) y) ^ 2 +
          deriv hglob.U_aff (Φ y 0) *
            pderiv4 0 (fun q => pderiv4 0 (fun w => Φ w 0) q) y) U_sub :=
      ((hddU_cont.comp (hΦ_coord_sm 0).continuousOn hΦ0_in_Ioi).mul
        ((hdΦ_sm 0).continuousOn.pow 2)).add
        ((hdU_cont.comp (hΦ_coord_sm 0).continuousOn hΦ0_in_Ioi).mul hddΦ0_sm.continuousOn)
    refine hform_cont.congr fun y hy => ?_
    exact (global_ray_logDeriv_bound4 H hglob hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth
      hΦ_inv_smooth (fun q μ ν => cMetricInChart4_symm g_ext fc.c q μ ν)
      (fun a b q hq => fc.hM_near q (hU_ball hq) a b) hpull_metric hpos_time hy).2.2.1
  let K_sp : Set Vec3 := Metric.closedBall (0 : Vec3) (r_sub / 2)
  have hK_sp_comp : IsCompact K_sp := isCompact_closedBall 0 (r_sub / 2)
  have hK_sp_ne : K_sp.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let Φ_init : Vec3 → Vec4 := fun y' => joinTimeSpatial4 (fc.f y' - s_0) y'
  have hΦ_init_cont : Continuous Φ_init :=
    continuous_joinTimeSpatial4.comp
      ((fc.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
  have hΦ_init_U : ∀ y' ∈ K_sp, Φ_init y' ∈ U_sub := by
    intro y' hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [Φ_init, dist_zero_right]; linarith only [hy', hr_pos]
    · simp [Φ_init]; linarith only [hs0_pos, show s_0 = τ_sub / 2 from rfl, hτ_pos]
    · simp [Φ_init]; linarith only [hs0_pos]
  have hu_init_cont : ContinuousOn (fun y' => Φ (Φ_init y') 0) K_sp :=
    (hΦ_coord_sm 0).continuousOn.comp hΦ_init_cont.continuousOn hΦ_init_U
  obtain ⟨y_ulo, hy_ulo, hu_min_on⟩ := hK_sp_comp.exists_isMinOn hK_sp_ne hu_init_cont
  let u_lo : ℝ := Φ (Φ_init y_ulo) 0
  have hu_lo_gt : hglob.u_min < u_lo := hΦ0_in_Ioi _ (hΦ_init_U y_ulo hy_ulo)
  have hU_init_cont : ContinuousOn (fun y' => hglob.U_aff (Φ (Φ_init y') 0)) K_sp :=
    hU_cont.comp hu_init_cont (fun y' hy' => hΦ0_in_Ioi _ (hΦ_init_U y' hy'))
  obtain ⟨y_Uhi, hy_Uhi, hU_max_on⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hU_init_cont
  let U_init_hi : ℝ := hglob.U_aff (Φ (Φ_init y_Uhi) 0)
  have hUinv_init_cont : ContinuousOn (fun y' => (hglob.U_aff (Φ (Φ_init y') 0))⁻¹) K_sp :=
    hU_init_cont.inv₀ fun y' hy' => (hglob.hU_pos _ (hΦ0_in_Ioi _ (hΦ_init_U y' hy'))).ne'
  obtain ⟨y_Uinv, hy_Uinv, hUinv_max_on⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hUinv_init_cont
  let U_inv_hi : ℝ := (hglob.U_aff (Φ (Φ_init y_Uinv) 0))⁻¹
  obtain ⟨y_Bhi, hy_Bhi, hB_max_on⟩ :=
    hK_sp_comp.exists_isMaxOn hK_sp_ne (hB_cont.comp hΦ_init_cont.continuousOn hΦ_init_U)
  let B_i_hi : ℝ := B_fn (Φ_init y_Bhi)
  have hBi_pos : 0 < B_i_hi :=
    mul_pos (hglob.hdU_pos _ (hΦ0_in_Ioi _ (hΦ_init_U y_Bhi hy_Bhi)))
      (hpos_time _ (hΦ_init_U y_Bhi hy_Bhi)).1
  have hθ_init_cont : ContinuousOn
      (fun y' => dist (Φ (Φ_init y') 2, Φ (Φ_init y') 3) (0, 0)) K_sp :=
    continuous_dist.comp_continuousOn
      ((((hΦ_coord_sm 2).continuousOn.comp hΦ_init_cont.continuousOn hΦ_init_U).prodMk
        ((hΦ_coord_sm 3).continuousOn.comp hΦ_init_cont.continuousOn hΦ_init_U)).prodMk
        continuousOn_const)
  obtain ⟨y_θhi, hy_θhi, hθ_max_on⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hθ_init_cont
  let R_θ_init : ℝ := dist (Φ (Φ_init y_θhi) 2, Φ (Φ_init y_θhi) 3) (0, 0)
  -- Global constants and compact target sets K_u, K_ang
  let C_glob : ℝ := 3 * hglob.C_global + 2 * hglob.C_global ^ 5 + 5
  have hC_glob_pos : 0 < C_glob := by
    have hC_nn := hglob.hC_global_nn
    have hC5_nn : 0 ≤ hglob.C_global ^ 5 := pow_nonneg hC_nn 5
    dsimp [C_glob]; linarith only [hC_nn, hC5_nn]
  let I_MV : ℝ := ∫ v in Set.Ioo (-H.V_0) 0, H.M_V v
  have hI_MV_nn : 0 ≤ I_MV :=
    setIntegral_nonneg measurableSet_Ioo fun v hv => le_trans zero_le_one (H.hM_V_ge_one v hv)
  let M_exp : ℝ := C_glob * (U_inv_hi + I_MV + (N_dg : ℝ))
  let B_max : ℝ := B_i_hi * Real.exp M_exp
  have hB_max_pos : 0 < B_max := mul_pos hBi_pos (Real.exp_pos _)
  let U_top : ℝ := U_init_hi + s_0 * B_max
  obtain ⟨u_tend, hu_tend⟩ :=
    Filter.eventually_atTop.mp (hglob.hU_tendsto.eventually_ge_atTop (U_top + 1))
  let u_hi : ℝ := max u_lo u_tend
  let K_u : Set ℝ := Set.Icc u_lo u_hi
  have hKu_comp : IsCompact K_u := isCompact_Icc
  have hKu_ne : K_u.Nonempty := Set.nonempty_Icc.mpr (le_max_left _ _)
  have hKu_sub_Ioi : K_u ⊆ Set.Ioi hglob.u_min := fun u hu => lt_of_lt_of_le hu_lo_gt hu.1
  have hKu_sub : K_u ⊆ H.I_u := hglob.hI_u_eq ▸ hKu_sub_Ioi
  obtain ⟨u_dmin, hu_dmin, hdU_min_on⟩ :=
    hKu_comp.exists_isMinOn hKu_ne (hdU_cont.mono hKu_sub_Ioi)
  let dU_min : ℝ := deriv hglob.U_aff u_dmin
  have hdU_min_pos : 0 < dU_min := hglob.hdU_pos _ (hKu_sub_Ioi hu_dmin)
  let v0_max : ℝ := B_max / dU_min
  let M_θ : ℝ := (hglob.C_global + 2 * hglob.C_global ^ 3) * v0_max
  let Δ_θ : ℝ := s_0 * M_θ + H.V_0
  let R_θ : ℝ := R_θ_init + Δ_θ
  let K_ang : Set (ℝ × ℝ) := Metric.closedBall (0, 0) R_θ
  have hKang_comp : IsCompact K_ang := isCompact_closedBall (0, 0) R_θ
  have hKang_sub : K_ang ⊆ H.W_ang := by rw [hglob.hW_ang_eq]; exact Set.subset_univ _
  -- Prove every vertical ray over E₁ stays inside K_u × K_ang on Ioc 0 (τ_sub / 2)
  have hE₁_strip : ∀ y' ∈ E₁, ∀ s ∈ Set.Ioc (0 : ℝ) (τ_sub / 2),
      let z := H.c_ch ((pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def).symm
        (joinTimeSpatial4 (fc.f y' - s) y'))
      z 0 ∈ K_u ∧ (z 2, z 3) ∈ K_ang := by
    intro y' hy'
    have hyB : y' ∈ B_half := hy'.1
    have hyK : y' ∈ K_sp := Metric.ball_subset_closedBall hyB
    have hI_le : I_borel y' ≤ (N_dg : ℝ≥0∞) := hy'.2
    let α_ray : ℝ → Vec4 := fun t => joinTimeSpatial4 (fc.f y' - t) y'
    have hα_cont : Continuous α_ray :=
      continuous_joinTimeSpatial4.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hmem_ray : ∀ t ∈ Set.Ioo (0 : ℝ) τ_sub, α_ray t ∈ U_sub := by
      intro t ht
      have hy_r : ‖y'‖ < r_sub := by
        rw [Metric.mem_ball, dist_zero_right] at hyB; linarith only [hyB, hr_pos]
      refine ⟨?_, ?_, ?_⟩
      · simp [α_ray, dist_zero_right]; exact hy_r
      · simp [α_ray]; linarith only [ht.2, hτ_pos]
      · simp [α_ray]; linarith only [ht.1]
    let u_ray : ℝ → ℝ := fun t => Φ (α_ray t) 0
    let V_ray : ℝ → ℝ := fun t => Φ (α_ray t) 1
    have hcoord_deriv : ∀ (α : Fin 4), ∀ t ∈ Set.Ioo (0 : ℝ) τ_sub,
        HasDerivAt (fun r => Φ (α_ray r) α) (-pderiv4 0 (fun w => Φ w α) (α_ray t)) t := by
      intro α t ht
      have hdiff : DifferentiableAt ℝ (fun w => Φ w α) (α_ray t) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt).comp (α_ray t)
          (((hΦ_smooth.of_le hle1).contDiffAt
            (hU_open.mem_nhds (hmem_ray t ht))).differentiableAt one_ne_zero)
      exact hasDerivAt_shifted_time hdiff
    have hu_anti : StrictAntiOn u_ray (Set.Ioo (0 : ℝ) τ_sub) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 τ_sub)
        (fun t ht => (hcoord_deriv 0 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht; rw [(hcoord_deriv 0 t ht).deriv]
      linarith [(hpos_time (α_ray t) (hmem_ray t ht)).1]
    have hV_anti : StrictAntiOn V_ray (Set.Ioo (0 : ℝ) τ_sub) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 τ_sub)
        (fun t ht => (hcoord_deriv 1 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht; rw [(hcoord_deriv 1 t ht).deriv]
      linarith [(hpos_time (α_ray t) (hmem_ray t ht)).2]
    -- Step 1: for all r ∈ Ioc 0 s_0, B_fn (α_ray r) ≤ B_max and u_ray r ∈ K_u
    have hB_and_Ku : ∀ r ∈ Set.Ioc (0 : ℝ) s_0,
        B_fn (α_ray r) ≤ B_max ∧ u_ray r ∈ K_u := by
      intro r hr
      have hIcc_Ioo : Set.Icc r s_0 ⊆ Set.Ioo (0 : ℝ) τ_sub :=
        fun t ht => ⟨lt_of_lt_of_le hr.1 ht.1, by linarith only [ht.2, show s_0 = τ_sub / 2 from rfl, hτ_pos]⟩
      have hpt_ray : ∀ t ∈ Set.Icc r s_0, _ := fun t ht =>
        global_ray_logDeriv_bound4 H hglob hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth
          hΦ_inv_smooth (fun q μ ν => cMetricInChart4_symm g_ext fc.c q μ ν)
          (fun a b q hq => fc.hM_near q (hU_ball hq) a b) hpull_metric hpos_time
          (hmem_ray t (hIcc_Ioo ht))
      let φ_B : ℝ → ℝ := fun t => B_fn (α_ray t)
      let φ_B' : ℝ → ℝ := fun t => -pderiv4 0 B_fn (α_ray t)
      have hφB_pos : ∀ t ∈ Set.Icc r s_0, 0 < φ_B t := fun t ht => (hpt_ray t ht).1
      have hφB_d : ∀ t ∈ Set.Icc r s_0, HasDerivAt φ_B (φ_B' t) t := fun t ht =>
        hasDerivAt_shifted_time (hpt_ray t ht).2.1
      have hφB'_c : ContinuousOn φ_B' (Set.Icc r s_0) :=
        ((hp0B_cont.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo).neg
      let du_fn : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 0) (α_ray t)
      let dV_fn : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 1) (α_ray t)
      let A_ray : ℝ → ℝ := fun t =>
        deriv hglob.U_aff (u_ray t) * du_fn t / (hglob.U_aff (u_ray t)) ^ 2
      have hdu_c : ContinuousOn du_fn (Set.Icc r s_0) :=
        (((hdΦ_sm 0).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)
      have hdV_c : ContinuousOn dV_fn (Set.Icc r s_0) :=
        (((hdΦ_sm 1).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)
      have hu_c : ContinuousOn u_ray (Set.Icc r s_0) :=
        (((hΦ_coord_sm 0).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)
      have hV_c : ContinuousOn V_ray (Set.Icc r s_0) :=
        (((hΦ_coord_sm 1).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)
      have hu_Ioi_ray : ∀ t ∈ Set.Icc r s_0, u_ray t ∈ Set.Ioi hglob.u_min :=
        fun t ht => hΦ0_in_Ioi _ (hmem_ray t (hIcc_Ioo ht))
      have hV_Ioo_ray : ∀ t ∈ Set.Icc r s_0, V_ray t ∈ Set.Ioo (-H.V_0) 0 := by
        intro t ht
        exact (H.htarget_eq ▸ hΦ_targ ⟨α_ray t, hmem_ray t (hIcc_Ioo ht), rfl⟩).2.1
      have hA_c : ContinuousOn A_ray (Set.Icc r s_0) :=
        ((hdU_cont.comp hu_c hu_Ioi_ray).mul hdu_c).div
          ((hU_cont.comp hu_c hu_Ioi_ray).pow 2)
          (fun t ht => (sq_pos_of_pos (hglob.hU_pos _ (hu_Ioi_ray t ht))).ne')
      have hA_int : IntegrableOn A_ray (Set.Ioc r s_0) volume ∧
          (∫ t in Set.Ioc r s_0, A_ray t) ≤ U_inv_hi := by
        have hint : IntegrableOn A_ray (Set.Ioc r s_0) volume :=
          (hA_c.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        refine ⟨hint, ?_⟩
        rw [← intervalIntegral.integral_of_le hr.2]
        have hd_inv : ∀ t ∈ Set.uIcc r s_0,
            HasDerivAt (fun q => (hglob.U_aff (u_ray q))⁻¹) (A_ray t) t := by
          rw [Set.uIcc_of_le hr.2]
          intro t ht
          have h1 : HasDerivAt (fun q => hglob.U_aff (u_ray q))
              (deriv hglob.U_aff (u_ray t) * -du_fn t) t := by
            simpa only [Function.comp_def] using
              (hU_diff (u_ray t) (hu_Ioi_ray t ht)).hasDerivAt.comp t
                (hcoord_deriv 0 t (hIcc_Ioo ht))
          have hne : hglob.U_aff (u_ray t) ≠ 0 := (hglob.hU_pos _ (hu_Ioi_ray t ht)).ne'
          have heq_A : -(deriv hglob.U_aff (u_ray t) * -du_fn t) / (hglob.U_aff (u_ray t)) ^ 2 =
              A_ray t := by
            change _ = deriv hglob.U_aff (u_ray t) * du_fn t / (hglob.U_aff (u_ray t)) ^ 2
            ring
          rw [← heq_A]
          exact h1.fun_inv hne
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv
          (hA_c.intervalIntegrable_of_Icc hr.2)
        rw [hftc]
        have hpos_r : 0 < (hglob.U_aff (u_ray r))⁻¹ :=
          inv_pos.mpr (hglob.hU_pos _ (hu_Ioi_ray r ⟨le_rfl, hr.2⟩))
        have hle_hi : (hglob.U_aff (u_ray s_0))⁻¹ ≤ U_inv_hi :=
          isMaxOn_iff.mp hUinv_max_on y' hyK
        linarith only [hpos_r, hle_hi]
      have hMV_c : ContinuousOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Icc r s_0) :=
        (H.hM_V_cont.comp hV_c hV_Ioo_ray).mul hdV_c
      have hMV_int : IntegrableOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Ioc r s_0) volume ∧
          (∫ t in Set.Ioc r s_0, H.M_V (V_ray t) * dV_fn t) ≤ I_MV := by
        have hint : IntegrableOn (fun t => H.M_V (V_ray t) * dV_fn t) (Set.Ioc r s_0) volume :=
          (hMV_c.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        refine ⟨hint, ?_⟩
        have hae_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioc r s_0)),
            0 ≤ H.M_V (V_ray t) * dV_fn t := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg
            (le_trans zero_le_one (H.hM_V_ge_one _ (hV_Ioo_ray t ⟨ht.1.le, ht.2⟩)))
            (hpos_time _ (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))).2.le
        have hlin : (∫⁻ t in Set.Ioc r s_0, ENNReal.ofReal (H.M_V (V_ray t) * dV_fn t)) ≤
            ∫⁻ v in Set.Ioo (-H.V_0) 0, ENNReal.ofReal (H.M_V v) := by
          have hpt : ∀ t ∈ Set.Ioc r s_0,
              ENNReal.ofReal (H.M_V (V_ray t) * dV_fn t) =
                ENNReal.ofReal |-dV_fn t| * ENNReal.ofReal (H.M_V (V_ray t)) := by
            intro t ht
            have hp := (hpos_time _ (hmem_ray t (hIcc_Ioo ⟨ht.1.le, ht.2⟩))).2
            rw [abs_neg, abs_of_pos hp, mul_comm, ENNReal.ofReal_mul hp.le]
          rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
            ← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
              (fun t ht => (hcoord_deriv 1 t (hIcc_Ioo ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt)
              (hV_anti.injOn.mono fun t ht => hIcc_Ioo ⟨ht.1.le, ht.2⟩)
              (fun v => ENNReal.ofReal (H.M_V v))]
          refine lintegral_mono_set ?_
          rintro _ ⟨t, ht, rfl⟩
          exact hV_Ioo_ray t ⟨ht.1.le, ht.2⟩
        have hI_ofReal : ENNReal.ofReal I_MV =
            ∫⁻ v in Set.Ioo (-H.V_0) 0, ENNReal.ofReal (H.M_V v) := by
          refine ofReal_integral_eq_lintegral_ofReal H.hM_V_l1 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact le_trans zero_le_one (H.hM_V_ge_one v hv)
        rw [← ofReal_integral_eq_lintegral_ofReal hint hae_nn, ← hI_ofReal] at hlin
        exact (ENNReal.ofReal_le_ofReal_iff hI_MV_nn).mp hlin
      have hG_c : ContinuousOn (fun t => G_dg (α_ray t)) (Set.Icc r s_0) :=
        (hG_dg_cont.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo
      have hG_int : IntegrableOn (fun t => G_dg (α_ray t)) (Set.Ioc r s_0) volume ∧
          (∫ t in Set.Ioc r s_0, G_dg (α_ray t)) ≤ (N_dg : ℝ) := by
        have hint : IntegrableOn (fun t => G_dg (α_ray t)) (Set.Ioc r s_0) volume :=
          (hG_c.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hlin : (∫⁻ t in Set.Ioc r s_0, ENNReal.ofReal (G_dg (α_ray t))) ≤ (N_dg : ℝ≥0∞) := by
          have heq : (∫⁻ t in Set.Ioc r s_0, ENNReal.ofReal (G_dg (α_ray t))) =
              ∫⁻ t in Set.Ioc r s_0, G_borel (t, y') := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
            have hoh : (t, y') ∈ S_open_half := ⟨hIcc_Ioo ⟨ht.1.le, ht.2⟩, hyB⟩
            simp only [G_borel, Set.indicator_of_mem hoh]; rfl
          rw [heq]
          exact (lintegral_mono_set (Set.Ioc_subset_Ioc_left hr.1.le)).trans hI_le
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => chartMetricDerivSumPub4_nonneg g_chart _)] at hlin
        have hnn : 0 ≤ ∫ t in Set.Ioc r s_0, G_dg (α_ray t) :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ => chartMetricDerivSumPub4_nonneg g_chart _
        have hb := ENNReal.toReal_mono (ENNReal.natCast_ne_top N_dg) hlin
        exact ⟨hint, by simpa [ENNReal.toReal_ofReal hnn] using hb⟩
      have hB_log_int : (∫ t in Set.Ioc r s_0, |φ_B' t| / φ_B t) ≤ M_exp := by
        have hlhs_int : IntegrableOn (fun t => |φ_B' t| / φ_B t) (Set.Ioc r s_0) volume := by
          have hc : ContinuousOn (fun t => |φ_B' t| / φ_B t) (Set.Icc r s_0) :=
            hφB'_c.abs.div (fun t ht => (hφB_d t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hφB_pos t ht).ne')
          exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have h01_int : IntegrableOn
            (fun t => A_ray t + H.M_V (V_ray t) * dV_fn t)
            (Set.Ioc r s_0) volume := hA_int.1.add hMV_int.1
        have hsum_int : IntegrableOn
            (fun t => (A_ray t + H.M_V (V_ray t) * dV_fn t) + G_dg (α_ray t))
            (Set.Ioc r s_0) volume := h01_int.add hG_int.1
        have hrhs_int := hsum_int.const_mul C_glob
        have hle_int : (∫ t in Set.Ioc r s_0, |φ_B' t| / φ_B t) ≤
            ∫ t in Set.Ioc r s_0,
              C_glob * ((A_ray t + H.M_V (V_ray t) * dV_fn t) + G_dg (α_ray t)) := by
          refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht => ?_
          change |-pderiv4 0 B_fn (α_ray t)| / B_fn (α_ray t) ≤ _
          rw [abs_neg]
          exact (hpt_ray t ⟨ht.1.le, ht.2⟩).2.2.2.1
        rw [integral_const_mul, integral_add h01_int hG_int.1,
          integral_add hA_int.1 hMV_int.1] at hle_int
        have hm := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hA_int.2 hMV_int.2) hG_int.2) hC_glob_pos.le
        exact hle_int.trans hm
      have hratio := log_ratio_bounds_of_deriv_on_Icc4 hr.2 hφB_pos hφB_d hφB'_c hB_log_int
      have hB_le : B_fn (α_ray r) ≤ B_max :=
        hratio.2.trans (mul_le_mul_of_nonneg_right
          (isMaxOn_iff.mp hB_max_on y' hyK) (Real.exp_pos _).le)
      -- Now deduce u_ray r ∈ K_u = Icc u_lo u_hi
      have hu_ge : u_lo ≤ u_ray r := by
        have h1 : u_lo ≤ u_ray s_0 := isMinOn_iff.mp hu_min_on y' hyK
        have h2 : u_ray s_0 ≤ u_ray r :=
          hu_anti.antitoneOn (hIcc_Ioo ⟨le_rfl, hr.2⟩) (hIcc_Ioo ⟨hr.2, le_rfl⟩) hr.2
        exact h1.trans h2
      have hU_le_top : hglob.U_aff (u_ray r) ≤ U_top := by
        have hd_U : ∀ t ∈ Set.uIcc r s_0,
            HasDerivAt (fun q => hglob.U_aff (u_ray q)) (-φ_B t) t := by
          rw [Set.uIcc_of_le hr.2]
          intro t ht
          have h1 := (hU_diff (u_ray t) (hu_Ioi_ray t ht)).hasDerivAt.comp t
            (hcoord_deriv 0 t (hIcc_Ioo ht))
          simpa only [Function.comp_def, φ_B, B_fn, mul_neg] using h1
        have hφB_c : ContinuousOn φ_B (Set.Icc r s_0) :=
          fun t ht => (hφB_d t ht).continuousAt.continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_U
          (hφB_c.neg.intervalIntegrable_of_Icc hr.2)
        rw [intervalIntegral.integral_neg] at hftc
        have hφB_le_all : ∀ t ∈ Set.Icc r s_0, φ_B t ≤ B_max := by
          intro t ht
          have hsub_t : Set.Icc t s_0 ⊆ Set.Icc r s_0 := Set.Icc_subset_Icc_left ht.1
          have hsub_oc : Set.Ioc t s_0 ⊆ Set.Ioc r s_0 := Set.Ioc_subset_Ioc_left ht.1
          have hint_t : (∫ q in Set.Ioc t s_0, |φ_B' q| / φ_B q) ≤ M_exp := by
            have hlhs_r : IntegrableOn (fun q => |φ_B' q| / φ_B q) (Set.Ioc r s_0) volume :=
              ((hφB'_c.abs.div hφB_c fun q hq => (hφB_pos q hq).ne').integrableOn_compact
                isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
            refine (setIntegral_mono_set hlhs_r ?_ hsub_oc.eventuallyLE).trans hB_log_int
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
            exact div_nonneg (abs_nonneg _) (hφB_pos q ⟨hq.1.le, hq.2⟩).le
          exact ((log_ratio_bounds_of_deriv_on_Icc4 ht.2
            (fun q hq => hφB_pos q (hsub_t hq))
            (fun q hq => hφB_d q (hsub_t hq))
            (hφB'_c.mono hsub_t) hint_t).2).trans
            (mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hB_max_on y' hyK) (Real.exp_pos _).le)
        have hint_le : (∫ t in r..s_0, φ_B t) ≤ ∫ _t in r..s_0, B_max :=
          intervalIntegral.integral_mono_on hr.2
            (hφB_c.intervalIntegrable_of_Icc hr.2) intervalIntegrable_const hφB_le_all
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        have hUi : hglob.U_aff (u_ray s_0) ≤ U_init_hi := isMaxOn_iff.mp hU_max_on y' hyK
        have hsr : (s_0 - r) * B_max ≤ s_0 * B_max :=
          mul_le_mul_of_nonneg_right (by linarith only [hr.1]) hB_max_pos.le
        change hglob.U_aff (u_ray r) ≤ U_init_hi + s_0 * B_max
        linarith only [hftc, hint_le, hUi, hsr]
      have hu_le : u_ray r ≤ u_hi := by
        by_contra hgt
        push Not at hgt
        have hge_tend : u_tend ≤ u_ray r := le_trans (le_max_right _ _) hgt.le
        have hge_top := hu_tend (u_ray r) hge_tend
        linarith only [hU_le_top, hge_top]
      exact ⟨hB_le, hu_ge, hu_le⟩
    -- Step 2: deduce v 0 ≤ v0_max and angular bound (z 2, z 3) ∈ K_ang for all s ∈ Ioc 0 s_0
    intro s hs
    have hKu_s : u_ray s ∈ K_u := (hB_and_Ku s hs).2
    have hIcc_Ioo : Set.Icc s s_0 ⊆ Set.Ioo (0 : ℝ) τ_sub :=
      fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith only [ht.2, show s_0 = τ_sub / 2 from rfl, hτ_pos]⟩
    have hIcc_Ioc : Set.Icc s s_0 ⊆ Set.Ioc (0 : ℝ) s_0 :=
      fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩
    let dV_fn : ℝ → ℝ := fun t => pderiv4 0 (fun w => Φ w 1) (α_ray t)
    have hdV_c : ContinuousOn dV_fn (Set.Icc s s_0) :=
      (((hdΦ_sm 1).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)
    have hint_dV : (∫ t in s..s_0, dV_fn t) ≤ H.V_0 := by
      have hneg : (∫ t in s..s_0, -dV_fn t) = V_ray s_0 - V_ray s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hcoord_deriv 1 t (hIcc_Ioo (by rwa [Set.uIcc_of_le hs.2] at ht)))
          (hdV_c.neg.intervalIntegrable_of_Icc hs.2)
      rw [intervalIntegral.integral_neg] at hneg
      have hVs : V_ray s ∈ Set.Ioo (-H.V_0) 0 :=
        (H.htarget_eq ▸ hΦ_targ ⟨α_ray s, hmem_ray s (hIcc_Ioo ⟨le_rfl, hs.2⟩), rfl⟩).2.1
      have hVs0 : V_ray s_0 ∈ Set.Ioo (-H.V_0) 0 :=
        (H.htarget_eq ▸ hΦ_targ ⟨α_ray s_0, hmem_ray s_0 (hIcc_Ioo ⟨hs.2, le_rfl⟩), rfl⟩).2.1
      linarith only [hneg, hVs.2, hVs0.1]
    have hθ_coord_bd : ∀ (i : Fin 4), (i = 2 ∨ i = 3) →
        |Φ (α_ray s) i - Φ (α_ray s_0) i| ≤ Δ_θ := by
      intro i hi
      let dθ_fn : ℝ → ℝ := fun t => -pderiv4 0 (fun w => Φ w i) (α_ray t)
      have hdθ_c : ContinuousOn dθ_fn (Set.Icc s s_0) :=
        ((((hdΦ_sm i).continuousOn.comp hα_cont.continuousOn hmem_ray).mono hIcc_Ioo)).neg
      have hftc : (∫ t in s..s_0, dθ_fn t) = Φ (α_ray s_0) i - Φ (α_ray s) i :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hcoord_deriv i t (hIcc_Ioo (by rwa [Set.uIcc_of_le hs.2] at ht)))
          (hdθ_c.intervalIntegrable_of_Icc hs.2)
      have hpt_θ : ∀ t ∈ Set.Icc s s_0, |dθ_fn t| ≤ M_θ + dV_fn t := by
        intro t ht
        have hpt := global_ray_logDeriv_bound4 H hglob hU_open hΦ_open hΦ_targ hΦ_left hΦ_smooth
          hΦ_inv_smooth (fun q μ ν => cMetricInChart4_symm g_ext fc.c q μ ν)
          (fun a b q hq => fc.hM_near q (hU_ball hq) a b) hpull_metric hpos_time
          (hmem_ray t (hIcc_Ioo ht))
        have hBt := hB_and_Ku t (hIcc_Ioc ht)
        have hdU_ge : dU_min ≤ deriv hglob.U_aff (u_ray t) :=
          isMinOn_iff.mp hdU_min_on (u_ray t) hBt.2
        have hv0_le : pderiv4 0 (fun w => Φ w 0) (α_ray t) ≤ v0_max := by
          rw [le_div_iff₀ hdU_min_pos, mul_comm]
          calc deriv hglob.U_aff u_dmin * pderiv4 0 (fun w => Φ w 0) (α_ray t)
              ≤ deriv hglob.U_aff (u_ray t) * pderiv4 0 (fun w => Φ w 0) (α_ray t) :=
                mul_le_mul_of_nonneg_right hdU_ge
                  (hpos_time _ (hmem_ray t (hIcc_Ioo ht))).1.le
            _ = B_fn (α_ray t) := rfl
            _ ≤ B_max := hBt.1
        have hC_coeff_nn : 0 ≤ hglob.C_global + 2 * hglob.C_global ^ 3 := by
          have := hglob.hC_global_nn; positivity
        change |-pderiv4 0 (fun w => Φ w i) (α_ray t)| ≤
          (hglob.C_global + 2 * hglob.C_global ^ 3) * v0_max +
            pderiv4 0 (fun w => Φ w 1) (α_ray t)
        rw [abs_neg]
        rcases hi with rfl | rfl
        · exact hpt.2.2.2.2.1.trans (add_le_add_left
            (mul_le_mul_of_nonneg_left hv0_le hC_coeff_nn) _)
        · exact hpt.2.2.2.2.2.trans (add_le_add_left
            (mul_le_mul_of_nonneg_left hv0_le hC_coeff_nn) _)
      have hMθ_ii : IntervalIntegrable (fun _ : ℝ => M_θ) volume s s_0 :=
        intervalIntegrable_const
      have hdV_ii : IntervalIntegrable dV_fn volume s s_0 :=
        hdV_c.intervalIntegrable_of_Icc hs.2
      have hsum_ii : IntervalIntegrable (fun t : ℝ => M_θ + dV_fn t) volume s s_0 :=
        hMθ_ii.add hdV_ii
      have hneg_ii : IntervalIntegrable (fun t : ℝ => -(M_θ + dV_fn t)) volume s s_0 :=
        hsum_ii.neg
      have hup := intervalIntegral.integral_mono_on hs.2
        (hdθ_c.intervalIntegrable_of_Icc hs.2) hsum_ii
        (fun t ht => (le_abs_self _).trans (hpt_θ t ht))
      have hlo := intervalIntegral.integral_mono_on hs.2
        hneg_ii (hdθ_c.intervalIntegrable_of_Icc hs.2)
        (fun t ht => neg_le_of_abs_le (hpt_θ t ht))
      rw [intervalIntegral.integral_add hMθ_ii hdV_ii,
        intervalIntegral.integral_const, smul_eq_mul] at hup
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_add hMθ_ii hdV_ii,
        intervalIntegral.integral_const, smul_eq_mul] at hlo
      have hM_nn : 0 ≤ M_θ := by
        have := hglob.hC_global_nn
        have : 0 ≤ v0_max := div_nonneg hB_max_pos.le hdU_min_pos.le
        change 0 ≤ (hglob.C_global + 2 * hglob.C_global ^ 3) * v0_max
        positivity
      have hss0 : (s_0 - s) * M_θ ≤ s_0 * M_θ :=
        mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hM_nn
      rw [abs_le]
      change -(s_0 * M_θ + H.V_0) ≤ _ ∧ _ ≤ s_0 * M_θ + H.V_0
      exact ⟨by linarith only [hftc, hup, hss0, hint_dV],
        by linarith only [hftc, hlo, hss0, hint_dV]⟩
    have hKang_s : (Φ (α_ray s) 2, Φ (α_ray s) 3) ∈ K_ang := by
      rw [Metric.mem_closedBall]
      have hd1 : dist (Φ (α_ray s) 2, Φ (α_ray s) 3) (Φ (α_ray s_0) 2, Φ (α_ray s_0) 3) ≤ Δ_θ := by
        rw [Prod.dist_eq]
        exact max_le (by simpa [Real.dist_eq] using hθ_coord_bd 2 (Or.inl rfl))
          (by simpa [Real.dist_eq] using hθ_coord_bd 3 (Or.inr rfl))
      have hd2 : dist (Φ (α_ray s_0) 2, Φ (α_ray s_0) 3) (0, 0) ≤ R_θ_init :=
        isMaxOn_iff.mp hθ_max_on y' hyK
      exact (dist_triangle _ (Φ (α_ray s_0) 2, Φ (α_ray s_0) 3) _).trans (add_le_add hd1 hd2 |>.trans_eq (add_comm _ _))
    exact ⟨hKu_s, hKang_s⟩
  exact no_localized_crossing_family_of_curvatureBlowUp4 H hblow hp1 hp2 h_w1p fc
    hr_pos hr_le hτ_pos hτ_le hr_small hU_in_H hKu_comp hKu_sub hKang_comp hKang_sub
    hE₁_meas hE₁_sub hN_pos hE₁_strip

end TruthMines.StrongCosmicCensorship
