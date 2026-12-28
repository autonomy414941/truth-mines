module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereEmbedding

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ### Smooth multipliers and the Sobolev algebra on the sphere -/

noncomputable def extendBilinCompletion {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) :
    E →L[ℝ] E →L[ℝ] E :=
  (B₀.mkContinuous C hB₀).extend ι

lemma extendBilinCompletion_eq {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (hd : DenseRange ι) (hui : IsUniformInducing ι)
    (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) (p : P) :
    extendBilinCompletion ι B₀ C hB₀ (ι p) = B₀ p := by
  unfold extendBilinCompletion
  rw [ContinuousLinearMap.extend_eq _ hd hui]
  rfl

lemma clm_eq_of_dense_range {X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : X → E} (hd : DenseRange φ)
    {L₁ L₂ : E →L[ℝ] F} (h : ∀ x : X, L₁ (φ x) = L₂ (φ x)) :
    L₁ = L₂ := by
  ext u
  have hcl : IsClosed {w : E | L₁ w = L₂ w} := isClosed_eq L₁.continuous L₂.continuous
  have hsub : Set.range φ ⊆ {w : E | L₁ w = L₂ w} := by
    rintro _ ⟨x, rfl⟩; exact h x
  have huniv : closure (Set.range φ) = Set.univ := hd.closure_eq
  have hu : u ∈ closure (Set.range φ) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hu

lemma clm_bilin_eq_of_dense {X E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : X → E} (hdE : DenseRange φ)
    {ψ : X → F} (hdF : DenseRange ψ)
    {B₁ B₂ : E →L[ℝ] F →L[ℝ] G}
    (h : ∀ x y : X, B₁ (φ x) (ψ y) = B₂ (φ x) (ψ y)) :
    B₁ = B₂ :=
  clm_eq_of_dense_range hdE fun x => clm_eq_of_dense_range hdF (h x)

/-- Pointwise reciprocal of a strictly positive `SmoothSphereFn`. -/
noncomputable def SmoothSphereFn.invOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) : SmoothSphereFn where
  chart b p := (a.chart b p)⁻¹
  smooth b := (a.smooth b).inv fun p => ne_of_gt (ha b p)
  transition p hp := by rw [a.transition p hp]

lemma SmoothSphereFn.halfTurnLinear_mul (f g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (f * g) =
      SmoothSphereFn.halfTurnLinear f * SmoothSphereFn.halfTurnLinear g := by
  ext b p; rfl

lemma sphereSobolevInner_add_self_le (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (f + g) (f + g) ≤
      2 * sphereSobolevInner s f f + 2 * sphereSobolevInner s g g := by
  have hsub : 0 ≤ sphereSobolevInner s (f - g) (f - g) :=
    sphereSobolevInner_self_nonneg s (f - g)
  have hadd_exp : sphereSobolevInner s (f + g) (f + g) =
      sphereSobolevInner s f f + 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_add_right, sphereSobolevInner_comm s g f]
    ring
  have hsub_exp : sphereSobolevInner s (f - g) (f - g) =
      sphereSobolevInner s f f - 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_sub_left, sphereSobolevInner_sub_right,
        sphereSobolevInner_sub_right, sphereSobolevInner_comm s g f]
    ring
  linarith

lemma exists_sphereSobolevInner_mul_smooth_le (s : ℕ) :
    ∀ a : SmoothSphereFn, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : SmoothSphereFn,
        sphereSobolevInner s (a * u) (a * u) ≤ C * sphereSobolevInner s u u := by
  induction s with
  | zero =>
    intro a
    let B2 : Set Pt2 := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
    have hB2_cpt : IsCompact B2 := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mt, hMt⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth true).continuous.pow 2).continuousOn)
    obtain ⟨Mf, hMf⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth false).continuous.pow 2).continuousOn)
    let M : ℝ := max 0 (max Mt Mf)
    have hM_nn : 0 ≤ M := le_max_left 0 _
    refine ⟨M, hM_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hdiff_nn : 0 ≤ sphereIntegral (M • (u * u) - (a * u) * (a * u)) := by
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
      by_cases hp : normSq2 p < 2
      · have hp_box : p ∈ B2 := mem_box2_of_normSq2_le_four (by linarith)
        have ha_le : (a.chart b p) ^ 2 ≤ M := by
          cases b
          · have h1 := hMf p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_right Mt Mf).trans (le_max_right 0 _))
          · have h1 := hMt p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_left Mt Mf).trans (le_max_right 0 _))
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.mul_chart]
        have hpt : 0 ≤ M * (u.chart b p * u.chart b p) -
            a.chart b p * u.chart b p * (a.chart b p * u.chart b p) := by
          have : a.chart b p * u.chart b p * (a.chart b p * u.chart b p) =
              (a.chart b p) ^ 2 * (u.chart b p) ^ 2 := by ring
          rw [this]
          have : u.chart b p * u.chart b p = (u.chart b p) ^ 2 := by ring
          rw [this]
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _))
        exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
          (le_of_lt (roundAreaWeight2_pos p))
      · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp
    have hlin : sphereIntegral (M • (u * u) - (a * u) * (a * u)) =
        M * sphereIntegral (u * u) - sphereIntegral ((a * u) * (a * u)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  | succ s ih =>
    intro a
    obtain ⟨Ca, hCa_nn, hCa⟩ := ih a
    have hLj : ∀ j : Fin 3, ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ u : SmoothSphereFn,
          sphereSobolevInner s ((killL j a) * u) ((killL j a) * u) ≤
            Cj * sphereSobolevInner s u u := fun j => ih (killL j a)
    choose Cj hCj_nn hCj using hLj
    let C_tot : ℝ := Ca + 2 * Ca + 2 * ∑ j : Fin 3, Cj j
    have hC_tot_nn : 0 ≤ C_tot := by
      dsimp [C_tot]
      have : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
      linarith
    refine ⟨C_tot, hC_tot_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hsum_u_nn : 0 ≤ ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) :=
      Finset.sum_nonneg fun j _ => sphereSobolevInner_self_nonneg s _
    have hu_nn : 0 ≤ sphereSobolevInner s u u := sphereSobolevInner_self_nonneg s u
    have hsum_le :
        (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u))) ≤
        (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
        (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
      calc (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u)))
          ≤ ∑ j : Fin 3, (2 * (Cj j * sphereSobolevInner s u u) +
              2 * (Ca * sphereSobolevInner s (killL j u) (killL j u))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [killL_mul]
            exact (sphereSobolevInner_add_self_le s _ _).trans
              (add_le_add
                (mul_le_mul_of_nonneg_left (hCj j u) (by norm_num))
                (mul_le_mul_of_nonneg_left (hCa (killL j u)) (by norm_num)))
        _ = (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
            (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have h0_le := hCa u
    have hCj_sum_nn : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
    dsimp [C_tot]
    nlinarith

/-- Continuous linear multiplier `u ↦ a * u` on `SphereH s` for any smooth `a : SmoothSphereFn`. -/
noncomputable def mulSmoothCLM (a : SmoothSphereFn) (s : ℕ) :
    SphereH s →L[ℝ] SphereH s :=
  let C := (exists_sphereSobolevInner_mul_smooth_le s a).choose
  have hC := (exists_sphereSobolevInner_mul_smooth_le s a).choose_spec
  extendSmoothCLM s s (LinearMap.mulLeft ℝ a) (Real.sqrt C) (Real.sqrt_nonneg C) fun u => by
    rw [Real.sq_sqrt hC.1]
    exact hC.2 u

@[simp] lemma mulSmoothCLM_smooth (a : SmoothSphereFn) (s : ℕ) (u : SmoothSphereFn) :
    mulSmoothCLM a s (smoothToSphereH s u) = smoothToSphereH s (a * u) := by
  unfold mulSmoothCLM
  exact extendSmoothCLM_smooth s s (LinearMap.mulLeft ℝ a) _ _ _ u

lemma evalChartH_mulSmoothCLM {s : ℕ} (hs : 2 ≤ s) (a : SmoothSphereFn)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (mulSmoothCLM a s u) b p =
      a.chart b p * evalChartH s hs u b p := by
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box s hs _ b hp, evalChartH_eq_box s hs u b hp]
    let L₁ : SphereH s →L[ℝ] ℝ := (evalIterPDerivCLM s [] hs b p hp).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ := (a.chart b p) • evalIterPDerivCLM s [] hs b p hp
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by dsimp [L₁, L₂]; simp [iterPDeriv])) u
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle; exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_box : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    let L₁ : SphereH s →L[ℝ] ℝ :=
      (evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ :=
      (a.chart b p) • evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by
        dsimp [L₁, L₂]
        simp only [_root_.smul_apply, mulSmoothCLM_smooth, evalIterPDerivCLM_smooth, iterPDeriv,
          SmoothSphereFn.mul_chart, a.transition_bool b hne, smul_eq_mul])) u

/-! #### Sobolev Banach Algebra `sphereMulCLM` on `SphereH s` (`s ≥ 3`) -/

/-- Uniform global `L^∞(S²)` Sobolev embedding constant `sphereSupConst ≥ 0`
controlling `|evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖` for all `s ≥ 2`. -/
noncomputable def sphereSupConst : ℝ :=
  max (sobolevBox2Const true []) (sobolevBox2Const false [])

lemma sphereSupConst_nonneg : 0 ≤ sphereSupConst :=
  (sobolevBox2Const_nonneg true []).trans (le_max_left _ _)

lemma sobolevBox2Const_nil_le_sphereSupConst (b : Bool) :
    sobolevBox2Const b [] ≤ sphereSupConst := by
  unfold sphereSupConst
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma abs_evalChartH_le_sphereSupConst {s : ℕ} (hs : 2 ≤ s) (u : SphereH s)
    (b : Bool) (p : Pt2) :
    |evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖ := by
  unfold evalChartH
  split_ifs with hp
  · exact (abs_evalIterPDerivCLM_le s [] hs b p hp u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst b) (norm_nonneg u))
  · exact (abs_evalIterPDerivCLM_le s [] hs (!b) (stereoTransition2 p) _ u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst (!b)) (norm_nonneg u))

lemma sphereSobolevInner_zero_mul_le (u v : SmoothSphereFn) :
    sphereSobolevInner 0 (u * v) (u * v) ≤
      sphereSupConst ^ 2 * sphereSobolevInner 2 u u * sphereSobolevInner 0 v v := by
  let M : ℝ := sphereSupConst ^ 2 * sphereSobolevInner 2 u u
  change sphereIntegral ((u * v) * (u * v)) ≤ M * sphereIntegral (v * v)
  suffices hnn : 0 ≤ sphereIntegral (M • (v * v) - (u * v) * (u * v)) by
    have hlin : sphereIntegral (M • (v * v) - (u * v) * (u * v)) =
        M * sphereIntegral (v * v) - sphereIntegral ((u * v) * (u * v)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  by_cases hp : normSq2 p < 2
  · have hu_abs : |u.chart b p| ≤ sphereSupConst * ‖smoothToSphereH 2 u‖ := by
      rw [← evalChartH_smooth 2 (by omega) u b p]
      exact abs_evalChartH_le_sphereSupConst (by omega) (smoothToSphereH 2 u) b p
    have hu_sq : (u.chart b p) ^ 2 ≤ M := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      rw [sq_abs, mul_pow, norm_sq_smoothToSphereH] at h1
      exact h1
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]
    have hpt : 0 ≤ M * (v.chart b p * v.chart b p) -
        u.chart b p * v.chart b p * (u.chart b p * v.chart b p) := by
      have hrew1 : u.chart b p * v.chart b p * (u.chart b p * v.chart b p) =
          (u.chart b p) ^ 2 * (v.chart b p) ^ 2 := by ring
      have hrew2 : v.chart b p * v.chart b p = (v.chart b p) ^ 2 := by ring
      rw [hrew1, hrew2]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _))
    exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
      (le_of_lt (roundAreaWeight2_pos p))
  · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp

lemma sphereSobolevInner_killWordL_add_le (r : ℕ) (α : List (Fin 3)) (f : SmoothSphereFn) :
    sphereSobolevInner r (killWordL α f) (killWordL α f) ≤
      sphereSobolevInner (r + α.length) f f := by
  induction α generalizing r with
  | nil => simp [killWordL]
  | cons j α ih =>
    simp only [killWordL, LinearMap.comp_apply, List.length_cons]
    have h1 := sphereSobolevInner_killL_le_succ r j (killWordL α f)
    have h2 := ih (r + 1)
    have hlen : r + 1 + α.length = r + (α.length + 1) := by omega
    rw [hlen] at h2
    exact h1.trans h2

lemma sphereSobolevInner_killWord_mul_le {s : ℕ} (hs : 3 ≤ s) :
    ∀ (r : ℕ) (β γ : List (Fin 3)) (u v : SmoothSphereFn),
      r + β.length + γ.length ≤ s →
      sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤
        (13 : ℝ) ^ r * sphereSupConst ^ 2 *
          sphereSobolevInner s u u * sphereSobolevInner s v v := by
  intro r
  induction r with
  | zero =>
    intro β γ u v hlen
    simp only [pow_zero, one_mul]
    have hsplit : 2 + β.length ≤ s ∨ 2 + γ.length ≤ s := by omega
    rcases hsplit with hβ | hγ
    · calc sphereSobolevInner 0 ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL β u) (killWordL β u) *
              sphereSobolevInner 0 (killWordL γ v) (killWordL γ v) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + β.length) u u *
              sphereSobolevInner (0 + γ.length) v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 β u) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 γ v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hβ u) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
    · rw [mul_comm (killWordL β u) (killWordL γ v)]
      calc sphereSobolevInner 0 ((killWordL γ v) * (killWordL β u))
            ((killWordL γ v) * (killWordL β u))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL γ v) (killWordL γ v) *
              sphereSobolevInner 0 (killWordL β u) (killWordL β u) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + γ.length) v v *
              sphereSobolevInner (0 + β.length) u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 γ v) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 β u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s v v * sphereSobolevInner s u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hγ v) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ = sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by ring
  | succ r ih =>
    intro β γ u v hlen
    let K : ℝ := (13 : ℝ) ^ r * sphereSupConst ^ 2 *
      sphereSobolevInner s u u * sphereSobolevInner s v v
    simp only [sphereSobolevInner]
    have h0 : sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤ K :=
      ih β γ u v (by omega)
    have hsum :
        (∑ j : Fin 3, sphereSobolevInner r
          (killL j ((killWordL β u) * (killWordL γ v)))
          (killL j ((killWordL β u) * (killWordL γ v)))) ≤ 12 * K := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v))) ≤ 4 * K := by
        intro j _
        rw [killL_mul]
        have h1 : sphereSobolevInner r
            ((killL j (killWordL β u)) * (killWordL γ v))
            ((killL j (killWordL β u)) * (killWordL γ v)) ≤ K :=
          ih (j :: β) γ u v (by simp; omega)
        have h2 : sphereSobolevInner r
            ((killWordL β u) * (killL j (killWordL γ v)))
            ((killWordL β u) * (killL j (killWordL γ v))) ≤ K :=
          ih β (j :: γ) u v (by simp; omega)
        have hadd := sphereSobolevInner_add_self_le r
          ((killL j (killWordL β u)) * (killWordL γ v))
          ((killWordL β u) * (killL j (killWordL γ v)))
        linarith
      calc (∑ j : Fin 3, sphereSobolevInner r
              (killL j ((killWordL β u) * (killWordL γ v)))
              (killL j ((killWordL β u) * (killWordL γ v))))
          ≤ ∑ _j : Fin 3, (4 * K) := Finset.sum_le_sum hterm
        _ = 12 * K := by simp; ring
    calc sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v)) +
          ∑ j : Fin 3, sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v)))
        ≤ K + 12 * K := add_le_add h0 hsum
      _ = (13 : ℝ) ^ (r + 1) * sphereSupConst ^ 2 *
            sphereSobolevInner s u u * sphereSobolevInner s v v := by
          dsimp [K]; rw [pow_succ]; ring

/-- Sobolev Banach-algebra constant `sphereAlgConst s ≥ 1` on `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereAlgConst (s : ℕ) : ℝ :=
  max 1 (Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst)

lemma one_le_sphereAlgConst (s : ℕ) : 1 ≤ sphereAlgConst s :=
  le_max_left 1 _

lemma sphereAlgConst_pos (s : ℕ) : 0 < sphereAlgConst s :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereAlgConst s)

lemma norm_smoothToSphereH_mul_le {s : ℕ} (hs : 3 ≤ s) (u v : SmoothSphereFn) :
    ‖smoothToSphereH s (u * v)‖ ≤
      sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖ := by
  have hsq : ‖smoothToSphereH s (u * v)‖ ^ 2 ≤
      (sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖) ^ 2 := by
    rw [norm_sq_smoothToSphereH, mul_pow, mul_pow, norm_sq_smoothToSphereH,
        norm_sq_smoothToSphereH]
    have h0 := sphereSobolevInner_killWord_mul_le hs s [] [] u v (by simp)
    simp only [killWordL, LinearMap.id_apply] at h0
    have halg_sq : (13 : ℝ) ^ s * sphereSupConst ^ 2 ≤ (sphereAlgConst s) ^ 2 := by
      have h1 : Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst ≤ sphereAlgConst s :=
        le_max_right 1 _
      have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) sphereSupConst_nonneg) h1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right halg_sq (sphereSobolevInner_self_nonneg s u))
      (sphereSobolevInner_self_nonneg s v)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
       Real.sqrt_sq (mul_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _))
         (norm_nonneg _))] at h

lemma opNorm_mulSmoothCLM_le {s : ℕ} (hs : 3 ≤ s) (u : SmoothSphereFn) :
    ‖mulSmoothCLM u s‖ ≤ sphereAlgConst s * ‖smoothToSphereH s u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _)) fun v => ?_
  refine le_of_smoothToSphereH_le
    (continuous_norm.comp (mulSmoothCLM u s).continuous)
    (continuous_const.mul continuous_norm) (fun g => ?_) v
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [mulSmoothCLM_smooth]
  exact norm_smoothToSphereH_mul_le hs u g

/-- Continuous bilinear Banach-algebra multiplication on `SphereH s` for all `s ≥ 3`. -/
noncomputable def sphereMulPreLM (s : ℕ) :
    SpherePreH s →ₗ[ℝ] (SphereH s →L[ℝ] SphereH s) where
  toFun u := mulSmoothCLM u.val s
  map_add' u₁ u₂ := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.add_val, add_mul, smoothToSphereH_add]
  map_smul' c u := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.smul_val, smul_mul_assoc, smoothToSphereH_smul]

noncomputable def sphereMulCLM (s : ℕ) (hs : 3 ≤ s) :
    SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
  extendBilinCompletion
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    (sphereMulPreLM s) (sphereAlgConst s) fun u => by
      have h1 := opNorm_mulSmoothCLM_le hs u.val
      have hnorm : ‖smoothToSphereH s u.val‖ = ‖u‖ :=
        (preToSphereHLI s).norm_map u
      rwa [hnorm] at h1

lemma sphereMulCLM_smooth_left {s : ℕ} (hs : 3 ≤ s) (f : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) = mulSmoothCLM f s := by
  unfold sphereMulCLM
  exact extendBilinCompletion_eq
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)
    (sphereMulPreLM s) (sphereAlgConst s) _ ⟨f⟩

@[simp] lemma sphereMulCLM_smooth {s : ℕ} (hs : 3 ≤ s) (f g : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g) =
      smoothToSphereH s (f * g) := by
  rw [sphereMulCLM_smooth_left, mulSmoothCLM_smooth]

/-- Multiplicative identity `1 ∈ SphereH s`. -/
noncomputable def sphereOneH (s : ℕ) : SphereH s :=
  smoothToSphereH s 1

lemma evalChartH_sphereOneH {s : ℕ} (hs : 2 ≤ s) (b : Bool) (p : Pt2) :
    evalChartH s hs (sphereOneH s) b p = 1 := by
  unfold sphereOneH
  rw [evalChartH_smooth]
  rfl

lemma evalChartH_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s)
    (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereMulCLM s hs u v) b p =
      evalChartH s (by omega) u b p * evalChartH s (by omega) v b p := by
  have hs_nil : ([] : List Bool).length + 2 ≤ s := by simp; omega
  have hbox_ev : ∀ (c : Bool) (q : Pt2) (hq : q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2),
      evalIterPDerivCLM s [] hs_nil c q hq (sphereMulCLM s hs u v) =
        evalIterPDerivCLM s [] hs_nil c q hq u *
          evalIterPDerivCLM s [] hs_nil c q hq v := by
    intro c q hq
    let ev := evalIterPDerivCLM s [] hs_nil c q hq
    let B₁ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) ℝ) ev).comp (sphereMulCLM s hs)
    let B₂ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ev.smulRight ev
    have heq := clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
      (B₁ := B₁) (B₂ := B₂) fun f g => by
        dsimp [B₁, B₂, ev]
        simp [iterPDeriv]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v
  unfold evalChartH
  split_ifs with hp
  · exact hbox_ev b p hp
  · exact hbox_ev (!b) (stereoTransition2 p) _

lemma evalChartH_add {s : ℕ} (hs : 2 ≤ s) (w₁ w₂ : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (w₁ + w₂) b p = evalChartH s hs w₁ b p + evalChartH s hs w₂ b p := by
  unfold evalChartH
  split_ifs with hp <;> exact map_add _ w₁ w₂

end TruthMines.SubextremalKerrHorizonGluing
