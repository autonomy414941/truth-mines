module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Defs
public import TruthMines.Results.VacuumShrinkingEndContinuation.BianchiStress
public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedBianchi
public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedCurvCurrent
public import TruthMines.Results.VacuumShrinkingEndContinuation.ChartPullback
public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Moving-Cone Divergence Calculus, All-Rank Commuted Energy Grönwall, and 4D Vacuum `L⁴` Closure

Stage I.2–I.4 analytic core of the shrinking-cone continuation proof:

1. **3D Ball Polar Integration, 3D Ball Divergence Theorem, and 4D Moving-Ball Leibniz–Divergence**
   (`integral_closedBall_eq_toSphere_radial`, `integral_closedBall_div3_eq_toSphere`,
   `hasDerivAt_movingClosedBall_integral`, `movingClosedBall_spacetimeDiv4_eq`):
   Exact polar disintegration over `S² = Metric.sphere (0 : Vec3) 1` with surface measure
   `sphereMeasure3 = (volume : Measure Vec3).toSphere`, exact 3D divergence identity on
   `Metric.closedBall (0 : Vec3) ρ`, and exact `HasDerivAt` moving-ball spacetime divergence
   identity for slice integrals `t ↦ ∫_{‖x‖ ≤ -t} J⁰(t, x) dx`.
2. **Exact ADM Densitized Curvature Energy & Outflow Sign**
   (`sqrt_neg_det_mul_rankedCurvCurrent4_zero_eq`, `rankedCurvCurrent4_lateral_outflow_nonneg`):
   Proves `√(-det g) J_T^{(j), 0} = (1 / 4) |∇^j Rm|_{G_T}² √(det h)` identically (zero lapse
   distortion on `t`-slices) and `J_T^{(j), 0} + ∑_i ω_i J_T^{(j), i} ≥ 0` on `‖x‖ = -t`.
3. **All-Rank Commuted Curvature Energy Grönwall Inequality (1)**
   (`sliceCurvEnergy4_gronwall_le`, `sliceCurvEnergy4_zero_gronwall_le`):
   Integrates `√(E_j(t) + δ²)` across `[-R, 0)` and passes to `δ ↓ 0` without equivalent-norm loss.
4. **4D Vacuum Moving-Cone `L³` Trace, Algebraic Reconstruction Curl IBP, and Short-Slab `L⁴` Bound**
   (`sliceCurvL34_short_slab_sup_le`): closes the moving-cone `L³`/`L⁴` trace-and-commutator
   estimates `(2)–(4)` on short subslabs with small scale-invariant deformation budget (combined in
   `LowOrderClosure.lean` and `SpikeSubdivision.lean` to propagate `w₀` and `w₁` across narrow
   deformation spikes).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Pointwise Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. 3D Ball Polar Integration, 3D Ball Divergence, and 4D Moving-Ball Divergence -/

/-- Canonical surface measure `(volume : Measure Vec3).toSphere` on the unit 2-sphere `S² ⊂ ℝ³`. -/
def sphereMeasure3 : Measure (Metric.sphere (0 : Vec3) 1) :=
  (volume : Measure Vec3).toSphere

instance : IsFiniteMeasure sphereMeasure3 := by
  unfold sphereMeasure3
  infer_instance

instance : CompactSpace (Metric.sphere (0 : Vec3) 1) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Vec3) 1)

lemma contDiff_mkSpacetimePt4_slice (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mkSpacetimePt4 t) := by
  have heq : mkSpacetimePt4 t = fun x : Vec3 =>
      t • basisE4 0 + ∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j) := by
    ext x μ; rw [mkSpacetimePt4_eq_basis_sum]
  rw [heq]
  exact contDiff_const.add (ContDiff.sum fun j _ =>
    ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff).smul contDiff_const)

lemma continuous_mkSpacetimePt4_slice (t : ℝ) :
    Continuous (mkSpacetimePt4 t) :=
  ((contDiff_mkSpacetimePt4_slice t).of_le (by simp : (0 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous

lemma contDiffOn_one_mkSpacetimePt4_slice (t : ℝ) (s : Set Vec3) :
    ContDiffOn ℝ 1 (mkSpacetimePt4 t) s :=
  ((contDiff_mkSpacetimePt4_slice t).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn

lemma finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

lemma smul_unitClosedBall_vec3 {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • Metric.closedBall (0 : Vec3) 1 = Metric.closedBall (0 : Vec3) ρ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith
  · intro hx
    refine ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ.ne' x⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_eq_div]
    exact (div_le_one hρ).mpr hx

/-- Rescaling a 3D closed-ball integral `∫_{‖x‖ ≤ ρ} F(x) dx = ρ³ ∫_{‖y‖ ≤ 1} F(ρ y) dy`. -/
lemma setIntegral_closedBall_smul {ρ : ℝ} (hρ : 0 < ρ) (F : Vec3 → ℝ) :
    (∫ x in Metric.closedBall (0 : Vec3) ρ, F x) =
      ρ ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1, F (ρ • y) := by
  have h1 := (volume : Measure Vec3).setIntegral_comp_smul F (Metric.closedBall (0 : Vec3) 1) hρ.ne'
  rw [finrank_vec3, smul_unitClosedBall_vec3 hρ,
      abs_of_pos (inv_pos.mpr (pow_pos hρ 3)), smul_eq_mul] at h1
  have hne : ρ ^ 3 ≠ 0 := (pow_pos hρ 3).ne'
  calc (∫ x in Metric.closedBall (0 : Vec3) ρ, F x)
      = ρ ^ 3 * ((ρ ^ 3)⁻¹ * ∫ x in Metric.closedBall (0 : Vec3) ρ, F x) := by
          field_simp [hne]
    _ = ρ ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1, F (ρ • y) := by rw [← h1]

lemma ball_ae_eq_closedBall_vec3 (ρ : ℝ) :
    (Metric.ball (0 : Vec3) ρ : Set Vec3) =ᵐ[volume] Metric.closedBall (0 : Vec3) ρ := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall]
    exact measure_empty
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume (0 : Vec3) ρ

/-- **Exact 3D Ball Polar Coordinate Disintegration**:
For any `ρ > 0` and any `F : Vec3 → ℝ` continuous on `Metric.closedBall (0 : Vec3) ρ`,
`∫_{‖x‖ ≤ ρ} F(x) dx = ∫_{om ∈ S²} (∫_0^ρ r² F(r om) dr) dσ(om)`. -/
theorem integral_closedBall_eq_toSphere_radial {ρ : ℝ} (hρ : 0 < ρ)
    {F : Vec3 → ℝ} (hF : ContinuousOn F (Metric.closedBall (0 : Vec3) ρ)) :
    (∫ x in Metric.closedBall (0 : Vec3) ρ, F x) =
      ∫ om : Metric.sphere (0 : Vec3) 1,
        (∫ r in (0 : ℝ)..ρ, r ^ 2 * F (r • (om : Vec3))) ∂sphereMeasure3 := by
  have hae := ball_ae_eq_closedBall_vec3 ρ
  rw [← setIntegral_congr_set hae]
  let G : Vec3 → ℝ := (Metric.ball (0 : Vec3) ρ).indicator F
  have hF_int : IntegrableOn F (Metric.closedBall (0 : Vec3) ρ) volume :=
    hF.integrableOn_compact (isCompact_closedBall (0 : Vec3) ρ)
  have hG_int : Integrable G volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (hF_int.mono_set Metric.ball_subset_closedBall)
  change (∫ x in Metric.ball (0 : Vec3) ρ, F x) = _
  rw [← integral_indicator measurableSet_ball]
  change (∫ x : Vec3, G x) = _
  let S_nz : Set Vec3 := {(0 : Vec3)}ᶜ
  have hS_nz_meas : MeasurableSet S_nz := (measurableSet_singleton (0 : Vec3)).compl
  have hsub : (∫ x : Vec3, G x) =
      ∫ x : S_nz, G x.1 ∂(volume.comap (Subtype.val : S_nz → Vec3)) := by
    rw [integral_subtype_comap hS_nz_meas G, restrict_compl_singleton]
  rw [hsub]
  let e := homeomorphUnitSphereProd Vec3
  let H : Metric.sphere (0 : Vec3) 1 × Ioi (0 : ℝ) → ℝ := fun p => G ((e.symm p).1)
  have hGe : (fun x : S_nz => G x.1) = H ∘ e := by
    ext x; simp [H, Function.comp]
  have mp := (volume : Measure Vec3).measurePreserving_homeomorphUnitSphereProd
  have hcomap_int : Integrable (fun x : S_nz => G x.1)
      (volume.comap (Subtype.val : S_nz → Vec3)) :=
    (integrableOn_iff_comap_subtypeVal hS_nz_meas).mp hG_int.integrableOn
  have hH_int' : Integrable H
      (sphereMeasure3.prod (Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1))) := by
    have h1 : Integrable (H ∘ e) (volume.comap (Subtype.val : S_nz → Vec3)) := by rwa [← hGe]
    exact (mp.integrable_comp_emb (Homeomorph.measurableEmbedding e)).mp h1
  have hcomp_eq :
      (∫ x : S_nz, G x.1 ∂(volume.comap (Subtype.val : S_nz → Vec3))) =
        ∫ p, H p ∂(sphereMeasure3.prod (Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1))) := by
    rw [hGe]
    exact mp.integral_comp (Homeomorph.measurableEmbedding e) H
  rw [hcomp_eq]
  rw [finrank_vec3] at hH_int' ⊢
  change (∫ p, H p ∂(sphereMeasure3.prod (Measure.volumeIoiPow 2))) = _
  rw [MeasureTheory.integral_prod H hH_int']
  refine integral_congr_ae (Eventually.of_forall fun om => ?_)
  have hom_norm : ‖(om : Vec3)‖ = 1 := by simp
  let g_om : ℝ → ℝ := (Ioo (0 : ℝ) ρ).indicator (fun s => F (s • (om : Vec3)))
  have hH_eval : ∀ r : Ioi (0 : ℝ), H (om, r) = g_om r.1 := by
    intro r
    have hr_pos : 0 < r.1 := r.2
    dsimp [H, G, g_om, e]
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    have hmem : r.1 • (om : Vec3) ∈ Metric.ball (0 : Vec3) ρ ↔ r.1 ∈ Ioo (0 : ℝ) ρ := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hom_norm, mul_one, Set.mem_Ioo]
      exact ⟨fun h => ⟨hr_pos, h⟩, fun h => h.2⟩
    by_cases h : r.1 ∈ Ioo (0 : ℝ) ρ
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (fun hm => h (hmem.mp hm)), Set.indicator_of_notMem h]
  simp_rw [hH_eval]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const 2).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ 2) • g_om a)]
  have hcongr1 :
      (∫ a in Ioi (0 : ℝ), Real.toNNReal (a ^ 2) • g_om a) =
        ∫ a in Ioi (0 : ℝ), (Ioo (0 : ℝ) ρ).indicator (fun s => s ^ 2 * F (s • (om : Vec3))) a := by
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg a), smul_eq_mul]
    dsimp [g_om]
    by_cases h : a ∈ Ioo (0 : ℝ) ρ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hcongr1, setIntegral_indicator measurableSet_Ioo]
  have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) ρ = Ioo (0 : ℝ) ρ :=
    Set.inter_eq_right.mpr fun _ hx => hx.1
  rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hρ.le]

/-! #### Smooth 3D norm squared, smooth compactly supported extension, and 3D Ball Divergence -/

private def normSq3 (x : Vec3) : ℝ :=
  ∑ i : Fin 3, (x i) ^ 2

private lemma normSq3_eq_norm_sq (x : Vec3) : normSq3 x = ‖x‖ ^ 2 := by
  simp [normSq3, PiLp.norm_sq_eq_of_L2]

private lemma contDiff_normSq3 : ContDiff ℝ (⊤ : ℕ∞) normSq3 := by
  unfold normSq3
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).pow 2

private lemma hasFDerivAt_normSq3 (x : Vec3) :
    HasFDerivAt normSq3
      (∑ i : Fin 3, (2 * x i) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x := by
  unfold normSq3
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h1 := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have heq_clm : ((2 : ℕ) • ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) x) ^ (2 - 1)) •
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) =
      (2 * x i) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) := by
    ext v
    change ((2 : ℕ) • (x i) ^ 1) * v i = (2 * x i) * v i
    rw [nsmul_eq_mul]; push_cast; ring
  rwa [heq_clm] at h1

private lemma pderiv3_norm_of_ne_zero {x : Vec3} (hx : x ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec3 => ‖y‖) x ∧
    pderiv3 i (fun y : Vec3 => ‖y‖) x = x i / ‖x‖ := by
  have hpos : 0 < normSq3 x := by
    rw [normSq3_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have heq : (fun y : Vec3 => ‖y‖) = fun y : Vec3 => Real.sqrt (normSq3 y) := by
    ext y; rw [normSq3_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  rw [heq]
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec3 => Real.sqrt (normSq3 y)) x :=
    (ContDiffAt.sqrt contDiff_normSq3.contDiffAt hpos.ne')
  refine ⟨hcd, ?_⟩
  have hfd := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x (hasFDerivAt_normSq3 x)
  unfold pderiv3
  have hval : fderiv ℝ (fun y : Vec3 => Real.sqrt (normSq3 y)) x (basisVec3 i) =
      (1 / (2 * Real.sqrt (normSq3 x))) * (2 * x i) := by
    change fderiv ℝ (Real.sqrt ∘ normSq3) x (basisVec3 i) = _
    rw [hfd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    change (1 / (2 * Real.sqrt (normSq3 x))) *
        (2 * x 0 * (basisVec3 i) 0 + 2 * x 1 * (basisVec3 i) 1 + 2 * x 2 * (basisVec3 i) 2) = _
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
  rw [hval, normSq3_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hne]

private lemma contDiff_pderiv3_one {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (pderiv3 i f) := by
  have hfd : ContDiff ℝ 0 (fderiv ℝ f) :=
    hf.fderiv_right (m := 0) (by exact_mod_cast le_rfl)
  exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).contDiff.of_le le_top).comp hfd).continuous

private lemma integral_cutoff_pderiv3 (i : Fin 3) {χ V : Vec3 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_cpt : HasCompactSupport χ) (hV : ContDiff ℝ 1 V) :
    (∫ x : Vec3, χ x * pderiv3 i V x) = - ∫ x : Vec3, pderiv3 i χ x * V x := by
  have hdχ_cont : Continuous (pderiv3 i χ) := contDiff_pderiv3_one hχ i
  have hdV_cont : Continuous (pderiv3 i V) := contDiff_pderiv3_one hV i
  have hdχ_cpt : HasCompactSupport (pderiv3 i χ) := by
    refine HasCompactSupport.intro hχ_cpt.isCompact fun x hx => ?_
    have hz : χ =ᶠ[nhds x] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport χ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
        isOpen_compl_iff.mpr hχ_cpt.isCompact.isClosed, hx⟩
    simp [pderiv3, hz.fderiv_eq]
  have hcpt1 : HasCompactSupport (fun x => pderiv3 i χ x * V x) :=
    HasCompactSupport.intro hdχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt2 : HasCompactSupport (fun x => χ x * pderiv3 i V x) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt3 : HasCompactSupport (fun x => χ x * V x) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdχ_cont.mul hV.continuous).integrable_of_hasCompactSupport hcpt1)
    ((hχ.continuous.mul hdV_cont).integrable_of_hasCompactSupport hcpt2)
    ((hχ.continuous.mul hV.continuous).integrable_of_hasCompactSupport hcpt3)
    (fun x _ => hχ.differentiable one_ne_zero x)
    (fun x _ => hV.differentiable one_ne_zero x)

private lemma exists_closedBall_margin_subset3 {U₃ : Set Vec3} (hU₃ : IsOpen U₃)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.closedBall (0 : Vec3) ρ ⊆ U₃) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ Metric.closedBall (0 : Vec3) (ρ + δ₀) ⊆ U₃ := by
  obtain ⟨δ, hδ_pos, hth⟩ :=
    (isCompact_closedBall (0 : Vec3) ρ).exists_thickening_subset_open hU₃ hsub
  refine ⟨δ / 2, half_pos hδ_pos, fun x hx => hth ?_⟩
  rw [Metric.mem_thickening_iff]
  simp only [Metric.mem_closedBall, dist_zero_right] at hx
  by_cases hlt : ‖x‖ ≤ ρ
  · refine ⟨x, by simpa [Metric.mem_closedBall] using hlt, by simp [hδ_pos]⟩
  · have hlt' : ρ < ‖x‖ := lt_of_not_ge hlt
    have hnx_pos : 0 < ‖x‖ := lt_trans hρ hlt'
    refine ⟨(ρ / ‖x‖) • x, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hρ hnx_pos).le, div_mul_cancel₀ _ hnx_pos.ne', le_rfl]
    · have hdiff : x - (ρ / ‖x‖) • x = ((‖x‖ - ρ) / ‖x‖) • x := by
        rw [sub_div, div_self hnx_pos.ne', sub_smul, one_smul]
      rw [dist_eq_norm, hdiff, norm_smul,
          Real.norm_of_nonneg (div_nonneg (by linarith) hnx_pos.le),
          div_mul_cancel₀ _ hnx_pos.ne']
      linarith

private lemma exists_contDiff_one_ext_closedBall3 {U₃ : Set Vec3} (hU₃ : IsOpen U₃)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.closedBall (0 : Vec3) ρ ⊆ U₃)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 1 f U₃) :
    ∃ f_ext : Vec3 → ℝ,
      ContDiff ℝ 1 f_ext ∧
      HasCompactSupport f_ext ∧
      (∀ x ∈ Metric.closedBall (0 : Vec3) ρ, f_ext x = f x) ∧
      (∀ (i : Fin 3), ∀ x ∈ Metric.closedBall (0 : Vec3) ρ,
        pderiv3 i f_ext x = pderiv3 i f x) := by
  obtain ⟨δ₀, hδ₀_pos, hcb_sub⟩ := exists_closedBall_margin_subset3 hU₃ hρ hsub
  let r₁ : ℝ := ρ + δ₀ / 3
  let r₂ : ℝ := ρ + 2 * δ₀ / 3
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hdenom_pos : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  let χ : Vec3 → ℝ := fun x =>
    Real.smoothTransition ((r₂ ^ 2 - normSq3 x) / (r₂ ^ 2 - r₁ ^ 2))
  have hχ_cd : ContDiff ℝ 1 χ := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) χ :=
      (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        ((contDiff_const.sub contDiff_normSq3).div_const _)
    exact h1.of_le (by simp)
  have hχ_zero : ∀ x : Vec3, r₂ ≤ ‖x‖ → χ x = 0 := fun x hx => by
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_nonpos_iff]
    right
    refine ⟨?_, hdenom_pos.le⟩
    rw [normSq3_eq_norm_sq]
    nlinarith [norm_nonneg x]
  have hχ_one : ∀ x : Vec3, ‖x‖ ≤ r₁ → χ x = 1 := fun x hx => by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hdenom_pos, normSq3_eq_norm_sq]
    nlinarith [norm_nonneg x]
  let B_open := Metric.ball (0 : Vec3) (ρ + δ₀)
  have hB_sub : B_open ⊆ U₃ := Subset.trans Metric.ball_subset_closedBall hcb_sub
  let f_ext : Vec3 → ℝ := B_open.indicator (fun x => χ x * f x)
  have hf_ext_cd : ContDiff ℝ 1 f_ext := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ B_open
    · have hprod_cd : ContDiffOn ℝ 1 (fun y => χ y * f y) B_open :=
        hχ_cd.contDiffOn.mul (hf.mono hB_sub)
      have hev : f_ext =ᶠ[nhds x] (fun y => χ y * f y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact Set.indicator_of_mem hy _
      exact (hprod_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hev
    · have hgt : r₂ < ‖x‖ := by
        simp only [B_open, Metric.mem_ball, dist_zero_right, not_lt] at hx
        dsimp [r₂]; linarith
      have hev0 : f_ext =ᶠ[nhds x] 0 := by
        have hopen : IsOpen {y : Vec3 | r₂ < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hgt] with y hy
        dsimp [f_ext]
        by_cases hyB : y ∈ B_open
        · rw [Set.indicator_of_mem hyB, hχ_zero y (le_of_lt hy), zero_mul]
        · rw [Set.indicator_of_notMem hyB]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hf_ext_cpt : HasCompactSupport f_ext := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) r₂) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    dsimp [f_ext]
    by_cases hxB : x ∈ B_open
    · rw [Set.indicator_of_mem hxB, hχ_zero x (le_of_lt hx), zero_mul]
    · rw [Set.indicator_of_notMem hxB]
  have heq_ball : ∀ y ∈ Metric.ball (0 : Vec3) r₁, f_ext y = f y := by
    intro y hy
    simp only [Metric.mem_ball, dist_zero_right] at hy
    have hyB : y ∈ B_open := by
      simp only [B_open, Metric.mem_ball, dist_zero_right]; dsimp [r₁] at hy; linarith
    dsimp [f_ext]
    rw [Set.indicator_of_mem hyB, hχ_one y hy.le, one_mul]
  refine ⟨f_ext, hf_ext_cd, hf_ext_cpt, ?_, ?_⟩
  · intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    exact heq_ball x (by simp only [Metric.mem_ball, dist_zero_right]; dsimp [r₁]; linarith)
  · intro i x hx
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    have hx_r1 : x ∈ Metric.ball (0 : Vec3) r₁ := by
      simp only [Metric.mem_ball, dist_zero_right]; dsimp [r₁]; linarith
    have hev : f_ext =ᶠ[nhds x] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_r1] with y hy
      exact heq_ball y hy
    unfold pderiv3
    rw [hev.fderiv_eq]

/-- **Exact 3D Closed-Ball Divergence Theorem**:
For any `C¹` vector field `V : Fin 3 → Vec3 → ℝ` on an open neighborhood `U₃` of
`Metric.closedBall (0 : Vec3) ρ` (`ρ > 0`),
`∫_{‖x‖ ≤ ρ} (∑_i ∂_i V_i(x)) dx = ρ² ∫_{om ∈ S²} (∑_i om_i V_i(ρ om)) dσ(om)`. -/
theorem integral_closedBall_div3_eq_toSphere {U₃ : Set Vec3} (hU₃ : IsOpen U₃)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.closedBall (0 : Vec3) ρ ⊆ U₃)
    {V : Fin 3 → Vec3 → ℝ} (hV : ∀ i : Fin 3, ContDiffOn ℝ 1 (V i) U₃) :
    (∫ x in Metric.closedBall (0 : Vec3) ρ, ∑ i : Fin 3, pderiv3 i (V i) x) =
      ρ ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
        (∑ i : Fin 3, (om : Vec3) i * V i (ρ • (om : Vec3))) ∂sphereMeasure3 := by
  choose V_ext hV_cd hV_cpt hV_eq hV_deq using
    fun i : Fin 3 => exists_contDiff_one_ext_closedBall3 hU₃ hρ hsub (hV i)
  -- Sequence of radial shell widths `ε_k = (ρ / 4) / (k + 1) ↓ 0`, satisfying `0 < ε_k < ρ / 2`.
  let ε : ℕ → ℝ := fun k => (ρ / 4) / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => div_pos (by linarith) (by positivity)
  have hε_lt : ∀ k : ℕ, ε k < ρ / 2 := fun k => by
    dsimp [ε]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (ρ / 4) / ((k : ℝ) + 1) ≤ ρ / 4 := div_le_self (by linarith) h1
    linarith
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, div_eq_mul_inv, mul_zero] using h1.const_mul (ρ / 4)
  -- Define smooth inner radial cutoff `η k x = Real.smoothTransition ((ρ - ‖x‖) / ε k)`.
  let η : ℕ → Vec3 → ℝ := fun k x => Real.smoothTransition ((ρ - ‖x‖) / ε k)
  have hη_props : ∀ k : ℕ,
      ContDiff ℝ 1 (η k) ∧
      HasCompactSupport (η k) ∧
      (∀ x : Vec3, 0 ≤ η k x ∧ η k x ≤ 1) ∧
      (∀ x : Vec3, ‖x‖ ≤ ρ - ε k → η k x = 1) ∧
      (∀ x : Vec3, ρ ≤ ‖x‖ → η k x = 0) ∧
      (∀ (i : Fin 3) (x : Vec3), x ≠ 0 →
        pderiv3 i (η k) x =
          - (deriv Real.smoothTransition ((ρ - ‖x‖) / ε k) / ε k) * (x i / ‖x‖)) := by
    intro k
    have hεk_pos := hε_pos k
    have hεk_lt := hε_lt k
    have h1_one : ∀ x : Vec3, ‖x‖ ≤ ρ - ε k → η k x = 1 := fun x hx =>
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hεk_pos).mpr (by linarith))
    have h1_zero : ∀ x : Vec3, ρ ≤ ‖x‖ → η k x = 0 := fun x hx =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hεk_pos.le)
    have hcd : ContDiff ℝ 1 (η k) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hr_pos : 0 < ρ - ε k := by linarith
        have hev1 : η k =ᶠ[nhds (0 : Vec3)] fun _ => (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with y hy
          simp only [Metric.mem_ball, dist_zero_right] at hy
          exact h1_one y hy.le
        exact contDiffAt_const.congr_of_eventuallyEq hev1
      · have hnorm_cd := (pderiv3_norm_of_ne_zero hx0 0).1
        have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (η k) x :=
          (Real.smoothTransition.contDiff.contDiffAt : ContDiffAt ℝ (⊤ : ℕ∞) Real.smoothTransition _).comp x
            ((contDiffAt_const.sub hnorm_cd).div_const (ε k))
        exact hcomp.of_le (by simp)
    have hcpt : HasCompactSupport (η k) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) ρ) fun x hx => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact h1_zero x hx.le
    refine ⟨hcd, hcpt, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      h1_one, h1_zero, ?_⟩
    intro i x hx0
    obtain ⟨hnorm_cd, hp_norm⟩ := pderiv3_norm_of_ne_zero hx0 i
    have hnorm_diff : DifferentiableAt ℝ (fun y : Vec3 => ‖y‖) x :=
      (hnorm_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
    have hg_fd : HasFDerivAt (fun y : Vec3 => (ρ - ‖y‖) / ε k)
        ((- (ε k)⁻¹) • fderiv ℝ (fun y : Vec3 => ‖y‖) x) x := by
      have hsub_fd : HasFDerivAt (fun y : Vec3 => ρ - ‖y‖)
          (0 - fderiv ℝ (fun y : Vec3 => ‖y‖) x) x :=
        (hasFDerivAt_const (ρ : ℝ) x).sub hnorm_diff.hasFDerivAt
      have hmul_fd : HasFDerivAt (fun y : Vec3 => (ρ - ‖y‖) * (ε k)⁻¹)
          ((ε k)⁻¹ • (0 - fderiv ℝ (fun y : Vec3 => ‖y‖) x)) x := by
        convert hsub_fd.const_smul (ε k)⁻¹ using 1
        ext y; simp [smul_eq_mul, mul_comm]
      simpa [div_eq_mul_inv, zero_sub, smul_neg] using hmul_fd
    have hst_d : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((ρ - ‖x‖) / ε k)) ((ρ - ‖x‖) / ε k) :=
      ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).differentiable
        (by simp) _).hasDerivAt
    have hη_fd := hst_d.comp_hasFDerivAt x hg_fd
    unfold pderiv3 at hp_norm ⊢
    change fderiv ℝ (Real.smoothTransition ∘ fun y => (ρ - ‖y‖) / ε k) x (basisVec3 i) = _
    rw [hη_fd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, hp_norm]
    ring
  -- Let `D_ext x = ∑ i, pderiv3 i (V_ext i) x`.
  let D_ext : Vec3 → ℝ := fun x => ∑ i : Fin 3, pderiv3 i (V_ext i) x
  have hD_cont : Continuous D_ext :=
    continuous_finsetSum _ fun i _ => contDiff_pderiv3_one (hV_cd i) i
  -- Identity at step `k` via IBP + 3D polar coordinates.
  let g_rad : Metric.sphere (0 : Vec3) 1 → ℝ → ℝ := fun om r =>
    ∑ i : Fin 3, (om : Vec3) i * V_ext i (r • (om : Vec3))
  have hibp_k : ∀ k : ℕ,
      (∫ x : Vec3, η k x * D_ext x) =
        ∫ om : Metric.sphere (0 : Vec3) 1,
          (∫ r in (0 : ℝ)..ρ,
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (r ^ 2 * g_rad om r))
          ∂sphereMeasure3 := by
    intro k
    obtain ⟨hη_cd, hη_cpt, _, hη_one, hη_zero, hη_pderiv⟩ := hη_props k
    have hsum_lhs : (∫ x : Vec3, η k x * D_ext x) =
        ∑ i : Fin 3, ∫ x : Vec3, η k x * pderiv3 i (V_ext i) x := by
      have hint_each : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun x => η k x * pderiv3 i (V_ext i) x) volume := by
        intro i _
        refine (hη_cd.continuous.mul (contDiff_pderiv3_one (hV_cd i) i)).integrable_of_hasCompactSupport ?_
        exact HasCompactSupport.intro hη_cpt.isCompact fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
      simp_rw [D_ext, Finset.mul_sum]
      exact integral_finsetSum Finset.univ hint_each
    rw [hsum_lhs]
    simp_rw [fun i => integral_cutoff_pderiv3 i hη_cd hη_cpt (hV_cd i)]
    have hint_rhs : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun x => - (pderiv3 i (η k) x * V_ext i x)) volume := by
      intro i _
      refine ((contDiff_pderiv3_one hη_cd i).mul (hV_cd i).continuous).neg.integrable_of_hasCompactSupport ?_
      exact HasCompactSupport.intro (hV_cpt i).isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    simp_rw [← integral_neg]
    rw [← integral_finsetSum Finset.univ hint_rhs]
    let Φ_k : Vec3 → ℝ := fun x => ∑ i : Fin 3, - (pderiv3 i (η k) x * V_ext i x)
    have hΦ_cont : Continuous Φ_k :=
      continuous_finsetSum _ fun i _ => ((contDiff_pderiv3_one hη_cd i).mul (hV_cd i).continuous).neg
    have hΦ_out : ∀ x : Vec3, ρ < ‖x‖ → Φ_k x = 0 := by
      intro x hx
      have hev0 : η k =ᶠ[nhds x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        exact hη_zero y hy.le
      have hp0 : ∀ i : Fin 3, pderiv3 i (η k) x = 0 := fun i => by
        simp [pderiv3, hev0.fderiv_eq]
      simp [Φ_k, hp0]
    have hΦ_cb : (∫ x : Vec3, Φ_k x) = ∫ x in Metric.closedBall (0 : Vec3) ρ, Φ_k x := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.closedBall (0 : Vec3) ρ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hΦ_out x hx
    change (∫ x : Vec3, Φ_k x) = _
    rw [hΦ_cb, integral_closedBall_eq_toSphere_radial hρ hΦ_cont.continuousOn]
    refine integral_congr_ae (Eventually.of_forall fun om => ?_)
    have hom_norm : ‖(om : Vec3)‖ = 1 := by simp
    have hom_ne : (om : Vec3) ≠ 0 := norm_ne_zero_iff.mp (by rw [hom_norm]; exact one_ne_zero)
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hρ.le] at hr
    by_cases hr0 : r = 0
    · subst hr0
      have hr_pos : 0 < ρ - ε k := by linarith [hε_lt k]
      have hev1 : η k =ᶠ[nhds (0 : Vec3)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with y hy
        simp only [Metric.mem_ball, dist_zero_right] at hy
        exact hη_one y hy.le
      have hp0 : ∀ i : Fin 3, pderiv3 i (η k) 0 = 0 := fun i => by
        simp [pderiv3, hev1.fderiv_eq]
      simp [Φ_k, hp0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      have hx_ne : r • (om : Vec3) ≠ 0 := smul_ne_zero hr0 hom_ne
      have hx_norm : ‖r • (om : Vec3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hom_norm, mul_one]
      dsimp only [Φ_k, g_rad]
      simp_rw [hη_pderiv _ (r • (om : Vec3)) hx_ne, hx_norm, PiLp.smul_apply, smul_eq_mul,
        mul_div_cancel_left₀ _ hr0]
      simp only [Fin.sum_univ_three]
      ring
  -- Limit of LHS as `k → ∞` via Dominated Convergence.
  have hlhs_lim :
      Tendsto (fun k : ℕ => ∫ x : Vec3, η k x * D_ext x) atTop
        (nhds (∫ x in Metric.closedBall (0 : Vec3) ρ, ∑ i : Fin 3, pderiv3 i (V i) x)) := by
    let target_fn : Vec3 → ℝ := (Metric.ball (0 : Vec3) ρ).indicator D_ext
    let bound_fn : Vec3 → ℝ := (Metric.closedBall (0 : Vec3) ρ).indicator (fun x => ‖D_ext x‖)
    have hbound_int : Integrable bound_fn volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact hD_cont.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec3) ρ)
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x => η k x * D_ext x) volume :=
      fun k => ((hη_props k).1.continuous.mul hD_cont).aestronglyMeasurable
    have hdom : ∀ k : ℕ, ∀ᵐ x ∂volume, ‖η k x * D_ext x‖ ≤ bound_fn x := by
      intro k
      refine Eventually.of_forall fun x => ?_
      obtain ⟨_, _, h01, _, hzero, _⟩ := hη_props k
      dsimp [bound_fn]
      by_cases hx : x ∈ Metric.closedBall (0 : Vec3) ρ
      · rw [Set.indicator_of_mem hx]
        simp only [abs_mul, abs_of_nonneg (h01 x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (h01 x).2
      · rw [Set.indicator_of_notMem hx]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        simp [hzero x hx.le]
    have hae_lim : ∀ᵐ x ∂volume,
        Tendsto (fun k : ℕ => η k x * D_ext x) atTop (nhds (target_fn x)) := by
      have hsph_null : volume (Metric.sphere (0 : Vec3) ρ) = 0 :=
        Measure.addHaar_sphere volume (0 : Vec3) ρ
      rw [eventually_iff, MeasureTheory.mem_ae_iff]
      refine measure_mono_null (fun x hx => ?_) hsph_null
      by_contra hnsph
      apply hx
      change Tendsto (fun k : ℕ => η k x * D_ext x) atTop (nhds (target_fn x))
      by_cases hlt : ‖x‖ < ρ
      · have hball : x ∈ Metric.ball (0 : Vec3) ρ := by simpa [Metric.mem_ball] using hlt
        dsimp [target_fn]
        rw [Set.indicator_of_mem hball]
        have hev : (fun _ : ℕ => D_ext x) =ᶠ[atTop] (fun k : ℕ => η k x * D_ext x) := by
          have hpos_diff : 0 < ρ - ‖x‖ := sub_pos.mpr hlt
          filter_upwards [hε_tendsto.eventually (gt_mem_nhds hpos_diff)] with k hk
          rw [(hη_props k).2.2.2.1 x (by linarith), one_mul]
        exact tendsto_const_nhds.congr' hev
      · have hgt : ρ < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt)
          (Ne.symm fun heq => hnsph (by simpa [Metric.mem_sphere] using heq))
        have hnball : x ∉ Metric.ball (0 : Vec3) ρ := by
          simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hgt.le
        dsimp [target_fn]
        rw [Set.indicator_of_notMem hnball]
        have heq0 : ∀ k : ℕ, η k x * D_ext x = 0 := fun k => by
          rw [(hη_props k).2.2.2.2.1 x hgt.le, zero_mul]
        simp [heq0]
    have htend := tendsto_integral_of_dominated_convergence bound_fn hmeas hbound_int hdom hae_lim
    have htarget_eq :
        (∫ x : Vec3, target_fn x) =
          ∫ x in Metric.closedBall (0 : Vec3) ρ, ∑ i : Fin 3, pderiv3 i (V i) x := by
      dsimp [target_fn]
      rw [integral_indicator measurableSet_ball,
          setIntegral_congr_set (ball_ae_eq_closedBall_vec3 ρ)]
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      dsimp [D_ext]
      exact Finset.sum_congr rfl fun i _ => hV_deq i i x hx
    rwa [← htarget_eq]
  -- Limit of RHS as `k → ∞` via uniform continuity on `S² × [0, ρ]`.
  have hrhs_lim :
      Tendsto (fun k : ℕ =>
        ∫ om : Metric.sphere (0 : Vec3) 1,
          (∫ r in (0 : ℝ)..ρ,
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (r ^ 2 * g_rad om r))
          ∂sphereMeasure3) atTop
        (nhds (ρ ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
          (∑ i : Fin 3, (om : Vec3) i * V i (ρ • (om : Vec3))) ∂sphereMeasure3)) := by
    let P : Metric.sphere (0 : Vec3) 1 × ℝ → ℝ := fun p => p.2 ^ 2 * g_rad p.1 p.2
    have hP_cont : Continuous P := by
      refine (continuous_snd.pow 2).mul ?_
      refine continuous_finsetSum _ fun i _ => ?_
      have h1 : Continuous (fun p : Metric.sphere (0 : Vec3) 1 × ℝ => (p.1 : Vec3) i) :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).comp
          (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous (fun p : Metric.sphere (0 : Vec3) 1 × ℝ => V_ext i (p.2 • (p.1 : Vec3))) :=
        (hV_cd i).continuous.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
      exact h1.mul h2
    have hK_cpt : IsCompact ((Set.univ : Set (Metric.sphere (0 : Vec3) 1)) ×ˢ Icc (0 : ℝ) ρ) :=
      isCompact_univ.prod isCompact_Icc
    have hP_uc : UniformContinuousOn P
        ((Set.univ : Set (Metric.sphere (0 : Vec3) 1)) ×ˢ Icc (0 : ℝ) ρ) :=
      hK_cpt.uniformContinuousOn_of_continuous hP_cont.continuousOn
    -- Unit-mass kernel identity `∫_0^ρ (deriv smoothTransition ((ρ - r) / ε k) / ε k) dr = 1`
    -- and vanishing on `[0, ρ - ε k]`.
    have hker_int : ∀ k : ℕ,
        (∀ r : ℝ, 0 ≤ deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) ∧
        (∀ r : ℝ, r ≤ ρ - ε k → deriv Real.smoothTransition ((ρ - r) / ε k) / ε k = 0) ∧
        (∫ r in (0 : ℝ)..ρ, deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) = 1 := by
      intro k
      have hεk_pos := hε_pos k
      have hεk_lt := hε_lt k
      have hnn : ∀ r : ℝ, 0 ≤ deriv Real.smoothTransition ((ρ - r) / ε k) / ε k := fun r =>
        div_nonneg Real.smoothTransition.monotone.deriv_nonneg hεk_pos.le
      have hzero_left : ∀ r : ℝ, r < ρ - ε k →
          deriv Real.smoothTransition ((ρ - r) / ε k) / ε k = 0 := by
        intro r hr
        have hgt1 : 1 < (ρ - r) / ε k := (one_lt_div hεk_pos).mpr (by linarith)
        have hev1 : Real.smoothTransition =ᶠ[nhds ((ρ - r) / ε k)] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hgt1] with u hu
          exact Real.smoothTransition.one_of_one_le hu.le
        rw [hev1.deriv_eq, deriv_const, zero_div]
      have hderiv_cont : Continuous (fun r : ℝ =>
          deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) := by
        have hc2 : ContDiff ℝ (2 : ℕ∞ω) Real.smoothTransition :=
          (Real.smoothTransition.contDiff (n := 2)).of_le le_rfl
        have hc1 : ContDiff ℝ (1 : ℕ∞ω) (deriv Real.smoothTransition) := by
          rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl] at hc2
          exact (contDiff_succ_iff_deriv.mp hc2).2.2
        exact (hc1.continuous.comp ((continuous_const.sub continuous_id').div_const _)).div_const _
      have hzero_le : ∀ r : ℝ, r ≤ ρ - ε k →
          deriv Real.smoothTransition ((ρ - r) / ε k) / ε k = 0 := by
        intro r hr
        rcases lt_or_eq_of_le hr with hlt | rfl
        · exact hzero_left r hlt
        · have htend : Tendsto (fun s : ℝ => deriv Real.smoothTransition ((ρ - s) / ε k) / ε k)
              (nhdsWithin (ρ - ε k) (Iio (ρ - ε k)))
              (nhds (deriv Real.smoothTransition ((ρ - (ρ - ε k)) / ε k) / ε k)) :=
            (hderiv_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          have htend0 : Tendsto (fun s : ℝ => deriv Real.smoothTransition ((ρ - s) / ε k) / ε k)
              (nhdsWithin (ρ - ε k) (Iio (ρ - ε k))) (nhds 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact (hzero_left s hs).symm)
          have : Filter.NeBot (nhdsWithin (ρ - ε k) (Iio (ρ - ε k))) :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
          exact tendsto_nhds_unique htend htend0
      have hd_anti : ∀ r ∈ Set.uIcc (0 : ℝ) ρ,
          HasDerivAt (fun s : ℝ => - Real.smoothTransition ((ρ - s) / ε k))
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) r := by
        intro r _
        have h1 : HasDerivAt (fun s : ℝ => (ρ - s) / ε k) ((0 - 1) / ε k) r :=
          ((hasDerivAt_const r ρ).sub (hasDerivAt_id r)).div_const (ε k)
        have h2 : HasDerivAt Real.smoothTransition
            (deriv Real.smoothTransition ((ρ - r) / ε k)) ((ρ - r) / ε k) :=
          ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).differentiable
            (by simp) _).hasDerivAt
        have h21 : HasDerivAt (fun s : ℝ => Real.smoothTransition ((ρ - s) / ε k))
            (deriv Real.smoothTransition ((ρ - r) / ε k) * ((0 - 1) / ε k)) r := by
          change HasDerivAt (Real.smoothTransition ∘ fun s : ℝ => (ρ - s) / ε k) _ r
          exact h2.comp r h1
        have h3 := h21.neg
        have hval : - (deriv Real.smoothTransition ((ρ - r) / ε k) * ((0 - 1) / ε k)) =
            deriv Real.smoothTransition ((ρ - r) / ε k) / ε k := by ring
        rwa [hval] at h3
      have hint_one : (∫ r in (0 : ℝ)..ρ, deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) = 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti
              (hderiv_cont.continuousOn.intervalIntegrable)]
        have h_at_ρ : Real.smoothTransition ((ρ - ρ) / ε k) = 0 := by simp
        have h_at_0 : Real.smoothTransition ((ρ - 0) / ε k) = 1 :=
          Real.smoothTransition.one_of_one_le ((le_div_iff₀ hεk_pos).mpr (by linarith))
        rw [h_at_ρ, h_at_0]; ring
      exact ⟨hnn, hzero_le, hint_one⟩
    have htarget_eq :
        ρ ^ 2 * (∫ om : Metric.sphere (0 : Vec3) 1,
          (∑ i : Fin 3, (om : Vec3) i * V i (ρ • (om : Vec3))) ∂sphereMeasure3) =
        ∫ om : Metric.sphere (0 : Vec3) 1, P (om, ρ) ∂sphereMeasure3 := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun om => ?_)
      have hρ_mem : ρ • (om : Vec3) ∈ Metric.closedBall (0 : Vec3) ρ := by
        have hom1 : ‖(om : Vec3)‖ = 1 := by simp
        simp [Metric.mem_closedBall, norm_smul, abs_of_pos hρ, hom1]
      dsimp [P, g_rad]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hV_eq i _ hρ_mem]
    rw [htarget_eq, Metric.tendsto_atTop]
    intro η_tol hη_tol
    let M_sph : ℝ := sphereMeasure3.real Set.univ + 1
    have hM_sph_pos : 0 < M_sph := by
      dsimp [M_sph]; linarith [MeasureTheory.measureReal_nonneg (μ := sphereMeasure3) (s := Set.univ)]
    rw [Metric.uniformContinuousOn_iff] at hP_uc
    obtain ⟨δ_u, hδ_u_pos, huc⟩ := hP_uc (η_tol / (2 * M_sph)) (div_pos hη_tol (by positivity))
    obtain ⟨N, hN⟩ := (hε_tendsto.eventually (gt_mem_nhds hδ_u_pos)).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    have hεk_lt_δ : ε k < δ_u := hN k hk
    obtain ⟨hker_nn, hker_zero, hker_one⟩ := hker_int k
    have hker_cont : Continuous (fun r : ℝ =>
        deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) := by
      have hc2 : ContDiff ℝ (2 : ℕ∞ω) Real.smoothTransition :=
        (Real.smoothTransition.contDiff (n := 2)).of_le le_rfl
      have hc1 : ContDiff ℝ (1 : ℕ∞ω) (deriv Real.smoothTransition) := by
        rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl] at hc2
        exact (contDiff_succ_iff_deriv.mp hc2).2.2
      exact (hc1.continuous.comp ((continuous_const.sub continuous_id').div_const _)).div_const _
    have hpw_err : ∀ om : Metric.sphere (0 : Vec3) 1,
        |(∫ r in (0 : ℝ)..ρ,
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, r)) - P (om, ρ)| ≤
          η_tol / (2 * M_sph) := by
      intro om
      have hP_const : P (om, ρ) =
          ∫ r in (0 : ℝ)..ρ, (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, ρ) := by
        rw [intervalIntegral.integral_mul_const, hker_one, one_mul]
      have hint1 : IntervalIntegrable
          (fun r => (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, r)) volume 0 ρ :=
        (hker_cont.mul (hP_cont.comp (continuous_const.prodMk continuous_id'))).continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun r => (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, ρ)) volume 0 ρ :=
        (hker_cont.mul continuous_const).continuousOn.intervalIntegrable
      have hsub_int :
          (∫ r in (0 : ℝ)..ρ, (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, r)) -
            P (om, ρ) =
          ∫ r in (0 : ℝ)..ρ,
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (P (om, r) - P (om, ρ)) := by
        conv_lhs => rhs; rw [hP_const]
        rw [← intervalIntegral.integral_sub hint1 hint2]
        exact intervalIntegral.integral_congr fun r _ => by ring
      rw [hsub_int]
      have hpt : ∀ r ∈ Ioc (0 : ℝ) ρ,
          ‖(deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (P (om, r) - P (om, ρ))‖ ≤
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (η_tol / (2 * M_sph)) := by
        intro r hr
        by_cases hle : r ≤ ρ - ε k
        · rw [hker_zero r hle, zero_mul, zero_mul, norm_zero]
        · have hgt : ρ - ε k < r := lt_of_not_ge hle
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_nn r)]
          refine mul_le_mul_of_nonneg_left ?_ (hker_nn r)
          have hdist : dist (om, r) (om, ρ) < δ_u := by
            rw [Prod.dist_eq, dist_self, max_eq_right_iff.mpr dist_nonneg, Real.dist_eq,
                abs_of_nonpos (by linarith [hr.2])]
            linarith
          exact le_of_lt (huc (om, r) ⟨trivial, hr.1.le, hr.2⟩ (om, ρ)
            ⟨trivial, hρ.le, le_rfl⟩ hdist)
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hρ.le
        (Eventually.of_forall fun r hr => hpt r hr)
        ((hker_cont.mul continuous_const).continuousOn.intervalIntegrable
          (μ := (volume : Measure ℝ)))
      rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hker_one, one_mul] at hnorm_le
      exact hnorm_le
    -- Integrate the uniform pointwise bound over the finite measure `sphereMeasure3`.
    let F_k : Metric.sphere (0 : Vec3) 1 → ℝ := fun om =>
      ∫ r in (0 : ℝ)..ρ, (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, r)
    have hFk_cont : Continuous F_k := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun om r => (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * P (om, r)) ?_ 0 ρ
      exact (hker_cont.comp continuous_snd).mul hP_cont
    have hPρ_cont : Continuous (fun om : Metric.sphere (0 : Vec3) 1 => P (om, ρ)) :=
      hP_cont.comp (continuous_id.prodMk continuous_const)
    rw [Real.dist_eq,
        ← integral_sub
          (hFk_cont.integrable_of_hasCompactSupport (μ := sphereMeasure3)
            (HasCompactSupport.of_compactSpace _))
          (hPρ_cont.integrable_of_hasCompactSupport (μ := sphereMeasure3)
            (HasCompactSupport.of_compactSpace _))]
    have hnorm_sph :
        ‖∫ om : Metric.sphere (0 : Vec3) 1, (F_k om - P (om, ρ)) ∂sphereMeasure3‖ ≤
          (η_tol / (2 * M_sph)) * sphereMeasure3.real Set.univ :=
      norm_integral_le_of_norm_le_const (C := η_tol / (2 * M_sph))
        (Eventually.of_forall fun om => by
          rw [Real.norm_eq_abs]
          exact hpw_err om)
    rw [Real.norm_eq_abs] at hnorm_sph
    have hcalc : (η_tol / (2 * M_sph)) * sphereMeasure3.real Set.univ < η_tol := by
      have h1 : sphereMeasure3.real Set.univ < M_sph := by dsimp [M_sph]; linarith
      have h2 : (η_tol / (2 * M_sph)) * sphereMeasure3.real Set.univ ≤
          (η_tol / (2 * M_sph)) * M_sph :=
        mul_le_mul_of_nonneg_left h1.le (div_nonneg hη_tol.le (by positivity))
      have h3 : (η_tol / (2 * M_sph)) * M_sph = η_tol / 2 := by
        field_simp [hM_sph_pos.ne']
      linarith
    exact lt_of_le_of_lt hnorm_sph hcalc
  have heq_seq : (fun k : ℕ => ∫ x : Vec3, η k x * D_ext x) =
      fun k : ℕ =>
        ∫ om : Metric.sphere (0 : Vec3) 1,
          (∫ r in (0 : ℝ)..ρ,
            (deriv Real.smoothTransition ((ρ - r) / ε k) / ε k) * (r ^ 2 * g_rad om r))
          ∂sphereMeasure3 := funext hibp_k
  rw [heq_seq] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-! #### 4D Moving-Ball Leibniz Rule and Moving-Ball Spacetime Divergence Identity -/

lemma pderiv3_mkSpacetimePt4_slice {F : SpacetimePt4 → ℝ} (t : ℝ) {x : Vec3}
    (hF : DifferentiableAt ℝ F (mkSpacetimePt4 t x)) (i : Fin 3) :
    pderiv3 i (fun y : Vec3 => F (mkSpacetimePt4 t y)) x =
      pderivE4 (spatialIdx4 i) F (mkSpacetimePt4 t x) := by
  let L : Vec3 →L[ℝ] SpacetimePt4 :=
    ∑ j : Fin 3, (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).smulRight (basisE4 (spatialIdx4 j))
  have hmk : HasFDerivAt (mkSpacetimePt4 t) L x := by
    have heq : mkSpacetimePt4 t = fun y : Vec3 => t • basisE4 0 + L y := by
      ext y μ
      rw [mkSpacetimePt4_eq_basis_sum]
      simp [L]
    rw [heq]
    have h1 := (hasFDerivAt_const (t • basisE4 0) x).add L.hasFDerivAt
    rwa [zero_add] at h1
  have hcomp := hF.hasFDerivAt.comp x hmk
  unfold pderiv3 pderivE4
  change fderiv ℝ (F ∘ mkSpacetimePt4 t) x (basisVec3 i) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hL_basis : L (basisVec3 i) = basisE4 (spatialIdx4 i) := by
    ext μ
    simp only [L, Fin.sum_univ_three, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (basisVec3 i) 0 * (basisE4 (spatialIdx4 0) μ) +
        (basisVec3 i) 1 * (basisE4 (spatialIdx4 1) μ) +
        (basisVec3 i) 2 * (basisE4 (spatialIdx4 2) μ) =
      basisE4 (spatialIdx4 i) μ
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
  rw [hL_basis]

lemma hasDerivAt_mkSpacetimePt4_coneRay {F : SpacetimePt4 → ℝ} {s : ℝ} (y : Vec3)
    (hF : DifferentiableAt ℝ F (mkSpacetimePt4 s ((-s) • y))) :
    let p := mkSpacetimePt4 s ((-s) • y)
    HasDerivAt (fun u : ℝ => F (mkSpacetimePt4 u ((-u) • y)))
      (pderivE4 0 F p - ∑ i : Fin 3, y i * pderivE4 (spatialIdx4 i) F p) s := by
  intro p
  let v_ray : SpacetimePt4 := basisE4 0 - ∑ j : Fin 3, (y j) • basisE4 (spatialIdx4 j)
  have hray : HasDerivAt (fun u : ℝ => mkSpacetimePt4 u ((-u) • y)) v_ray s := by
    have heq : (fun u : ℝ => mkSpacetimePt4 u ((-u) • y)) =
        fun u : ℝ => u • v_ray := by
      ext u μ
      rw [mkSpacetimePt4_eq_basis_sum]
      simp only [v_ray, smul_sub, PiLp.smul_apply, smul_eq_mul,
        PiLp.add_apply, PiLp.sub_apply, Fin.sum_univ_three]
      ring
    rw [heq]
    simpa using (hasDerivAt_id s).smul_const v_ray
  have hcomp : HasDerivAt (fun u : ℝ => F (mkSpacetimePt4 u ((-u) • y)))
      (fderiv ℝ F p v_ray) s :=
    hF.hasFDerivAt.comp_hasDerivAt s hray
  have hval : fderiv ℝ F p v_ray =
      pderivE4 0 F p - ∑ i : Fin 3, y i * pderivE4 (spatialIdx4 i) F p := by
    dsimp only [v_ray]
    rw [map_sub, map_sum]
    unfold pderivE4
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rwa [hval] at hcomp

/-- **Exact Moving-Ball Leibniz Differentiation Formula**:
For any open `U : Set SpacetimePt4`, any `t < 0` such that
`{mkSpacetimePt4 t x | x ∈ closedBall 0 (-t)} ⊆ U`, and any `C¹` function `f : SpacetimePt4 → ℝ`
on `U`,
`d/dt (∫_{‖x‖ ≤ -t} f(t, x) dx) =
   ∫_{‖x‖ ≤ -t} ∂_0 f(t, x) dx - (-t)² ∫_{om ∈ S²} f(t, (-t) om) dσ(om)`. -/
theorem hasDerivAt_movingClosedBall_integral {U : Set SpacetimePt4} (hU : IsOpen U)
    {t : ℝ} (ht : t < 0)
    (hslice_sub : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t), mkSpacetimePt4 t x ∈ U)
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    HasDerivAt
      (fun s : ℝ => ∫ x in Metric.closedBall (0 : Vec3) (-s), f (mkSpacetimePt4 s x))
      ((∫ x in Metric.closedBall (0 : Vec3) (-t), pderivE4 0 f (mkSpacetimePt4 t x)) -
        (-t) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
          f (mkSpacetimePt4 t ((-t) • (om : Vec3))) ∂sphereMeasure3)
      t := by
  have hτ_pos : 0 < -t := neg_pos.mpr ht
  -- Find a small time neighborhood `[t - δ_t, t + δ_t]` (`δ_t < (-t)/2`) keeping the cone ray in `U`.
  let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
  have hg_cont : Continuous g_map := by
    have heq : g_map = fun p : ℝ × Vec3 =>
        p.1 • basisE4 0 + ∑ j : Fin 3, (-p.1 * p.2 j) • basisE4 (spatialIdx4 j) := by
      ext p μ; dsimp [g_map]; rw [mkSpacetimePt4_eq_basis_sum]; simp
    rw [heq]
    refine (continuous_fst.smul continuous_const).add
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.neg.mul
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
          continuous_const))
  have hK_sub : g_map '' ({t} ×ˢ Metric.closedBall (0 : Vec3) 1) ⊆ U := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    dsimp at hs hy
    rw [mem_singleton_iff.mp hs]
    refine hslice_sub ((-t) • y) ?_
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    nlinarith
  have hpre_open : IsOpen (g_map ⁻¹' U) := hU.preimage hg_cont
  have hprod_sub : ({t} : Set ℝ) ×ˢ Metric.closedBall (0 : Vec3) 1 ⊆ g_map ⁻¹' U := by
    intro z hz; exact hK_sub ⟨z, hz, rfl⟩
  obtain ⟨δ_raw, hδ_raw_pos, hth⟩ :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Vec3) 1)).exists_thickening_subset_open
      hpre_open hprod_sub
  let δ_t : ℝ := min (δ_raw / 2) ((-t) / 2)
  have hδ_t_pos : 0 < δ_t := lt_min (half_pos hδ_raw_pos) (half_pos hτ_pos)
  have hbox_U : ∀ s ∈ Icc (t - δ_t) (t + δ_t),
      ∀ y ∈ Metric.closedBall (0 : Vec3) 1, g_map (s, y) ∈ U := by
    intro s hs y hy
    apply hth
    rw [Metric.mem_thickening_iff]
    refine ⟨(t, y), ⟨mem_singleton t, hy⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left_iff.mpr dist_nonneg, Real.dist_eq]
    have h1 : |s - t| ≤ δ_t := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have h2 : δ_t < δ_raw := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_raw_pos)
    exact lt_of_le_of_lt h1 h2
  -- Rescale `∫_{‖x‖ ≤ -s} f(s, x) dx = ∫_{‖y‖ ≤ 1} (-s)³ f(s, (-s) y) dy` near `t`.
  let μ₁ : Measure Vec3 := volume.restrict (Metric.closedBall (0 : Vec3) 1)
  let F_param : ℝ → Vec3 → ℝ := fun s y => (-s) ^ 3 * f (g_map (s, y))
  let F'_param : ℝ → Vec3 → ℝ := fun s y =>
    -3 * (-s) ^ 2 * f (g_map (s, y)) +
      (-s) ^ 3 * (pderivE4 0 f (g_map (s, y)) -
        ∑ i : Fin 3, y i * pderivE4 (spatialIdx4 i) f (g_map (s, y)))
  have hF'_cont_on : ContinuousOn (fun p : ℝ × Vec3 => F'_param p.1 p.2)
      (Icc (t - δ_t) (t + δ_t) ×ˢ Metric.closedBall (0 : Vec3) 1) := by
    have hg_maps : MapsTo g_map
        (Icc (t - δ_t) (t + δ_t) ×ˢ Metric.closedBall (0 : Vec3) 1) U :=
      fun p hp => hbox_U p.1 hp.1 p.2 hp.2
    have hf_c : ContinuousOn (fun p : ℝ × Vec3 => f (g_map p))
        (Icc (t - δ_t) (t + δ_t) ×ˢ Metric.closedBall (0 : Vec3) 1) :=
      hf.continuousOn.comp hg_cont.continuousOn hg_maps
    have hpd_c : ∀ μ : Fin 4, ContinuousOn (fun p : ℝ × Vec3 => pderivE4 μ f (g_map p))
        (Icc (t - δ_t) (t + δ_t) ×ˢ Metric.closedBall (0 : Vec3) 1) :=
      fun μ => (contDiffOn_pderivE4 hU (n := 0) hf μ).continuousOn.comp hg_cont.continuousOn hg_maps
    refine ((continuousOn_const.mul ((continuous_fst.neg.pow 2).continuousOn)).mul hf_c).add ?_
    refine ((continuous_fst.neg.pow 3).continuousOn).mul ((hpd_c 0).sub ?_)
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd).continuousOn).mul
      (hpd_c (spatialIdx4 i))
  obtain ⟨M_b, hM_b⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 1)).exists_bound_of_continuousOn
      hF'_cont_on
  have hs_nhds : Icc (t - δ_t) (t + δ_t) ∈ nhds t :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in nhds t, AEStronglyMeasurable (F_param s) μ₁ := by
    filter_upwards [hs_nhds] with s hs
    have hc : ContinuousOn (F_param s) (Metric.closedBall (0 : Vec3) 1) := by
      refine continuousOn_const.mul (hf.continuousOn.comp
        (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn ?_)
      intro y hy; exact hbox_U s hs y hy
    exact hc.aestronglyMeasurable measurableSet_closedBall
  have hFt_int : Integrable (F_param t) μ₁ := by
    have hc : ContinuousOn (F_param t) (Metric.closedBall (0 : Vec3) 1) := by
      refine continuousOn_const.mul (hf.continuousOn.comp
        (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn ?_)
      intro y hy; exact hbox_U t ⟨by linarith, by linarith⟩ y hy
    exact hc.integrableOn_compact (isCompact_closedBall (0 : Vec3) 1)
  have hF't_meas : AEStronglyMeasurable (F'_param t) μ₁ := by
    have hc : ContinuousOn (F'_param t) (Metric.closedBall (0 : Vec3) 1) :=
      hF'_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨⟨by linarith, by linarith⟩, hy⟩)
    exact hc.aestronglyMeasurable measurableSet_closedBall
  have hae_ball : ∀ᵐ y ∂μ₁, y ∈ Metric.closedBall (0 : Vec3) 1 :=
    ae_restrict_mem measurableSet_closedBall
  have h_bound : ∀ᵐ y ∂μ₁, ∀ s ∈ Icc (t - δ_t) (t + δ_t), ‖F'_param s y‖ ≤ max M_b 0 := by
    filter_upwards [hae_ball] with y hy s hs
    exact le_trans (hM_b (s, y) ⟨hs, hy⟩) (le_max_left _ _)
  have hbound_int : Integrable (fun _ : Vec3 => max M_b 0) μ₁ :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have h_diff : ∀ᵐ y ∂μ₁, ∀ s ∈ Icc (t - δ_t) (t + δ_t),
      HasDerivAt (fun u => F_param u y) (F'_param s y) s := by
    filter_upwards [hae_ball] with y hy s hs
    have hd1 : HasDerivAt (fun u : ℝ => (-u) ^ 3) (-3 * (-s) ^ 2) s := by
      have h1 : HasDerivAt (fun u : ℝ => (-u) ^ 3) (((3 : ℕ) * (-s) ^ (3 - 1)) * (-1)) s :=
        (hasDerivAt_pow 3 (-s)).comp s (hasDerivAt_id s).neg
      have hv : ((3 : ℕ) * (-s) ^ (3 - 1)) * (-1) = -3 * (-s) ^ 2 := by push_cast; ring
      rwa [hv] at h1
    have hf_diff : DifferentiableAt ℝ f (g_map (s, y)) :=
      differentiableAt_of_contDiffOn hU le_rfl hf (hbox_U s hs y hy)
    have hd2 := hasDerivAt_mkSpacetimePt4_coneRay y hf_diff
    have hmul : HasDerivAt (fun u => F_param u y)
        ((-3 * (-s) ^ 2) * f (g_map (s, y)) +
          (-s) ^ 3 * (pderivE4 0 f (g_map (s, y)) -
            ∑ i : Fin 3, y i * pderivE4 (spatialIdx4 i) f (g_map (s, y)))) s :=
      hd1.mul hd2
    have hval : (-3 * (-s) ^ 2) * f (g_map (s, y)) +
        (-s) ^ 3 * (pderivE4 0 f (g_map (s, y)) -
          ∑ i : Fin 3, y i * pderivE4 (spatialIdx4 i) f (g_map (s, y))) =
        F'_param s y := rfl
    rwa [hval] at hmul
  have hderiv_unit := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hFt_int hF't_meas h_bound hbound_int h_diff).2
  have hev_eq : (fun s : ℝ => ∫ y, F_param s y ∂μ₁) =ᶠ[nhds t]
      (fun s : ℝ => ∫ x in Metric.closedBall (0 : Vec3) (-s), f (mkSpacetimePt4 s x)) := by
    filter_upwards [hs_nhds] with s hs
    have hs_pos : 0 < -s := by
      have h1 : δ_t ≤ (-t) / 2 := min_le_right _ _
      linarith [hs.2]
    dsimp [μ₁, F_param, g_map]
    rw [MeasureTheory.integral_const_mul,
        ← setIntegral_closedBall_smul hs_pos (fun x => f (mkSpacetimePt4 s x))]
  have hderiv_raw := hderiv_unit.congr_of_eventuallyEq hev_eq.symm
  -- Identify `∫ y in closedBall 0 1, F'_param t y` via 3D ball divergence of `(x_i / (-t)) f(t, x)`.
  convert hderiv_raw using 1
  dsimp [μ₁]
  let U₃ : Set Vec3 := (mkSpacetimePt4 t) ⁻¹' U
  have hU₃_open : IsOpen U₃ := hU.preimage (continuous_mkSpacetimePt4_slice t)
  have hU₃_sub : Metric.closedBall (0 : Vec3) (-t) ⊆ U₃ := fun x hx => hslice_sub x hx
  let V_rad : Fin 3 → Vec3 → ℝ := fun i x => (x i / (-t)) * f (mkSpacetimePt4 t x)
  have hV_rad_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (V_rad i) U₃ := by
    intro i
    have hproj_cd : ContDiffOn ℝ 1 (fun x : Vec3 => x i / (-t)) U₃ :=
      ((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).div_const (-t)).of_le
        (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞ω))).contDiffOn
    exact hproj_cd.mul (hf.comp (contDiffOn_one_mkSpacetimePt4_slice t U₃) fun x hx => hx)
  have hdiv_rad : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      ∑ i : Fin 3, pderiv3 i (V_rad i) x =
        (3 / (-t)) * f (mkSpacetimePt4 t x) +
          ∑ i : Fin 3, (x i / (-t)) * pderivE4 (spatialIdx4 i) f (mkSpacetimePt4 t x) := by
    intro x hx
    have hf_d : DifferentiableAt ℝ f (mkSpacetimePt4 t x) :=
      differentiableAt_of_contDiffOn hU le_rfl hf (hslice_sub x hx)
    have hft_d : DifferentiableAt ℝ (fun y : Vec3 => f (mkSpacetimePt4 t y)) x :=
      hf_d.comp x (((contDiff_mkSpacetimePt4_slice t).of_le
        (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x)
    have hpt : ∀ i : Fin 3,
        pderiv3 i (V_rad i) x =
          (1 / (-t)) * f (mkSpacetimePt4 t x) +
            (x i / (-t)) * pderivE4 (spatialIdx4 i) f (mkSpacetimePt4 t x) := by
      intro i
      have hlin : HasFDerivAt (fun y : Vec3 => y i / (-t))
          (((-t)⁻¹) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x := by
        convert (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul ((-t)⁻¹)) using 1
        ext y; simp [div_eq_inv_mul]
      have hmul_fd := hlin.mul hft_d.hasFDerivAt
      have hp_ft := pderiv3_mkSpacetimePt4_slice t hf_d i
      unfold pderiv3 at hp_ft ⊢
      change fderiv ℝ ((fun y : Vec3 => y i / (-t)) * (fun y : Vec3 => f (mkSpacetimePt4 t y)))
          x (basisVec3 i) = _
      rw [hmul_fd.fderiv]
      change (x i / (-t)) * (fderiv ℝ (fun y : Vec3 => f (mkSpacetimePt4 t y)) x (basisVec3 i)) +
          f (mkSpacetimePt4 t x) * ((-t)⁻¹ * (basisVec3 i i)) = _
      rw [hp_ft]
      have hbi : basisVec3 i i = 1 := by
        simp [basisVec3, EuclideanSpace.single]
      rw [hbi]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [div_eq_mul_inv]
    ring
  have hdiv_thm := integral_closedBall_div3_eq_toSphere hU₃_open hτ_pos hU₃_sub hV_rad_cd
  have hsurf_eq :
      (∫ om : Metric.sphere (0 : Vec3) 1,
        (∑ i : Fin 3, (om : Vec3) i * V_rad i ((-t) • (om : Vec3))) ∂sphereMeasure3) =
      ∫ om : Metric.sphere (0 : Vec3) 1,
        f (mkSpacetimePt4 t ((-t) • (om : Vec3))) ∂sphereMeasure3 := by
    refine integral_congr_ae (Eventually.of_forall fun om => ?_)
    have hom_sq : ∑ i : Fin 3, ((om : Vec3) i) ^ 2 = 1 := by
      have h1 : ‖(om : Vec3)‖ = 1 := by simp
      have h2 := normSq3_eq_norm_sq (om : Vec3)
      rw [h1, one_pow] at h2
      exact h2
    have hne : -t ≠ 0 := hτ_pos.ne'
    have hpoint : ∀ i : Fin 3, ((-t) • (om : Vec3)) i / (-t) = (om : Vec3) i := fun i => by
      change ((-t) * (om : Vec3) i) / (-t) = (om : Vec3) i
      exact mul_div_cancel_left₀ _ hne
    dsimp only [V_rad]
    simp_rw [hpoint]
    calc ∑ i : Fin 3, (om : Vec3) i * ((om : Vec3) i * f (mkSpacetimePt4 t ((-t) • (om : Vec3))))
        = (∑ i : Fin 3, ((om : Vec3) i) ^ 2) * f (mkSpacetimePt4 t ((-t) • (om : Vec3))) := by
          simp only [Fin.sum_univ_three]; ring
      _ = f (mkSpacetimePt4 t ((-t) • (om : Vec3))) := by rw [hom_sq, one_mul]
  rw [hsurf_eq] at hdiv_thm
  -- Rewrite `(∫ x in closedBall 0 (-t), ∂_0 f) - (-t)^2 * surf` as `(∫ x in closedBall 0 (-t), ∂_0 f - div V_rad)`.
  rw [← hdiv_thm]
  have hint_d0 : IntegrableOn (fun x => pderivE4 0 f (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    ((contDiffOn_pderivE4 hU (n := 0) hf 0).continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hU₃_sub).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hint_div : IntegrableOn (fun x => ∑ i : Fin 3, pderiv3 i (V_rad i) x)
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_finsetSum _ fun i _ =>
      ((hV_rad_cd i).fderivWithin hU₃_open.uniqueDiffOn (m := 0) (by exact_mod_cast le_rfl) |> fun hfd =>
        (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).contDiff.of_le le_top).comp_contDiffOn hfd).continuousOn.congr
          (fun x hx => by simp [pderiv3, fderivWithin_of_isOpen hU₃_open hx])).mono hU₃_sub).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  rw [← integral_sub hint_d0 hint_div, setIntegral_closedBall_smul hτ_pos,
      ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
  have hx_mem : (-t) • y ∈ Metric.closedBall (0 : Vec3) (-t) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    nlinarith
  dsimp only [F'_param, g_map]
  rw [hdiv_rad ((-t) • y) hx_mem]
  have hne : -t ≠ 0 := hτ_pos.ne'
  simp only [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hne]
  field_simp [ht.ne, hne]
  ring

/-- **Exact 4D Moving-Ball Spacetime Divergence Identity**:
For any open `U : Set SpacetimePt4`, any `t < 0` with `{t} × closedBall 0 (-t) ⊆ U`, and any
`C¹` 4-vector field `J : Fin 4 → SpacetimePt4 → ℝ` on `U`,
`d/dt (∫_{‖x‖ ≤ -t} J_0(t, x) dx) =
   (∫_{‖x‖ ≤ -t} ∑_λ ∂_λ J_λ(t, x) dx) -
     (-t)² ∫_{om ∈ S²} (J_0(t, (-t) om) + ∑_i om_i J_{i+1}(t, (-t) om)) dσ(om)`. -/
theorem movingClosedBall_spacetimeDiv4_eq {U : Set SpacetimePt4} (hU : IsOpen U)
    {t : ℝ} (ht : t < 0)
    (hslice_sub : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t), mkSpacetimePt4 t x ∈ U)
    {J : Fin 4 → SpacetimePt4 → ℝ} (hJ : ∀ lam : Fin 4, ContDiffOn ℝ 1 (J lam) U) :
    HasDerivAt
      (fun s : ℝ => ∫ x in Metric.closedBall (0 : Vec3) (-s), J 0 (mkSpacetimePt4 s x))
      ((∫ x in Metric.closedBall (0 : Vec3) (-t),
          ∑ lam : Fin 4, pderivE4 lam (J lam) (mkSpacetimePt4 t x)) -
        (-t) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
          (J 0 (mkSpacetimePt4 t ((-t) • (om : Vec3))) +
            ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i) (mkSpacetimePt4 t ((-t) • (om : Vec3))))
          ∂sphereMeasure3)
      t := by
  have hτ_pos : 0 < -t := neg_pos.mpr ht
  have hd0 := hasDerivAt_movingClosedBall_integral hU ht hslice_sub (hJ 0)
  convert hd0 using 1
  let U₃ : Set Vec3 := (mkSpacetimePt4 t) ⁻¹' U
  have hU₃_open : IsOpen U₃ := hU.preimage (continuous_mkSpacetimePt4_slice t)
  have hU₃_sub : Metric.closedBall (0 : Vec3) (-t) ⊆ U₃ := fun x hx => hslice_sub x hx
  let V_sp : Fin 3 → Vec3 → ℝ := fun i x => J (spatialIdx4 i) (mkSpacetimePt4 t x)
  have hV_sp_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (V_sp i) U₃ :=
    fun i => (hJ (spatialIdx4 i)).comp (contDiffOn_one_mkSpacetimePt4_slice t U₃) (fun x hx => hx)
  have hdiv_sp := integral_closedBall_div3_eq_toSphere hU₃_open hτ_pos hU₃_sub hV_sp_cd
  have hdiv_sp_eq :
      (∫ x in Metric.closedBall (0 : Vec3) (-t), ∑ i : Fin 3, pderiv3 i (V_sp i) x) =
        ∫ x in Metric.closedBall (0 : Vec3) (-t),
          ∑ i : Fin 3, pderivE4 (spatialIdx4 i) (J (spatialIdx4 i)) (mkSpacetimePt4 t x) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact pderiv3_mkSpacetimePt4_slice t
      (differentiableAt_of_contDiffOn hU le_rfl (hJ (spatialIdx4 i)) (hslice_sub x hx)) i
  rw [hdiv_sp_eq] at hdiv_sp
  have hint0 : IntegrableOn (fun x => pderivE4 0 (J 0) (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    ((contDiffOn_pderivE4 hU (n := 0) (hJ 0) 0).continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hU₃_sub).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hint_sp : IntegrableOn
      (fun x => ∑ i : Fin 3, pderivE4 (spatialIdx4 i) (J (spatialIdx4 i)) (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_finsetSum _ fun i _ =>
      (contDiffOn_pderivE4 hU (n := 0) (hJ (spatialIdx4 i)) (spatialIdx4 i)).continuousOn.comp
        (continuous_mkSpacetimePt4_slice t).continuousOn hU₃_sub).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hsplit_4 :
      (∫ x in Metric.closedBall (0 : Vec3) (-t),
          ∑ lam : Fin 4, pderivE4 lam (J lam) (mkSpacetimePt4 t x)) =
        (∫ x in Metric.closedBall (0 : Vec3) (-t), pderivE4 0 (J 0) (mkSpacetimePt4 t x)) +
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          ∑ i : Fin 3, pderivE4 (spatialIdx4 i) (J (spatialIdx4 i)) (mkSpacetimePt4 t x)) := by
    rw [← integral_add hint0 hint_sp]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    have hs0 : spatialIdx4 0 = 1 := rfl
    have hs1 : spatialIdx4 1 = 2 := rfl
    have hs2 : spatialIdx4 2 = 3 := rfl
    rw [hs0, hs1, hs2]; ring
  have hsurf_add :
      (∫ om : Metric.sphere (0 : Vec3) 1,
          (J 0 (mkSpacetimePt4 t ((-t) • (om : Vec3))) +
            ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i) (mkSpacetimePt4 t ((-t) • (om : Vec3))))
          ∂sphereMeasure3) =
        (∫ om : Metric.sphere (0 : Vec3) 1,
            J 0 (mkSpacetimePt4 t ((-t) • (om : Vec3))) ∂sphereMeasure3) +
        (∫ om : Metric.sphere (0 : Vec3) 1,
            (∑ i : Fin 3, (om : Vec3) i * V_sp i ((-t) • (om : Vec3))) ∂sphereMeasure3) := by
    have hsmul_cont : Continuous (fun om : Metric.sphere (0 : Vec3) 1 => (-t) • (om : Vec3)) :=
      (continuous_const : Continuous fun _ : Metric.sphere (0 : Vec3) 1 => -t).smul continuous_subtype_val
    have hmem_cb : ∀ om : Metric.sphere (0 : Vec3) 1,
        (-t) • (om : Vec3) ∈ Metric.closedBall (0 : Vec3) (-t) := by
      intro om
      have h1 : ‖(om : Vec3)‖ = 1 := by simp
      simp [Metric.mem_closedBall, norm_smul, abs_of_neg ht, h1]
    have hc1 : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
        J 0 (mkSpacetimePt4 t ((-t) • (om : Vec3)))) :=
      (hJ 0).continuousOn.comp_continuous
        ((continuous_mkSpacetimePt4_slice t).comp hsmul_cont)
        (fun om => hslice_sub _ (hmem_cb om))
    have hc2 : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
        ∑ i : Fin 3, (om : Vec3) i * V_sp i ((-t) • (om : Vec3))) :=
      continuous_finsetSum _ fun i _ =>
        (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).comp continuous_subtype_val).mul
          ((hJ (spatialIdx4 i)).continuousOn.comp_continuous
            ((continuous_mkSpacetimePt4_slice t).comp hsmul_cont)
            (fun om => hslice_sub _ (hmem_cb om)))
    exact integral_add
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hsplit_4, hsurf_add, hdiv_sp]
  ring

/-! ### 2. Exact ADM Densitized Curvature Energy and Outflow Sign on `ShrinkingVacuumEndWindow4` -/

/-- Slice Riemannian volume density `√(det h(p))` (`dμ_h = √(det h) dx`) on `t = const` slices. -/
def sliceSpatialDensity4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  Real.sqrt (admSpatialBlock4 g4 p).det

/-- Rank-`j` squared `G_T`-norm `|∇^j Rm(p)|_{G_T}²` along the canonical slice normal `T`. -/
def curvNormSq4 (g4 : Sym2Field4) (j : ℕ) (p : SpacetimePt4) : ℝ :=
  genObserverNormSq4 g4 p (admObserverVec4 g4 p) (iteratedCovRiemannGen4 g4 j p)

/-- Rank-`j` `G_T`-norm `|∇^j Rm(p)|_{G_T}` along the canonical slice normal `T`. -/
def curvNorm4 (g4 : Sym2Field4) (j : ℕ) (p : SpacetimePt4) : ℝ :=
  genObserverNorm4 g4 p (admObserverVec4 g4 p) (iteratedCovRiemannGen4 g4 j p)

lemma curvNorm4_sq (g4 : Sym2Field4) (j : ℕ) (p : SpacetimePt4)
    (hnn : 0 ≤ curvNormSq4 g4 j p) :
    (curvNorm4 g4 j p) ^ 2 = curvNormSq4 g4 j p :=
  Real.sq_sqrt hnn

/-- Open ADM neighborhood `U_adm = W.chart.target ∩ {p | (admSpatialBlock4 g4 p).PosDef}` containing
`shrinkingCone4 R` on which `g4`, `T = admObserverVec4 g4`, `iteratedCovRiemannGen4 g4 j`, and
`rankedCurvCurrent4 g4 (admObserverVec4 g4) j` are all `C^∞`. -/
def windowAdmOpen4 {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) : Set SpacetimePt4 :=
  W.chart.target ∩ {p : SpacetimePt4 | (admSpatialBlock4 (dev.pullbackMetric Φ) p).PosDef}

lemma windowAdmOpen4_props {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    let g4 := dev.pullbackMetric Φ
    let U_adm := windowAdmOpen4 W
    IsOpen U_adm ∧
    shrinkingCone4 R ⊆ U_adm ∧
    SatisfiesEinsteinVacuum4 g4 U_adm ∧
    (∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U_adm) ∧
    (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => admObserverVec4 g4 p μ) U_adm) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (sliceSpatialDensity4 g4) U_adm ∧
    (∀ p ∈ U_adm,
      0 < admLapse4 g4 p ∧
      dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (admObserverVec4 g4 p)) = -1 ∧
      Real.sqrt (- (g4 p).det) = admLapse4 g4 p * sliceSpatialDensity4 g4 p) := by
  intro g4 U_adm
  have hU_open : IsOpen W.chart.target := W.chart.open_target
  have hg4_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) W.chart.target :=
    contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hvac_full : SatisfiesEinsteinVacuum4 g4 W.chart.target :=
    satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
      hU_open Subset.rfl W.eq_symm_on_target
  have hU_adm_open : IsOpen U_adm := by
    rw [isOpen_iff_mem_nhds]
    rintro p₀ ⟨hp₀_t, hh₀⟩
    have hsph_ne : (Metric.sphere (0 : Vec3) 1).Nonempty :=
      ⟨basisVec3 0, by simp [basisVec3]⟩
    have hquad_cont : ContinuousOn
        (fun v : Vec3 => dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i)))
        (Metric.sphere (0 : Vec3) 1) := by
      have heq : (fun v : Vec3 =>
          dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i))) =
          fun v : Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, v i * (admSpatialBlock4 g4 p₀ i j * v j) := by
        ext v; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [heq]
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous).mul
          (continuous_const.mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous))).continuousOn
    obtain ⟨v_min, hv_min_mem, hv_min_isMin⟩ :=
      (isCompact_sphere (0 : Vec3) 1).exists_isMinOn hsph_ne hquad_cont
    let c₀ : ℝ := dotProduct (fun i => v_min i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v_min i))
    have hv_min_ne : (fun i : Fin 3 => v_min i) ≠ 0 := by
      intro h0
      have hnorm1 : ‖v_min‖ = 1 := by simpa using hv_min_mem
      have hzero_v : v_min = 0 := by ext i; exact congrFun h0 i
      rw [hzero_v, norm_zero] at hnorm1
      norm_num at hnorm1
    have hc₀_pos : 0 < c₀ := by
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hh₀).2 hv_min_ne
      simpa [c₀] using hp
    have hlow_p0 : ∀ v : Vec3,
        c₀ * ‖v‖ ^ 2 ≤ dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i)) := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp [Matrix.mulVec, dotProduct]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : Vec3 := ‖v‖⁻¹ • v
        have hu_sph : u ∈ Metric.sphere (0 : Vec3) 1 := by
          simp [u, norm_smul, hnv.ne']
        have hmin_u : c₀ ≤ dotProduct (fun i => u i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => u i)) :=
          hv_min_isMin hu_sph
        have hscale : dotProduct (fun i => u i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => u i)) =
            (‖v‖ ^ 2)⁻¹ * dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i)) := by
          dsimp [u]
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          change (‖v‖⁻¹ * v 0) * _ + (‖v‖⁻¹ * v 1) * _ + (‖v‖⁻¹ * v 2) * _ = _
          ring
        rw [hscale] at hmin_u
        have hmul := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg ‖v‖)
        have hcancel : ‖v‖ ^ 2 * ((‖v‖ ^ 2)⁻¹ *
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i))) =
            dotProduct (fun i => v i) ((admSpatialBlock4 g4 p₀).mulVec (fun i => v i)) := by
          field_simp [hnv.ne']
        nlinarith
    have hentry_nhds : ∀ i j : Fin 3,
        {p : SpacetimePt4 | |admSpatialBlock4 g4 p i j - admSpatialBlock4 g4 p₀ i j| < c₀ / 18} ∈
          nhds p₀ := by
      intro i j
      have hcont_ij : ContinuousAt (fun p => g4 p (spatialIdx4 i) (spatialIdx4 j)) p₀ :=
        ((hg4_cd (spatialIdx4 i) (spatialIdx4 j)).contDiffAt (hU_open.mem_nhds hp₀_t)).continuousAt
      have habs_cont : ContinuousAt
          (fun p => |admSpatialBlock4 g4 p i j - admSpatialBlock4 g4 p₀ i j|) p₀ :=
        (hcont_ij.sub continuousAt_const).abs
      have h0_lt : |(admSpatialBlock4 g4 p₀ i j - admSpatialBlock4 g4 p₀ i j)| < c₀ / 18 := by
        rw [sub_self, abs_zero]; exact div_pos hc₀_pos (by norm_num)
      exact habs_cont.eventually (gt_mem_nhds h0_lt)
    have hall_nhds : (⋂ i : Fin 3, ⋂ j : Fin 3,
        {p : SpacetimePt4 | |admSpatialBlock4 g4 p i j - admSpatialBlock4 g4 p₀ i j| < c₀ / 18}) ∈
          nhds p₀ :=
      Filter.iInter_mem.mpr fun i => Filter.iInter_mem.mpr fun j => hentry_nhds i j
    filter_upwards [hU_open.mem_nhds hp₀_t, hall_nhds] with p hp_t hp_all
    refine ⟨hp_t, ?_⟩
    have hh_symm : (admSpatialBlock4 g4 p).IsSymm := by
      ext i j; simp [admSpatialBlock4, (hvac_full.lorentzian.symm p hp_t).apply]
    refine posDef_of_lower_bound3 hh_symm (c := c₀ / 2) (half_pos hc₀_pos) fun v => ?_
    have herr := mat3_quad_sub_abs_le (A := admSpatialBlock4 g4 p) (B := admSpatialBlock4 g4 p₀)
      (η := c₀ / 18) (by positivity)
      (fun i j => le_of_lt (by
        have h1 := Set.mem_iInter.mp hp_all i
        exact Set.mem_iInter.mp h1 j)) v
    have hdiff_le := (abs_le.mp herr).1
    have hp0_v := hlow_p0 v
    nlinarith [sq_nonneg ‖v‖]
  have hadm := contDiffOn_adm_fields4 hU_open hg4_cd hvac_full.lorentzian
  have hcone_sub : shrinkingCone4 R ⊆ U_adm := fun p hp =>
    ⟨W.cone_subset_target hp, W.spatial_posDef p hp⟩
  have hsub_t : U_adm ⊆ W.chart.target := Set.inter_subset_left
  have hsub_det : U_adm ⊆ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
    fun p hp => ⟨hp.1, hp.2.det_pos⟩
  have hvac : SatisfiesEinsteinVacuum4 g4 U_adm :=
    { lorentzian :=
        { symm := fun p hp => hvac_full.lorentzian.symm p (hsub_t hp)
          det_neg := fun p hp => hvac_full.lorentzian.det_neg p (hsub_t hp)
          exists_timelike := fun p hp => hvac_full.lorentzian.exists_timelike p (hsub_t hp)
          spatial_posDef := fun p hp => hvac_full.lorentzian.spatial_posDef p (hsub_t hp) }
      ricci_eq_zero := fun p hp μ ν => hvac_full.ricci_eq_zero p (hsub_t hp) μ ν }
  have hdens_cd : ContDiffOn ℝ (⊤ : ℕ∞) (sliceSpatialDensity4 g4) U_adm := by
    have hdet3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (admSpatialBlock4 g4 p).det) U_adm :=
      contDiffOn_det3 fun i j => (hg4_cd (spatialIdx4 i) (spatialIdx4 j)).mono hsub_t
    exact hdet3.sqrt fun p hp => ne_of_gt hp.2.det_pos
  refine ⟨hU_adm_open, hcone_sub, hvac, fun α β => (hg4_cd α β).mono hsub_t,
    fun μ => (hadm.2.2.2.2.2.1 μ).mono hsub_det, hdens_cd, ?_⟩
  intro p hp
  obtain ⟨hlsq_pos, _⟩ := admLapse_pos_and_differentiableAt_admObserverVec4 hU_open
    (fun a b => (hg4_cd a b).of_le (by simp)) hvac_full.lorentzian hp.1 hp.2.det_pos
  have hn_pos : 0 < admLapse4 g4 p := Real.sqrt_pos.mpr hlsq_pos
  have hdet_inv : IsUnit (admSpatialBlock4 g4 p).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hp.2.det_pos)
  have hh_symm : (admSpatialBlock4 g4 p).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hp.2.1
  have hunit := (admObserverCovec4_eq_and_unit g4 p (hvac_full.lorentzian.symm p hp.1)
    hp.2 hn_pos).2
  have hdet4 := det_g4_eq_neg_admLapseSq_mul_det_spatial g4 p (hvac_full.lorentzian.symm p hp.1)
    hdet_inv
  have hsqrt_det : Real.sqrt (- (g4 p).det) = admLapse4 g4 p * sliceSpatialDensity4 g4 p := by
    rw [hdet4]
    have h1 : - (- admLapseSq4 g4 p * (admSpatialBlock4 g4 p).det) =
        admLapseSq4 g4 p * (admSpatialBlock4 g4 p).det := by ring
    rw [h1, Real.sqrt_mul hlsq_pos.le]
    rfl
  exact ⟨hn_pos, hunit, hsqrt_det⟩

/-- Smoothness (`C^∞`) of `curvNormSq4 g4 j` and `rankedCurvCurrent4 g4 (admObserverVec4 g4) j`
on `windowAdmOpen4 W`. -/
lemma contDiffOn_curvNormSq4_and_rankedCurvCurrent4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ) :
    let g4 := dev.pullbackMetric Φ
    let U_adm := windowAdmOpen4 W
    ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 j) U_adm ∧
    (∀ lam : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => Real.sqrt (- (g4 p).det) *
          rankedCurvCurrent4 g4 (admObserverVec4 g4) j p lam) U_adm) := by
  intro g4 U_adm
  obtain ⟨hU_adm, _, hvac, hg4_cd, hT_cd, _, _⟩ := windowAdmOpen4_props dev W
  have hginv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g4 p)⁻¹ α β) U_adm :=
    contDiffOn_inv_matrix4 hg4_cd fun p hp => ne_of_lt (hvac.lorentzian.det_neg p hp)
  have hGinv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => unitObserverInv4 g4 p (admObserverVec4 g4 p) α β) U_adm := by
    intro α β
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => (g4 p)⁻¹ α β + 2 * admObserverVec4 g4 p α * admObserverVec4 g4 p β) U_adm
    exact (hginv_cd α β).add ((contDiffOn_const.mul (hT_cd α)).mul (hT_cd β))
  have hFj_cd : ∀ I : Fin ((j + 2) + 2) → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => iteratedCovRiemannGen4 g4 j p I) U_adm := by
    intro I
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian j m
      (fun a b => (hg4_cd a b).of_le (by simp)) I
  have hinner_cd : ∀ (r : ℕ) (A B : GenTensorField4 r),
      (∀ I : Fin r → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p I) U_adm) →
      (∀ I : Fin r → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => B p I) U_adm) →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => genObserverInner4 g4 p (admObserverVec4 g4 p) (A p) (B p)) U_adm := by
    intro r
    induction r with
    | zero =>
        intro A B hA hB
        change ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p Fin.elim0 * B p Fin.elim0) U_adm
        exact (hA Fin.elim0).mul (hB Fin.elim0)
    | succ r ih =>
        intro A B hA hB
        simp only [genObserverInner4_succ]
        refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun α' _ => (hGinv_cd α α').mul ?_
        exact ih (fun p J => A p (Fin.cons α J)) (fun p J' => B p (Fin.cons α' J'))
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J'))
  have hnormSq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 j) U_adm :=
    hinner_cd ((j + 2) + 2) (iteratedCovRiemannGen4 g4 j) (iteratedCovRiemannGen4 g4 j)
      hFj_cd hFj_cd
  have hsqrt_det_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (- (g4 p).det)) U_adm := by
    have hdet4_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => - (g4 p).det) U_adm := by
      have h1 : (fun p : SpacetimePt4 => (g4 p).det) =
          fun p => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin 4, g4 p (σ k) k := by
        ext p; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [show (fun p => - (g4 p).det) = fun p => - ((fun q => (g4 q).det) p) from rfl, h1]
      refine (ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_).neg
      have hprod : ∀ s : Finset (Fin 4),
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∏ k ∈ s, g4 p (σ k) k) U_adm := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hg4_cd (σ a) a).mul ih
      exact hprod Finset.univ
    exact hdet4_cd.sqrt fun p hp => ne_of_gt (neg_pos.mpr (hvac.lorentzian.det_neg p hp))
  refine ⟨hnormSq_cd, fun lam => hsqrt_det_cd.mul ?_⟩
  unfold rankedCurvCurrent4 rankedMaxwellCurrent4
  refine (ContDiffOn.sum fun ρ _ => (hT_cd ρ).mul ?_).neg
  have hstress_cd : ∀ (m : ℕ) (A B : GenTensorField4 (m + 2)),
      (∀ I : Fin (m + 2) → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p I) U_adm) →
      (∀ I : Fin (m + 2) → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => B p I) U_adm) →
      ∀ (a b : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p => rankedMaxwellStress4 g4 p (admObserverVec4 g4 p) (A p) (B p) a b) U_adm := by
    intro m
    induction m with
    | zero =>
        intro A B hA hB a b
        unfold rankedMaxwellStress4 maxwellStress4
        refine (contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ContDiffOn.sum fun σ _ =>
            (((hginv_cd a μ).mul (hginv_cd ν σ)).mul
              (((hA ![μ, ν]).mul (hB ![b, σ])).add ((hB ![μ, ν]).mul (hA ![b, σ])))))).sub ?_
        refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
            ((((hginv_cd μ α).mul (hginv_cd ν β)).mul (hA ![μ, ν])).mul (hB ![α, β])))
    | succ m ih =>
        intro A B hA hB a b
        unfold rankedMaxwellStress4
        refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun α' _ => (hGinv_cd α α').mul ?_
        exact ih (fun p J => A p (Fin.cons α J)) (fun p J' => B p (Fin.cons α' J'))
          (fun J => hA (Fin.cons α J)) (fun J' => hB (Fin.cons α' J')) a b
  exact hstress_cd (j + 2) (iteratedCovRiemannGen4 g4 j) (iteratedCovRiemannGen4 g4 j)
    hFj_cd hFj_cd lam _

/-- **Exact Densitized `0`-Component Identity**:
On `windowAdmOpen4 W`, `√(-det g(p)) * J_T^{(j), 0}(p) = (1 / 4) * |∇^j Rm(p)|_{G_T}² * √(det h(p))`
holds identically without any lapse distortion factor. -/
theorem sqrt_neg_det_mul_rankedCurvCurrent4_zero_eq {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {p : SpacetimePt4} (hp : p ∈ windowAdmOpen4 W) :
    let g4 := dev.pullbackMetric Φ
    Real.sqrt (- (g4 p).det) * rankedCurvCurrent4 g4 (admObserverVec4 g4) j p 0 =
      (1 / 4 : ℝ) * curvNormSq4 g4 j p * sliceSpatialDensity4 g4 p := by
  intro g4
  obtain ⟨_, _, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  obtain ⟨hn_pos, hunit, hsqrt_det⟩ := hpt p hp
  have hcovec := (admObserverCovec4_eq_and_unit g4 p (hvac.lorentzian.symm p hp)
    hp.2 hn_pos).1
  have hen := (rankedCurvCurrent4_energy_and_causal hvac.lorentzian hp hunit j).2
  have hdot : - dotProduct (rankedCurvCurrent4 g4 (admObserverVec4 g4) j p)
      ((g4 p).mulVec (admObserverVec4 g4 p)) =
      admLapse4 g4 p * rankedCurvCurrent4 g4 (admObserverVec4 g4) j p 0 := by
    have hmv : (g4 p).mulVec (admObserverVec4 g4 p) = admObserverCovec4 g4 p := rfl
    rw [hmv]
    simp [dotProduct, hcovec]
    ring
  rw [hdot] at hen
  rw [hsqrt_det]
  calc (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
        rankedCurvCurrent4 g4 (admObserverVec4 g4) j p 0
      = (admLapse4 g4 p * rankedCurvCurrent4 g4 (admObserverVec4 g4) j p 0) *
          sliceSpatialDensity4 g4 p := by ring
    _ = (1 / 4 : ℝ) * curvNormSq4 g4 j p * sliceSpatialDensity4 g4 p := by
          rw [hen]; rfl

/-- **Nonnegative Lateral Outflow of `rankedCurvCurrent4` on `‖x‖ = -t`**:
On the lateral boundary `q = (t, (-t) om)` (`-R ≤ t < 0`, `om ∈ S²`) of any
`ShrinkingVacuumEndWindow4`, `√(-det g(q)) * (J_T^{(j), 0}(q) + ∑_i om_i J_T^{(j), i+1}(q)) ≥ 0`. -/
theorem rankedCurvCurrent4_lateral_outflow_nonneg {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) (om : Metric.sphere (0 : Vec3) 1) :
    let g4 := dev.pullbackMetric Φ
    let q := mkSpacetimePt4 t ((-t) • (om : Vec3))
    0 ≤ Real.sqrt (- (g4 q).det) *
      (rankedCurvCurrent4 g4 (admObserverVec4 g4) j q 0 +
        ∑ i : Fin 3, (om : Vec3) i *
          rankedCurvCurrent4 g4 (admObserverVec4 g4) j q (spatialIdx4 i)) := by
  intro g4 q
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  have hom1 : ‖(om : Vec3)‖ = 1 := by simp
  have hlat : ‖spatialPart4 q‖ = -q 0 := by
    dsimp only [q]
    rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, hom1, mul_one]
  have hq_cone : q ∈ shrinkingCone4 R :=
    ⟨by simpa [q] using ht.1, by simpa [q] using ht.2, le_of_eq hlat⟩
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  have hq_adm : q ∈ windowAdmOpen4 W := hcone_sub hq_cone
  obtain ⟨hn_pos, hunit, _⟩ := hpt q hq_adm
  obtain ⟨hcausal_rel, _⟩ := rankedCurvCurrent4_energy_and_causal hvac.lorentzian hq_adm hunit j
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  let J := rankedCurvCurrent4 g4 (admObserverVec4 g4) j q
  change 0 ≤ J 0 + ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i)
  by_cases hJ0 : J = 0
  · simp [hJ0]
  · obtain ⟨hJ_causal, hJT_neg⟩ := hcausal_rel
    have hcovec := (admObserverCovec4_eq_and_unit g4 q (hvac.lorentzian.symm q hq_adm)
      hq_adm.2 hn_pos).1
    have hJT_eq : dotProduct J ((g4 q).mulVec (admObserverVec4 g4 q)) =
        - admLapse4 g4 q * J 0 := by
      have hmv : (g4 q).mulVec (admObserverVec4 g4 q) = admObserverCovec4 g4 q := rfl
      rw [hmv]
      simp [dotProduct, hcovec]
      ring
    have hJT_lt : dotProduct J ((g4 q).mulVec (admObserverVec4 g4 q)) < 0 :=
      lt_of_le_of_ne hJT_neg (fun heq => by
        have hJ0_val : J 0 = 0 := by nlinarith [heq, hJT_eq, hn_pos]
        have hlsq_nn : 0 ≤ admLapseSq4 g4 q := (W.lapse_bounds q hq_cone).1
        have hquad := adm_quadForm_eq4 g4 q (hvac.lorentzian.symm q hq_adm)
          (W.spatial_posDef q hq_cone) hlsq_nn J
        rw [hJ0_val] at hquad
        have hquad_sp : dotProduct J ((g4 q).mulVec J) =
            dotProduct (fun i => J (spatialIdx4 i))
              ((admSpatialBlock4 g4 q).mulVec (fun i => J (spatialIdx4 i))) := by
          simpa using hquad
        have hpos_sp : dotProduct (fun i => J (spatialIdx4 i))
            ((admSpatialBlock4 g4 q).mulVec (fun i => J (spatialIdx4 i))) ≤ 0 := by
          linarith [hJ_causal, hquad_sp]
        have hsp_zero : (fun i : Fin 3 => J (spatialIdx4 i)) = 0 := by
          by_contra hne
          have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp (W.spatial_posDef q hq_cone)).2 hne
          simp only [star_trivial] at hgt
          linarith
        apply hJ0
        ext μ
        fin_cases μ
        · exact hJ0_val
        · exact congrFun hsp_zero 0
        · exact congrFun hsp_zero 1
        · exact congrFun hsp_zero 2)
    have hJ0_pos : 0 < J 0 := by nlinarith [hJT_lt, hJT_eq, hn_pos]
    have hfut : dev.pullbackTimePairing Φ q J < 0 :=
      (futureCausal_pullbackTimePairing_neg_iff_zero_pos dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target hq_adm.1
        (W.spatial_posDef q hq_cone) (W.t_future_increasing q hq_cone) hJ_causal).mpr hJ0_pos
    have hout := W.lateral_outflow q hq_cone hlat J hJ_causal hfut
    have hdir : ∀ i : Fin 3, (spatialPart4 q i) / ‖spatialPart4 q‖ = (om : Vec3) i := by
      intro i
      rw [hlat]
      dsimp only [q]
      rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, PiLp.smul_apply, smul_eq_mul,
          mul_div_cancel_left₀ _ hτ_pos.ne']
    have hsum_eq :
        (∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * J (spatialIdx4 i)) =
          ∑ i : Fin 3, (om : Vec3) i * J (spatialIdx4 i) :=
      Finset.sum_congr rfl fun i _ => by rw [hdir i]
    linarith [hout, hsum_eq]

/-! ### 3. All-Rank Commuted Curvature Energy Grönwall Inequality (1) -/

/-- Slice supremum `u_j(t) = sup_{‖x‖ ≤ -t} |∇^j Rm(t, x)|_{G_T}`. -/
def sliceCurvMax4 (g4 : Sym2Field4) (j : ℕ) (t : ℝ) : ℝ :=
  sSup ((fun x : Vec3 => curvNorm4 g4 j (mkSpacetimePt4 t x)) '' Metric.closedBall 0 (-t))

/-- Squared slice curvature energy `w_j(t)² = ∫_{‖x‖ ≤ -t} |∇^j Rm(t, x)|_{G_T}² √(det h(t, x)) dx`. -/
def sliceCurvEnergySq4 (g4 : Sym2Field4) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : Vec3) (-t),
    curvNormSq4 g4 j (mkSpacetimePt4 t x) * sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)

/-- Slice curvature `L²(G_T, dμ_h)` energy `w_j(t) = √(sliceCurvEnergySq4 g4 j t)`. -/
def sliceCurvEnergy4 (g4 : Sym2Field4) (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (sliceCurvEnergySq4 g4 j t)

/-- Slice quadratic curvature product `L²(dμ_h)` norm
`‖ |∇^i Rm(t)|_{G_T} |∇^k Rm(t)|_{G_T} ‖_{L²(B_{-t}, dμ_h)}`. -/
def sliceQuadCurvL24 (g4 : Sym2Field4) (i k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt
    (∫ x in Metric.closedBall (0 : Vec3) (-t),
      (curvNormSq4 g4 i (mkSpacetimePt4 t x) * curvNormSq4 g4 k (mkSpacetimePt4 t x)) *
        sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))

lemma sliceCurvEnergySq4_nonneg {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    0 ≤ sliceCurvEnergySq4 (dev.pullbackMetric Φ) j t := by
  refine setIntegral_nonneg measurableSet_closedBall fun x hx => ?_
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
  let p := mkSpacetimePt4 t x
  have hp_cone : p ∈ shrinkingCone4 R :=
    ⟨by simpa [p] using ht.1, by simpa [p] using ht.2,
     by simpa [p, spatialPart4_mkSpacetimePt4] using hx_le⟩
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  have hp_adm : p ∈ windowAdmOpen4 W := hcone_sub hp_cone
  have hunit := (hpt p hp_adm).2.1
  exact mul_nonneg (genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _)
    (Real.sqrt_nonneg _)

/-- Elementary weighted Cauchy–Schwarz inequality on `Metric.closedBall (0 : Vec3) ρ`:
`∫_{‖x‖ ≤ ρ} f(x) g(x) μ(x) dx ≤ √(∫ f² μ) * √(∫ g² μ)` for continuous nonnegative `f, g, μ`. -/
lemma closedBall_weighted_cauchy_schwarz3 {ρ : ℝ} {f g w : Vec3 → ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : Vec3) ρ))
    (hg : ContinuousOn g (Metric.closedBall (0 : Vec3) ρ))
    (hw : ContinuousOn w (Metric.closedBall (0 : Vec3) ρ))
    (hw_nn : ∀ x ∈ Metric.closedBall (0 : Vec3) ρ, 0 ≤ w x) :
    (∫ x in Metric.closedBall (0 : Vec3) ρ, f x * g x * w x) ≤
      Real.sqrt (∫ x in Metric.closedBall (0 : Vec3) ρ, (f x) ^ 2 * w x) *
      Real.sqrt (∫ x in Metric.closedBall (0 : Vec3) ρ, (g x) ^ 2 * w x) := by
  let S := Metric.closedBall (0 : Vec3) ρ
  let A : ℝ := ∫ x in S, (f x) ^ 2 * w x
  let B : ℝ := ∫ x in S, (g x) ^ 2 * w x
  let C : ℝ := ∫ x in S, f x * g x * w x
  have hA_nn : 0 ≤ A :=
    setIntegral_nonneg measurableSet_closedBall fun x hx => mul_nonneg (sq_nonneg _) (hw_nn x hx)
  have hB_nn : 0 ≤ B :=
    setIntegral_nonneg measurableSet_closedBall fun x hx => mul_nonneg (sq_nonneg _) (hw_nn x hx)
  by_cases hC_pos : C ≤ 0
  · exact le_trans hC_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hC_gt : 0 < C := lt_of_not_ge hC_pos
    have hS_cpt : IsCompact S := isCompact_closedBall (0 : Vec3) ρ
    have hintA : IntegrableOn (fun x => (f x) ^ 2 * w x) S volume :=
      ((hf.pow 2).mul hw).integrableOn_compact hS_cpt
    have hintB : IntegrableOn (fun x => (g x) ^ 2 * w x) S volume :=
      ((hg.pow 2).mul hw).integrableOn_compact hS_cpt
    have hintC : IntegrableOn (fun x => f x * g x * w x) S volume :=
      ((hf.mul hg).mul hw).integrableOn_compact hS_cpt
    -- Quadratic discriminant: for every `λ : ℝ`, `0 ≤ A * λ² - 2 * C * λ + B`.
    have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * C + B := by
      intro lam
      have hnn : 0 ≤ ∫ x in S, (lam * f x - g x) ^ 2 * w x :=
        setIntegral_nonneg measurableSet_closedBall fun x hx =>
          mul_nonneg (sq_nonneg _) (hw_nn x hx)
      have hexp : (∫ x in S, (lam * f x - g x) ^ 2 * w x) =
          lam ^ 2 * A - 2 * lam * C + B := by
        have h1 : (fun x => (lam * f x - g x) ^ 2 * w x) =
            fun x => ((lam ^ 2 * ((f x) ^ 2 * w x)) - ((2 * lam) * (f x * g x * w x))) +
              ((g x) ^ 2 * w x) := by ext x; ring
        have hadd := integral_add ((hintA.const_mul (lam ^ 2)).sub (hintC.const_mul (2 * lam))) hintB
        have hsub := integral_sub (hintA.const_mul (lam ^ 2)) (hintC.const_mul (2 * lam))
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [h1, hadd, hsub, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      linarith
    have hA_pos : 0 < A := by
      by_contra hA0
      have hA_eq : A = 0 := le_antisymm (not_lt.mp hA0) hA_nn
      have hq := hquad ((B + 1) / (2 * C))
      rw [hA_eq, mul_zero, zero_sub] at hq
      have hsim : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_gt.ne']
      linarith
    have hdisc := hquad (C / A)
    have hC2_le : C ^ 2 ≤ A * B := by
      have hmul := mul_le_mul_of_nonneg_left hdisc hA_pos.le
      have hsim : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      nlinarith
    change C ≤ Real.sqrt A * Real.sqrt B
    rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq hC_gt.le]
    exact Real.sqrt_le_sqrt hC2_le

/-- Continuity of `t ↦ sliceQuadCurvL24 g4 i k t` on `[-R, -r]` (`0 < r ≤ R`). -/
lemma continuousOn_sliceQuadCurvL24 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (i k : ℕ)
    {r : ℝ} (hr_pos : 0 < r) (_hr_le : r ≤ R) :
    ContinuousOn (sliceQuadCurvL24 (dev.pullbackMetric Φ) i k) (Icc (-R) (-r)) := by
  let g4 := dev.pullbackMetric Φ
  obtain ⟨_, hcone_sub, _, _, _, hdens_cd, _⟩ := windowAdmOpen4_props dev W
  have hni_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W i).1
  have hnk_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W k).1
  have heq : ∀ t ∈ Icc (-R) (-r),
      sliceQuadCurvL24 g4 i k t =
        Real.sqrt
          ((-t) ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1,
            (curvNormSq4 g4 i (mkSpacetimePt4 t ((-t) • y)) *
             curvNormSq4 g4 k (mkSpacetimePt4 t ((-t) • y))) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t ((-t) • y))) := by
    intro t ht
    have hτ_pos : 0 < -t := by linarith [ht.2]
    unfold sliceQuadCurvL24
    rw [setIntegral_closedBall_smul hτ_pos]
  change ContinuousOn (sliceQuadCurvL24 g4 i k) (Icc (-R) (-r))
  refine ContinuousOn.congr ?_ heq
  let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
  have hg_cont : Continuous g_map := by
    have heq' : g_map = fun p : ℝ × Vec3 =>
        p.1 • basisE4 0 + ∑ j : Fin 3, (-p.1 * p.2 j) • basisE4 (spatialIdx4 j) := by
      ext p μ; dsimp [g_map]; rw [mkSpacetimePt4_eq_basis_sum]; simp
    rw [heq']
    exact (continuous_fst.smul continuous_const).add
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.neg.mul
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
          continuous_const))
  have hmaps : MapsTo g_map (Icc (-R) (-r) ×ˢ Metric.closedBall (0 : Vec3) 1) (windowAdmOpen4 W) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    apply hcone_sub
    have hτ_pos : 0 < -t := by linarith [ht.2]
    simp only [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨by simpa [g_map] using ht.1, by dsimp only [g_map]; rw [mkSpacetimePt4_zero]; linarith [ht.2], ?_⟩
    dsimp only [g_map]
    rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
        Real.norm_of_nonneg hτ_pos.le]
    nlinarith
  have hint_cont : ContinuousOn
      (fun p : ℝ × Vec3 =>
        (curvNormSq4 g4 i (g_map p) * curvNormSq4 g4 k (g_map p)) * sliceSpatialDensity4 g4 (g_map p))
      (Icc (-R) (-r) ×ˢ Metric.closedBall (0 : Vec3) 1) :=
    (((hni_cd.continuousOn.comp hg_cont.continuousOn hmaps).mul
      (hnk_cd.continuousOn.comp hg_cont.continuousOn hmaps)).mul
      (hdens_cd.continuousOn.comp hg_cont.continuousOn hmaps))
  have hparam_cont : ContinuousOn
      (fun t : ℝ => ∫ y in Metric.closedBall (0 : Vec3) 1,
        (curvNormSq4 g4 i (g_map (t, y)) * curvNormSq4 g4 k (g_map (t, y))) *
          sliceSpatialDensity4 g4 (g_map (t, y)))
      (Icc (-R) (-r)) := by
    have huc := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 1)).uniformContinuousOn_of_continuous hint_cont
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε_tol hε_tol
    let M_vol : ℝ := (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) + 1
    have hM_pos : 0 < M_vol := by
      dsimp [M_vol]; linarith [MeasureTheory.measureReal_nonneg (μ := volume)
        (s := Metric.closedBall (0 : Vec3) 1)]
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_u, hδ_u_pos, huc_d⟩ := huc (ε_tol / (2 * M_vol)) (div_pos hε_tol (by positivity))
    refine ⟨δ_u, hδ_u_pos, fun t₁ ht₁ hdist => ?_⟩
    have hc0 : ContinuousOn
        (fun y : Vec3 => (curvNormSq4 g4 i (g_map (t₀, y)) * curvNormSq4 g4 k (g_map (t₀, y))) *
          sliceSpatialDensity4 g4 (g_map (t₀, y))) (Metric.closedBall (0 : Vec3) 1) :=
      hint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨ht₀, hy⟩)
    have hc1 : ContinuousOn
        (fun y : Vec3 => (curvNormSq4 g4 i (g_map (t₁, y)) * curvNormSq4 g4 k (g_map (t₁, y))) *
          sliceSpatialDensity4 g4 (g_map (t₁, y))) (Metric.closedBall (0 : Vec3) 1) :=
      hint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨ht₁, hy⟩)
    rw [Real.dist_eq, ← integral_sub (hc1.integrableOn_compact (isCompact_closedBall (0 : Vec3) 1))
          (hc0.integrableOn_compact (isCompact_closedBall (0 : Vec3) 1))]
    have hnorm_b := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Vec3))
      (s := Metric.closedBall (0 : Vec3) 1)
      (measure_closedBall_lt_top (μ := (volume : Measure Vec3))) (C := ε_tol / (2 * M_vol))
      (fun y hy => by
        rw [Real.norm_eq_abs]
        have hd_p : dist (t₁, y) (t₀, y) < δ_u := by
          rw [Prod.dist_eq, dist_self, max_eq_left_iff.mpr dist_nonneg]; exact hdist
        exact le_of_lt (huc_d (t₁, y) ⟨ht₁, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd_p))
    rw [Real.norm_eq_abs] at hnorm_b
    have h1 : (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) < M_vol := by
      dsimp [M_vol]; linarith
    have h2 : (ε_tol / (2 * M_vol)) * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) ≤
        (ε_tol / (2 * M_vol)) * M_vol :=
      mul_le_mul_of_nonneg_left h1.le (div_nonneg hε_tol.le (by positivity))
    have h3 : (ε_tol / (2 * M_vol)) * M_vol = ε_tol / 2 := by field_simp [hM_pos.ne']
    linarith
  exact (((continuous_id.neg.pow 3).continuousOn).mul hparam_cont).sqrt

/-- **Exact Differential Inequality for `sliceCurvEnergySq4` (`w_j²`)**:
For every rank `j : ℕ`, there exists a universal rank-only constant `C_j ≥ 0` such that on any
`W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`Λ ≥ 2`) and every `t ∈ [-R, 0)`,
`sliceCurvEnergySq4 g4 j` is differentiable at `t` with derivative bounded by
`E_j'(t) ≤ 4 Λ (8 j + 18) H(t) E_j(t) + 4 Λ C_j w_j(t) ∑_{i < j} sliceQuadCurvL24 g4 i (j - 1 - i) t`. -/
theorem hasDerivAt_sliceCurvEnergySq4_and_le (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {M : Type*} [TopologicalSpace M] (dev : VacuumDevelopment4 M)
        {R Λ : ℝ} (_hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
        (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
        {t : ℝ} (_ht : t ∈ Ico (-R) (0 : ℝ)),
        let g4 := dev.pullbackMetric Φ
        ∃ E' : ℝ,
          HasDerivAt (sliceCurvEnergySq4 g4 j) E' t ∧
          E' ≤ 4 * Λ * (8 * (j : ℝ) + 18) * windowDeformationMax4 dev Φ t *
                sliceCurvEnergySq4 g4 j t +
               4 * Λ * C_j * sliceCurvEnergy4 g4 j t *
                ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) t := by
  obtain ⟨C_j, hCj_nn, hdiv_bound⟩ := abs_coordDiv_densitized_rankedCurvCurrent4_le j
  refine ⟨C_j, hCj_nn, ?_⟩
  intro M _ dev R Λ hΛ Φ W t ht g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  obtain ⟨_, hJ_dens_cd⟩ := contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W j
  let J_dens : Fin 4 → SpacetimePt4 → ℝ := fun lam p =>
    Real.sqrt (- (g4 p).det) * rankedCurvCurrent4 g4 (admObserverVec4 g4) j p lam
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := by
    intro x hx
    apply hcone_sub
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hd_flux := movingClosedBall_spacetimeDiv4_eq hU_adm ht.2 hslice_adm
    (fun lam => (hJ_dens_cd lam).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
  -- Near `t`, `sliceCurvEnergySq4 g4 j s = 4 * ∫_{‖x‖ ≤ -s} J_dens 0 (s, x) dx`.
  have hev_E : (fun s : ℝ => 4 * ∫ x in Metric.closedBall (0 : Vec3) (-s),
      J_dens 0 (mkSpacetimePt4 s x)) =ᶠ[nhds t] sliceCurvEnergySq4 g4 j := by
    let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
    have hg_cont : Continuous g_map := by
      have heq : g_map = fun p : ℝ × Vec3 =>
          p.1 • basisE4 0 + ∑ k : Fin 3, (-p.1 * p.2 k) • basisE4 (spatialIdx4 k) := by
        ext p μ; dsimp [g_map]; rw [mkSpacetimePt4_eq_basis_sum]; simp
      rw [heq]
      exact (continuous_fst.smul continuous_const).add
        (continuous_finsetSum _ fun k _ =>
          ((continuous_fst.neg.mul
            (((EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
            continuous_const))
    have hK_sub : ({t} : Set ℝ) ×ˢ Metric.closedBall (0 : Vec3) 1 ⊆ g_map ⁻¹' windowAdmOpen4 W := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      dsimp at hs hy
      rw [mem_singleton_iff.mp hs]
      refine hslice_adm ((-t) • y) ?_
      simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]; nlinarith
    obtain ⟨δ_raw, hδ_raw_pos, hth⟩ :=
      (isCompact_singleton.prod (isCompact_closedBall (0 : Vec3) 1)).exists_thickening_subset_open
        (hU_adm.preimage hg_cont) hK_sub
    let δ_t : ℝ := min (δ_raw / 2) ((-t) / 2)
    have hδ_t_pos : 0 < δ_t := lt_min (half_pos hδ_raw_pos) (half_pos hτ_pos)
    filter_upwards [Ioo_mem_nhds (by linarith : t - δ_t < t) (by linarith : t < t + δ_t)] with s hs
    have hs_pos : 0 < -s := by
      have h1 : δ_t ≤ (-t) / 2 := min_le_right _ _
      linarith [hs.2]
    unfold sliceCurvEnergySq4
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    have hy_mem : (-s)⁻¹ • x ∈ Metric.closedBall (0 : Vec3) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
      exact (div_le_one hs_pos).mpr hx
    have hp_adm : mkSpacetimePt4 s x ∈ windowAdmOpen4 W := by
      have h1 : mkSpacetimePt4 s x = g_map (s, (-s)⁻¹ • x) := by
        dsimp [g_map]; rw [smul_inv_smul₀ hs_pos.ne']
      rw [h1]
      apply hth
      rw [Metric.mem_thickening_iff]
      refine ⟨(t, (-s)⁻¹ • x), ⟨mem_singleton t, hy_mem⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left_iff.mpr dist_nonneg, Real.dist_eq]
      have ha : |s - t| < δ_t := by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
      exact lt_trans ha (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_raw_pos))
    dsimp [J_dens]
    rw [sqrt_neg_det_mul_rankedCurvCurrent4_zero_eq dev W j hp_adm]
    ring
  have hd_E := (hd_flux.const_mul (4 : ℝ)).congr_of_eventuallyEq hev_E.symm
  refine ⟨_, hd_E, ?_⟩
  -- Drop nonnegative lateral boundary term and bound the interior divergence integral.
  have hlat_nn : 0 ≤ (-t) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
      (J_dens 0 (mkSpacetimePt4 t ((-t) • (om : Vec3))) +
        ∑ i : Fin 3, (om : Vec3) i * J_dens (spatialIdx4 i) (mkSpacetimePt4 t ((-t) • (om : Vec3))))
      ∂sphereMeasure3 := by
    refine mul_nonneg (sq_nonneg _) (integral_nonneg fun om => ?_)
    dsimp [J_dens]
    have h1 : Real.sqrt (- (g4 (mkSpacetimePt4 t ((-t) • (om : Vec3)))).det) *
        rankedCurvCurrent4 g4 (admObserverVec4 g4) j (mkSpacetimePt4 t ((-t) • (om : Vec3))) 0 +
        ∑ i : Fin 3, (om : Vec3) i *
          (Real.sqrt (- (g4 (mkSpacetimePt4 t ((-t) • (om : Vec3)))).det) *
            rankedCurvCurrent4 g4 (admObserverVec4 g4) j
              (mkSpacetimePt4 t ((-t) • (om : Vec3))) (spatialIdx4 i)) =
        Real.sqrt (- (g4 (mkSpacetimePt4 t ((-t) • (om : Vec3)))).det) *
          (rankedCurvCurrent4 g4 (admObserverVec4 g4) j (mkSpacetimePt4 t ((-t) • (om : Vec3))) 0 +
            ∑ i : Fin 3, (om : Vec3) i *
              rankedCurvCurrent4 g4 (admObserverVec4 g4) j
                (mkSpacetimePt4 t ((-t) • (om : Vec3))) (spatialIdx4 i)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [h1]
    exact rankedCurvCurrent4_lateral_outflow_nonneg dev W j ht om
  -- Pointwise bound on `∑_λ ∂_λ J_dens(λ)(t, x)` on `closedBall 0 (-t)`.
  have hH_bdd : BddAbove
      ((fun y : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 t y)) ''
        Metric.closedBall 0 (-t)) := by
    have hadm_cont := (contDiffOn_adm_fields4 W.chart.open_target
      (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target)
      (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
    have hslice_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
        mkSpacetimePt4 t x ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
      fun x hx => ⟨(hslice_adm x hx).1, (hslice_adm x hx).2.det_pos⟩
    exact ((isCompact_closedBall (0 : Vec3) (-t)).image_of_continuousOn
      (hadm_cont.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_det)).bddAbove
  have hH_nn : 0 ≤ windowDeformationMax4 dev Φ t := by
    have h0_mem : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (-t) :=
      Metric.mem_closedBall_self hτ_pos.le
    exact le_trans (Real.sqrt_nonneg _)
      (le_csSup hH_bdd ⟨0, h0_mem, rfl⟩)
  have hpw_div : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      ∑ lam : Fin 4, pderivE4 lam (J_dens lam) (mkSpacetimePt4 t x) ≤
        Λ * (8 * (j : ℝ) + 18) * windowDeformationMax4 dev Φ t *
          (curvNormSq4 g4 j (mkSpacetimePt4 t x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) +
        Λ * C_j *
          ∑ i ∈ Finset.range j,
            curvNorm4 g4 j (mkSpacetimePt4 t x) *
              (curvNorm4 g4 i (mkSpacetimePt4 t x) *
                curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x) := by
    intro x hx
    let p := mkSpacetimePt4 t x
    have hp_adm : p ∈ windowAdmOpen4 W := hslice_adm x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    have hp_cone : p ∈ shrinkingCone4 R :=
      ⟨by simpa [p] using ht.1, by simpa [p] using ht.2,
       by simpa [p, spatialPart4_mkSpacetimePt4] using hx_le⟩
    obtain ⟨hn_pos, hunit, hsqrt_det⟩ := hpt_adm p hp_adm
    have hT_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => admObserverVec4 g4 q μ) p :=
      fun μ => (((hT_cd μ).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
        (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
    have hb := hdiv_bound hU_adm (fun a b => (hg4_cd a b).of_le (by simp))
      hvac hp_adm hunit hT_diff
    rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hb
    have hdef_le : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ t :=
      le_csSup hH_bdd ⟨x, hx, rfl⟩
    have hn_le : admLapse4 g4 p ≤ Λ := (W.lapse_bounds p hp_cone).2.2
    have hsq_nn : 0 ≤ curvNormSq4 g4 j p :=
      genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _
    have hdens_nn : 0 ≤ sliceSpatialDensity4 g4 p := Real.sqrt_nonneg _
    have hsqrt_le : Real.sqrt (- (g4 p).det) ≤ Λ * sliceSpatialDensity4 g4 p := by
      rw [hsqrt_det]
      exact mul_le_mul_of_nonneg_right hn_le hdens_nn
    have hinner_nn : 0 ≤ ((8 * (j : ℝ) + 18) * observerDeformationNorm4 g4 p) *
          curvNormSq4 g4 j p +
        C_j * curvNorm4 g4 j p *
          ∑ i ∈ Finset.range j, curvNorm4 g4 i p * curvNorm4 g4 (j - 1 - i) p := by
      refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hsq_nn) ?_
      refine mul_nonneg (mul_nonneg hCj_nn (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc ∑ lam : Fin 4, pderivE4 lam (J_dens lam) p
        ≤ |∑ lam : Fin 4, pderivE4 lam (J_dens lam) p| := le_abs_self _
      _ ≤ Real.sqrt (- (g4 p).det) *
            (((8 * (j : ℝ) + 18) * observerDeformationNorm4 g4 p) * curvNormSq4 g4 j p +
             C_j * curvNorm4 g4 j p *
              ∑ i ∈ Finset.range j, curvNorm4 g4 i p * curvNorm4 g4 (j - 1 - i) p) := hb
      _ ≤ (Λ * sliceSpatialDensity4 g4 p) *
            (((8 * (j : ℝ) + 18) * windowDeformationMax4 dev Φ t) * curvNormSq4 g4 j p +
             C_j * curvNorm4 g4 j p *
              ∑ i ∈ Finset.range j, curvNorm4 g4 i p * curvNorm4 g4 (j - 1 - i) p) := by
          refine mul_le_mul hsqrt_le ?_ hinner_nn (mul_nonneg hΛ_pos.le hdens_nn)
          have h1 : ((8 * (j : ℝ) + 18) * observerDeformationNorm4 g4 p) * curvNormSq4 g4 j p ≤
              ((8 * (j : ℝ) + 18) * windowDeformationMax4 dev Φ t) * curvNormSq4 g4 j p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdef_le (by positivity)) hsq_nn
          linarith
      _ = _ := by
          have hsum_eq :
              (Λ * sliceSpatialDensity4 g4 p) *
                (C_j * curvNorm4 g4 j p *
                  ∑ i ∈ Finset.range j, curvNorm4 g4 i p * curvNorm4 g4 (j - 1 - i) p) =
              Λ * C_j *
                ∑ i ∈ Finset.range j,
                  curvNorm4 g4 j p * (curvNorm4 g4 i p * curvNorm4 g4 (j - 1 - i) p) *
                    sliceSpatialDensity4 g4 p := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [mul_add, hsum_eq]
          ring
  -- Integrate `hpw_div` on `closedBall 0 (-t)` and apply `closedBall_weighted_cauchy_schwarz3`.
  have hnorm_cont : ∀ m : ℕ,
      ContinuousOn (fun x : Vec3 => curvNorm4 g4 m (mkSpacetimePt4 t x))
        (Metric.closedBall (0 : Vec3) (-t)) := fun m =>
    ((contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W m).1.continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm).sqrt
  have hnormSq_cont : ∀ m : ℕ,
      ContinuousOn (fun x : Vec3 => curvNormSq4 g4 m (mkSpacetimePt4 t x))
        (Metric.closedBall (0 : Vec3) (-t)) := fun m =>
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W m).1.continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hdens_cont : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hint_lhs : IntegrableOn
      (fun x => ∑ lam : Fin 4, pderivE4 lam (J_dens lam) (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_finsetSum _ fun lam _ =>
      (contDiffOn_pderivE4 hU_adm (n := 0)
        ((hJ_dens_cd lam).of_le (WithTop.coe_le_coe.mpr le_top)) lam).continuousOn.comp
        (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hint_rhs1 : IntegrableOn
      (fun x => Λ * (8 * (j : ℝ) + 18) * windowDeformationMax4 dev Φ t *
        (curvNormSq4 g4 j (mkSpacetimePt4 t x) * sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_const.mul ((hnormSq_cont j).mul hdens_cont)).integrableOn_compact
      (isCompact_closedBall (0 : Vec3) (-t))
  have hint_rhs2_term : ∀ i ∈ Finset.range j, IntegrableOn
      (fun x => curvNorm4 g4 j (mkSpacetimePt4 t x) *
        (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
        sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume := fun i _ =>
    (((hnorm_cont j).mul ((hnorm_cont i).mul (hnorm_cont (j - 1 - i)))).mul
      hdens_cont).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
  have hint_rhs2 : IntegrableOn
      (fun x => Λ * C_j * ∑ i ∈ Finset.range j,
        curvNorm4 g4 j (mkSpacetimePt4 t x) *
          (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) volume :=
    (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (((hnorm_cont j).mul ((hnorm_cont i).mul (hnorm_cont (j - 1 - i)))).mul
        hdens_cont))).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
  have hint_mono := setIntegral_mono_on hint_lhs (hint_rhs1.add hint_rhs2)
    measurableSet_closedBall hpw_div
  have hadd_rhs := integral_add hint_rhs1 hint_rhs2
  dsimp only [Pi.add_apply] at hint_mono hadd_rhs
  rw [hadd_rhs, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_finsetSum (Finset.range j) hint_rhs2_term] at hint_mono
  have hcs_each : ∀ i ∈ Finset.range j,
      (∫ x in Metric.closedBall (0 : Vec3) (-t),
        curvNorm4 g4 j (mkSpacetimePt4 t x) *
          (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) ≤
      sliceCurvEnergy4 g4 j t * sliceQuadCurvL24 g4 i (j - 1 - i) t := by
    intro i _
    have hcs := closedBall_weighted_cauchy_schwarz3 (ρ := -t)
      (f := fun x => curvNorm4 g4 j (mkSpacetimePt4 t x))
      (g := fun x => curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x))
      (w := fun x => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (hnorm_cont j) ((hnorm_cont i).mul (hnorm_cont (j - 1 - i))) hdens_cont
      (fun _ _ => Real.sqrt_nonneg _)
    have heq1 :
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          (curvNorm4 g4 j (mkSpacetimePt4 t x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
        sliceCurvEnergySq4 g4 j t := by
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      have hp_adm := hslice_adm x hx
      rw [curvNorm4_sq g4 j _
        (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1 _)]
    have heq2 :
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          (curvNormSq4 g4 i (mkSpacetimePt4 t x) * curvNormSq4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      have hp_adm := hslice_adm x hx
      have hunit := (hpt_adm _ hp_adm).2.1
      rw [mul_pow,
          curvNorm4_sq g4 i _ (genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _),
          curvNorm4_sq g4 (j - 1 - i) _ (genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _)]
    rw [heq1, heq2] at hcs
    exact hcs
  have hsum_cs :
      (∑ i ∈ Finset.range j,
        ∫ x in Metric.closedBall (0 : Vec3) (-t),
          curvNorm4 g4 j (mkSpacetimePt4 t x) *
            (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) ≤
      sliceCurvEnergy4 g4 j t *
        ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcs_each
  have hmul_cs :
      Λ * C_j * (∑ i ∈ Finset.range j,
        ∫ x in Metric.closedBall (0 : Vec3) (-t),
          curvNorm4 g4 j (mkSpacetimePt4 t x) *
            (curvNorm4 g4 i (mkSpacetimePt4 t x) * curvNorm4 g4 (j - 1 - i) (mkSpacetimePt4 t x)) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) ≤
      Λ * C_j * sliceCurvEnergy4 g4 j t *
        ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) t := by
    calc Λ * C_j * _
        ≤ Λ * C_j * (sliceCurvEnergy4 g4 j t *
            ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) t) :=
          mul_le_mul_of_nonneg_left hsum_cs (mul_nonneg hΛ_pos.le hCj_nn)
      _ = _ := by ring
  change 4 * (_ - _) ≤ _
  dsimp [sliceCurvEnergySq4] at hint_mono ⊢
  linarith [hlat_nn, hint_mono, hmul_cs]

/-- **All-Rank Integrated Commuted Curvature Energy Grönwall Inequality (1)**:
For every differentiation order `j : ℕ`, there exists a universal rank-only constant `C_j ≥ 0`
such that for any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`) and any
`-R ≤ t₁ ≤ t₂ < 0`,
`w_j(t₂) ≤ exp (2 Λ (8 j + 18) ∫_{t₁}^{t₂} H(s) ds) *
   (w_j(t₁) + 2 Λ C_j ∫_{t₁}^{t₂} (∑_{i < j} sliceQuadCurvL24 g4 i (j - 1 - i) s) ds)`. -/
theorem sliceCurvEnergy4_gronwall_le (j : ℕ) :
    ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ {M : Type*} [TopologicalSpace M] (dev : VacuumDevelopment4 M)
        {R Λ : ℝ} (_hR : 0 < R) (_hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
        (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
        {t₁ t₂ : ℝ} (_ht₁ : -R ≤ t₁) (_ht₁₂ : t₁ ≤ t₂) (_ht₂ : t₂ < 0),
        let g4 := dev.pullbackMetric Φ
        sliceCurvEnergy4 g4 j t₂ ≤
          Real.exp ((2 * Λ * (8 * (j : ℝ) + 18)) * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) *
            (sliceCurvEnergy4 g4 j t₁ +
              (2 * Λ * C_j) * ∫ s in t₁..t₂,
                ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s) := by
  obtain ⟨C_j, hCj_nn, hderiv_sq⟩ := hasDerivAt_sliceCurvEnergySq4_and_le j
  refine ⟨C_j, hCj_nn, ?_⟩
  intro M _ dev R Λ hR hΛ Φ W t₁ t₂ ht₁ ht₁₂ ht₂ g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hr_pos : 0 < -t₂ := neg_pos.mpr ht₂
  have hr_le : -t₂ ≤ R := by linarith
  obtain ⟨hH_cont_full, hH_nn_full, _⟩ :=
    continuousOn_windowDeformationMax4 dev W hr_pos hr_le
  have hI_sub : Icc t₁ t₂ ⊆ Icc (-R) (-(-t₂)) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) (Icc t₁ t₂) :=
    hH_cont_full.mono hI_sub
  let K₁ : ℝ := 2 * Λ * (8 * (j : ℝ) + 18)
  let K₂ : ℝ := 2 * Λ * C_j
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := mul_nonneg (by positivity) hCj_nn
  let Q : ℝ → ℝ := fun s => ∑ i ∈ Finset.range j, sliceQuadCurvL24 g4 i (j - 1 - i) s
  have hQ_cont : ContinuousOn Q (Icc t₁ t₂) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_sliceQuadCurvL24 dev W i (j - 1 - i) hr_pos hr_le).mono hI_sub
  have hQ_nn : ∀ s ∈ Icc t₁ t₂, 0 ≤ Q s :=
    fun s _ => Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  -- Clamp `[t₁, t₂]` so `H_ext, Q_ext : ℝ → ℝ` are globally continuous and `intervalIntegral.integral_hasDerivAt_right` applies everywhere.
  let clampI : ℝ → ℝ := fun s => max t₁ (min s t₂)
  have hclamp_cont : Continuous clampI := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ s : ℝ, clampI s ∈ Icc t₁ t₂ := fun s =>
    ⟨le_max_left _ _, max_le ht₁₂ (min_le_right _ _)⟩
  have hclamp_id : ∀ s ∈ Icc t₁ t₂, clampI s = s := fun s hs => by
    dsimp [clampI]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let H_ext : ℝ → ℝ := fun s => windowDeformationMax4 dev Φ (clampI s)
  let Q_ext : ℝ → ℝ := fun s => Q (clampI s)
  have hH_ext_cont : Continuous H_ext := hH_cont.comp_continuous hclamp_cont hclamp_mem
  have hQ_ext_cont : Continuous Q_ext := hQ_cont.comp_continuous hclamp_cont hclamp_mem
  have hint_H_eq : (∫ s in t₁..t₂, H_ext s) = ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht₁₂] at hs
    dsimp [H_ext]; rw [hclamp_id s hs]
  have hint_Q_eq : (∫ s in t₁..t₂, Q_ext s) = ∫ s in t₁..t₂, Q s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht₁₂] at hs
    dsimp [Q_ext]; rw [hclamp_id s hs]
  -- Prove the regularized bound for `w_δ(t) = √(E_j(t) + δ)` (`δ > 0`) and pass to `δ ↓ 0`.
  have hreg : ∀ δ : ℝ, 0 < δ →
      Real.sqrt (sliceCurvEnergySq4 g4 j t₂ + δ) ≤
        Real.exp (K₁ * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) *
          (Real.sqrt (sliceCurvEnergySq4 g4 j t₁ + δ) +
            K₂ * ∫ s in t₁..t₂, Q s) := by
    intro δ hδ_pos
    let w_δ : ℝ → ℝ := fun s => Real.sqrt (sliceCurvEnergySq4 g4 j s + δ)
    let I_H : ℝ → ℝ := fun s => ∫ u in t₁..s, H_ext u
    let F : ℝ → ℝ := fun s => Real.exp (- K₁ * I_H s) * w_δ s
    have hE_diff_on : ∀ s ∈ Icc t₁ t₂,
        ∃ E' : ℝ, HasDerivAt (sliceCurvEnergySq4 g4 j) E' s ∧
          E' ≤ 2 * K₁ * windowDeformationMax4 dev Φ s * sliceCurvEnergySq4 g4 j s +
               2 * K₂ * sliceCurvEnergy4 g4 j s * Q s := by
      intro s hs
      obtain ⟨E', hd, hle⟩ := hderiv_sq dev hΛ W (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨E', hd, ?_⟩
      dsimp [K₁, K₂, Q]
      linarith
    choose E'_fn hE'_hd hE'_le using fun s : Icc t₁ t₂ => hE_diff_on s.1 s.2
    have hI_H_deriv : ∀ s : ℝ, HasDerivAt I_H (H_ext s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hH_ext_cont.intervalIntegrable t₁ s)
        (hH_ext_cont.stronglyMeasurableAtFilter volume (nhds s)) hH_ext_cont.continuousAt
    have hF_cont : ContinuousOn F (Icc t₁ t₂) := by
      have hI_cont : Continuous I_H := continuous_iff_continuousAt.mpr fun s => (hI_H_deriv s).continuousAt
      have hw_cont : ContinuousOn w_δ (Icc t₁ t₂) :=
        fun s hs => (((hE'_hd ⟨s, hs⟩).continuousAt.add continuousAt_const).sqrt).continuousWithinAt
      exact ((Real.continuous_exp.comp (continuous_const.mul hI_cont)).continuousOn).mul hw_cont
    let F'_fn : ℝ → ℝ := fun s =>
      if hs : s ∈ Icc t₁ t₂ then
        Real.exp (- K₁ * I_H s) *
          (E'_fn ⟨s, hs⟩ / (2 * w_δ s) - K₁ * H_ext s * w_δ s)
      else 0
    have hF_deriv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt F (F'_fn s) s := by
      intro s hs
      have hs_cc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
      have hw_hd : HasDerivAt w_δ (E'_fn ⟨s, hs_cc⟩ / (2 * w_δ s)) s := by
        have hE_nn : 0 ≤ sliceCurvEnergySq4 g4 j s :=
          sliceCurvEnergySq4_nonneg dev W j ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h1 := ((hE'_hd ⟨s, hs_cc⟩).add_const δ).sqrt (by linarith)
        simpa [w_δ, div_eq_inv_mul] using h1
      have hexp_hd : HasDerivAt (fun u => Real.exp (- K₁ * I_H u))
          (Real.exp (- K₁ * I_H s) * (- K₁ * H_ext s)) s :=
        ((hI_H_deriv s).const_mul (- K₁)).exp
      have hprod := hexp_hd.mul hw_hd
      dsimp only [F'_fn]
      rw [dite_eq_left_of_eq_true (eq_true hs_cc)]
      convert hprod using 1
      ring
    have hF'_le : ∀ s ∈ Icc t₁ t₂, F'_fn s ≤ K₂ * Q_ext s := by
      intro s hs
      dsimp only [F'_fn]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      have hH_eq_s : H_ext s = windowDeformationMax4 dev Φ s := by
        dsimp [H_ext]; rw [hclamp_id s hs]
      have hQ_eq_s : Q_ext s = Q s := by
        dsimp [Q_ext]; rw [hclamp_id s hs]
      rw [hH_eq_s, hQ_eq_s]
      have hE_nn : 0 ≤ sliceCurvEnergySq4 g4 j s :=
        sliceCurvEnergySq4_nonneg dev W j ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hw_pos : 0 < w_δ s := Real.sqrt_pos.mpr (by linarith)
      have hw_le : sliceCurvEnergy4 g4 j s ≤ w_δ s :=
        Real.sqrt_le_sqrt (by linarith)
      have hE_le_w2 : sliceCurvEnergySq4 g4 j s ≤ (w_δ s) ^ 2 := by
        dsimp [w_δ]; rw [Real.sq_sqrt (by linarith)]; linarith
      have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hs)
      have h1 : E'_fn ⟨s, hs⟩ ≤
          2 * K₁ * windowDeformationMax4 dev Φ s * (w_δ s) ^ 2 +
          2 * K₂ * w_δ s * Q s := by
        have ha : 2 * K₁ * windowDeformationMax4 dev Φ s * sliceCurvEnergySq4 g4 j s ≤
            2 * K₁ * windowDeformationMax4 dev Φ s * (w_δ s) ^ 2 :=
          mul_le_mul_of_nonneg_left hE_le_w2 (by positivity)
        have hb : 2 * K₂ * sliceCurvEnergy4 g4 j s * Q s ≤ 2 * K₂ * w_δ s * Q s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_le (by positivity)) (hQ_nn s hs)
        linarith [hE'_le ⟨s, hs⟩]
      have h2 : E'_fn ⟨s, hs⟩ / (2 * w_δ s) - K₁ * windowDeformationMax4 dev Φ s * w_δ s ≤
          K₂ * Q s := by
        have hdiv : E'_fn ⟨s, hs⟩ / (2 * w_δ s) ≤
            K₁ * windowDeformationMax4 dev Φ s * w_δ s + K₂ * Q s := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * w_δ s)]
          nlinarith
        linarith
      have hI_nn : 0 ≤ I_H s :=
        intervalIntegral.integral_nonneg hs.1 fun u _ =>
          hH_nn_full (clampI u) (hI_sub (hclamp_mem u))
      have hexp_le1 : Real.exp (- K₁ * I_H s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (- K₁ * I_H s) *
            (E'_fn ⟨s, hs⟩ / (2 * w_δ s) - K₁ * windowDeformationMax4 dev Φ s * w_δ s)
          ≤ Real.exp (- K₁ * I_H s) * (K₂ * Q s) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ 1 * (K₂ * Q s) :=
            mul_le_mul_of_nonneg_right hexp_le1 (mul_nonneg hK₂_nn (hQ_nn s hs))
        _ = K₂ * Q s := one_mul _
    let G : ℝ → ℝ := fun s => F s - K₂ * ∫ u in t₁..s, Q_ext u
    have hQ_deriv : ∀ s : ℝ, HasDerivAt (fun v => ∫ u in t₁..v, Q_ext u) (Q_ext s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hQ_ext_cont.intervalIntegrable t₁ s)
        (hQ_ext_cont.stronglyMeasurableAtFilter volume (nhds s)) hQ_ext_cont.continuousAt
    have hG_cont : ContinuousOn G (Icc t₁ t₂) :=
      hF_cont.sub (continuousOn_const.mul
        ((continuous_iff_continuousAt.mpr fun s => (hQ_deriv s).continuousAt).continuousOn))
    have hG_deriv_nonpos : ∀ s ∈ Ioo t₁ t₂,
        HasDerivAt G (F'_fn s - K₂ * Q_ext s) s ∧ F'_fn s - K₂ * Q_ext s ≤ 0 := by
      intro s hs
      refine ⟨(hF_deriv s hs).sub ((hQ_deriv s).const_mul K₂), ?_⟩
      linarith [hF'_le s ⟨hs.1.le, hs.2.le⟩]
    have hG_anti : AntitoneOn G (Icc t₁ t₂) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hG_cont
        (by rw [interior_Icc]; exact fun s hs => (hG_deriv_nonpos s hs).1.hasDerivWithinAt)
        (by rw [interior_Icc]; exact fun s hs => (hG_deriv_nonpos s hs).2)
    have hle_G : G t₂ ≤ G t₁ := hG_anti ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
    dsimp [G, F, I_H] at hle_G
    rw [intervalIntegral.integral_same, intervalIntegral.integral_same,
        mul_zero, mul_zero, Real.exp_zero, one_mul, sub_zero,
        hint_H_eq, hint_Q_eq] at hle_G
    have hexp_pos : 0 < Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) :=
      Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hle_G hexp_pos.le
    have hcancel : Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) *
        Real.exp (- K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) = 1 := by
      rw [← Real.exp_add]; simp
    have hrew : Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) *
        (Real.exp (- K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) * w_δ t₂ -
          K₂ * ∫ u in t₁..t₂, Q u) =
        w_δ t₂ - Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) *
          (K₂ * ∫ u in t₁..t₂, Q u) := by
      calc _ = (Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) *
                Real.exp (- K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u)) * w_δ t₂ -
               Real.exp (K₁ * ∫ u in t₁..t₂, windowDeformationMax4 dev Φ u) *
                (K₂ * ∫ u in t₁..t₂, Q u) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hrew] at hmul
    linarith
  -- Send `δ = (n + 1)⁻¹ ↓ 0` in `hreg`.
  have hδ_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs_t : Tendsto
      (fun n : ℕ => Real.sqrt (sliceCurvEnergySq4 g4 j t₂ + ((n : ℝ) + 1)⁻¹)) atTop
      (nhds (sliceCurvEnergy4 g4 j t₂)) := by
    unfold sliceCurvEnergy4
    simpa [add_zero] using ((tendsto_const_nhds.add hδ_seq).sqrt)
  have hrhs_t : Tendsto
      (fun n : ℕ => Real.exp (K₁ * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) *
        (Real.sqrt (sliceCurvEnergySq4 g4 j t₁ + ((n : ℝ) + 1)⁻¹) +
          K₂ * ∫ s in t₁..t₂, Q s)) atTop
      (nhds (Real.exp (K₁ * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) *
        (sliceCurvEnergy4 g4 j t₁ + K₂ * ∫ s in t₁..t₂, Q s))) := by
    unfold sliceCurvEnergy4
    refine tendsto_const_nhds.mul (((?_) : Tendsto _ _ _).add tendsto_const_nhds)
    simpa [add_zero] using ((tendsto_const_nhds.add hδ_seq).sqrt)
  exact le_of_tendsto_of_tendsto hlhs_t hrhs_t
    (Eventually.of_forall fun n => hreg (((n : ℝ) + 1)⁻¹) (by positivity))

/-- **Rank-0 (`j = 0`) Commuted Curvature Energy Bound**:
Since `Finset.range 0 = ∅`, `w_0(t₂) ≤ exp (36 Λ ∫_{t₁}^{t₂} H(s) ds) * w_0(t₁)` holds for all
`-R ≤ t₁ ≤ t₂ < 0` on any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`R > 0`, `Λ ≥ 2`). -/
theorem sliceCurvEnergy4_zero_gronwall_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t₁ t₂ : ℝ} (ht₁ : -R ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < 0) :
    let g4 := dev.pullbackMetric Φ
    sliceCurvEnergy4 g4 0 t₂ ≤
      Real.exp ((36 * Λ) * ∫ s in t₁..t₂, windowDeformationMax4 dev Φ s) *
        sliceCurvEnergy4 g4 0 t₁ := by
  obtain ⟨C₀, _, h0⟩ := sliceCurvEnergy4_gronwall_le 0
  have hb := h0 dev hR hΛ W ht₁ ht₁₂ ht₂
  simp only [Finset.range_zero, Finset.sum_empty, intervalIntegral.integral_zero,
    mul_zero, add_zero, Nat.cast_zero, zero_add] at hb
  have hcoef : 2 * Λ * 18 = 36 * Λ := by ring
  rwa [hcoef] at hb

/-! ### 4. 4D Vacuum `L³`/`L⁴` Moving-Cone Trace, Curl IBP, and Short-Slab Closure `(2)–(4)` -/

/-- Two-sided polynomial volume-density bounds `Λ⁻² ≤ √(det h(q)) ≤ Λ²` on `shrinkingCone4 R`
(`Λ ≥ 2`), obtained from `W.spatial_metric_bounds` and the spectral decomposition of `h(q)`. -/
lemma sliceSpatialDensity4_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {q : SpacetimePt4} (hq : q ∈ shrinkingCone4 R) :
    let g4 := dev.pullbackMetric Φ
    Λ⁻¹ ^ 2 ≤ sliceSpatialDensity4 g4 q ∧ sliceSpatialDensity4 g4 q ≤ Λ ^ 2 := by
  intro g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hinv_pos : 0 < Λ⁻¹ := inv_pos.mpr hΛ_pos
  have hinv_le1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ_ge1
  let H : Matrix (Fin 3) (Fin 3) ℝ := admSpatialBlock4 g4 q
  have hH : H.PosDef := W.spatial_posDef q hq
  let U_u := hH.1.eigenvectorUnitary
  let U : Matrix (Fin 3) (Fin 3) ℝ := (U_u : Matrix (Fin 3) (Fin 3) ℝ)
  let eig : Fin 3 → ℝ := hH.1.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.mem_unitaryGroup_iff'.mp U_u.2)
  have hspec : H = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1.spectral_theorem
  have hdet_eq : H.det = ∏ i : Fin 3, eig i := by
    have hd1 : (U * Matrix.diagonal eig * Uᵀ).det =
        (Uᵀ * U).det * (Matrix.diagonal eig).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      ring
    rw [hspec, hd1, hUtU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have heig_bounds : ∀ i : Fin 3, Λ⁻¹ ≤ eig i ∧ eig i ≤ Λ := by
    intro i
    let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun k => U k i)
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      rw [← normSq3_eq_norm_sq]
      have h1 : normSq3 v = (Uᵀ * U) i i := by
        simp [normSq3, v, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [h1, hUtU, Matrix.one_apply_eq]
    have hquad_v : dotProduct (fun k => v k) (H.mulVec (fun k => v k)) = eig i := by
      have hHU : H * U = U * Matrix.diagonal eig := by
        calc H * U = (U * Matrix.diagonal eig * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal eig * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal eig := by rw [hUtU, Matrix.mul_one]
      have hcol : ∀ k : Fin 3, (H.mulVec (fun m => v m)) k = eig i * U k i := by
        intro k
        have hk := congrFun (congrFun hHU k) i
        have hk' : ∑ j : Fin 3, H k j * U j i = U k i * eig i := by
          simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hk
        change ∑ j : Fin 3, H k j * U j i = eig i * U k i
        rw [hk', mul_comm]
      have hsum1 : (∑ k : Fin 3, U k i * U k i) = 1 := by
        have h1 := congrFun (congrFun hUtU i) i
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
      calc dotProduct (fun k => v k) (H.mulVec (fun k => v k))
          = ∑ k : Fin 3, U k i * (eig i * U k i) := by
              unfold dotProduct
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hcol k]; rfl
        _ = eig i * ∑ k : Fin 3, U k i * U k i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = eig i := by rw [hsum1, mul_one]
    have hmb := W.spatial_metric_bounds q hq v
    rw [hv_norm_sq, mul_one, mul_one, hquad_v] at hmb
    exact hmb
  have hdet_low : (Λ⁻¹ ^ 2) ^ 2 ≤ H.det := by
    have h1 : (Λ⁻¹ ^ 2) ^ 2 ≤ Λ⁻¹ ^ 3 := by
      have : (Λ⁻¹ ^ 2) ^ 2 = Λ⁻¹ ^ 3 * Λ⁻¹ := by ring
      rw [this]
      exact mul_le_of_le_one_right (pow_nonneg hinv_pos.le 3) hinv_le1
    have h2 : Λ⁻¹ ^ 3 ≤ ∏ i : Fin 3, eig i := by
      rw [Fin.prod_univ_three]
      have hb0 := (heig_bounds 0).1
      have hb1 := (heig_bounds 1).1
      have hb2 := (heig_bounds 2).1
      have h01 : Λ⁻¹ * Λ⁻¹ ≤ eig 0 * eig 1 :=
        mul_le_mul hb0 hb1 hinv_pos.le (le_trans hinv_pos.le hb0)
      have h012 : (Λ⁻¹ * Λ⁻¹) * Λ⁻¹ ≤ (eig 0 * eig 1) * eig 2 :=
        mul_le_mul h01 hb2 hinv_pos.le (mul_nonneg (le_trans hinv_pos.le hb0) (le_trans hinv_pos.le hb1))
      linarith [show Λ⁻¹ ^ 3 = (Λ⁻¹ * Λ⁻¹) * Λ⁻¹ by ring]
    rw [hdet_eq]
    exact le_trans h1 h2
  have hdet_high : H.det ≤ (Λ ^ 2) ^ 2 := by
    have h1 : ∏ i : Fin 3, eig i ≤ Λ ^ 3 := by
      rw [Fin.prod_univ_three]
      have hb0 := (heig_bounds 0).2
      have hb1 := (heig_bounds 1).2
      have hb2 := (heig_bounds 2).2
      have h0_nn : 0 ≤ eig 0 := le_trans hinv_pos.le (heig_bounds 0).1
      have h1_nn : 0 ≤ eig 1 := le_trans hinv_pos.le (heig_bounds 1).1
      have h2_nn : 0 ≤ eig 2 := le_trans hinv_pos.le (heig_bounds 2).1
      have h01 : eig 0 * eig 1 ≤ Λ * Λ :=
        mul_le_mul hb0 hb1 h1_nn hΛ_pos.le
      have h012 : (eig 0 * eig 1) * eig 2 ≤ (Λ * Λ) * Λ :=
        mul_le_mul h01 hb2 h2_nn (by positivity)
      linarith [show Λ ^ 3 = (Λ * Λ) * Λ by ring]
    have h2 : Λ ^ 3 ≤ (Λ ^ 2) ^ 2 := by
      have : (Λ ^ 2) ^ 2 = Λ ^ 3 * Λ := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) hΛ_ge1
    rw [hdet_eq]
    exact le_trans h1 h2
  unfold sliceSpatialDensity4
  change Λ⁻¹ ^ 2 ≤ Real.sqrt H.det ∧ Real.sqrt H.det ≤ Λ ^ 2
  constructor
  · rw [← Real.sqrt_sq (pow_nonneg hinv_pos.le 2)]
    exact Real.sqrt_le_sqrt hdet_low
  · rw [← Real.sqrt_sq (pow_nonneg hΛ_pos.le 2)]
    exact Real.sqrt_le_sqrt hdet_high

/-- Coordinate-to-`G_T` vector bounds on `shrinkingCone4 R` (`Λ ≥ 2`):
`Xᵀ G_T X = n² (X⁰)² + (X⃗ + X⁰ β⃗)ᵀ h (X⃗ + X⁰ β⃗)` controls `|X⁰|`, lateral fluxes
`|X⁰ + ∑_i om_i X^{i+1}|`, purely spatial unit vectors, and `|T|_{G_T} = 1`. -/
lemma adm_unitObserverMetric4_coord_bounds {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {q : SpacetimePt4} (hq : q ∈ shrinkingCone4 R) :
    let g4 := dev.pullbackMetric Φ
    let G_T := unitObserverMetric4 g4 q (admObserverVec4 g4 q)
    (∀ X : Fin 4 → ℝ, |X 0| ≤ Λ * Real.sqrt (dotProduct X (G_T.mulVec X))) ∧
    (∀ (X : Fin 4 → ℝ) (om : Metric.sphere (0 : Vec3) 1),
      |X 0 + ∑ i : Fin 3, (om : Vec3) i * X (spatialIdx4 i)| ≤
        3 * Λ ^ 2 * Real.sqrt (dotProduct X (G_T.mulVec X))) ∧
    (∀ X : Fin 4 → ℝ, X 0 = 0 → (∑ i : Fin 3, (X (spatialIdx4 i)) ^ 2) ≤ 1 →
      Real.sqrt (dotProduct X (G_T.mulVec X)) ≤ Λ) ∧
    Real.sqrt (dotProduct (admObserverVec4 g4 q) (G_T.mulVec (admObserverVec4 g4 q))) = 1 := by
  intro g4 G_T
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨_, hcone_sub, hvac, _, _, _, hpt⟩ := windowAdmOpen4_props dev W
  have hq_adm : q ∈ windowAdmOpen4 W := hcone_sub hq
  obtain ⟨hn_pos, hunit, _⟩ := hpt q hq_adm
  have hsym : (g4 q).IsSymm := hvac.lorentzian.symm q hq_adm
  have hh_pos : (admSpatialBlock4 g4 q).PosDef := W.spatial_posDef q hq
  obtain ⟨hlsq_nn, hn_low, hn_high⟩ := W.lapse_bounds q hq
  have hcovec := (admObserverCovec4_eq_and_unit g4 q hsym hh_pos hn_pos).1
  have hquad_GT : ∀ X : Fin 4 → ℝ,
      dotProduct X (G_T.mulVec X) =
        (admLapse4 g4 q) ^ 2 * (X 0) ^ 2 +
          dotProduct (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 q i)
            ((admSpatialBlock4 g4 q).mulVec
              (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 q i)) := by
    intro X
    have hrec := adm_quadForm_eq4 g4 q hsym hh_pos hlsq_nn X
    have hc0 : admObserverCovec4 g4 q 0 = - admLapse4 g4 q := (hcovec 0).trans rfl
    have hc1 : admObserverCovec4 g4 q 1 = 0 := (hcovec 1).trans rfl
    have hc2 : admObserverCovec4 g4 q 2 = 0 := (hcovec 2).trans rfl
    have hc3 : admObserverCovec4 g4 q 3 = 0 := (hcovec 3).trans rfl
    have hexp : dotProduct X (G_T.mulVec X) =
        dotProduct X ((g4 q).mulVec X) + 2 * (admObserverCovec4 g4 q 0 * X 0) ^ 2 := by
      dsimp only [G_T]
      unfold unitObserverMetric4 unitObserverCovec4
      change dotProduct X ((Matrix.of fun α β =>
        g4 q α β + 2 * admObserverCovec4 g4 q α * admObserverCovec4 g4 q β).mulVec X) = _
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
        hc1, hc2, hc3]
      ring
    rw [hexp, hrec, hc0]
    ring
  have hX0_bound : ∀ X : Fin 4 → ℝ, |X 0| ≤ Λ * Real.sqrt (dotProduct X (G_T.mulVec X)) := by
    intro X
    let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 q i)
    have hw_nn : 0 ≤ dotProduct (fun i => w i) ((admSpatialBlock4 g4 q).mulVec (fun i => w i)) :=
      le_trans (by positivity : (0 : ℝ) ≤ Λ⁻¹ * ‖w‖ ^ 2) (W.spatial_metric_bounds q hq w).1
    have h1 : (Λ⁻¹ * |X 0|) ^ 2 ≤ dotProduct X (G_T.mulVec X) := by
      rw [hquad_GT X]
      have hn2 : Λ⁻¹ ^ 2 ≤ (admLapse4 g4 q) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hΛ_pos.le) hn_low 2
      have hsq : (Λ⁻¹ * |X 0|) ^ 2 ≤ (admLapse4 g4 q) ^ 2 * (X 0) ^ 2 := by
        rw [mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
      exact le_trans hsq (le_add_of_nonneg_right hw_nn)
    have h2 : Λ⁻¹ * |X 0| ≤ Real.sqrt (dotProduct X (G_T.mulVec X)) := by
      rw [← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (abs_nonneg _))]
      exact Real.sqrt_le_sqrt h1
    have h3 := mul_le_mul_of_nonneg_left h2 hΛ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul] at h3
  refine ⟨hX0_bound, ?_, ?_, ?_⟩
  · intro X om
    let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun i => X (spatialIdx4 i) + X 0 * admShiftVec4 g4 q i)
    let x_vec : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => X (spatialIdx4 i))
    have hw_sq : Λ⁻¹ * ‖w‖ ^ 2 ≤ dotProduct X (G_T.mulVec X) := by
      rw [hquad_GT X]
      exact le_trans (W.spatial_metric_bounds q hq w).1
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hw_norm : ‖w‖ ≤ Λ * Real.sqrt (dotProduct X (G_T.mulVec X)) := by
      have h1 : ‖w‖ ^ 2 ≤ Λ * dotProduct X (G_T.mulVec X) := by
        have hm := mul_le_mul_of_nonneg_left hw_sq hΛ_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul] at hm
      have h2 : ‖w‖ ^ 2 ≤ (Λ * Real.sqrt (dotProduct X (G_T.mulVec X))) ^ 2 := by
        have hgt_nn : 0 ≤ dotProduct X (G_T.mulVec X) :=
          le_trans (by positivity) hw_sq
        rw [mul_pow, Real.sq_sqrt hgt_nn]
        exact le_trans h1 (mul_le_mul_of_nonneg_right
          (by nlinarith : Λ ≤ Λ ^ 2) hgt_nn)
      have hr_nn : 0 ≤ Λ * Real.sqrt (dotProduct X (G_T.mulVec X)) :=
        mul_nonneg hΛ_pos.le (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq hr_nn]
      exact Real.sqrt_le_sqrt h2
    have hx_eq : x_vec = w - (X 0) • admShiftVec4 g4 q := by
      ext i; simp [x_vec, w]
    have hx_norm : ‖x_vec‖ ≤ 2 * Λ ^ 2 * Real.sqrt (dotProduct X (G_T.mulVec X)) := by
      rw [hx_eq]
      have hβ : ‖admShiftVec4 g4 q‖ ≤ Λ := W.shift_norm_le q hq
      have htri : ‖w - (X 0) • admShiftVec4 g4 q‖ ≤ ‖w‖ + |X 0| * ‖admShiftVec4 g4 q‖ := by
        simpa [norm_smul] using norm_sub_le w ((X 0) • admShiftVec4 g4 q)
      have hmul_β : |X 0| * ‖admShiftVec4 g4 q‖ ≤
          (Λ * Real.sqrt (dotProduct X (G_T.mulVec X))) * Λ :=
        mul_le_mul (hX0_bound X) hβ (norm_nonneg _)
          (mul_nonneg hΛ_pos.le (Real.sqrt_nonneg _))
      have hΛ_le_sq : Λ ≤ Λ ^ 2 := by nlinarith
      have hrt_nn : 0 ≤ Real.sqrt (dotProduct X (G_T.mulVec X)) := Real.sqrt_nonneg _
      nlinarith
    have hom_dot : |∑ i : Fin 3, (om : Vec3) i * X (spatialIdx4 i)| ≤ ‖x_vec‖ := by
      have hinner : (∑ i : Fin 3, (om : Vec3) i * X (spatialIdx4 i)) =
          @inner ℝ Vec3 _ (om : Vec3) x_vec := by
        simp [PiLp.inner_apply, x_vec, mul_comm]
      rw [hinner]
      have hcs := abs_real_inner_le_norm (om : Vec3) x_vec
      have hom1 : ‖(om : Vec3)‖ = 1 := by simp
      rwa [hom1, one_mul] at hcs
    have habs_add := abs_add_le (X 0) (∑ i : Fin 3, (om : Vec3) i * X (spatialIdx4 i))
    have hX0 := hX0_bound X
    have hrt_nn : 0 ≤ Real.sqrt (dotProduct X (G_T.mulVec X)) := Real.sqrt_nonneg _
    have hΛ_le_sq : Λ ≤ Λ ^ 2 := by nlinarith
    nlinarith
  · intro X hX0 hsum_le
    let v : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => X (spatialIdx4 i))
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simpa [v] using hsum_le
    have hq_le : dotProduct X (G_T.mulVec X) ≤ Λ ^ 2 := by
      rw [hquad_GT X, hX0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul, add_zero, zero_add]
      calc dotProduct (fun i => v i) ((admSpatialBlock4 g4 q).mulVec (fun i => v i))
          ≤ Λ * ‖v‖ ^ 2 := (W.spatial_metric_bounds q hq v).2
        _ ≤ Λ * 1 := mul_le_mul_of_nonneg_left hv_sq hΛ_pos.le
        _ ≤ Λ ^ 2 := by nlinarith
    rw [← Real.sqrt_sq hΛ_pos.le]
    exact Real.sqrt_le_sqrt hq_le
  · have hT_quad : dotProduct (admObserverVec4 g4 q) (G_T.mulVec (admObserverVec4 g4 q)) = 1 := by
      have hexp : dotProduct (admObserverVec4 g4 q) (G_T.mulVec (admObserverVec4 g4 q)) =
          dotProduct (admObserverVec4 g4 q) ((g4 q).mulVec (admObserverVec4 g4 q)) +
            2 * (dotProduct (admObserverVec4 g4 q) ((g4 q).mulVec (admObserverVec4 g4 q))) ^ 2 := by
        dsimp only [G_T]
        unfold unitObserverMetric4 unitObserverCovec4
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
        ring
      rw [hexp, hunit]; norm_num
    rw [hT_quad, Real.sqrt_one]

/-- Pointwise trace bound `|∑_λ (∇_λ u)^λ| ≤ 2 |∇u|_{G_u}` for any unit timelike observer `u`. -/
lemma abs_covDiv_unitObserver_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ}
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    |∑ lam : Fin 4, covDerivVec4 g4 u p lam lam| ≤
      2 * unitObserverDeformationNorm4 g4 u p := by
  obtain ⟨E, hE_unit, _, hEEt, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  let Einv : Fin 4 → Fin 4 → ℝ := fun a α => E⁻¹ a α
  have hEEinv_pt : ∀ α β : Fin 4,
      (∑ a : Fin 4, Em α a * Einv a β) = if α = β then 1 else 0 := by
    intro α β
    simpa [Em, Einv, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hEEinv α) β
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hGu_Einv : unitObserverMetric4 g4 p (u p) = (E⁻¹)ᵀ * E⁻¹ := by
    have hEt_inv : (E⁻¹)ᵀ * Eᵀ = 1 := by
      rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
    calc unitObserverMetric4 g4 p (u p)
        = 1 * unitObserverMetric4 g4 p (u p) * 1 := by simp
      _ = ((E⁻¹)ᵀ * Eᵀ) * unitObserverMetric4 g4 p (u p) * (E * E⁻¹) := by rw [hEt_inv, hEEinv]
      _ = (E⁻¹)ᵀ * (Eᵀ * unitObserverMetric4 g4 p (u p) * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (E⁻¹)ᵀ * 1 * E⁻¹ := by rw [hEtGE]
      _ = (E⁻¹)ᵀ * E⁻¹ := by rw [Matrix.mul_one]
  have hGu_pt : ∀ ρ ρ' : Fin 4,
      unitObserverMetric4 g4 p (u p) ρ ρ' = ∑ d : Fin 4, Einv d ρ * Einv d ρ' := by
    intro ρ ρ'
    simpa [Einv, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hGu_Einv ρ) ρ'
  let Wt : Fin 4 → Fin 4 → ℝ := fun a d =>
    ∑ lam : Fin 4, ∑ ρ : Fin 4, Em lam a * Einv d ρ * covDerivVec4 g4 u p lam ρ
  have htr_eq : (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam) = ∑ a : Fin 4, Wt a a := by
    dsimp [Wt]
    calc (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam)
        = ∑ lam : Fin 4, ∑ ρ : Fin 4,
            (if lam = ρ then 1 else 0) * covDerivVec4 g4 u p lam ρ := by
          refine Finset.sum_congr rfl fun lam _ => ?_
          simp
      _ = ∑ lam : Fin 4, ∑ ρ : Fin 4,
            (∑ a : Fin 4, Em lam a * Einv a ρ) * covDerivVec4 g4 u p lam ρ := by
          simp_rw [hEEinv_pt]
      _ = ∑ a : Fin 4, ∑ lam : Fin 4, ∑ ρ : Fin 4,
            Em lam a * Einv a ρ * covDerivVec4 g4 u p lam ρ := by
          simp only [Fin.sum_univ_four]; ring
  have hnorm_eq : (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) =
      ∑ lam : Fin 4, ∑ lam' : Fin 4, ∑ ρ : Fin 4, ∑ ρ' : Fin 4,
        unitObserverInv4 g4 p (u p) lam lam' *
          unitObserverMetric4 g4 p (u p) ρ ρ' *
          covDerivVec4 g4 u p lam ρ * covDerivVec4 g4 u p lam' ρ' := by
    dsimp [Wt]
    simp_rw [hH, hGu_pt]
    simp only [Fin.sum_univ_four]; ring
  have hsq_le : (∑ a : Fin 4, Wt a a) ^ 2 ≤
      4 * (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2) := by
    have hdiag : (∑ a : Fin 4, Wt a a) ^ 2 ≤ 4 * ∑ a : Fin 4, (Wt a a) ^ 2 := by
      simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (Wt 0 0 - Wt 1 1), sq_nonneg (Wt 0 0 - Wt 2 2),
        sq_nonneg (Wt 0 0 - Wt 3 3), sq_nonneg (Wt 1 1 - Wt 2 2),
        sq_nonneg (Wt 1 1 - Wt 3 3), sq_nonneg (Wt 2 2 - Wt 3 3)]
    have hle_all : (∑ a : Fin 4, (Wt a a) ^ 2) ≤ ∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      exact Finset.single_le_sum (fun d _ => sq_nonneg (Wt a d)) (Finset.mem_univ a)
    linarith
  rw [htr_eq]
  unfold unitObserverDeformationNorm4
  have hsum_nn : 0 ≤ ∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun d _ => sq_nonneg _
  rw [← hnorm_eq]
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
  have h4 : (2 * Real.sqrt (∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2)) ^ 2 =
      4 * ∑ a : Fin 4, ∑ d : Fin 4, (Wt a d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsum_nn]; ring
  rw [← Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _)), h4]
  exact Real.sqrt_le_sqrt hsq_le

lemma curvNorm4_eq_sqrt (g4 : Sym2Field4) (j : ℕ) (p : SpacetimePt4) :
    curvNorm4 g4 j p = Real.sqrt (curvNormSq4 g4 j p) := rfl

/-- Slice `L³(G_T, dμ_h)` curvature functional
`Z(t) = ∫_{‖x‖ ≤ -t} |Rm(t, x)|_{G_T}³ √(det h(t, x)) dx`. -/
def sliceCurvL34 (g4 : Sym2Field4) (t : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : Vec3) (-t),
    (curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 * sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)

/-- Slice `L⁴(G_T, dμ_h)⁴` curvature functional
`∫_{‖x‖ ≤ -t} |Rm(t, x)|_{G_T}⁴ √(det h(t, x)) dx = (sliceQuadCurvL24 g4 0 0 t)²`. -/
def sliceCurvL4Pow4 (g4 : Sym2Field4) (t : ℝ) : ℝ :=
  ∫ x in Metric.closedBall (0 : Vec3) (-t),
    (curvNormSq4 g4 0 (mkSpacetimePt4 t x)) ^ 2 * sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)

lemma sliceCurvL34_nonneg (g4 : Sym2Field4) (t : ℝ) :
    0 ≤ sliceCurvL34 g4 t :=
  setIntegral_nonneg measurableSet_closedBall fun _ _ =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (Real.sqrt_nonneg _)

lemma sliceCurvL4Pow4_nonneg (g4 : Sym2Field4) (t : ℝ) :
    0 ≤ sliceCurvL4Pow4 g4 t :=
  setIntegral_nonneg measurableSet_closedBall fun _ _ =>
    mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

lemma sliceQuadCurvL24_zero_zero_sq (g4 : Sym2Field4) (t : ℝ) :
    (sliceQuadCurvL24 g4 0 0 t) ^ 2 = sliceCurvL4Pow4 g4 t := by
  unfold sliceQuadCurvL24
  have h_eq :
      (∫ x in Metric.closedBall (0 : Vec3) (-t),
        (curvNormSq4 g4 0 (mkSpacetimePt4 t x) * curvNormSq4 g4 0 (mkSpacetimePt4 t x)) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
      sliceCurvL4Pow4 g4 t := by
    unfold sliceCurvL4Pow4
    exact setIntegral_congr_fun measurableSet_closedBall fun x _ => by ring
  rw [h_eq]
  exact Real.sq_sqrt (sliceCurvL4Pow4_nonneg g4 t)

/-- Interpolation `Z(t) ≤ w_0(t) * sliceQuadCurvL24 g4 0 0 t` (`‖F₀‖₃³ ≤ ‖F₀‖₂ ‖F₀‖₄²`). -/
lemma sliceCurvL34_le_energy_mul_quadL2 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    sliceCurvL34 g4 t ≤ sliceCurvEnergy4 g4 0 t * sliceQuadCurvL24 g4 0 0 t := by
  intro g4
  obtain ⟨_, hcone_sub, hvac, _, _, hdens_cd, hpt⟩ := windowAdmOpen4_props dev W
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := by
    intro x hx
    apply hcone_sub
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hnormSq_cont : ContinuousOn
      (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1.continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hnorm_cont : ContinuousOn
      (fun x : Vec3 => curvNorm4 g4 0 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) := hnormSq_cont.sqrt
  have hdens_cont : ContinuousOn
      (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hcs := closedBall_weighted_cauchy_schwarz3 (ρ := -t)
    (f := fun x => curvNorm4 g4 0 (mkSpacetimePt4 t x))
    (g := fun x => curvNormSq4 g4 0 (mkSpacetimePt4 t x))
    (w := fun x => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
    hnorm_cont hnormSq_cont hdens_cont (fun _ _ => Real.sqrt_nonneg _)
  have hlhs_eq :
      (∫ x in Metric.closedBall (0 : Vec3) (-t),
        curvNorm4 g4 0 (mkSpacetimePt4 t x) *
          curvNormSq4 g4 0 (mkSpacetimePt4 t x) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
      sliceCurvL34 g4 t := by
    unfold sliceCurvL34
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    have hp_adm := hslice_adm x hx
    have hsq := curvNorm4_sq g4 0 _
      (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt _ hp_adm).2.1 _)
    rw [← hsq]; ring
  have hrhs1 :
      (∫ x in Metric.closedBall (0 : Vec3) (-t),
        (curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 2 *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
      sliceCurvEnergySq4 g4 0 t := by
    unfold sliceCurvEnergySq4
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    have hp_adm := hslice_adm x hx
    rw [curvNorm4_sq g4 0 _
      (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt _ hp_adm).2.1 _)]
  have hrhs2 :
      Real.sqrt
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          (curvNormSq4 g4 0 (mkSpacetimePt4 t x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
      sliceQuadCurvL24 g4 0 0 t := by
    unfold sliceQuadCurvL24
    congr 1
    exact setIntegral_congr_fun measurableSet_closedBall fun x _ => by ring
  rw [hlhs_eq, hrhs1, hrhs2] at hcs
  exact hcs

/-- Continuity of `sliceCurvEnergy4 g4 j` (`w_j`) on `[-R, -r]` (`0 < r ≤ R`, `2 ≤ Λ`). -/
lemma continuousOn_sliceCurvEnergy4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (j : ℕ)
    {r : ℝ} (hr_pos : 0 < r) (_hr_le : r ≤ R) :
    ContinuousOn (sliceCurvEnergy4 (dev.pullbackMetric Φ) j) (Icc (-R) (-r)) := by
  obtain ⟨_, _, hd⟩ := hasDerivAt_sliceCurvEnergySq4_and_le j
  have hdiff : DifferentiableOn ℝ (sliceCurvEnergySq4 (dev.pullbackMetric Φ) j) (Icc (-R) (-r)) := by
    intro t ht
    obtain ⟨E', hE', _⟩ := hd dev hΛ W ⟨ht.1, by linarith [ht.2]⟩
    exact hE'.differentiableAt.differentiableWithinAt
  exact hdiff.continuousOn.sqrt

/-- Continuity of `sliceCurvL34 g4` (`Z`) on `[-R, -r]` (`0 < r ≤ R`). -/
lemma continuousOn_sliceCurvL34 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {r : ℝ} (hr_pos : 0 < r) (_hr_le : r ≤ R) :
    ContinuousOn (sliceCurvL34 (dev.pullbackMetric Φ)) (Icc (-R) (-r)) := by
  let g4 := dev.pullbackMetric Φ
  obtain ⟨_, hcone_sub, _, _, _, hdens_cd, _⟩ := windowAdmOpen4_props dev W
  have hn0_cd := (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1
  have heq : ∀ t ∈ Icc (-R) (-r),
      sliceCurvL34 g4 t =
        (-t) ^ 3 * ∫ y in Metric.closedBall (0 : Vec3) 1,
          (Real.sqrt (curvNormSq4 g4 0 (mkSpacetimePt4 t ((-t) • y)))) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t ((-t) • y)) := by
    intro t ht
    have hτ_pos : 0 < -t := by linarith [ht.2]
    unfold sliceCurvL34
    simp_rw [curvNorm4_eq_sqrt]
    rw [setIntegral_closedBall_smul hτ_pos]
  change ContinuousOn (sliceCurvL34 g4) (Icc (-R) (-r))
  refine ContinuousOn.congr ?_ heq
  let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
  have hg_cont : Continuous g_map := by
    have heq' : g_map = fun p : ℝ × Vec3 =>
        p.1 • basisE4 0 + ∑ j : Fin 3, (-p.1 * p.2 j) • basisE4 (spatialIdx4 j) := by
      ext p μ; dsimp [g_map]; rw [mkSpacetimePt4_eq_basis_sum]; simp
    rw [heq']
    exact (continuous_fst.smul continuous_const).add
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.neg.mul
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
          continuous_const))
  have hmaps : MapsTo g_map (Icc (-R) (-r) ×ˢ Metric.closedBall (0 : Vec3) 1) (windowAdmOpen4 W) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    apply hcone_sub
    have hτ_pos : 0 < -t := by linarith [ht.2]
    simp only [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨by simpa [g_map] using ht.1, by dsimp only [g_map]; rw [mkSpacetimePt4_zero]; linarith [ht.2], ?_⟩
    dsimp only [g_map]
    rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero, norm_smul,
        Real.norm_of_nonneg hτ_pos.le]
    nlinarith
  have hint_cont : ContinuousOn
      (fun p : ℝ × Vec3 =>
        (Real.sqrt (curvNormSq4 g4 0 (g_map p))) ^ 3 * sliceSpatialDensity4 g4 (g_map p))
      (Icc (-R) (-r) ×ˢ Metric.closedBall (0 : Vec3) 1) :=
    (((hn0_cd.continuousOn.comp hg_cont.continuousOn hmaps).sqrt.pow 3).mul
      (hdens_cd.continuousOn.comp hg_cont.continuousOn hmaps))
  have hparam_cont : ContinuousOn
      (fun t : ℝ => ∫ y in Metric.closedBall (0 : Vec3) 1,
        (Real.sqrt (curvNormSq4 g4 0 (g_map (t, y)))) ^ 3 *
          sliceSpatialDensity4 g4 (g_map (t, y)))
      (Icc (-R) (-r)) := by
    have huc := (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 1)).uniformContinuousOn_of_continuous
      hint_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε_tol hε_tol
    let M_vol : ℝ := (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) + 1
    have hM_pos : 0 < M_vol := by dsimp [M_vol]; positivity
    obtain ⟨δ_u, hδ_u_pos, huc_d⟩ := huc (ε_tol / (2 * M_vol)) (div_pos hε_tol (by positivity))
    refine ⟨δ_u, hδ_u_pos, fun t₁ ht₁ hdist => ?_⟩
    have hc0 : ContinuousOn
        (fun y : Vec3 => (Real.sqrt (curvNormSq4 g4 0 (g_map (t₀, y)))) ^ 3 *
          sliceSpatialDensity4 g4 (g_map (t₀, y))) (Metric.closedBall (0 : Vec3) 1) :=
      hint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨ht₀, hy⟩)
    have hc1 : ContinuousOn
        (fun y : Vec3 => (Real.sqrt (curvNormSq4 g4 0 (g_map (t₁, y)))) ^ 3 *
          sliceSpatialDensity4 g4 (g_map (t₁, y))) (Metric.closedBall (0 : Vec3) 1) :=
      hint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨ht₁, hy⟩)
    rw [Real.dist_eq, ← integral_sub (hc1.integrableOn_compact (isCompact_closedBall (0 : Vec3) 1))
          (hc0.integrableOn_compact (isCompact_closedBall (0 : Vec3) 1))]
    have hnorm_b := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Vec3))
      (s := Metric.closedBall (0 : Vec3) 1)
      (measure_closedBall_lt_top (μ := (volume : Measure Vec3))) (C := ε_tol / (2 * M_vol))
      (fun y hy => by
        rw [Real.norm_eq_abs]
        have hd_p : dist (t₁, y) (t₀, y) < δ_u := by
          rw [Prod.dist_eq, dist_self, max_eq_left_iff.mpr dist_nonneg]; exact hdist
        exact le_of_lt (huc_d (t₁, y) ⟨ht₁, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd_p))
    rw [Real.norm_eq_abs] at hnorm_b
    have h1 : (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) < M_vol := by
      dsimp [M_vol]; linarith
    have h2 : (ε_tol / (2 * M_vol)) * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) ≤
        (ε_tol / (2 * M_vol)) * M_vol :=
      mul_le_mul_of_nonneg_left h1.le (div_nonneg hε_tol.le (by positivity))
    have h3 : (ε_tol / (2 * M_vol)) * M_vol = ε_tol / 2 := by field_simp [hM_pos.ne']
    linarith
  exact ((continuous_id.neg.pow 3).continuousOn).mul hparam_cont

/-- Chain rule for `q ↦ (S q + δ) * √(S q + δ)` (`δ > 0`, `S q ≥ 0`) along `pderivE4`. -/
private lemma pderivE4_three_halves_reg {S : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    {δ : ℝ} (hS_nn : 0 ≤ S p) (hδ : 0 < δ) (hS_diff : DifferentiableAt ℝ S p)
    (lam : Fin 4) :
    pderivE4 lam (fun q => (S q + δ) * Real.sqrt (S q + δ)) p =
      ((3 : ℝ) / 2) * Real.sqrt (S p + δ) * pderivE4 lam S p := by
  have hpos : 0 < S p + δ := by linarith
  have h1d : HasDerivAt (fun u : ℝ => u * Real.sqrt u) (((3 : ℝ) / 2) * Real.sqrt (S p + δ))
      (S p + δ) := by
    have hval : 1 * Real.sqrt (S p + δ) +
        (S p + δ) * (1 / (2 * Real.sqrt (S p + δ))) =
        ((3 : ℝ) / 2) * Real.sqrt (S p + δ) := by
      have hrt_ne : Real.sqrt (S p + δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : Real.sqrt (S p + δ) * Real.sqrt (S p + δ) = S p + δ :=
        Real.mul_self_sqrt hpos.le
      field_simp [hrt_ne]
      linarith [hsq]
    have hm : HasDerivAt (fun u : ℝ => u * Real.sqrt u)
        (1 * Real.sqrt (S p + δ) + (S p + δ) * (1 / (2 * Real.sqrt (S p + δ)))) (S p + δ) :=
      (hasDerivAt_id' (S p + δ)).mul (Real.hasDerivAt_sqrt hpos.ne')
    rwa [hval] at hm
  have hSδ_fd : HasFDerivAt (fun q => S q + δ) (fderiv ℝ S p) p := by
    convert hS_diff.hasFDerivAt.add (hasFDerivAt_const δ p) using 1
    simp
  have hcomp := h1d.comp_hasFDerivAt p hSδ_fd
  unfold pderivE4
  change fderiv ℝ ((fun u : ℝ => u * Real.sqrt u) ∘ fun q => S q + δ) p (basisE4 lam) = _
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

/-- Elementary regularized square-root upper bounds for `S ≥ 0`, `δ ∈ (0, 1]`:
`√(S + δ) ≤ √S + √δ` and `(S + δ) √(S + δ) ≤ (√S)³ + (S + 2 √S + 2) √δ`. -/
private lemma sqrt_add_reg_bounds {S δ : ℝ} (hS : 0 ≤ S) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (S + δ) ≤ Real.sqrt S + Real.sqrt δ ∧
    (S + δ) * Real.sqrt (S + δ) ≤ (Real.sqrt S) ^ 3 + (S + 2 * Real.sqrt S + 2) * Real.sqrt δ := by
  have hrt_sum : Real.sqrt (S + δ) ≤ Real.sqrt S + Real.sqrt δ := by
    have hnn : 0 ≤ Real.sqrt S + Real.sqrt δ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (Real.sqrt S + Real.sqrt δ) ^ 2 =
        (Real.sqrt S) ^ 2 + (Real.sqrt δ) ^ 2 + 2 * Real.sqrt S * Real.sqrt δ := by ring
    rw [h1, Real.sq_sqrt hS, Real.sq_sqrt hδ0.le]
    have hprod_nn : 0 ≤ 2 * Real.sqrt S * Real.sqrt δ := by positivity
    linarith
  refine ⟨hrt_sum, ?_⟩
  have hδ_le_rt : δ ≤ Real.sqrt δ := by
    have hrt1 : Real.sqrt δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    have hsq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ0.le
    nlinarith [Real.sqrt_nonneg δ]
  have hmul : (S + δ) * Real.sqrt (S + δ) ≤ (S + δ) * (Real.sqrt S + Real.sqrt δ) :=
    mul_le_mul_of_nonneg_left hrt_sum (by linarith)
  have hexp : (S + δ) * (Real.sqrt S + Real.sqrt δ) =
      (Real.sqrt S) ^ 3 + S * Real.sqrt δ + δ * Real.sqrt S + δ * Real.sqrt δ := by
    have hS2 : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
    calc (S + δ) * (Real.sqrt S + Real.sqrt δ)
        = S * Real.sqrt S + S * Real.sqrt δ + δ * Real.sqrt S + δ * Real.sqrt δ := by ring
      _ = (Real.sqrt S) ^ 2 * Real.sqrt S + S * Real.sqrt δ + δ * Real.sqrt S + δ * Real.sqrt δ := by
          rw [hS2]
      _ = (Real.sqrt S) ^ 3 + S * Real.sqrt δ + δ * Real.sqrt S + δ * Real.sqrt δ := by ring
  have hδ_rt_le : δ * Real.sqrt δ ≤ 2 * Real.sqrt δ := by nlinarith [Real.sqrt_nonneg δ]
  have hδ_S_le : δ * Real.sqrt S ≤ 2 * Real.sqrt S * Real.sqrt δ := by
    nlinarith [Real.sqrt_nonneg S, Real.sqrt_nonneg δ, hδ_le_rt]
  linarith

/-- Pure real-algebra combination for the regularized `L³` radial trace integrand, keeping
large 4D tensor contexts out of `linarith`/`nlinarith`. -/
private lemma radial_trace_pointwise_algebra
    {τ Λ H δ S₀ F₀ F₁ dir dens M₀ M₁ : ℝ}
    (hτ : 0 < τ) (hΛ : (2 : ℝ) ≤ Λ) (hH : 0 ≤ H)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hS₀_nn : 0 ≤ S₀) (hF₀_eq : F₀ = Real.sqrt S₀) (hF₁_nn : 0 ≤ F₁)
    (hS₀_M : S₀ ≤ max M₀ 0) (hF₁_M : F₁ ≤ Real.sqrt (max M₁ 0))
    (hdens : 1 ≤ Λ ^ 2 * dens)
    (hdir : |dir| ≤ 2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀) :
    (3 / τ) * ((S₀ + δ) * Real.sqrt (S₀ + δ)) +
        ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dir ≤
      27 * Λ ^ 3 * τ⁻¹ * (F₀ ^ 3 * dens) +
      27 * Λ ^ 3 * H * (F₀ ^ 3 * dens) +
      27 * Λ ^ 3 * (F₁ * S₀ * dens) +
      (((3 / τ + 24 * Λ * H) * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Λ * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hF₀_nn : 0 ≤ F₀ := by rw [hF₀_eq]; exact Real.sqrt_nonneg _
  have hF₀_sq : F₀ ^ 2 = S₀ := by rw [hF₀_eq]; exact Real.sq_sqrt hS₀_nn
  have hF₀_M : F₀ ≤ Real.sqrt (max M₀ 0) := by rw [hF₀_eq]; exact Real.sqrt_le_sqrt hS₀_M
  obtain ⟨hrt_reg, hfδ_reg⟩ := sqrt_add_reg_bounds hS₀_nn hδ0 hδ1
  rw [← hF₀_eq] at hrt_reg hfδ_reg
  have hreg1 : (S₀ + δ) * Real.sqrt (S₀ + δ) ≤
      F₀ ^ 3 + (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
    have herr : S₀ + 2 * F₀ + 2 ≤ max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by
      linarith [hS₀_M, hF₀_M]
    have hm := mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg δ)
    linarith
  have hd_cub : F₀ ^ 3 ≤ Λ ^ 2 * (F₀ ^ 3 * dens) := by
    have hm := mul_le_mul_of_nonneg_left hdens (pow_nonneg hF₀_nn 3)
    linarith [show F₀ ^ 3 * (Λ ^ 2 * dens) = Λ ^ 2 * (F₀ ^ 3 * dens) by ring,
              show F₀ ^ 3 * 1 = F₀ ^ 3 by ring]
  have hd_prod : F₁ * S₀ ≤ Λ ^ 2 * (F₁ * S₀ * dens) := by
    have hm := mul_le_mul_of_nonneg_left hdens (mul_nonneg hF₁_nn hS₀_nn)
    linarith [show (F₁ * S₀) * (Λ ^ 2 * dens) = Λ ^ 2 * (F₁ * S₀ * dens) by ring,
              show (F₁ * S₀) * 1 = F₁ * S₀ by ring]
  have hterm1 : (3 / τ) * ((S₀ + δ) * Real.sqrt (S₀ + δ)) ≤
      (3 * Λ ^ 2) * τ⁻¹ * (F₀ ^ 3 * dens) +
      (3 / τ) * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
    have hc : 0 ≤ 3 / τ := div_nonneg (by norm_num) hτ.le
    have hm1 := mul_le_mul_of_nonneg_left hreg1 hc
    have hm2 := mul_le_mul_of_nonneg_left hd_cub hc
    have hrw : (3 / τ) * (Λ ^ 2 * (F₀ ^ 3 * dens)) = (3 * Λ ^ 2) * τ⁻¹ * (F₀ ^ 3 * dens) := by
      rw [div_eq_mul_inv]; ring
    linarith
  have hstep2 : ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dir ≤
      ((3 : ℝ) / 2) * (F₀ + Real.sqrt δ) * (2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀) := by
    have habs : dir ≤ 2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀ := le_trans (le_abs_self _) hdir
    have hrhs_nn : 0 ≤ 2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀ := by positivity
    have hma := mul_le_mul_of_nonneg_left habs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (Real.sqrt_nonneg (S₀ + δ)))
    have hmb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrt_reg (by norm_num : (0 : ℝ) ≤ 3 / 2)) hrhs_nn
    linarith
  have hexp2 : ((3 : ℝ) / 2) * (F₀ + Real.sqrt δ) * (2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀) =
      24 * Λ * H * F₀ ^ 3 + 3 * Λ * (F₁ * S₀) +
      (24 * Λ * H * S₀ + 3 * Λ * F₁ * F₀) * Real.sqrt δ := by
    calc ((3 : ℝ) / 2) * (F₀ + Real.sqrt δ) * (2 * Λ * F₁ * F₀ + 16 * Λ * H * S₀)
        = 24 * Λ * H * (F₀ * S₀) + 3 * Λ * (F₁ * F₀ ^ 2) +
          (24 * Λ * H * S₀ + 3 * Λ * F₁ * F₀) * Real.sqrt δ := by ring
      _ = 24 * Λ * H * F₀ ^ 3 + 3 * Λ * (F₁ * S₀) +
          (24 * Λ * H * S₀ + 3 * Λ * F₁ * F₀) * Real.sqrt δ := by
          rw [← hF₀_sq]; ring
  rw [hexp2] at hstep2
  have herr2 : (24 * Λ * H * S₀ + 3 * Λ * F₁ * F₀) * Real.sqrt δ ≤
      (24 * Λ * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Λ * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg δ)
    have h1 : S₀ ≤ max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by
      have : 0 ≤ 2 * Real.sqrt (max M₀ 0) + 2 := by positivity
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity : (0 : ℝ) ≤ 24 * Λ) hH)
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hF₁_M hF₀_M hF₀_nn (Real.sqrt_nonneg _))
      (by positivity : (0 : ℝ) ≤ 3 * Λ)
    linarith
  have h2a := mul_le_mul_of_nonneg_left hd_cub (mul_nonneg (by positivity : (0 : ℝ) ≤ 24 * Λ) hH)
  have h2b := mul_le_mul_of_nonneg_left hd_prod (by positivity : (0 : ℝ) ≤ 3 * Λ)
  have hΛ23 : Λ ^ 2 ≤ Λ ^ 3 := by
    have : Λ ^ 3 = Λ ^ 2 * Λ := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) hΛ_ge1
  have hdens_nn : 0 ≤ dens := by
    have : 0 < Λ ^ 2 * dens := lt_of_lt_of_le zero_lt_one hdens
    exact le_of_lt (pos_of_mul_pos_right this (by positivity))
  have hc1 : (3 * Λ ^ 2) * τ⁻¹ * (F₀ ^ 3 * dens) ≤ (27 * Λ ^ 3) * τ⁻¹ * (F₀ ^ 3 * dens) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [pow_pos hΛ_pos 2, hΛ23]) (inv_nonneg.mpr hτ.le))
      (mul_nonneg (pow_nonneg hF₀_nn 3) hdens_nn)
  have hc2 : (24 * Λ) * (Λ ^ 2 * (F₀ ^ 3 * dens)) * H ≤ (27 * Λ ^ 3) * H * (F₀ ^ 3 * dens) := by
    have hrew : (24 * Λ) * (Λ ^ 2 * (F₀ ^ 3 * dens)) * H =
        (24 * Λ ^ 3) * (H * (F₀ ^ 3 * dens)) := by ring
    have hrew2 : (27 * Λ ^ 3) * H * (F₀ ^ 3 * dens) =
        (27 * Λ ^ 3) * (H * (F₀ ^ 3 * dens)) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hΛ_pos 3])
      (mul_nonneg hH (mul_nonneg (pow_nonneg hF₀_nn 3) hdens_nn))
  have hc3 : (3 * Λ) * (Λ ^ 2 * (F₁ * S₀ * dens)) ≤ (27 * Λ ^ 3) * (F₁ * S₀ * dens) := by
    have hrew : (3 * Λ) * (Λ ^ 2 * (F₁ * S₀ * dens)) = (3 * Λ ^ 3) * (F₁ * S₀ * dens) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_pos hΛ_pos 3])
      (mul_nonneg (mul_nonneg hF₁_nn hS₀_nn) hdens_nn)
  have h2a' : 24 * Λ * H * F₀ ^ 3 ≤ (24 * Λ) * (Λ ^ 2 * (F₀ ^ 3 * dens)) * H := by linarith
  linarith

/-- **3D Euclidean Radial Trace Bound on `S²` for `|Rm|_{G_T}³` (Christoffel-Free)**:
On any `W : ShrinkingVacuumEndWindow4 dev R Λ Φ` (`Λ ≥ 2`) and every `t ∈ [-R, 0)`,
`(-t)² ∫_{S²} |Rm(t, (-t) om)|_{G_T}³ dσ(om)
  ≤ 27 Λ³ (((-t)⁻¹ + H(t)) Z(t) + w₁(t) sliceQuadCurvL24 g4 0 0 t)`. -/
theorem sliceCurvL34_sphere_trace_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t : ℝ} (ht : t ∈ Ico (-R) (0 : ℝ)) :
    let g4 := dev.pullbackMetric Φ
    (-t) ^ 2 * (∫ om : Metric.sphere (0 : Vec3) 1,
        (curvNorm4 g4 0 (mkSpacetimePt4 t ((-t) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) ≤
      27 * Λ ^ 3 *
        (((-t)⁻¹ + windowDeformationMax4 dev Φ t) * sliceCurvL34 g4 t +
          sliceCurvEnergy4 g4 1 t * sliceQuadCurvL24 g4 0 0 t) := by
  intro g4
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hτ_pos : 0 < -t := neg_pos.mpr ht.2
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 0) (windowAdmOpen4 W) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1
  have hslice_cone : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ shrinkingCone4 R := by
    intro x hx
    have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
      mkSpacetimePt4 t x ∈ windowAdmOpen4 W := fun x hx => hcone_sub (hslice_cone x hx)
  let U₃ : Set Vec3 := (mkSpacetimePt4 t) ⁻¹' (windowAdmOpen4 W)
  have hU₃_open : IsOpen U₃ := hU_adm.preimage (continuous_mkSpacetimePt4_slice t)
  have hU₃_sub : Metric.closedBall (0 : Vec3) (-t) ⊆ U₃ := fun x hx => hslice_adm x hx
  -- Bounds on `H(t)` and uniform bounds on `|F₀|` and `|F₁|` on the compact ball `B_{-t}`.
  have hH_bdd : BddAbove
      ((fun y : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 t y)) ''
        Metric.closedBall 0 (-t)) := by
    have hadm_cont := (contDiffOn_adm_fields4 W.chart.open_target
      (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target)
      (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
    have hslice_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
        mkSpacetimePt4 t x ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
      fun x hx => ⟨(hslice_adm x hx).1, (hslice_adm x hx).2.det_pos⟩
    exact ((isCompact_closedBall (0 : Vec3) (-t)).image_of_continuousOn
      (hadm_cont.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_det)).bddAbove
  have hH_nn : 0 ≤ windowDeformationMax4 dev Φ t := by
    have h0_mem : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (-t) :=
      Metric.mem_closedBall_self hτ_pos.le
    exact le_trans (Real.sqrt_nonneg _) (le_csSup hH_bdd ⟨0, h0_mem, rfl⟩)
  have hS0_cont : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    hS_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hS1_cont : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 1 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 1).1.continuousOn.comp
      (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  have hdens_cont : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      (Metric.closedBall (0 : Vec3) (-t)) :=
    hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice t).continuousOn hslice_adm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Vec3) (-t)).exists_bound_of_continuousOn hS0_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Vec3) (-t)).exists_bound_of_continuousOn hS1_cont
  let B_err : ℝ :=
    ((3 / (-t) + 24 * Λ * windowDeformationMax4 dev Φ t) *
      (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
     3 * Λ * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))
  -- Prove the regularized bound for any `δ ∈ (0, 1]`.
  have hreg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (-t) ^ 2 * (∫ om : Metric.sphere (0 : Vec3) 1,
          (curvNorm4 g4 0 (mkSpacetimePt4 t ((-t) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) ≤
        27 * Λ ^ 3 *
          (((-t)⁻¹ + windowDeformationMax4 dev Φ t) * sliceCurvL34 g4 t +
            sliceCurvEnergy4 g4 1 t * sliceQuadCurvL24 g4 0 0 t) +
        (B_err * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-t))) * Real.sqrt δ := by
    intro δ hδ0 hδ1
    let f_δ : SpacetimePt4 → ℝ := fun p =>
      (curvNormSq4 g4 0 p + δ) * Real.sqrt (curvNormSq4 g4 0 p + δ)
    have hf_δ_cd : ContDiffOn ℝ 1 (fun x : Vec3 => f_δ (mkSpacetimePt4 t x)) U₃ := by
      have hsub_cd : ContDiffOn ℝ 1 (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 t x) + δ) U₃ :=
        ((hS_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (contDiffOn_one_mkSpacetimePt4_slice t U₃) (fun x hx => hx)).add contDiffOn_const
      refine hsub_cd.mul (hsub_cd.sqrt fun x hx => ?_)
      have hnn := genObserverNormSq4_nonneg hvac.lorentzian hx (hpt_adm _ hx).2.1
        (iteratedCovRiemannGen4 g4 0 (mkSpacetimePt4 t x))
      exact ne_of_gt (by dsimp [curvNormSq4]; linarith)
    let V_rad : Fin 3 → Vec3 → ℝ := fun i x => (x i / (-t)) * f_δ (mkSpacetimePt4 t x)
    have hV_cd : ∀ i : Fin 3, ContDiffOn ℝ 1 (V_rad i) U₃ := fun i =>
      (((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).div_const (-t)).of_le
        (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞ω))).contDiffOn).mul hf_δ_cd
    have hdiv_eq := integral_closedBall_div3_eq_toSphere hU₃_open hτ_pos hU₃_sub hV_cd
    have hsurf_le :
        (-t) ^ 2 * (∫ om : Metric.sphere (0 : Vec3) 1,
            (curvNorm4 g4 0 (mkSpacetimePt4 t ((-t) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) ≤
        (-t) ^ 2 * (∫ om : Metric.sphere (0 : Vec3) 1,
            (∑ i : Fin 3, (om : Vec3) i * V_rad i ((-t) • (om : Vec3))) ∂sphereMeasure3) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      let c_smul : Metric.sphere (0 : Vec3) 1 → Vec3 := fun om => (-t) • (om : Vec3)
      have hc_smul : Continuous c_smul :=
        (continuous_const : Continuous fun _ : Metric.sphere (0 : Vec3) 1 => -t).smul
          continuous_subtype_val
      have hmap_c : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 t ((-t) • (om : Vec3))) :=
        (continuous_mkSpacetimePt4_slice t).comp hc_smul
      have hmem_c : ∀ om : Metric.sphere (0 : Vec3) 1,
          mkSpacetimePt4 t ((-t) • (om : Vec3)) ∈ windowAdmOpen4 W := by
        intro om
        refine hslice_adm ((-t) • (om : Vec3)) ?_
        have hom1 : ‖(om : Vec3)‖ = 1 := by simp
        simp [Metric.mem_closedBall, norm_smul, abs_of_neg ht.2, hom1]
      have hc1 : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          (curvNorm4 g4 0 (mkSpacetimePt4 t ((-t) • (om : Vec3)))) ^ 3) := by
        simp_rw [curvNorm4_eq_sqrt]
        exact ((hS_cd.continuousOn.comp_continuous hmap_c hmem_c).sqrt).pow 3
      have hc2 : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          ∑ i : Fin 3, (om : Vec3) i * V_rad i ((-t) • (om : Vec3))) := by
        have hfδ_c : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
            f_δ (mkSpacetimePt4 t ((-t) • (om : Vec3)))) := by
          have hs := hS_cd.continuousOn.comp_continuous hmap_c hmem_c
          exact (hs.add continuous_const).mul (hs.add continuous_const).sqrt
        refine continuous_finsetSum _ fun i _ => ?_
        exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)).mul
          ((((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hc_smul).div_const (-t)).mul hfδ_c)
      refine integral_mono
        (hc1.integrable_of_hasCompactSupport (μ := sphereMeasure3) (HasCompactSupport.of_compactSpace _))
        (hc2.integrable_of_hasCompactSupport (μ := sphereMeasure3) (HasCompactSupport.of_compactSpace _))
        fun om => ?_
      have hom_sq : ∑ i : Fin 3, ((om : Vec3) i) ^ 2 = 1 := by
        have h1 : ‖(om : Vec3)‖ = 1 := by simp
        have h2 := normSq3_eq_norm_sq (om : Vec3)
        rw [h1, one_pow] at h2; exact h2
      have hpoint : ∀ i : Fin 3, ((-t) • (om : Vec3)) i / (-t) = (om : Vec3) i := fun i => by
        change ((-t) * (om : Vec3) i) / (-t) = (om : Vec3) i
        exact mul_div_cancel_left₀ _ hτ_pos.ne'
      have hrhs_om : (∑ i : Fin 3, (om : Vec3) i * V_rad i ((-t) • (om : Vec3))) =
          f_δ (mkSpacetimePt4 t ((-t) • (om : Vec3))) := by
        dsimp only [V_rad]
        simp_rw [hpoint]
        calc ∑ i : Fin 3, (om : Vec3) i * ((om : Vec3) i * f_δ (mkSpacetimePt4 t ((-t) • (om : Vec3))))
            = (∑ i : Fin 3, ((om : Vec3) i) ^ 2) * f_δ (mkSpacetimePt4 t ((-t) • (om : Vec3))) := by
                simp only [Fin.sum_univ_three]; ring
          _ = f_δ (mkSpacetimePt4 t ((-t) • (om : Vec3))) := by rw [hom_sq, one_mul]
      rw [hrhs_om]
      let q := mkSpacetimePt4 t ((-t) • (om : Vec3))
      have hq_adm : q ∈ windowAdmOpen4 W := hmem_c om
      have hS_nn : 0 ≤ curvNormSq4 g4 0 q :=
        genObserverNormSq4_nonneg hvac.lorentzian hq_adm (hpt_adm q hq_adm).2.1 _
      change (curvNorm4 g4 0 q) ^ 3 ≤ (curvNormSq4 g4 0 q + δ) * Real.sqrt (curvNormSq4 g4 0 q + δ)
      rw [curvNorm4_eq_sqrt]
      have h1 : (Real.sqrt (curvNormSq4 g4 0 q)) ^ 3 =
          curvNormSq4 g4 0 q * Real.sqrt (curvNormSq4 g4 0 q) := by
        have hsq := Real.sq_sqrt hS_nn
        calc (Real.sqrt (curvNormSq4 g4 0 q)) ^ 3
            = (Real.sqrt (curvNormSq4 g4 0 q)) ^ 2 * Real.sqrt (curvNormSq4 g4 0 q) := by ring
          _ = curvNormSq4 g4 0 q * Real.sqrt (curvNormSq4 g4 0 q) := by rw [hsq]
      rw [h1]
      exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (by linarith)
    -- Pointwise upper bound on `∑_i ∂_i V_rad(i)(x)` on `closedBall 0 (-t)`.
    have hpw_div : ∀ x ∈ Metric.closedBall (0 : Vec3) (-t),
        ∑ i : Fin 3, pderiv3 i (V_rad i) x ≤
          27 * Λ ^ 3 * (-t)⁻¹ *
            ((curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) +
          27 * Λ ^ 3 * windowDeformationMax4 dev Φ t *
            ((curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) +
          27 * Λ ^ 3 *
            (curvNorm4 g4 1 (mkSpacetimePt4 t x) * curvNormSq4 g4 0 (mkSpacetimePt4 t x) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) +
          B_err * Real.sqrt δ := by
      intro x hx
      let p := mkSpacetimePt4 t x
      have hp_cone : p ∈ shrinkingCone4 R := hslice_cone x hx
      have hp_adm : p ∈ windowAdmOpen4 W := hslice_adm x hx
      obtain ⟨_, hunit, _⟩ := hpt_adm p hp_adm
      have hS_nn : 0 ≤ curvNormSq4 g4 0 p :=
        genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _
      have hS1_nn : 0 ≤ curvNormSq4 g4 1 p :=
        genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _
      have hS_diff : DifferentiableAt ℝ (curvNormSq4 g4 0) p :=
        ((hS_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hfδ_diff : DifferentiableAt ℝ f_δ p := by
        have hpos : 0 < curvNormSq4 g4 0 p + δ := by linarith
        exact (hS_diff.add_const δ).mul ((hS_diff.add_const δ).sqrt hpos.ne')
      have hfδ_slice_d : DifferentiableAt ℝ (fun y : Vec3 => f_δ (mkSpacetimePt4 t y)) x := by
        change DifferentiableAt ℝ (f_δ ∘ mkSpacetimePt4 t) x
        exact hfδ_diff.comp x (((contDiff_mkSpacetimePt4_slice t).of_le
          (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero x)
      have hpt_i : ∀ i : Fin 3,
          pderiv3 i (V_rad i) x =
            (1 / (-t)) * f_δ p +
              (x i / (-t)) * (((3 : ℝ) / 2) * Real.sqrt (curvNormSq4 g4 0 p + δ) *
                pderivE4 (spatialIdx4 i) (curvNormSq4 g4 0) p) := by
        intro i
        have hlin : HasFDerivAt (fun y : Vec3 => y i / (-t))
            (((-t)⁻¹) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x := by
          convert (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul ((-t)⁻¹)) using 1
          ext y; simp [div_eq_inv_mul]
        have hmul_fd := hlin.mul hfδ_slice_d.hasFDerivAt
        have hp_ft := pderiv3_mkSpacetimePt4_slice t hfδ_diff i
        have hp_reg := pderivE4_three_halves_reg hS_nn hδ0 hS_diff (spatialIdx4 i)
        unfold pderiv3 at hp_ft ⊢
        change fderiv ℝ ((fun y : Vec3 => y i / (-t)) * (fun y : Vec3 => f_δ (mkSpacetimePt4 t y)))
            x (basisVec3 i) = _
        rw [hmul_fd.fderiv]
        change (x i / (-t)) * (fderiv ℝ (fun y : Vec3 => f_δ (mkSpacetimePt4 t y)) x (basisVec3 i)) +
            f_δ p * ((-t)⁻¹ * (basisVec3 i i)) = _
        rw [hp_ft, hp_reg]
        have hbi : basisVec3 i i = 1 := by simp [basisVec3, EuclideanSpace.single]
        rw [hbi]; ring
      have hsum_div :
          ∑ i : Fin 3, pderiv3 i (V_rad i) x =
            (3 / (-t)) * f_δ p +
              ((3 : ℝ) / 2) * Real.sqrt (curvNormSq4 g4 0 p + δ) *
                (∑ i : Fin 3, (x i / (-t)) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 0) p) := by
        simp_rw [hpt_i, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
        simp only [Fin.sum_univ_three]
        ring
      -- Apply `directional_pderiv_genObserverNormSq4_le` with `v = (0, x₁/(-t), x₂/(-t), x₃/(-t))`.
      let v_sp : Fin 4 → ℝ := fun μ =>
        if hμ : μ = 0 then 0 else x ⟨μ.val - 1, by omega⟩ / (-t)
      have hv_sp_norm : Real.sqrt (dotProduct v_sp
          ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) ≤ Λ := by
        refine (adm_unitObserverMetric4_coord_bounds dev hΛ W hp_cone).2.2.1 v_sp rfl ?_
        have hx_le : ‖x‖ ≤ -t := by simpa [Metric.mem_closedBall] using hx
        have hx_sq : ∑ i : Fin 3, (x i) ^ 2 ≤ (-t) ^ 2 := by
          change normSq3 x ≤ (-t) ^ 2
          rw [normSq3_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        have hv_i : ∀ i : Fin 3, v_sp (spatialIdx4 i) = x i / (-t) := by
          intro i; fin_cases i <;> rfl
        simp_rw [hv_i, div_pow, ← Finset.sum_div]
        exact (div_le_one (sq_pos_of_pos hτ_pos)).mpr hx_sq
      have hT_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => admObserverVec4 g4 q μ) p :=
        fun μ => (((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hF0_cd : ∀ I : Fin 4 → Fin 4,
          ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 0 q I) (windowAdmOpen4 W) :=
        contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian 0 1
          (fun a b => (hg4_cd a b).of_le (by simp))
      have hF0_diff : ∀ I : Fin 4 → Fin 4,
          DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 0 q I) p :=
        fun I => ((hF0_cd I).contDiffAt (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
      have hdir := directional_pderiv_genObserverNormSq4_le hU_adm
        (fun a b => (hg4_cd a b).of_le (WithTop.coe_le_coe.mpr le_top))
        hvac.lorentzian hp_adm hT_diff hunit hF0_diff v_sp
      rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hdir
      have hv_sum_eq :
          (∑ lam : Fin 4, v_sp lam * pderivE4 lam (curvNormSq4 g4 0) p) =
            ∑ i : Fin 3, (x i / (-t)) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 0) p := by
        simp [Fin.sum_univ_four, Fin.sum_univ_three, v_sp, spatialIdx4]
      change |∑ lam : Fin 4, v_sp lam * pderivE4 lam (curvNormSq4 g4 0) p| ≤ _ at hdir
      rw [hv_sum_eq] at hdir
      have hdef_le : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ t :=
        le_csSup hH_bdd ⟨x, hx, rfl⟩
      have hdir_le :
          |∑ i : Fin 3, (x i / (-t)) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 0) p| ≤
            2 * Λ * curvNorm4 g4 1 p * curvNorm4 g4 0 p +
              16 * Λ * windowDeformationMax4 dev Φ t * curvNormSq4 g4 0 p := by
        have hd' : |∑ i : Fin 3, (x i / (-t)) * pderivE4 (spatialIdx4 i) (curvNormSq4 g4 0) p| ≤
            2 * Real.sqrt (dotProduct v_sp
                ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) *
              curvNorm4 g4 1 p * curvNorm4 g4 0 p +
            (4 * (4 : ℝ)) * Real.sqrt (dotProduct v_sp
                ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) *
              observerDeformationNorm4 g4 p * (curvNorm4 g4 0 p) ^ 2 := by
          simpa [curvNorm4, iteratedCovRiemannGen4_succ] using hdir
        rw [curvNorm4_sq g4 0 p hS_nn] at hd'
        have h1 : 2 * Real.sqrt (dotProduct v_sp
              ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) *
            curvNorm4 g4 1 p * curvNorm4 g4 0 p ≤
            2 * Λ * curvNorm4 g4 1 p * curvNorm4 g4 0 p := by
          have hm := mul_le_mul_of_nonneg_right hv_sp_norm
            (mul_nonneg (curvNorm4_eq_sqrt g4 1 p ▸ Real.sqrt_nonneg _)
              (curvNorm4_eq_sqrt g4 0 p ▸ Real.sqrt_nonneg _))
          linarith only [hm]
        have h2 : (4 * (4 : ℝ)) * Real.sqrt (dotProduct v_sp
              ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) *
            observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p ≤
            16 * Λ * windowDeformationMax4 dev Φ t * curvNormSq4 g4 0 p := by
          have hprod_le : Real.sqrt (dotProduct v_sp
                ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec v_sp)) *
              observerDeformationNorm4 g4 p ≤
              Λ * windowDeformationMax4 dev Φ t :=
            mul_le_mul hv_sp_norm hdef_le (Real.sqrt_nonneg _) hΛ_pos.le
          have hm := mul_le_mul_of_nonneg_right hprod_le hS_nn
          linarith only [hm]
        linarith only [hd', h1, h2]
      have hS0_le_M : curvNormSq4 g4 0 p ≤ max M₀ 0 :=
        le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM₀ x hx))
          (le_max_left _ _)
      have hS1_le_M : curvNormSq4 g4 1 p ≤ max M₁ 0 :=
        le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM₁ x hx))
          (le_max_left _ _)
      have hF1_le_M : curvNorm4 g4 1 p ≤ Real.sqrt (max M₁ 0) := by
        rw [curvNorm4_eq_sqrt]; exact Real.sqrt_le_sqrt hS1_le_M
      have hdens_low : Λ⁻¹ ^ 2 ≤ sliceSpatialDensity4 g4 p :=
        (sliceSpatialDensity4_bounds dev hΛ W hp_cone).1
      have h1_le_dens : 1 ≤ Λ ^ 2 * sliceSpatialDensity4 g4 p := by
        have hm := mul_le_mul_of_nonneg_left hdens_low (pow_nonneg hΛ_pos.le 2)
        have hcan : Λ ^ 2 * Λ⁻¹ ^ 2 = 1 := by field_simp [hΛ_pos.ne']
        rwa [hcan] at hm
      rw [hsum_div]
      exact radial_trace_pointwise_algebra hτ_pos hΛ hH_nn hδ0 hδ1 hS_nn
        (curvNorm4_eq_sqrt g4 0 p) (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _)
        hS0_le_M hF1_le_M h1_le_dens hdir_le
    -- Integrate `hpw_div` over `Metric.closedBall (0 : Vec3) (-t)`.
    have hint_lhs : IntegrableOn (fun x => ∑ i : Fin 3, pderiv3 i (V_rad i) x)
        (Metric.closedBall (0 : Vec3) (-t)) volume :=
      (continuousOn_finsetSum _ fun i _ =>
        ((hV_cd i).fderivWithin hU₃_open.uniqueDiffOn (m := 0) (by exact_mod_cast le_rfl) |> fun hfd =>
          (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).contDiff.of_le le_top).comp_contDiffOn hfd).continuousOn.congr
            (fun x hx => by simp [pderiv3, fderivWithin_of_isOpen hU₃_open hx])).mono hU₃_sub).integrableOn_compact
        (isCompact_closedBall (0 : Vec3) (-t))
    have hc_cub : ContinuousOn
        (fun x : Vec3 => (curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
        (Metric.closedBall (0 : Vec3) (-t)) :=
      ((hS0_cont.sqrt.pow 3).mul hdens_cont)
    have hc_prod : ContinuousOn
        (fun x : Vec3 => curvNorm4 g4 1 (mkSpacetimePt4 t x) *
          curvNormSq4 g4 0 (mkSpacetimePt4 t x) *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
        (Metric.closedBall (0 : Vec3) (-t)) :=
      ((hS1_cont.sqrt.mul hS0_cont).mul hdens_cont)
    have hint_1 : IntegrableOn
        (fun x => 27 * Λ ^ 3 * (-t)⁻¹ *
          ((curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)))
        (Metric.closedBall (0 : Vec3) (-t)) volume :=
      (continuousOn_const.mul hc_cub).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
    have hint_2 : IntegrableOn
        (fun x => 27 * Λ ^ 3 * windowDeformationMax4 dev Φ t *
          ((curvNorm4 g4 0 (mkSpacetimePt4 t x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)))
        (Metric.closedBall (0 : Vec3) (-t)) volume :=
      (continuousOn_const.mul hc_cub).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
    have hint_3 : IntegrableOn
        (fun x => 27 * Λ ^ 3 *
          (curvNorm4 g4 1 (mkSpacetimePt4 t x) * curvNormSq4 g4 0 (mkSpacetimePt4 t x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)))
        (Metric.closedBall (0 : Vec3) (-t)) volume :=
      (continuousOn_const.mul hc_prod).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-t))
    have hint_4 : IntegrableOn (fun _ : Vec3 => B_err * Real.sqrt δ)
        (Metric.closedBall (0 : Vec3) (-t)) volume :=
      integrableOn_const (hs := (measure_closedBall_lt_top (μ := (volume : Measure Vec3))).ne)
    have hint_mono := setIntegral_mono_on hint_lhs
      (((hint_1.add hint_2).add hint_3).add hint_4) measurableSet_closedBall hpw_div
    have ha1234 := integral_add ((hint_1.add hint_2).add hint_3) hint_4
    have ha123 := integral_add (hint_1.add hint_2) hint_3
    have ha12 := integral_add hint_1 hint_2
    dsimp only [Pi.add_apply] at hint_mono ha1234 ha123 ha12
    rw [ha1234, ha123, ha12, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        setIntegral_const] at hint_mono
    -- Bound `∫ |F₁| |F₀|² √(det h) ≤ w₁(t) * sliceQuadCurvL24 g4 0 0 t` via Cauchy–Schwarz.
    have hcs := closedBall_weighted_cauchy_schwarz3 (ρ := -t)
      (f := fun x => curvNorm4 g4 1 (mkSpacetimePt4 t x))
      (g := fun x => curvNormSq4 g4 0 (mkSpacetimePt4 t x))
      (w := fun x => sliceSpatialDensity4 g4 (mkSpacetimePt4 t x))
      hS1_cont.sqrt hS0_cont hdens_cont (fun _ _ => Real.sqrt_nonneg _)
    have hcs_1 :
        (∫ x in Metric.closedBall (0 : Vec3) (-t),
          (curvNorm4 g4 1 (mkSpacetimePt4 t x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
        sliceCurvEnergySq4 g4 1 t := by
      unfold sliceCurvEnergySq4
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      have hp_adm := hslice_adm x hx
      rw [curvNorm4_sq g4 1 _
        (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1 _)]
    have hcs_2 :
        Real.sqrt
          (∫ x in Metric.closedBall (0 : Vec3) (-t),
            (curvNormSq4 g4 0 (mkSpacetimePt4 t x)) ^ 2 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 t x)) =
        sliceQuadCurvL24 g4 0 0 t := by
      unfold sliceQuadCurvL24
      congr 1
      exact setIntegral_congr_fun measurableSet_closedBall fun x _ => by ring
    rw [hcs_1, hcs_2] at hcs
    have hcs_mul := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 27 * Λ ^ 3)
    have hconst_rw : ((volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-t))) •
        (B_err * Real.sqrt δ) =
        (B_err * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-t))) *
          Real.sqrt δ := by
      rw [smul_eq_mul]; ring
    rw [hconst_rw] at hint_mono
    rw [← hdiv_eq] at hsurf_le
    dsimp only [sliceCurvL34, sliceCurvEnergy4] at hint_mono hcs_mul ⊢
    linarith [hsurf_le, hint_mono, hcs_mul]
  -- Let `δ = (n + 1)⁻¹ ↓ 0`.
  have hδ_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_tendsto :
      Tendsto
        (fun n : ℕ =>
          27 * Λ ^ 3 *
            (((-t)⁻¹ + windowDeformationMax4 dev Φ t) * sliceCurvL34 g4 t +
              sliceCurvEnergy4 g4 1 t * sliceQuadCurvL24 g4 0 0 t) +
          (B_err * (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-t))) *
            Real.sqrt (((n : ℝ) + 1)⁻¹))
        atTop
        (nhds
          (27 * Λ ^ 3 *
            (((-t)⁻¹ + windowDeformationMax4 dev Φ t) * sliceCurvL34 g4 t +
              sliceCurvEnergy4 g4 1 t * sliceQuadCurvL24 g4 0 0 t))) := by
    simpa [Real.sqrt_zero, mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_seq.sqrt))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tendsto (Eventually.of_forall fun n : ℕ =>
    hreg (((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))

/-- 1D interval Cauchy–Schwarz inequality on `[a, b]` (`a ≤ b`):
`∫_a^b f(s) g(s) ds ≤ √(∫_a^b f(s)² ds) * √(∫_a^b g(s)² ds)` for continuous `f, g`. -/
lemma interval_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s * g s) ≤
      Real.sqrt (∫ s in a..b, (f s) ^ 2) * Real.sqrt (∫ s in a..b, (g s) ^ 2) := by
  let A : ℝ := ∫ s in a..b, (f s) ^ 2
  let B : ℝ := ∫ s in a..b, (g s) ^ 2
  let C : ℝ := ∫ s in a..b, f s * g s
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg (f s)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg (g s)
  by_cases hC_le : C ≤ 0
  · exact le_trans hC_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have hC_pos : 0 < C := lt_of_not_ge hC_le
    have huct : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
    have hintA : IntervalIntegrable (fun s => (f s) ^ 2) volume a b :=
      ((hf.pow 2).mono (by rw [huct])).intervalIntegrable
    have hintB : IntervalIntegrable (fun s => (g s) ^ 2) volume a b :=
      ((hg.pow 2).mono (by rw [huct])).intervalIntegrable
    have hintC : IntervalIntegrable (fun s => f s * g s) volume a b :=
      ((hf.mul hg).mono (by rw [huct])).intervalIntegrable
    have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * C + B := by
      intro lam
      have hnn : 0 ≤ ∫ s in a..b, (lam * f s - g s) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
      have hexp : (∫ s in a..b, (lam * f s - g s) ^ 2) = lam ^ 2 * A - 2 * lam * C + B := by
        have h1 : (fun s => (lam * f s - g s) ^ 2) =
            fun s => (lam ^ 2 * (f s) ^ 2 - (2 * lam) * (f s * g s)) + (g s) ^ 2 := by
          ext s; ring
        rw [h1,
            intervalIntegral.integral_add ((hintA.const_mul (lam ^ 2)).sub (hintC.const_mul (2 * lam))) hintB,
            intervalIntegral.integral_sub (hintA.const_mul (lam ^ 2)) (hintC.const_mul (2 * lam)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hA_pos : 0 < A := by
      by_contra hA0
      have hA_eq : A = 0 := le_antisymm (not_lt.mp hA0) hA_nn
      have hq := hquad ((B + 1) / (2 * C))
      rw [hA_eq, mul_zero, zero_sub] at hq
      have hsim : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
      linarith
    have hdisc := hquad (C / A)
    have hC2_le : C ^ 2 ≤ A * B := by
      have hmul := mul_le_mul_of_nonneg_left hdisc hA_pos.le
      have hsim : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      nlinarith
    change C ≤ Real.sqrt A * Real.sqrt B
    rw [← Real.sqrt_mul hA_nn, ← Real.sqrt_sq hC_pos.le]
    exact Real.sqrt_le_sqrt hC2_le

/-- Pure real-algebra bound for the interior divergence of `√(-det g) ((|F₀|² + δ)^{3/2} T^λ)`. -/
private lemma l3_spacetime_div_pointwise_algebra
    {Λ H δ S₀ F₀ F₁ trT dirT sdet dens M₀ M₁ : ℝ}
    (hΛ : (2 : ℝ) ≤ Λ) (hH : 0 ≤ H) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hS₀_nn : 0 ≤ S₀) (hF₀_eq : F₀ = Real.sqrt S₀) (hF₁_nn : 0 ≤ F₁)
    (hS₀_M : S₀ ≤ max M₀ 0) (hF₁_M : F₁ ≤ Real.sqrt (max M₁ 0))
    (hsdet_nn : 0 ≤ sdet) (hsdet_le : sdet ≤ Λ * dens)
    (hdens_nn : 0 ≤ dens) (hdens_le : dens ≤ Λ ^ 2)
    (htr : |trT| ≤ 2 * H) (hdir : |dirT| ≤ 2 * F₁ * F₀ + 16 * H * S₀) :
    |sdet * (((S₀ + δ) * Real.sqrt (S₀ + δ)) * trT +
        ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dirT)| ≤
      26 * Λ * H * (F₀ ^ 3 * dens) +
      3 * Λ * (F₁ * S₀ * dens) +
      (Λ ^ 3 * (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hF₀_nn : 0 ≤ F₀ := by rw [hF₀_eq]; exact Real.sqrt_nonneg _
  have hF₀_sq : F₀ ^ 2 = S₀ := by rw [hF₀_eq]; exact Real.sq_sqrt hS₀_nn
  have hF₀_M : F₀ ≤ Real.sqrt (max M₀ 0) := by rw [hF₀_eq]; exact Real.sqrt_le_sqrt hS₀_M
  obtain ⟨hrt_reg, hfδ_reg⟩ := sqrt_add_reg_bounds hS₀_nn hδ0 hδ1
  rw [← hF₀_eq] at hrt_reg hfδ_reg
  have hfδ_nn : 0 ≤ (S₀ + δ) * Real.sqrt (S₀ + δ) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg (S₀ + δ))
  have habs1 : |sdet * (((S₀ + δ) * Real.sqrt (S₀ + δ)) * trT +
      ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dirT)| ≤
      (Λ * dens) * (((S₀ + δ) * Real.sqrt (S₀ + δ)) * (2 * H) +
        ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * (2 * F₁ * F₀ + 16 * H * S₀)) := by
    rw [abs_mul, abs_of_nonneg hsdet_nn]
    have htri := abs_add_le (((S₀ + δ) * Real.sqrt (S₀ + δ)) * trT)
      (((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dirT)
    have hp1 : |((S₀ + δ) * Real.sqrt (S₀ + δ)) * trT| ≤
        ((S₀ + δ) * Real.sqrt (S₀ + δ)) * (2 * H) := by
      rw [abs_mul, abs_of_nonneg hfδ_nn]
      exact mul_le_mul_of_nonneg_left htr hfδ_nn
    have hp2 : |((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dirT| ≤
        ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * (2 * F₁ * F₀ + 16 * H * S₀) := by
      have hc_nn : 0 ≤ ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) :=
        mul_nonneg (by norm_num) (Real.sqrt_nonneg (S₀ + δ))
      rw [abs_mul, abs_of_nonneg hc_nn]
      exact mul_le_mul_of_nonneg_left hdir hc_nn
    have hinner : |((S₀ + δ) * Real.sqrt (S₀ + δ)) * trT +
        ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * dirT| ≤
        ((S₀ + δ) * Real.sqrt (S₀ + δ)) * (2 * H) +
          ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * (2 * F₁ * F₀ + 16 * H * S₀) :=
      by linarith
    exact mul_le_mul hsdet_le hinner (abs_nonneg _) (mul_nonneg hΛ_pos.le hdens_nn)
  have hreg1 : (S₀ + δ) * Real.sqrt (S₀ + δ) ≤
      F₀ ^ 3 + (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
    have herr : S₀ + 2 * F₀ + 2 ≤ max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by
      linarith [hS₀_M, hF₀_M]
    have hm := mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg δ)
    linarith
  have hreg2 : ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * (2 * F₁ * F₀ + 16 * H * S₀) ≤
      24 * H * F₀ ^ 3 + 3 * (F₁ * S₀) +
      (24 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ := by
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrt_reg (by norm_num : (0 : ℝ) ≤ 3 / 2))
      (by positivity : 0 ≤ 2 * F₁ * F₀ + 16 * H * S₀)
    have hexp : ((3 : ℝ) / 2) * (F₀ + Real.sqrt δ) * (2 * F₁ * F₀ + 16 * H * S₀) =
        24 * H * F₀ ^ 3 + 3 * (F₁ * S₀) + (24 * H * S₀ + 3 * F₁ * F₀) * Real.sqrt δ := by
      calc ((3 : ℝ) / 2) * (F₀ + Real.sqrt δ) * (2 * F₁ * F₀ + 16 * H * S₀)
          = 24 * H * (F₀ * S₀) + 3 * (F₁ * F₀ ^ 2) +
            (24 * H * S₀ + 3 * F₁ * F₀) * Real.sqrt δ := by ring
        _ = 24 * H * F₀ ^ 3 + 3 * (F₁ * S₀) + (24 * H * S₀ + 3 * F₁ * F₀) * Real.sqrt δ := by
            rw [← hF₀_sq]; ring
    rw [hexp] at hm1
    have herr : (24 * H * S₀ + 3 * F₁ * F₀) * Real.sqrt δ ≤
        (24 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
          3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg δ)
      have h1 : S₀ ≤ max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by
        have : 0 ≤ 2 * Real.sqrt (max M₀ 0) + 2 := by positivity
        linarith
      have hma := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 24 * H)
      have hmb := mul_le_mul_of_nonneg_left
        (mul_le_mul hF₁_M hF₀_M hF₀_nn (Real.sqrt_nonneg _))
        (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    linarith
  have hcomb : ((S₀ + δ) * Real.sqrt (S₀ + δ)) * (2 * H) +
      ((3 : ℝ) / 2) * Real.sqrt (S₀ + δ) * (2 * F₁ * F₀ + 16 * H * S₀) ≤
      26 * H * F₀ ^ 3 + 3 * (F₁ * S₀) +
      (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ := by
    have hm1 := mul_le_mul_of_nonneg_right hreg1 (by positivity : 0 ≤ 2 * H)
    linarith
  have hmul_dens := mul_le_mul_of_nonneg_left hcomb (mul_nonneg hΛ_pos.le hdens_nn)
  have herr_dens :
      (Λ * dens) * ((26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ) ≤
      (Λ ^ 3 * (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ := by
    have hcoeff_nn : 0 ≤ (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ := by positivity
    have hΛd : Λ * dens ≤ Λ ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hdens_le hΛ_pos.le
      linarith [show Λ * Λ ^ 2 = Λ ^ 3 by ring]
    have hm := mul_le_mul_of_nonneg_right hΛd hcoeff_nn
    linarith [show Λ ^ 3 * ((26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ) =
      (Λ ^ 3 * (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ by ring]
  linarith [habs1, hmul_dens, herr_dens,
    show (Λ * dens) * (26 * H * F₀ ^ 3 + 3 * (F₁ * S₀) +
        (26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
          3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ) =
      26 * Λ * H * (F₀ ^ 3 * dens) + 3 * Λ * (F₁ * S₀ * dens) +
      (Λ * dens) * ((26 * H * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
        3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0)) * Real.sqrt δ) by ring]

/-- **Time-Variation Inequality for `sliceCurvL34` (`|Z(t₂) - Z(t₁)|`)**:
Applying `movingClosedBall_spacetimeDiv4_eq` to `J_δ^λ = √(-det g) (|F₀|² + δ)^{3/2} T^λ`
(whose `0`-component equals `(|F₀|² + δ)^{3/2} √(det h)` identically) and sending `δ ↓ 0` yields
`|Z(t₂) - Z(t₁)| ≤ 115 Λ⁸ ∫_{t₁}^{t₂} (((-s)⁻¹ + H(s)) Z(s) + w₁(s) sliceQuadCurvL24 g4 0 0 s) ds`
for all `-R ≤ t₁ ≤ t₂ < 0`. -/
theorem sliceCurvL34_abs_sub_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t₁ t₂ : ℝ} (ht₁ : -R ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < 0) :
    let g4 := dev.pullbackMetric Φ
    |sliceCurvL34 g4 t₂ - sliceCurvL34 g4 t₁| ≤
      115 * Λ ^ 8 *
        ∫ s in t₁..t₂,
          (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
            sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) := by
  intro g4
  by_cases hsame : t₁ = t₂
  · subst hsame; simp
  have ht_lt : t₁ < t₂ := lt_of_le_of_ne ht₁₂ hsame
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hr_pos : 0 < -t₂ := neg_pos.mpr ht₂
  have hr_le : -t₂ ≤ R := by linarith
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  have hS0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 0) (windowAdmOpen4 W) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1
  have hS1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 1) (windowAdmOpen4 W) :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 1).1
  have hsdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (- (g4 p).det)) (windowAdmOpen4 W) := by
    have hdet4_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => - (g4 p).det) (windowAdmOpen4 W) := by
      have h1 : (fun p : SpacetimePt4 => (g4 p).det) =
          fun p => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin 4, g4 p (σ k) k := by
        ext p; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [show (fun p => - (g4 p).det) = fun p => - ((fun q => (g4 q).det) p) from rfl, h1]
      refine (ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_).neg
      have hprod : ∀ s : Finset (Fin 4),
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∏ k ∈ s, g4 p (σ k) k) (windowAdmOpen4 W) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hg4_cd (σ a) a).mul ih
      exact hprod Finset.univ
    exact hdet4_cd.sqrt fun p hp => ne_of_gt (neg_pos.mpr (hvac.lorentzian.det_neg p hp))
  -- Continuity of the RHS integrand `G₀` on `[t₁, t₂]`.
  have hI_sub : Icc t₁ t₂ ⊆ Icc (-R) (-(-t₂)) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hH_cont_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_le
  have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) (Icc t₁ t₂) := hH_cont_full.mono hI_sub
  have hZ_cont : ContinuousOn (sliceCurvL34 g4) (Icc t₁ t₂) :=
    (continuousOn_sliceCurvL34 dev W hr_pos hr_le).mono hI_sub
  have hw1_cont : ContinuousOn (sliceCurvEnergy4 g4 1) (Icc t₁ t₂) :=
    (continuousOn_sliceCurvEnergy4 dev hΛ W 1 hr_pos hr_le).mono hI_sub
  have hq00_cont : ContinuousOn (sliceQuadCurvL24 g4 0 0) (Icc t₁ t₂) :=
    (continuousOn_sliceQuadCurvL24 dev W 0 0 hr_pos hr_le).mono hI_sub
  let G₀ : ℝ → ℝ := fun s =>
    115 * Λ ^ 8 * (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
      sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s)
  have hG₀_cont : ContinuousOn G₀ (Icc t₁ t₂) := by
    have hinv_c : ContinuousOn (fun s : ℝ => (-s)⁻¹) (Icc t₁ t₂) :=
      continuousOn_id.neg.inv₀ fun s hs => ne_of_gt (by dsimp; linarith [hs.2])
    exact continuousOn_const.mul (((hinv_c.add hH_cont).mul hZ_cont).add (hw1_cont.mul hq00_cont))
  -- Uniform bounds `M₀, M₁, M_H` across the compact slab `s ∈ [t₁, t₂], ‖x‖ ≤ -s`.
  let g_map : ℝ × Vec3 → SpacetimePt4 := fun p => mkSpacetimePt4 p.1 ((-p.1) • p.2)
  have hg_cont : Continuous g_map := by
    have heq' : g_map = fun p : ℝ × Vec3 =>
        p.1 • basisE4 0 + ∑ j : Fin 3, (-p.1 * p.2 j) • basisE4 (spatialIdx4 j) := by
      ext p μ; dsimp [g_map]; rw [mkSpacetimePt4_eq_basis_sum]; simp
    rw [heq']
    exact (continuous_fst.smul continuous_const).add
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.neg.mul
          (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous).comp continuous_snd)).smul
          continuous_const))
  have hmaps_cone : ∀ s ∈ Icc t₁ t₂, ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
      mkSpacetimePt4 s x ∈ shrinkingCone4 R := by
    intro s hs x hx
    have hx_le : ‖x‖ ≤ -s := by simpa [Metric.mem_closedBall] using hx
    exact ⟨by simpa using (by linarith [hs.1] : -R ≤ s),
           by simpa using (by linarith [hs.2] : s < 0),
           by simpa [spatialPart4_mkSpacetimePt4] using hx_le⟩
  have hmaps_prod : MapsTo g_map (Icc t₁ t₂ ×ˢ Metric.closedBall (0 : Vec3) 1) (windowAdmOpen4 W) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    apply hcone_sub
    have hs_pos : 0 < -s := by linarith [hs.2]
    refine hmaps_cone s hs ((-s) • y) ?_
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 1)).exists_bound_of_continuousOn
      (hS0_cd.continuousOn.comp hg_cont.continuousOn hmaps_prod)
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 1)).exists_bound_of_continuousOn
      (hS1_cd.continuousOn.comp hg_cont.continuousOn hmaps_prod)
  obtain ⟨M_H, hM_H⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont
  have hpt_M : ∀ s ∈ Icc t₁ t₂, ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
      curvNormSq4 g4 0 (mkSpacetimePt4 s x) ≤ max M₀ 0 ∧
      curvNormSq4 g4 1 (mkSpacetimePt4 s x) ≤ max M₁ 0 ∧
      windowDeformationMax4 dev Φ s ≤ max M_H 0 := by
    intro s hs x hx
    have hs_pos : 0 < -s := by linarith [hs.2]
    have hy_mem : (-s)⁻¹ • x ∈ Metric.closedBall (0 : Vec3) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div]
      exact (div_le_one hs_pos).mpr hx
    have hgx : g_map (s, (-s)⁻¹ • x) = mkSpacetimePt4 s x := by
      dsimp [g_map]; rw [smul_inv_smul₀ hs_pos.ne']
    have hb0 : ‖curvNormSq4 g4 0 (g_map (s, (-s)⁻¹ • x))‖ ≤ M₀ := hM₀ (s, (-s)⁻¹ • x) ⟨hs, hy_mem⟩
    have hb1 : ‖curvNormSq4 g4 1 (g_map (s, (-s)⁻¹ • x))‖ ≤ M₁ := hM₁ (s, (-s)⁻¹ • x) ⟨hs, hy_mem⟩
    have hbH := hM_H s hs
    rw [hgx] at hb0 hb1
    exact ⟨le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hb0)) (le_max_left _ _),
           le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hb1)) (le_max_left _ _),
           le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hbH)) (le_max_left _ _)⟩
  let V_R : ℝ := (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) R)
  let B_slab : ℝ :=
    (Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
      3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * V_R +
    3 * Λ ^ 5 * R ^ 2 * sphereMeasure3.real Set.univ *
      (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)
  let B_cap : ℝ := Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * V_R
  -- Prove the regularized inequality for every `δ ∈ (0, 1]`.
  have hreg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |sliceCurvL34 g4 t₂ - sliceCurvL34 g4 t₁| ≤
        (∫ s in t₁..t₂, G₀ s) + (B_slab * (t₂ - t₁) + 2 * B_cap) * Real.sqrt δ := by
    intro δ hδ0 hδ1
    let f_δ : SpacetimePt4 → ℝ := fun p =>
      (curvNormSq4 g4 0 p + δ) * Real.sqrt (curvNormSq4 g4 0 p + δ)
    have hf_δ_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_δ (windowAdmOpen4 W) := by
      have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => curvNormSq4 g4 0 p + δ) (windowAdmOpen4 W) :=
        hS0_cd.add (contDiffOn_const (c := δ))
      refine hs.mul (hs.sqrt fun p hp => ?_)
      have hnn := genObserverNormSq4_nonneg hvac.lorentzian hp (hpt_adm p hp).2.1
        (iteratedCovRiemannGen4 g4 0 p)
      exact ne_of_gt (by dsimp [curvNormSq4]; linarith)
    let J_δ : Fin 4 → SpacetimePt4 → ℝ := fun lam p =>
      Real.sqrt (- (g4 p).det) * (f_δ p * admObserverVec4 g4 p lam)
    have hJ_δ_cd : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (J_δ lam) (windowAdmOpen4 W) :=
      fun lam => hsdet_cd.mul (hf_δ_cd.mul (hT_cd lam))
    let Z_δ : ℝ → ℝ := fun s =>
      ∫ x in Metric.closedBall (0 : Vec3) (-s), J_δ 0 (mkSpacetimePt4 s x)
    -- At every `s ∈ [-R, 0)`, `Z_δ` is differentiable with derivative `Z'_δ(s)` bounded by `G₀(s) + B_slab * √δ` on `[t₁, t₂]`.
    have hZ_δ_deriv : ∀ s ∈ Icc t₁ t₂,
        ∃ Z' : ℝ, HasDerivAt Z_δ Z' s ∧ |Z'| ≤ G₀ s + B_slab * Real.sqrt δ := by
      intro s hs
      have hs_neg : s < 0 := lt_of_le_of_lt hs.2 ht₂
      have hs_pos : 0 < -s := neg_pos.mpr hs_neg
      have hs_le_R : -s ≤ R := by linarith [hs.1]
      have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          mkSpacetimePt4 s x ∈ windowAdmOpen4 W :=
        fun x hx => hcone_sub (hmaps_cone s hs x hx)
      have hd_mov := movingClosedBall_spacetimeDiv4_eq hU_adm hs_neg hslice_adm
        (fun lam => (hJ_δ_cd lam).of_le (WithTop.coe_le_coe.mpr le_top))
      refine ⟨_, hd_mov, ?_⟩
      have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hs)
      have hH_bdd_s : BddAbove
          ((fun y : Vec3 => observerDeformationNorm4 g4 (mkSpacetimePt4 s y)) ''
            Metric.closedBall 0 (-s)) := by
        have hadm_cont := (contDiffOn_adm_fields4 W.chart.open_target
          (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
            W.chart.open_target Subset.rfl W.eq_symm_on_target)
          (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
            W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
        have hslice_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
            mkSpacetimePt4 s x ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
          fun x hx => ⟨(hslice_adm x hx).1, (hslice_adm x hx).2.det_pos⟩
        exact ((isCompact_closedBall (0 : Vec3) (-s)).image_of_continuousOn
          (hadm_cont.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_det)).bddAbove
      -- (a) Interior divergence bound on `closedBall 0 (-s)`.
      have hpw_int : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          ‖∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)‖ ≤
            26 * Λ * windowDeformationMax4 dev Φ s *
              ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
                sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) +
            3 * Λ *
              (curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
                sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) +
            (Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
              3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ := by
        intro x hx
        rw [Real.norm_eq_abs]
        let p := mkSpacetimePt4 s x
        have hp_cone : p ∈ shrinkingCone4 R := hmaps_cone s hs x hx
        have hp_adm : p ∈ windowAdmOpen4 W := hslice_adm x hx
        obtain ⟨hn_pos, hunit, hsqrt_det⟩ := hpt_adm p hp_adm
        have hS_nn : 0 ≤ curvNormSq4 g4 0 p :=
          genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _
        have hS_diff : DifferentiableAt ℝ (curvNormSq4 g4 0) p :=
          ((hS0_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
            (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
        have hfδ_diff : DifferentiableAt ℝ f_δ p :=
          ((hf_δ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
            (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
        have hT_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => admObserverVec4 g4 q μ) p :=
          fun μ => (((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
            (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
        have hcov_div := pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 hU_adm
          (fun a b => (hg4_cd a b).of_le (WithTop.coe_le_coe.mpr le_top))
          hvac.lorentzian hp_adm (J := fun q lam => f_δ q * admObserverVec4 g4 q lam)
          (fun lam => hfδ_diff.mul (hT_diff lam))
        have hcov_expand :
            (∑ lam : Fin 4, covDerivVec4 g4 (fun q lam => f_δ q * admObserverVec4 g4 q lam) p lam lam) =
              f_δ p * (∑ lam : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p lam lam) +
              ((3 : ℝ) / 2) * Real.sqrt (curvNormSq4 g4 0 p + δ) *
                (∑ lam : Fin 4, admObserverVec4 g4 p lam * pderivE4 lam (curvNormSq4 g4 0) p) := by
          have hpt_lam : ∀ lam : Fin 4,
              covDerivVec4 g4 (fun q mu => f_δ q * admObserverVec4 g4 q mu) p lam lam =
                f_δ p * covDerivVec4 g4 (admObserverVec4 g4) p lam lam +
                ((3 : ℝ) / 2) * Real.sqrt (curvNormSq4 g4 0 p + δ) *
                  (admObserverVec4 g4 p lam * pderivE4 lam (curvNormSq4 g4 0) p) := by
            intro lam
            unfold covDerivVec4
            have hm_p := pderivE4_mul hfδ_diff (hT_diff lam) lam
            have hr_p := pderivE4_three_halves_reg hS_nn hδ0 hS_diff lam
            change pderivE4 lam (fun q => f_δ q * admObserverVec4 g4 q lam) p + _ = _
            rw [hm_p, hr_p]
            simp only [Fin.sum_univ_four]; ring
          simp_rw [hpt_lam, Finset.sum_add_distrib, ← Finset.mul_sum]
        change |∑ lam : Fin 4, pderivE4 lam (fun q =>
          Real.sqrt (- (g4 q).det) * (f_δ q * admObserverVec4 g4 q lam)) p| ≤ _
        rw [hcov_div, hcov_expand]
        have htr_le : |∑ lam : Fin 4, covDerivVec4 g4 (admObserverVec4 g4) p lam lam| ≤
            2 * windowDeformationMax4 dev Φ s := by
          have h1 := abs_covDiv_unitObserver_le hvac.lorentzian hp_adm hunit
          rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at h1
          have h2 : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ s :=
            le_csSup hH_bdd_s ⟨x, hx, rfl⟩
          linarith
        have hF0_cd : ∀ I : Fin 4 → Fin 4,
            ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 0 q I) (windowAdmOpen4 W) :=
          contDiffOn_iteratedCovRiemannGen4 hU_adm hvac.lorentzian 0 1
            (fun a b => (hg4_cd a b).of_le (by simp))
        have hF0_diff : ∀ I : Fin 4 → Fin 4,
            DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 0 q I) p :=
          fun I => ((hF0_cd I).contDiffAt (hU_adm.mem_nhds hp_adm)).differentiableAt one_ne_zero
        have hdir_T := directional_pderiv_genObserverNormSq4_le hU_adm
          (fun a b => (hg4_cd a b).of_le (WithTop.coe_le_coe.mpr le_top))
          hvac.lorentzian hp_adm hT_diff hunit hF0_diff (admObserverVec4 g4 p)
        rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4,
            (adm_unitObserverMetric4_coord_bounds dev hΛ W hp_cone).2.2.2] at hdir_T
        have hdir_T_le :
            |∑ lam : Fin 4, admObserverVec4 g4 p lam * pderivE4 lam (curvNormSq4 g4 0) p| ≤
              2 * curvNorm4 g4 1 p * curvNorm4 g4 0 p +
                16 * windowDeformationMax4 dev Φ s * curvNormSq4 g4 0 p := by
          have hd' : |∑ lam : Fin 4, admObserverVec4 g4 p lam * pderivE4 lam (curvNormSq4 g4 0) p| ≤
              2 * curvNorm4 g4 1 p * curvNorm4 g4 0 p +
              (4 * (4 : ℝ)) * observerDeformationNorm4 g4 p * (curvNorm4 g4 0 p) ^ 2 := by
            have h1 := hdir_T
            simp only [mul_one] at h1
            exact h1
          rw [curvNorm4_sq g4 0 p hS_nn] at hd'
          have hdef_le : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ s :=
            le_csSup hH_bdd_s ⟨x, hx, rfl⟩
          have hm := mul_le_mul_of_nonneg_right hdef_le hS_nn
          linarith
        obtain ⟨hS0_M, hS1_M, hH_M⟩ := hpt_M s hs x hx
        have hF1_M : curvNorm4 g4 1 p ≤ Real.sqrt (max M₁ 0) := by
          rw [curvNorm4_eq_sqrt]; exact Real.sqrt_le_sqrt hS1_M
        have hsdet_le : Real.sqrt (- (g4 p).det) ≤ Λ * sliceSpatialDensity4 g4 p := by
          rw [hsqrt_det]
          exact mul_le_mul_of_nonneg_right (W.lapse_bounds p hp_cone).2.2 (Real.sqrt_nonneg _)
        have hdens_hi : sliceSpatialDensity4 g4 p ≤ Λ ^ 2 :=
          (sliceSpatialDensity4_bounds dev hΛ W hp_cone).2
        have halg := l3_spacetime_div_pointwise_algebra hΛ hH_s_nn hδ0 hδ1 hS_nn
          (curvNorm4_eq_sqrt g4 0 p) (by rw [curvNorm4_eq_sqrt]; exact Real.sqrt_nonneg _)
          hS0_M hF1_M (Real.sqrt_nonneg _) hsdet_le (Real.sqrt_nonneg _) hdens_hi htr_le hdir_T_le
        have herr_H :
            (Λ ^ 3 * (26 * windowDeformationMax4 dev Φ s *
                (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
              3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ ≤
            (Λ ^ 3 * (26 * max M_H 0 *
                (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
              3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg δ)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hm := mul_le_mul_of_nonneg_right hH_M
            (by positivity : 0 ≤ max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)
          linarith
        linarith
      -- Integrate `hpw_int` over `closedBall 0 (-s)`.
      have hS0_slice_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        hS0_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_adm
      have hS1_slice_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 1 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        hS1_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_adm
      have hdens_slice_c : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_adm
      have hc_cub : ContinuousOn
          (fun x : Vec3 => (curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        (hS0_slice_c.sqrt.pow 3).mul hdens_slice_c
      have hc_prod : ContinuousOn
          (fun x : Vec3 => curvNorm4 g4 1 (mkSpacetimePt4 s x) *
            curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        (hS1_slice_c.sqrt.mul hS0_slice_c).mul hdens_slice_c
      have hint_i1 : IntegrableOn
          (fun x => 26 * Λ * windowDeformationMax4 dev Φ s *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
          (Metric.closedBall (0 : Vec3) (-s)) volume :=
        (continuousOn_const.mul hc_cub).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
      have hint_i2 : IntegrableOn
          (fun x => 3 * Λ *
            (curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
          (Metric.closedBall (0 : Vec3) (-s)) volume :=
        (continuousOn_const.mul hc_prod).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
      let C_int_err : ℝ :=
        (Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
          3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ
      have hint_i3 : IntegrableOn (fun _ : Vec3 => C_int_err)
          (Metric.closedBall (0 : Vec3) (-s)) volume :=
        integrableOn_const (hs := (measure_closedBall_lt_top (μ := (volume : Measure Vec3))).ne)
      have hint_norm := MeasureTheory.norm_integral_le_of_norm_le
        ((hint_i1.add hint_i2).add hint_i3)
        ((ae_restrict_mem measurableSet_closedBall).mono hpw_int)
      rw [Real.norm_eq_abs] at hint_norm
      have ha123 := integral_add (hint_i1.add hint_i2) hint_i3
      have ha12 := integral_add hint_i1 hint_i2
      dsimp only [Pi.add_apply] at hint_norm ha123 ha12
      rw [ha123, ha12, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, setIntegral_const] at hint_norm
      have hcs := closedBall_weighted_cauchy_schwarz3 (ρ := -s)
        (f := fun x => curvNorm4 g4 1 (mkSpacetimePt4 s x))
        (g := fun x => curvNormSq4 g4 0 (mkSpacetimePt4 s x))
        (w := fun x => sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
        hS1_slice_c.sqrt hS0_slice_c hdens_slice_c (fun _ _ => Real.sqrt_nonneg _)
      have hcs_1 :
          (∫ x in Metric.closedBall (0 : Vec3) (-s),
            (curvNorm4 g4 1 (mkSpacetimePt4 s x)) ^ 2 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) =
          sliceCurvEnergySq4 g4 1 s := by
        unfold sliceCurvEnergySq4
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
        have hp_adm := hslice_adm x hx
        rw [curvNorm4_sq g4 1 _
          (genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm _ hp_adm).2.1 _)]
      have hcs_2 :
          Real.sqrt
            (∫ x in Metric.closedBall (0 : Vec3) (-s),
              (curvNormSq4 g4 0 (mkSpacetimePt4 s x)) ^ 2 *
                sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) =
          sliceQuadCurvL24 g4 0 0 s := by
        unfold sliceQuadCurvL24
        congr 1
        exact setIntegral_congr_fun measurableSet_closedBall fun x _ => by ring
      rw [hcs_1, hcs_2] at hcs
      have hvol_le : (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-s)) ≤ V_R :=
        MeasureTheory.measureReal_mono (Metric.closedBall_subset_closedBall hs_le_R)
          (measure_closedBall_lt_top (μ := (volume : Measure Vec3))).ne
      have hint_err_le :
          ((volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-s))) • C_int_err ≤
            ((Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
              3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * V_R) * Real.sqrt δ := by
        rw [smul_eq_mul]
        dsimp [C_int_err]
        have hm := mul_le_mul_of_nonneg_right hvol_le
          (by positivity : 0 ≤ (Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
            3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ)
        linarith [show V_R * ((Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
            3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * Real.sqrt δ) =
          ((Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
            3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * V_R) * Real.sqrt δ by ring]
      have hint_final :
          |∫ x in Metric.closedBall (0 : Vec3) (-s),
              ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x)| ≤
            26 * Λ * windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s +
            3 * Λ * (sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) +
            ((Λ ^ 3 * (26 * max M_H 0 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) +
              3 * Real.sqrt (max M₁ 0) * Real.sqrt (max M₀ 0))) * V_R) * Real.sqrt δ := by
        have hcs_m := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 3 * Λ)
        dsimp only [sliceCurvL34, sliceCurvEnergy4] at hint_norm hcs_m ⊢
        linarith
      -- (b) Lateral surface bound on `S²`.
      have hpw_surf : ∀ om : Metric.sphere (0 : Vec3) 1,
          ‖J_δ 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
              ∑ i : Fin 3, (om : Vec3) i *
                J_δ (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3)))‖ ≤
            3 * Λ ^ 5 * (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 +
            3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
        intro om
        rw [Real.norm_eq_abs]
        let q := mkSpacetimePt4 s ((-s) • (om : Vec3))
        have hq_ball : (-s) • (om : Vec3) ∈ Metric.closedBall (0 : Vec3) (-s) := by
          have hom1 : ‖(om : Vec3)‖ = 1 := by simp
          simp [Metric.mem_closedBall, norm_smul, abs_of_neg hs_neg, hom1]
        have hq_cone : q ∈ shrinkingCone4 R := hmaps_cone s hs _ hq_ball
        have hq_adm : q ∈ windowAdmOpen4 W := hslice_adm _ hq_ball
        have hS_nn : 0 ≤ curvNormSq4 g4 0 q :=
          genObserverNormSq4_nonneg hvac.lorentzian hq_adm (hpt_adm q hq_adm).2.1 _
        have hfac : J_δ 0 q + ∑ i : Fin 3, (om : Vec3) i * J_δ (spatialIdx4 i) q =
            (Real.sqrt (- (g4 q).det) * f_δ q) *
              (admObserverVec4 g4 q 0 +
                ∑ i : Fin 3, (om : Vec3) i * admObserverVec4 g4 q (spatialIdx4 i)) := by
          dsimp [J_δ]; simp only [Fin.sum_univ_three]; ring
        change |J_δ 0 q + ∑ i : Fin 3, (om : Vec3) i * J_δ (spatialIdx4 i) q| ≤ _
        rw [hfac, abs_mul]
        have hfδ_nn : 0 ≤ f_δ q := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hfδ_nn)]
        obtain ⟨_, hlat_b, _, hT_norm⟩ := adm_unitObserverMetric4_coord_bounds dev hΛ W hq_cone
        have hT_lat : |admObserverVec4 g4 q 0 +
            ∑ i : Fin 3, (om : Vec3) i * admObserverVec4 g4 q (spatialIdx4 i)| ≤ 3 * Λ ^ 2 := by
          have hb := hlat_b (admObserverVec4 g4 q) om
          rwa [hT_norm, mul_one] at hb
        have hsdet_q : Real.sqrt (- (g4 q).det) ≤ Λ ^ 3 := by
          rw [(hpt_adm q hq_adm).2.2]
          have hn_le := (W.lapse_bounds q hq_cone).2.2
          have hd_le := (sliceSpatialDensity4_bounds dev hΛ W hq_cone).2
          calc admLapse4 g4 q * sliceSpatialDensity4 g4 q
              ≤ Λ * Λ ^ 2 := mul_le_mul hn_le hd_le (Real.sqrt_nonneg _) hΛ_pos.le
            _ = Λ ^ 3 := by ring
        obtain ⟨_, hfδ_reg⟩ := sqrt_add_reg_bounds hS_nn hδ0 hδ1
        have hS0_M := (hpt_M s hs _ hq_ball).1
        have hF0_M : Real.sqrt (curvNormSq4 g4 0 q) ≤ Real.sqrt (max M₀ 0) :=
          Real.sqrt_le_sqrt hS0_M
        have hfδ_le : f_δ q ≤ (curvNorm4 g4 0 q) ^ 3 +
            (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
          dsimp [f_δ]; rw [curvNorm4_eq_sqrt]
          have herr : curvNormSq4 g4 0 q + 2 * Real.sqrt (curvNormSq4 g4 0 q) + 2 ≤
              max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by linarith
          have hm := mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg δ)
          linarith
        have hm1 : (Real.sqrt (- (g4 q).det) * f_δ q) *
            |admObserverVec4 g4 q 0 +
              ∑ i : Fin 3, (om : Vec3) i * admObserverVec4 g4 q (spatialIdx4 i)| ≤
            (Λ ^ 3 * f_δ q) * (3 * Λ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsdet_q hfδ_nn) hT_lat
            (abs_nonneg _) (mul_nonneg (by positivity) hfδ_nn)
        have hm2 := mul_le_mul_of_nonneg_left hfδ_le (by positivity : 0 ≤ 3 * Λ ^ 5)
        linarith [show (Λ ^ 3 * f_δ q) * (3 * Λ ^ 2) = 3 * Λ ^ 5 * f_δ q by ring,
                  show 3 * Λ ^ 5 * ((curvNorm4 g4 0 q) ^ 3 +
                      (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ) =
                    3 * Λ ^ 5 * (curvNorm4 g4 0 q) ^ 3 +
                    3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ by ring]
      let c_smul : Metric.sphere (0 : Vec3) 1 → Vec3 := fun om => (-s) • (om : Vec3)
      have hc_smul : Continuous c_smul :=
        (continuous_const : Continuous fun _ : Metric.sphere (0 : Vec3) 1 => -s).smul
          continuous_subtype_val
      have hmap_c : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 s ((-s) • (om : Vec3))) :=
        (continuous_mkSpacetimePt4_slice s).comp hc_smul
      have hmem_c : ∀ om : Metric.sphere (0 : Vec3) 1,
          mkSpacetimePt4 s ((-s) • (om : Vec3)) ∈ windowAdmOpen4 W := by
        intro om
        refine hslice_adm ((-s) • (om : Vec3)) ?_
        have hom1 : ‖(om : Vec3)‖ = 1 := by simp
        simp [Metric.mem_closedBall, norm_smul, abs_of_neg hs_neg, hom1]
      have hcub_sph_c : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3) := by
        simp_rw [curvNorm4_eq_sqrt]
        exact ((hS0_cd.continuousOn.comp_continuous hmap_c hmem_c).sqrt).pow 3
      have hint_sph1 : Integrable
          (fun om : Metric.sphere (0 : Vec3) 1 =>
            3 * Λ ^ 5 * (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3)
          sphereMeasure3 :=
        (continuous_const.mul hcub_sph_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      let C_sph_err : ℝ := 3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ
      have hint_sph2 : Integrable (fun _ : Metric.sphere (0 : Vec3) 1 => C_sph_err) sphereMeasure3 :=
        continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsurf_norm := MeasureTheory.norm_integral_le_of_norm_le (hint_sph1.add hint_sph2)
        (Eventually.of_forall hpw_surf)
      rw [Real.norm_eq_abs] at hsurf_norm
      have hsph_add := integral_add hint_sph1 hint_sph2
      dsimp only [Pi.add_apply] at hsurf_norm hsph_add
      rw [hsph_add, MeasureTheory.integral_const_mul, integral_const, smul_eq_mul] at hsurf_norm
      have htrace := sliceCurvL34_sphere_trace_le dev hΛ W ⟨by linarith [hs.1], hs_neg⟩
      have hs2_le_R2 : (-s) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_R 2
      have hsurf_final :
          |(-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
              (J_δ 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
                ∑ i : Fin 3, (om : Vec3) i *
                  J_δ (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3))))
              ∂sphereMeasure3| ≤
            81 * Λ ^ 8 * (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
              sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) +
            (3 * Λ ^ 5 * R ^ 2 * sphereMeasure3.real Set.univ *
              (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (-s))]
        have hm1 := mul_le_mul_of_nonneg_left hsurf_norm (sq_nonneg (-s))
        have hm2 := mul_le_mul_of_nonneg_left htrace (by positivity : 0 ≤ 3 * Λ ^ 5)
        have hm3 := mul_le_mul_of_nonneg_right hs2_le_R2
          (mul_nonneg (by positivity : 0 ≤ sphereMeasure3.real Set.univ)
            (by positivity : 0 ≤ C_sph_err))
        dsimp only [C_sph_err] at hm1 hm3
        linarith [show (-s) ^ 2 * (3 * Λ ^ 5 * ∫ om : Metric.sphere (0 : Vec3) 1,
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 ∂sphereMeasure3 +
              sphereMeasure3.real Set.univ *
                (3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ)) =
            3 * Λ ^ 5 * ((-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) +
            (-s) ^ 2 * (sphereMeasure3.real Set.univ *
              (3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ)) by ring,
          show 3 * Λ ^ 5 * (27 * Λ ^ 3 *
              (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
                sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s)) =
            81 * Λ ^ 8 *
              (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
                sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) by ring,
          show R ^ 2 * (sphereMeasure3.real Set.univ *
              (3 * Λ ^ 5 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ)) =
            (3 * Λ ^ 5 * R ^ 2 * sphereMeasure3.real Set.univ *
              (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ by ring]
      -- Combine interior + lateral bounds (`26 Λ + 81 Λ⁸ ≤ 115 Λ⁸`).
      have hΛ1_le_8 : Λ ≤ Λ ^ 8 := by
        have h7 : (1 : ℝ) ≤ Λ ^ 7 := one_le_pow₀ hΛ_ge1
        have hm := mul_le_mul_of_nonneg_left h7 hΛ_pos.le
        linarith [show Λ * Λ ^ 7 = Λ ^ 8 by ring]
      have hZ_nn : 0 ≤ sliceCurvL34 g4 s := sliceCurvL34_nonneg g4 s
      have hQ_nn : 0 ≤ sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hinvZ_nn : 0 ≤ (-s)⁻¹ * sliceCurvL34 g4 s :=
        mul_nonneg (inv_nonneg.mpr hs_pos.le) hZ_nn
      have hHZ_nn : 0 ≤ windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s :=
        mul_nonneg hH_s_nn hZ_nn
      have hup_HZ : 26 * Λ * windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s ≤
          26 * Λ ^ 8 * (windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s) := by
        have hm := mul_le_mul_of_nonneg_right hΛ1_le_8 hHZ_nn
        linarith
      have hup_Q : 3 * Λ * (sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) ≤
          3 * Λ ^ 8 * (sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) := by
        have hm := mul_le_mul_of_nonneg_right hΛ1_le_8 hQ_nn
        linarith
      have htri_sub := abs_sub
        (∫ x in Metric.closedBall (0 : Vec3) (-s),
          ∑ lam : Fin 4, pderivE4 lam (J_δ lam) (mkSpacetimePt4 s x))
        ((-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
          (J_δ 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
            ∑ i : Fin 3, (om : Vec3) i *
              J_δ (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ∂sphereMeasure3)
      dsimp only [G₀, B_slab]
      have hextra1 : 0 ≤ 34 * Λ ^ 8 * ((-s)⁻¹ * sliceCurvL34 g4 s) :=
        mul_nonneg (by positivity) hinvZ_nn
      have hextra2 : 0 ≤ 8 * Λ ^ 8 * (windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s) :=
        mul_nonneg (by positivity) hHZ_nn
      have hextra3 : 0 ≤ 31 * Λ ^ 8 * (sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) :=
        mul_nonneg (by positivity) hQ_nn
      linarith
    -- Integrate `|Z'_δ(s)| ≤ G₀(s) + B_slab * √δ` across `[t₁, t₂]` via clamped antitone primitives.
    let clampI : ℝ → ℝ := fun s => max t₁ (min s t₂)
    have hclamp_cont : Continuous clampI := continuous_const.max (continuous_id.min continuous_const)
    have hclamp_mem : ∀ s : ℝ, clampI s ∈ Icc t₁ t₂ := fun s =>
      ⟨le_max_left _ _, max_le ht₁₂ (min_le_right _ _)⟩
    have hclamp_id : ∀ s ∈ Icc t₁ t₂, clampI s = s := fun s hs => by
      dsimp [clampI]; rw [min_eq_left hs.2, max_eq_right hs.1]
    let G_ext : ℝ → ℝ := fun s => G₀ (clampI s) + B_slab * Real.sqrt δ
    have hG_ext_cont : Continuous G_ext :=
      (hG₀_cont.comp_continuous hclamp_cont hclamp_mem).add continuous_const
    let I_G : ℝ → ℝ := fun v => ∫ u in t₁..v, G_ext u
    have hIG_deriv : ∀ s : ℝ, HasDerivAt I_G (G_ext s) s := fun s =>
      intervalIntegral.integral_hasDerivAt_right (hG_ext_cont.intervalIntegrable t₁ s)
        (hG_ext_cont.stronglyMeasurableAtFilter volume (nhds s)) hG_ext_cont.continuousAt
    have hZ_δ_cont : ContinuousOn Z_δ (Icc t₁ t₂) := by
      intro s hs
      obtain ⟨_, hd, _⟩ := hZ_δ_deriv s hs
      exact hd.continuousAt.continuousWithinAt
    have hIG_cont : ContinuousOn I_G (Icc t₁ t₂) :=
      (continuous_iff_continuousAt.mpr fun s => (hIG_deriv s).continuousAt).continuousOn
    choose Z'_fn hZ'_hd hZ'_le using fun s : Icc t₁ t₂ => hZ_δ_deriv s.1 s.2
    let d1_fn : ℝ → ℝ := fun s =>
      if hs : s ∈ Icc t₁ t₂ then Z'_fn ⟨s, hs⟩ - G_ext s else 0
    let d2_fn : ℝ → ℝ := fun s =>
      if hs : s ∈ Icc t₁ t₂ then - Z'_fn ⟨s, hs⟩ - G_ext s else 0
    have hd1 : ∀ s ∈ Ioo t₁ t₂,
        HasDerivAt (fun u => Z_δ u - I_G u) (d1_fn s) s ∧ d1_fn s ≤ 0 := by
      intro s hs
      have hs_cc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
      dsimp only [d1_fn]
      rw [dite_eq_left_of_eq_true (eq_true hs_cc)]
      refine ⟨(hZ'_hd ⟨s, hs_cc⟩).sub (hIG_deriv s), ?_⟩
      dsimp [G_ext]; rw [hclamp_id s hs_cc]
      linarith [(abs_le.mp (hZ'_le ⟨s, hs_cc⟩)).2]
    have hd2 : ∀ s ∈ Ioo t₁ t₂,
        HasDerivAt (fun u => - Z_δ u - I_G u) (d2_fn s) s ∧ d2_fn s ≤ 0 := by
      intro s hs
      have hs_cc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
      dsimp only [d2_fn]
      rw [dite_eq_left_of_eq_true (eq_true hs_cc)]
      refine ⟨(hZ'_hd ⟨s, hs_cc⟩).neg.sub (hIG_deriv s), ?_⟩
      dsimp [G_ext]; rw [hclamp_id s hs_cc]
      linarith [(abs_le.mp (hZ'_le ⟨s, hs_cc⟩)).1]
    have h_anti1 : AntitoneOn (fun s => Z_δ s - I_G s) (Icc t₁ t₂) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) (hZ_δ_cont.sub hIG_cont)
        (by rw [interior_Icc]; exact fun s hs => (hd1 s hs).1.hasDerivWithinAt)
        (by rw [interior_Icc]; exact fun s hs => (hd1 s hs).2)
    have h_anti2 : AntitoneOn (fun s => - Z_δ s - I_G s) (Icc t₁ t₂) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) (hZ_δ_cont.neg.sub hIG_cont)
        (by rw [interior_Icc]; exact fun s hs => (hd2 s hs).1.hasDerivWithinAt)
        (by rw [interior_Icc]; exact fun s hs => (hd2 s hs).2)
    have hle1 := h_anti1 ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
    have hle2 := h_anti2 ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
    have hIG_t1 : I_G t₁ = 0 := by dsimp [I_G]; exact intervalIntegral.integral_same
    have hIG_t2 : I_G t₂ = (∫ s in t₁..t₂, G₀ s) + B_slab * (t₂ - t₁) * Real.sqrt δ := by
      dsimp [I_G, G_ext]
      have hcongr : ∫ u in t₁..t₂, (G₀ (clampI u) + B_slab * Real.sqrt δ) =
          ∫ u in t₁..t₂, (G₀ u + B_slab * Real.sqrt δ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ht₁₂] at hu
        rw [hclamp_id u hu]
      rw [hcongr,
          intervalIntegral.integral_add
            ((hG₀_cont.mono (by rw [Set.uIcc_of_le ht₁₂])).intervalIntegrable)
            (continuous_const.intervalIntegrable (μ := (volume : Measure ℝ)) t₁ t₂),
          intervalIntegral.integral_const, smul_eq_mul]
      ring
    dsimp only at hle1 hle2
    rw [hIG_t1, hIG_t2] at hle1 hle2
    have hZδ_diff : |Z_δ t₂ - Z_δ t₁| ≤
        (∫ s in t₁..t₂, G₀ s) + B_slab * (t₂ - t₁) * Real.sqrt δ := by
      rw [abs_le]; constructor <;> linarith
    -- Endpoint comparison `0 ≤ Z_δ(t) - Z(t) ≤ B_cap * √δ` for `t ∈ [t₁, t₂]`.
    have hcap_err : ∀ s ∈ Icc t₁ t₂, |Z_δ s - sliceCurvL34 g4 s| ≤ B_cap * Real.sqrt δ := by
      intro s hs
      have hs_le_R : -s ≤ R := by linarith [hs.1]
      have hslice_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          mkSpacetimePt4 s x ∈ windowAdmOpen4 W :=
        fun x hx => hcone_sub (hmaps_cone s hs x hx)
      have hJ0_eq : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          J_δ 0 (mkSpacetimePt4 s x) =
            f_δ (mkSpacetimePt4 s x) * sliceSpatialDensity4 g4 (mkSpacetimePt4 s x) := by
        intro x hx
        have hp_adm : mkSpacetimePt4 s x ∈ windowAdmOpen4 W := hslice_adm x hx
        have hn_pos : 0 < admLapse4 g4 (mkSpacetimePt4 s x) := (hpt_adm _ hp_adm).1
        have hsqrt_det : Real.sqrt (- (g4 (mkSpacetimePt4 s x)).det) =
            admLapse4 g4 (mkSpacetimePt4 s x) * sliceSpatialDensity4 g4 (mkSpacetimePt4 s x) :=
          (hpt_adm _ hp_adm).2.2
        dsimp [J_δ, admObserverVec4]
        rw [hsqrt_det]
        field_simp [hn_pos.ne']
      have hS0_slice_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        hS0_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_adm
      have hdens_slice_c : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hslice_adm
      have hint1 : IntegrableOn (fun x => J_δ 0 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) volume :=
        ((hJ_δ_cd 0).continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn
          hslice_adm).integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
      have hint2 : IntegrableOn
          (fun x => (curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) volume :=
        ((hS0_slice_c.sqrt.pow 3).mul hdens_slice_c).integrableOn_compact
          (isCompact_closedBall (0 : Vec3) (-s))
      dsimp only [Z_δ, sliceCurvL34]
      rw [← integral_sub hint1 hint2]
      have hpw_cap : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          ‖J_δ 0 (mkSpacetimePt4 s x) -
              (curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
                sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)‖ ≤
            (Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ := by
        intro x hx
        rw [Real.norm_eq_abs, hJ0_eq x hx]
        let p := mkSpacetimePt4 s x
        have hp_cone : p ∈ shrinkingCone4 R := hmaps_cone s hs x hx
        have hp_adm : p ∈ windowAdmOpen4 W := hslice_adm x hx
        have hS_nn : 0 ≤ curvNormSq4 g4 0 p :=
          genObserverNormSq4_nonneg hvac.lorentzian hp_adm (hpt_adm p hp_adm).2.1 _
        have hge : (curvNorm4 g4 0 p) ^ 3 ≤ f_δ p := by
          dsimp [f_δ]; rw [curvNorm4_eq_sqrt]
          have h1 : (Real.sqrt (curvNormSq4 g4 0 p)) ^ 3 =
              curvNormSq4 g4 0 p * Real.sqrt (curvNormSq4 g4 0 p) := by
            calc (Real.sqrt (curvNormSq4 g4 0 p)) ^ 3
                = (Real.sqrt (curvNormSq4 g4 0 p)) ^ 2 * Real.sqrt (curvNormSq4 g4 0 p) := by ring
              _ = curvNormSq4 g4 0 p * Real.sqrt (curvNormSq4 g4 0 p) := by rw [Real.sq_sqrt hS_nn]
          rw [h1]
          exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
            (Real.sqrt_nonneg _) (by linarith)
        obtain ⟨_, hfδ_reg⟩ := sqrt_add_reg_bounds hS_nn hδ0 hδ1
        have hS0_M := (hpt_M s hs x hx).1
        have hF0_M : Real.sqrt (curvNormSq4 g4 0 p) ≤ Real.sqrt (max M₀ 0) :=
          Real.sqrt_le_sqrt hS0_M
        have hle : f_δ p - (curvNorm4 g4 0 p) ^ 3 ≤
            (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ := by
          dsimp [f_δ]; rw [curvNorm4_eq_sqrt]
          have herr : curvNormSq4 g4 0 p + 2 * Real.sqrt (curvNormSq4 g4 0 p) + 2 ≤
              max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2 := by linarith
          have hm := mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg δ)
          linarith
        have hsub_eq : f_δ p * sliceSpatialDensity4 g4 p -
            (curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p =
            (f_δ p - (curvNorm4 g4 0 p) ^ 3) * sliceSpatialDensity4 g4 p := by ring
        have hdens_nn : 0 ≤ sliceSpatialDensity4 g4 p := Real.sqrt_nonneg _
        rw [hsub_eq, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hge) hdens_nn)]
        have hd_hi := (sliceSpatialDensity4_bounds dev hΛ W hp_cone).2
        have hm := mul_le_mul hle hd_hi (Real.sqrt_nonneg _) (by positivity)
        linarith [show ((max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * Real.sqrt δ) * Λ ^ 2 =
          (Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ by ring]
      have hnb := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Vec3))
        (s := Metric.closedBall (0 : Vec3) (-s))
        (measure_closedBall_lt_top (μ := (volume : Measure Vec3)))
        (C := (Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ) hpw_cap
      rw [Real.norm_eq_abs] at hnb
      have hvol_le : (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) (-s)) ≤ V_R :=
        MeasureTheory.measureReal_mono (Metric.closedBall_subset_closedBall hs_le_R)
          (measure_closedBall_lt_top (μ := (volume : Measure Vec3))).ne
      have hm := mul_le_mul_of_nonneg_left hvol_le
        (by positivity : 0 ≤ (Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ)
      dsimp only [B_cap]
      linarith [show ((Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2)) * Real.sqrt δ) * V_R =
        (Λ ^ 2 * (max M₀ 0 + 2 * Real.sqrt (max M₀ 0) + 2) * V_R) * Real.sqrt δ by ring]
    have hc1 := hcap_err t₁ ⟨le_rfl, ht₁₂⟩
    have hc2 := hcap_err t₂ ⟨ht₁₂, le_rfl⟩
    have hsplit : sliceCurvL34 g4 t₂ - sliceCurvL34 g4 t₁ =
        (Z_δ t₂ - Z_δ t₁) - (Z_δ t₂ - sliceCurvL34 g4 t₂) + (Z_δ t₁ - sliceCurvL34 g4 t₁) := by
      ring
    have habs1 := abs_add_le ((Z_δ t₂ - Z_δ t₁) - (Z_δ t₂ - sliceCurvL34 g4 t₂))
      (Z_δ t₁ - sliceCurvL34 g4 t₁)
    have habs2 := abs_sub (Z_δ t₂ - Z_δ t₁) (Z_δ t₂ - sliceCurvL34 g4 t₂)
    rw [hsplit]
    linarith
  -- Send `δ = (n + 1)⁻¹ ↓ 0` and pull `115 * Λ ^ 8` out of `∫ G₀`.
  have hδ_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_t : Tendsto
      (fun n : ℕ => (∫ s in t₁..t₂, G₀ s) +
        (B_slab * (t₂ - t₁) + 2 * B_cap) * Real.sqrt (((n : ℝ) + 1)⁻¹))
      atTop (nhds (∫ s in t₁..t₂, G₀ s)) := by
    simpa [Real.sqrt_zero, mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_seq.sqrt))
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_t
    (Eventually.of_forall fun n : ℕ =>
      hreg (((n : ℝ) + 1)⁻¹)
        (inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  dsimp only [G₀] at hlim
  rwa [intervalIntegral.integral_const_mul] at hlim

/-- **Short-Slab `L³` Supremum Bound (Equation (2))**:
On any short slab `[t_a, t_b] ⊆ [-R, 0)` of length `l = t_b - t_a > 0` at dyadic scale `d > 0`
satisfying `l ≤ 2 d`, `∀ s ∈ [t_a, t_b], d / 2 ≤ -s`,
`(l ∫_{t_a}^{t_b} H(s)² ds) ≤ η²` (`η ≥ 0`), and `115 Λ⁸ η ≤ 1 / 2`, we have
`sup_{s ∈ [t_a, t_b]} Z(s) ≤ (2 + 920 Λ⁸) * (A / l + X) * Y`,
where `A = sup_{[t_a, t_b]} w₀`, `X = sup_{[t_a, t_b]} w₁`, and
`Y = √(l ∫_{t_a}^{t_b} sliceCurvL4Pow4 g4 s ds)`. -/
theorem sliceCurvL34_short_slab_sup_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t_a t_b d η : ℝ} (hta : -R ≤ t_a) (htab : t_a < t_b) (htb : t_b < 0)
    (hd : 0 < d) (hl_le : t_b - t_a ≤ 2 * d)
    (hscale : ∀ s ∈ Icc t_a t_b, d / 2 ≤ -s)
    (hη_nn : 0 ≤ η)
    (hH2_int : (t_b - t_a) * (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η ^ 2)
    (hη_small : (115 * Λ ^ 8) * η ≤ (1 : ℝ) / 2) :
    let g4 := dev.pullbackMetric Φ
    let l := t_b - t_a
    let A := sSup ((sliceCurvEnergy4 g4 0) '' Icc t_a t_b)
    let X := sSup ((sliceCurvEnergy4 g4 1) '' Icc t_a t_b)
    let Y := Real.sqrt (l * ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s)
    ∀ t ∈ Icc t_a t_b,
      sliceCurvL34 g4 t ≤ (2 + 920 * Λ ^ 8) * (A / l + X) * Y := by
  intro g4 l A X Y
  have hl_pos : 0 < l := sub_pos.mpr htab
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hr_pos : 0 < -t_b := neg_pos.mpr htb
  have hr_le : -t_b ≤ R := by linarith
  have hI_sub : Icc t_a t_b ⊆ Icc (-R) (-(-t_b)) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI_ne : (Icc t_a t_b).Nonempty := nonempty_Icc.mpr htab.le
  obtain ⟨hH_cont_full, hH_nn_full, _⟩ := continuousOn_windowDeformationMax4 dev W hr_pos hr_le
  have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) (Icc t_a t_b) := hH_cont_full.mono hI_sub
  have hZ_cont : ContinuousOn (sliceCurvL34 g4) (Icc t_a t_b) :=
    (continuousOn_sliceCurvL34 dev W hr_pos hr_le).mono hI_sub
  have hw0_cont : ContinuousOn (sliceCurvEnergy4 g4 0) (Icc t_a t_b) :=
    (continuousOn_sliceCurvEnergy4 dev hΛ W 0 hr_pos hr_le).mono hI_sub
  have hw1_cont : ContinuousOn (sliceCurvEnergy4 g4 1) (Icc t_a t_b) :=
    (continuousOn_sliceCurvEnergy4 dev hΛ W 1 hr_pos hr_le).mono hI_sub
  have hq00_cont : ContinuousOn (sliceQuadCurvL24 g4 0 0) (Icc t_a t_b) :=
    (continuousOn_sliceQuadCurvL24 dev W 0 0 hr_pos hr_le).mono hI_sub
  have hw0_bdd : BddAbove ((sliceCurvEnergy4 g4 0) '' Icc t_a t_b) :=
    (isCompact_Icc.image_of_continuousOn hw0_cont).bddAbove
  have hw1_bdd : BddAbove ((sliceCurvEnergy4 g4 1) '' Icc t_a t_b) :=
    (isCompact_Icc.image_of_continuousOn hw1_cont).bddAbove
  have hZ_bdd : BddAbove ((sliceCurvL34 g4) '' Icc t_a t_b) :=
    (isCompact_Icc.image_of_continuousOn hZ_cont).bddAbove
  let Z_star : ℝ := sSup ((sliceCurvL34 g4) '' Icc t_a t_b)
  have hA_nn : 0 ≤ A := le_trans (Real.sqrt_nonneg _)
    (le_csSup hw0_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
  have hX_nn : 0 ≤ X := le_trans (Real.sqrt_nonneg _)
    (le_csSup hw1_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
  have hZ_star_nn : 0 ≤ Z_star := le_trans (sliceCurvL34_nonneg g4 t_a)
    (le_csSup hZ_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
  -- `∫_{t_a}^{t_b} H(s) ds ≤ η` and `∫_{t_a}^{t_b} sliceQuadCurvL24 g4 0 0 s ds ≤ Y` via `interval_cauchy_schwarz`.
  have hint_H_le : (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) ≤ η := by
    have hcs := interval_cauchy_schwarz htab.le (f := fun _ => (1 : ℝ))
      (g := windowDeformationMax4 dev Φ) continuousOn_const hH_cont
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [← Real.sqrt_mul hl_pos.le] at hcs
    rw [← Real.sqrt_sq hη_nn]
    exact le_trans hcs (Real.sqrt_le_sqrt hH2_int)
  have hint_Q_le : (∫ s in t_a..t_b, sliceQuadCurvL24 g4 0 0 s) ≤ Y := by
    have hcs := interval_cauchy_schwarz htab.le (f := fun _ => (1 : ℝ))
      (g := sliceQuadCurvL24 g4 0 0) continuousOn_const hq00_cont
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      sliceQuadCurvL24_zero_zero_sq] at hcs
    rw [← Real.sqrt_mul hl_pos.le] at hcs
    exact hcs
  -- `∫_{t_a}^{t_b} Z(s) ds ≤ A * Y`.
  have hint_Z_le : (∫ s in t_a..t_b, sliceCurvL34 g4 s) ≤ A * Y := by
    have hmono : (∫ s in t_a..t_b, sliceCurvL34 g4 s) ≤
        ∫ s in t_a..t_b, A * sliceQuadCurvL24 g4 0 0 s := by
      refine intervalIntegral.integral_mono_on htab.le
        ((hZ_cont.mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable)
        (((continuousOn_const.mul hq00_cont).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable)
        fun s hs => ?_
      have h1 := sliceCurvL34_le_energy_mul_quadL2 dev W (t := s)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 : sliceCurvEnergy4 g4 0 s ≤ A := le_csSup hw0_bdd ⟨s, hs, rfl⟩
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left hint_Q_le hA_nn)
  -- Pick a minimum-value time `t_min ∈ [t_a, t_b]` for `Z`: `Z(t_min) ≤ (A / l) * Y`.
  obtain ⟨t_min, ht_min_mem, ht_min_isMin⟩ := isCompact_Icc.exists_isMinOn hI_ne hZ_cont
  have hZ_min_le : sliceCurvL34 g4 t_min ≤ (A / l) * Y := by
    have h1 : l * sliceCurvL34 g4 t_min ≤ ∫ s in t_a..t_b, sliceCurvL34 g4 s := by
      have hm := intervalIntegral.integral_mono_on htab.le
        (continuous_const.intervalIntegrable (μ := (volume : Measure ℝ)) t_a t_b)
        ((hZ_cont.mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable)
        fun s hs => ht_min_isMin hs
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    have h2 : l * sliceCurvL34 g4 t_min ≤ A * Y := le_trans h1 hint_Z_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hl_pos]
    linarith
  -- Bound the full slab variation integral on `[t_a, t_b]`.
  let V_fn : ℝ → ℝ := fun s =>
    ((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
      sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s
  have hV_cont : ContinuousOn V_fn (Icc t_a t_b) := by
    have hinv_c : ContinuousOn (fun s : ℝ => (-s)⁻¹) (Icc t_a t_b) :=
      continuousOn_id.neg.inv₀ fun s hs => ne_of_gt (by dsimp; linarith [hs.2])
    exact ((hinv_c.add hH_cont).mul hZ_cont).add (hw1_cont.mul hq00_cont)
  have hV_nn : ∀ s ∈ Icc t_a t_b, 0 ≤ V_fn s := fun s hs => by
    dsimp [V_fn]
    have hs_pos : 0 < -s := by linarith [hs.2]
    refine add_nonneg
      (mul_nonneg (add_nonneg (inv_nonneg.mpr hs_pos.le) (hH_nn_full s (hI_sub hs)))
        (sliceCurvL34_nonneg g4 s))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hint_V_le :
      (∫ s in t_a..t_b, V_fn s) ≤ (4 * (A / l) + X) * Y + η * Z_star := by
    have hpw_V : ∀ s ∈ Icc t_a t_b,
        V_fn s ≤ (2 / d) * sliceCurvL34 g4 s +
          windowDeformationMax4 dev Φ s * Z_star +
          X * sliceQuadCurvL24 g4 0 0 s := by
      intro s hs
      dsimp [V_fn]
      have hsc := hscale s hs
      have hinv_le : (-s)⁻¹ ≤ 2 / d := by
        have hd2_pos : 0 < d / 2 := half_pos hd
        have h1 := inv_anti₀ hd2_pos hsc
        simpa [one_div_div] using h1
      have hZ_le : sliceCurvL34 g4 s ≤ Z_star := le_csSup hZ_bdd ⟨s, hs, rfl⟩
      have hw1_le : sliceCurvEnergy4 g4 1 s ≤ X := le_csSup hw1_bdd ⟨s, hs, rfl⟩
      have hm1 := mul_le_mul_of_nonneg_right hinv_le (sliceCurvL34_nonneg g4 s)
      have hm2 := mul_le_mul_of_nonneg_left hZ_le (hH_nn_full s (hI_sub hs))
      have hm3 := mul_le_mul_of_nonneg_right hw1_le
        (by unfold sliceQuadCurvL24; exact Real.sqrt_nonneg _ : 0 ≤ sliceQuadCurvL24 g4 0 0 s)
      linarith
    have hi1 : IntervalIntegrable (fun s => (2 / d) * sliceCurvL34 g4 s) volume t_a t_b :=
      ((continuousOn_const.mul hZ_cont).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s => windowDeformationMax4 dev Φ s * Z_star) volume t_a t_b :=
      ((hH_cont.mul continuousOn_const).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
    have hi3 : IntervalIntegrable (fun s => X * sliceQuadCurvL24 g4 0 0 s) volume t_a t_b :=
      ((continuousOn_const.mul hq00_cont).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
    have hm_int := intervalIntegral.integral_mono_on htab.le
      ((hV_cont.mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable)
      ((hi1.add hi2).add hi3) hpw_V
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul] at hm_int
    have h2d_le_4l : 2 / d ≤ 4 / l := by
      rw [div_le_div_iff₀ hd hl_pos]; linarith
    have hY_nn : 0 ≤ Y := by dsimp [Y]; exact Real.sqrt_nonneg _
    have hZ_term : (2 / d) * (∫ s in t_a..t_b, sliceCurvL34 g4 s) ≤ 4 * (A / l) * Y := by
      have hm_a := mul_le_mul_of_nonneg_left hint_Z_le (by positivity : (0 : ℝ) ≤ 2 / d)
      have hm_b := mul_le_mul_of_nonneg_right h2d_le_4l (mul_nonneg hA_nn hY_nn)
      have hrw : (4 / l) * (A * Y) = 4 * (A / l) * Y := by ring
      linarith
    have hH_term : (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) * Z_star ≤ η * Z_star :=
      mul_le_mul_of_nonneg_right hint_H_le hZ_star_nn
    have hQ_term : X * (∫ s in t_a..t_b, sliceQuadCurvL24 g4 0 0 s) ≤ X * Y :=
      mul_le_mul_of_nonneg_left hint_Q_le hX_nn
    linarith
  -- Bidirectional variation from `t_min` to any `t ∈ [t_a, t_b]`.
  have hpt_Z : ∀ t ∈ Icc t_a t_b,
      sliceCurvL34 g4 t ≤
        (1 + 460 * Λ ^ 8) * (A / l + X) * Y + ((1 : ℝ) / 2) * Z_star := by
    intro t ht
    have hsub_int_le : ∀ u v : ℝ, t_a ≤ u → u ≤ v → v ≤ t_b →
        (∫ s in u..v, V_fn s) ≤ ∫ s in t_a..t_b, V_fn s := by
      intro u v hu huv hv
      have hVi : ∀ x y : ℝ, t_a ≤ x → x ≤ y → y ≤ t_b → IntervalIntegrable V_fn volume x y := by
        intro x y hx hxy hy
        refine (hV_cont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hxy]
        exact fun s hs => ⟨le_trans hx hs.1, le_trans hs.2 hy⟩
      have h1 : ∫ s in t_a..t_b, V_fn s =
          ((∫ s in t_a..u, V_fn s) + (∫ s in u..v, V_fn s)) + (∫ s in v..t_b, V_fn s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hVi t_a u le_rfl hu (le_trans huv hv))
              (hVi u v hu huv hv),
            intervalIntegral.integral_add_adjacent_intervals (hVi t_a v le_rfl (le_trans hu huv) hv)
              (hVi v t_b (le_trans hu huv) hv le_rfl)]
      have hnn_l : 0 ≤ ∫ s in t_a..u, V_fn s :=
        intervalIntegral.integral_nonneg hu fun s hs => hV_nn s ⟨hs.1, le_trans hs.2 (le_trans huv hv)⟩
      have hnn_r : 0 ≤ ∫ s in v..t_b, V_fn s :=
        intervalIntegral.integral_nonneg hv fun s hs => hV_nn s ⟨le_trans (le_trans hu huv) hs.1, hs.2⟩
      linarith
    have hvar : |sliceCurvL34 g4 t - sliceCurvL34 g4 t_min| ≤
        115 * Λ ^ 8 * ∫ s in t_a..t_b, V_fn s := by
      by_cases hle : t_min ≤ t
      · have h1 := sliceCurvL34_abs_sub_le dev hR hΛ W (le_trans hta ht_min_mem.1) hle
          (lt_of_le_of_lt ht.2 htb)
        exact le_trans h1 (mul_le_mul_of_nonneg_left
          (hsub_int_le t_min t ht_min_mem.1 hle ht.2) (by positivity))
      · have hle' : t ≤ t_min := le_of_not_ge hle
        rw [abs_sub_comm]
        have h1 := sliceCurvL34_abs_sub_le dev hR hΛ W (le_trans hta ht.1) hle'
          (lt_of_le_of_lt ht_min_mem.2 htb)
        exact le_trans h1 (mul_le_mul_of_nonneg_left
          (hsub_int_le t t_min ht.1 hle' ht_min_mem.2) (by positivity))
    have hdiff_le : sliceCurvL34 g4 t ≤ sliceCurvL34 g4 t_min +
        115 * Λ ^ 8 * ∫ s in t_a..t_b, V_fn s := by
      linarith [(abs_le.mp hvar).2]
    have hm_V := mul_le_mul_of_nonneg_left hint_V_le (by positivity : 0 ≤ 115 * Λ ^ 8)
    have hm_η := mul_le_mul_of_nonneg_right hη_small hZ_star_nn
    have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
    have hextra_X : 0 ≤ 345 * Λ ^ 8 * X * Y :=
      mul_nonneg (mul_nonneg (by positivity) hX_nn) hY_nn
    have hextra_1 : 0 ≤ X * Y := mul_nonneg hX_nn hY_nn
    linarith [hZ_min_le,
      show 115 * Λ ^ 8 * ((4 * (A / l) + X) * Y + η * Z_star) =
        460 * Λ ^ 8 * (A / l) * Y + 115 * Λ ^ 8 * X * Y + ((115 * Λ ^ 8) * η) * Z_star by ring,
      show (1 + 460 * Λ ^ 8) * (A / l + X) * Y =
        (A / l) * Y + X * Y + 460 * Λ ^ 8 * (A / l) * Y + 460 * Λ ^ 8 * X * Y by ring]
  -- Absorb `(1 / 2) * Z_star` by taking `sSup` on `Icc t_a t_b`.
  have hZ_star_bound : Z_star ≤
      (1 + 460 * Λ ^ 8) * (A / l + X) * Y + ((1 : ℝ) / 2) * Z_star := by
    refine csSup_le (hI_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hpt_Z t ht
  have hZ_star_final : Z_star ≤ (2 + 920 * Λ ^ 8) * (A / l + X) * Y := by
    linarith
  intro t ht
  exact le_trans (le_csSup hZ_bdd ⟨t, ht, rfl⟩) hZ_star_final

end TruthMines.VacuumShrinkingEndContinuation
end
