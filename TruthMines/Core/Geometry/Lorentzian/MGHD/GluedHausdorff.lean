module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.MaximalCommon
public import TruthMines.Core.Geometry.Lorentzian.MGHD.GluedManifold
public import TruthMines.Core.Geometry.Lorentzian.MGHD.BoundaryExtension
import TruthMines.Core.Geometry.Lorentzian.MGHD.NormalConeMatch
import TruthMines.Core.Geometry.Lorentzian.MGHD.HarmonicMatching
import TruthMines.Core.Geometry.Lorentzian.MGHD.HarmonicPullback
import TruthMines.Core.Geometry.Lorentzian.MGHD.GluedExtension
import TruthMines.Core.Geometry.Lorentzian.MGHD.CausalCompactness

/-!
# Hausdorffness of the maximal common-subdevelopment gluing

Given a maximal common globally hyperbolic subdevelopment `C : CommonSubdev D₁ D₂`
of two vacuum globally hyperbolic 4D developments, `GluedSpace C` is Hausdorff.

If `GluedSpace C` failed to be Hausdorff, `frontier_pair_of_not_t2` yields a
frontier pair `(p₁, p₂)` in the closure of the graph of `C.map`, lying in either
the chronological future or the chronological past of the initial hypersurface.
Reversing time orientation and the unit normal (`CommonSubdev.timeReverse`) handles
the past case. In the future case, `normal_charts_past_cone_eq` produces a minimal
frontier pair `(r₁, r₂)` with matching Gaussian normal coordinates on the punctured
past null cone. Solving perturbed harmonic coordinate wave equations
(`HarmonicMatching`) so that the two harmonic coordinate maps agree along the past
slice and past cone, pulling back the harmonic vacuum Einstein wave equation along
`u₁` (`HarmonicPullback`) so that `exact_hyperboloid_spacelike` holds with zero
curvature error, and bootstrapping `quasilinear_wave_eq_on_sublevel` up a slightly
enlarged hyperboloid cap produces a local isometry on an open neighborhood of the
closed cap around `r₁`. Gluing via `common_extension_of_hyperboloid_isometry` extends
`C` past `r₁`, contradicting maximality.

References:
- Y. Choquet-Bruhat and R. Geroch, *Global aspects of the Cauchy problem in
  general relativity*, Comm. Math. Phys. 14 (1969), 329–335.
- H. Ringström, *The Cauchy Problem in General Relativity*, Ch. 16.
- J. Sbierski, *On the existence of a maximal Cauchy development for the
  Einstein equations: a dezornification*, Ann. Henri Poincaré 17 (2016), 301–329.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (splitChart)

universe uM uX uS

section SmoothHelpers

/-- Standard basis expansion in `Vec4`. -/
private theorem vec4_eq_sum_single (v : Vec4) :
    v = ∑ k : Fin 4, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext r
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For a maximal-atlas chart `c` on a 4D manifold, `(mfderiv c (c.symm q)).inverse`
equals `mfderiv c.symm q` on `c.target`. -/
private theorem inverse_mfderiv_chart_eq_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    {q : Vec4} (hq : q ∈ c.target) (v : Vec4) :
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c (c.symm q)).inverse v =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c.symm q v := by
  have hA := AtlasChart.deriv_invertible c hc (c.map_target hq)
  have h1 := mfderiv_comp_apply q
    ((contMDiffAt_of_mem_maximalAtlas hc (c.map_target hq)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)) v
  have hev : (c : M → Vec4) ∘ c.symm =ᶠ[𝓝 q] _root_.id :=
    Filter.mem_of_superset (c.open_target.mem_nhds hq) fun x hx => c.right_inv hx
  rw [hev.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)), mfderiv_id] at h1
  exact hA.injective ((hA.self_apply_inverse v).trans h1)

/-- Evaluate `AtlasChart.metricInChart` directly via `mfderiv c.symm q`. -/
private theorem metricInChart_apply_eq_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : PseudoRiemannianMetric 𝓘(ℝ, Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    {q : Vec4} (hq : q ∈ c.target) (v w : Vec4) :
    AtlasChart.metricInChart G c q v w =
      G.form (c.symm q)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c.symm q v)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c.symm q w) := by
  change G.form (c.symm q)
    ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c (c.symm q)).inverse v)
    ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c (c.symm q)).inverse w) = _
  rw [inverse_mfderiv_chart_eq_symm c hc hq v, inverse_mfderiv_chart_eq_symm c hc hq w]

/-- Continuity of the spatial projection `Vec4 → Vec3`. -/
private lemma splitChart_symm_zero (t : ℝ) (x : Vec3) : (splitChart.symm (t, x)) 0 = t := by
  rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time, splitChart.apply_symm_apply]

private lemma splitChart_symm_succ (t : ℝ) (x : Vec3) (i : Fin 3) : (splitChart.symm (t, x)) i.succ = x i := by
  rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space, splitChart.apply_symm_apply]

private theorem spacePart_continuous : Continuous (fun _y => (splitChart _y).2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp
    (continuous_pi fun i : Fin 3 => (EuclideanSpace.proj i.succ).continuous)

/-- Smoothness of a finite product of `ContDiffOn` scalar functions. -/
private theorem contDiffOn_finset_prod {ι : Type*} {s : Finset ι} {f : ι → Vec4 → ℝ}
    {U : Set Vec4} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun y => ∏ i ∈ s, f i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)) : ContDiffOn ℝ ∞ (fun _ : Vec4 => (1 : ℝ)) U)
  | @insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
      funext fun y => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Entrywise smoothness of the inverse of a smooth matrix-valued map where `det ≠ 0`. -/
private theorem contDiffOn_matrix_inv_entry {U : Set Vec4} (oU : IsOpen U)
    {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun y => M y i j) U)
    (hdet : ∀ y ∈ U, (M y).det ≠ 0) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => (M y)⁻¹ a b) U := by
  have hdet_sm : ContDiffOn ℝ ∞ (fun y => (M y).det) U := by
    have heq : (fun y => (M y).det) = fun y => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, M y (σ i) i := funext fun y => by
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_finset_prod fun i _ => hM (σ i) i)
  have hadj_sm : ContDiffOn ℝ ∞ (fun y => (M y).adjugate a b) U := by
    have heq : (fun y => (M y).adjugate a b) = fun y => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4,
          (if σ i = b then (Pi.single a (1 : ℝ) : Fin 4 → ℝ) i else M y (σ i) i) := funext fun y => by
      simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      by_cases h : σ i = b
      · rw [h, Matrix.updateRow_self, ite_eq_left rfl]
      · rw [Matrix.updateRow_ne h, ite_eq_right h]
    rw [heq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_finset_prod fun i _ => ?_)
    by_cases h : σ i = b
    · simp only [ite_eq_left h]; exact contDiffOn_const
    · simp only [ite_eq_right h]; exact hM (σ i) i
  have hformula : (fun y => (M y)⁻¹ a b) = fun y => (M y).det⁻¹ * (M y).adjugate a b := funext fun y => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [hformula]
  exact fun y hy => ((hdet_sm.contDiffAt (oU.mem_nhds hy)).inv (hdet y hy) |>.mul
    (hadj_sm.contDiffAt (oU.mem_nhds hy))).contDiffWithinAt

/-- Smoothness of the contracted Christoffel coefficient `B y α = g^{pr}(y) Γ^α_{pr}(y)`. -/
private theorem harmonic_B_smooth
    {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    {U : Set Vec4} (hU_sub : U ⊆ c.target)
    (hinv_sm : ∀ p r : Fin 4, ContDiffOn ℝ ∞ (fun y => (metricMatInChart G.toPseudoRiemannianMetric c y)⁻¹ p r) U)
    (α : Fin 4) :
    ContDiffOn ℝ ∞ (fun y =>
      ∑ p : Fin 4, ∑ r : Fin 4, (metricMatInChart G.toPseudoRiemannianMetric c y)⁻¹ p r *
        (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D (c.symm y)
          (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) α) U := by
  have hsym_sm := (AtlasChart.metricSymbol_smooth G.toPseudoRiemannianMetric D hmet htor c hc).mono hU_sub
  refine ContDiffOn.sum fun p _ => ContDiffOn.sum fun r _ => (hinv_sm p r).mul ?_
  have heq : EqOn
      (fun y => (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D (c.symm y)
        (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) α)
      (fun y => (AtlasChart.connectionSymbol (Module.finBasis ℝ Vec4) c D (c.symm y)
        (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) α) U := fun y hy => by
    have hp := c.map_target (hU_sub hy)
    dsimp only
    rw [AtlasChart.connectionSymbol_apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c hc D hp,
      AtlasChart.connectionSymbol_apply (Module.finBasis ℝ Vec4) c hc D hp]
  refine ContDiffOn.congr ?_ heq
  let ev : (Vec4 →L[ℝ] Vec4 →L[ℝ] Vec4) →L[ℝ] ℝ :=
    (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.apply ℝ Vec4 (EuclideanSpace.single r 1)).comp
        (ContinuousLinearMap.apply ℝ (Vec4 →L[ℝ] Vec4) (EuclideanSpace.single p 1)))
  exact ev.contDiff.comp_contDiffOn hsym_sm

/-- Two-sided uniqueness for a linear homogeneous wave equation on an open spatial
disk slab `{y | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax}` when the Cauchy data
vanish on the open disk `{splitChart.symm (t₀, x) | x ∈ Metric.ball 0 r₀}`. Reduces directly to
`linear_wave_zero_both_sides` by translating to each target point `(0, x)`. -/
private theorem linear_wave_zero_on_disk
    {t₀ δmax r₀ δ₁ : ℝ} (_hδmax : 0 < δmax)
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ < δmax / 32) (h2δ₁_lt : 2 * δ₁ < r₀)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {v : Vec4 → ℝ}
    (hA_sm : ∀ a b, ContDiffOn ℝ 1 (fun y => A y a b) {y | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax})
    (hA_sym : ∀ y, |y 0 - t₀| < δmax → ‖(splitChart y).2‖ < r₀ + δmax → (A y).IsSymm)
    (hA_close : ∀ y, |y 0 - t₀| < δmax → ‖(splitChart y).2‖ < r₀ + δmax → ∀ a b : Fin 4,
      |A y a b - minkowskiMat a b| ≤ 1 / 64)
    (hB_cont : ∀ a, ContinuousOn (fun y => B y a) {y | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax})
    (hv_sm : ContDiffOn ℝ 2 v {y | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax})
    (hwave : ∀ y, |y 0 - t₀| < δmax → ‖(splitChart y).2‖ < r₀ + δmax →
      ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet v _pd_y b)) y a =
        ∑ a : Fin 4, B y a * chartJet v y a)
    (hinit : ∀ x ∈ Metric.ball (0 : Vec3) r₀,
      v (splitChart.symm (t₀, x)) = 0 ∧ chartJet v (splitChart.symm (t₀, x)) 0 = 0) :
    ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ x : Vec3,
      (∑ i : Fin 3, (x i) ^ 2) < (r₀ - 2 * |t - t₀|) ^ 2 →
      v (splitChart.symm (t, x)) = 0 := by
  let S : Set Vec4 := {y | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax}
  have oS : IsOpen S :=
    (isOpen_Iio.preimage ((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).abs).inter
      (isOpen_Iio.preimage (continuous_norm.comp spacePart_continuous))
  intro t ht x hx
  by_cases ht0 : t = t₀
  · subst ht0
    have hnx : ‖x‖ < r₀ := by
      have hsq : ‖x‖ ^ 2 < r₀ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using hx
      nlinarith [norm_nonneg x]
    exact (hinit x (by simpa [Metric.mem_ball, dist_zero_right] using hnx)).1
  have habs_pos : 0 < |t - t₀| := abs_pos.2 (sub_ne_zero.2 ht0)
  have habs_le : |t - t₀| ≤ δ₁ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos_rhs : 0 < r₀ - 2 * |t - t₀| := by linarith
  have hnx_lt : ‖x‖ < r₀ - 2 * |t - t₀| := by
    have hsq : ‖x‖ ^ 2 < (r₀ - 2 * |t - t₀|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hx
    nlinarith [norm_nonneg x]
  let gap : ℝ := (r₀ - 2 * |t - t₀|) - ‖x‖
  have hgap : 0 < gap := sub_pos.2 hnx_lt
  let r_loc : ℝ := min (δmax / 16) (2 * |t - t₀| + gap / 2)
  have hr_pos : 0 < r_loc := lt_min (by linarith) (by linarith)
  have h2t_lt : 2 * |t - t₀| < r_loc := lt_min (by linarith) (by linarith)
  let shift : Vec4 := splitChart.symm (0, x)
  let U : Set Vec4 := (fun y => y + shift) ⁻¹' S
  have oU : IsOpen U := (continuous_id.add continuous_const).isOpen_preimage S oS
  have hadd_pack (s : ℝ) (z : Vec3) : splitChart.symm (s, z) + shift = splitChart.symm (s, (x + z)) := by
    apply splitChart.injective; rw [map_add, splitChart.apply_symm_apply, splitChart.apply_symm_apply, splitChart.apply_symm_apply]; exact Prod.ext (by simp) (by simp [add_comm])
  have hbig : ∀ s ∈ Icc (t₀ - |t - t₀|) (t₀ + |t - t₀|), ∀ z : Vec3,
      (∀ j : Fin 3, z j ∈ Icc (-r_loc) r_loc) → splitChart.symm (s, z) ∈ U := fun s hs z hz => by
    change splitChart.symm (s, z) + shift ∈ S
    rw [hadd_pack]
    refine ⟨?_, ?_⟩
    · rw [splitChart_symm_zero]
      have : |s - t₀| ≤ |t - t₀| := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith
    · rw [splitChart.apply_symm_apply]
      have hnz : ‖z‖ ≤ 2 * r_loc := by
        have hsq : ‖z‖ ^ 2 ≤ (2 * r_loc) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have : ∑ i : Fin 3, ‖z i‖ ^ 2 ≤ 3 * r_loc ^ 2 := by
            calc ∑ i : Fin 3, ‖z i‖ ^ 2
                ≤ ∑ _i : Fin 3, r_loc ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [Real.norm_eq_abs]; have := abs_le.2 (hz i); nlinarith [abs_nonneg (z i)]
              _ = 3 * r_loc ^ 2 := by simp
          nlinarith
        nlinarith [norm_nonneg z]
      have hr1 : r_loc ≤ δmax / 16 := min_le_left _ _
      have hr2 : ‖x‖ + r_loc < r₀ := by
        have : r_loc ≤ 2 * |t - t₀| + gap / 2 := min_le_right _ _
        dsimp only [gap] at this; linarith
      calc ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
        _ ≤ ‖x‖ + 2 * r_loc := by linarith
        _ < r₀ + δmax := by linarith
  have hpd_shift (f : Vec4 → ℝ) (y : Vec4) (a : Fin 4) :
      chartJet (fun z => f (z + shift)) y a = chartJet f (y + shift) a := by
    change fderiv ℝ (fun z => f (z + shift)) y (EuclideanSpace.single a 1) = _
    rw [fderiv_comp_add_right]; rfl
  have hzero := linear_wave_zero_both_sides oU habs_pos hr_pos h2t_lt
    (A := fun y => A (y + shift)) (B := fun y => B (y + shift)) (v := fun y => v (y + shift))
    hbig
    (fun a b => (hA_sm a b).comp (contDiff_id.add contDiff_const).contDiffOn fun _ h => h)
    (fun y hy => hA_sym _ hy.1 hy.2)
    (fun y hy => hA_close _ hy.1 hy.2)
    (fun a => (hB_cont a).comp (continuous_id.add continuous_const).continuousOn fun _ h => h)
    (hv_sm.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h => h)
    (fun y hy => by
      have hpd2 (a b : Fin 4) :
          chartJet ((fun _pd_y => chartJet (fun z => v (z + shift)) _pd_y b)) y a =
            chartJet ((fun _pd_y => chartJet v _pd_y b)) (y + shift) a := by
        have heq : (fun _pd_y => chartJet (fun z => v (z + shift)) _pd_y b) = fun z => chartJet v (z + shift) b :=
          funext fun z => hpd_shift v z b
        rw [heq]; exact hpd_shift (fun w => chartJet v w b) y a
      simp_rw [hpd2, hpd_shift]
      exact hwave _ hy.1 hy.2)
    (fun z hz => by
      have hnz : ‖z‖ ≤ r_loc := by
        have hsq : ‖z‖ ^ 2 ≤ r_loc ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hz
        nlinarith [norm_nonneg z]
      have hxz : x + z ∈ Metric.ball (0 : Vec3) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hr2 : r_loc ≤ 2 * |t - t₀| + gap / 2 := min_le_right _ _
        calc ‖x + z‖ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
          _ ≤ ‖x‖ + r_loc := by linarith
          _ < r₀ := by dsimp only [gap] at hr2; linarith
      rw [hpd_shift, hadd_pack]
      exact hinit (x + z) hxz)
    t ⟨by linarith [(abs_le.1 (le_refl |t - t₀|)).1], by linarith [(abs_le.1 (le_refl |t - t₀|)).2]⟩ 0
    (by simp; nlinarith)
  simpa [hadd_pack] using hzero

/-- A local isometry between two maximal-atlas charts with identical coordinate metric
preserves the coordinate Christoffel symbols. -/
private theorem connectionSymbol_eq_of_isometry_charts
    {M₁ M₂ : Type uM}
    [TopologicalSpace M₁] [ChartedSpace Vec4 M₁] [IsManifold 𝓘(ℝ, Vec4) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold 𝓘(ℝ, Vec4) ∞ M₂]
    (G₁ : LorentzianMetric 𝓘(ℝ, Vec4) M₁) (G₂ : LorentzianMetric 𝓘(ℝ, Vec4) M₂)
    (D₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M₁ → Type _))
    (D₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M₂ → Type _))
    (hmet₁ : G₁.toPseudoRiemannianMetric.Compatible D₁) (htor₁ : D₁.torsion = 0)
    (hmet₂ : G₂.toPseudoRiemannianMetric.Compatible D₂) (htor₂ : D₂.torsion = 0)
    (c₁ : OpenPartialHomeomorph M₁ Vec4) (hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M₁)
    (c₂ : OpenPartialHomeomorph M₂ Vec4) (hc₂ : c₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M₂)
    {W : Set Vec4} (oW : IsOpen W) (hW₁ : W ⊆ c₁.target) (hW₂ : W ⊆ c₂.target)
    (heq : ∀ z ∈ W, AtlasChart.metricInChart G₁.toPseudoRiemannianMetric c₁ z =
      AtlasChart.metricInChart G₂.toPseudoRiemannianMetric c₂ z)
    {y : Vec4} (hy : y ∈ W) (u v : Vec4) :
    AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₁ D₁ (c₁.symm y) u v =
      AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₂ D₂ (c₂.symm y) u v := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hB₁ := AtlasChart.metricInChart_invertible G₁.toPseudoRiemannianMetric c₁ hc₁ (hW₁ hy)
  have hBeq : AtlasChart.metricInChart G₁.toPseudoRiemannianMetric c₁ y =
      AtlasChart.metricInChart G₂.toPseudoRiemannianMetric c₂ y := heq y hy
  have hfeq : fderiv ℝ (AtlasChart.metricInChart G₁.toPseudoRiemannianMetric c₁) y =
      fderiv ℝ (AtlasChart.metricInChart G₂.toPseudoRiemannianMetric c₂) y :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (oW.mem_nhds hy) heq)
  apply hB₁.injective
  apply ContinuousLinearMap.ext
  intro w
  have hp₁ := c₁.map_target (hW₁ hy)
  have hp₂ := c₂.map_target (hW₂ hy)
  have hf₁ : AtlasChart.field c₁ (AtlasChart.connectionSymbol b c₁ D₁ (c₁.symm y) u v) (c₁.symm y) =
      D₁ (AtlasChart.field c₁ u) (c₁.symm y) (AtlasChart.field c₁ v (c₁.symm y)) := by
    apply (AtlasChart.deriv_invertible c₁ hc₁ hp₁).injective
    rw [AtlasChart.push_field c₁ hc₁ _ hp₁]
    exact AtlasChart.connectionSymbol_apply b c₁ hc₁ D₁ hp₁ u v
  have hf₂ : AtlasChart.field c₂ (AtlasChart.connectionSymbol b c₂ D₂ (c₂.symm y) u v) (c₂.symm y) =
      D₂ (AtlasChart.field c₂ u) (c₂.symm y) (AtlasChart.field c₂ v (c₂.symm y)) := by
    apply (AtlasChart.deriv_invertible c₂ hc₂ hp₂).injective
    rw [AtlasChart.push_field c₂ hc₂ _ hp₂]
    exact AtlasChart.connectionSymbol_apply b c₂ hc₂ D₂ hp₂ u v
  have h1 : (AtlasChart.metricInChart G₁.toPseudoRiemannianMetric c₁ y
      (AtlasChart.connectionSymbol b c₁ D₁ (c₁.symm y) u v)) w =
      G₁.form (c₁.symm y) (D₁ (AtlasChart.field c₁ u) (c₁.symm y) (AtlasChart.field c₁ v (c₁.symm y)))
        (AtlasChart.field c₁ w (c₁.symm y)) := by
    change G₁.form (c₁.symm y) (AtlasChart.field c₁ _ (c₁.symm y)) (AtlasChart.field c₁ w (c₁.symm y)) = _
    rw [hf₁]
  have h2 : (AtlasChart.metricInChart G₁.toPseudoRiemannianMetric c₁ y
      (AtlasChart.connectionSymbol b c₂ D₂ (c₂.symm y) u v)) w =
      G₂.form (c₂.symm y) (D₂ (AtlasChart.field c₂ u) (c₂.symm y) (AtlasChart.field c₂ v (c₂.symm y)))
        (AtlasChart.field c₂ w (c₂.symm y)) := by
    rw [hBeq]
    change G₂.form (c₂.symm y) (AtlasChart.field c₂ _ (c₂.symm y)) (AtlasChart.field c₂ w (c₂.symm y)) = _
    rw [hf₂]
  have hk₁ := AtlasChart.koszul c₁ hc₁ G₁.toPseudoRiemannianMetric D₁ hmet₁ htor₁ hp₁ v u w
  have hk₂ := AtlasChart.koszul c₂ hc₂ G₂.toPseudoRiemannianMetric D₂ hmet₂ htor₂ hp₂ v u w
  rw [AtlasChart.metricRate_chart G₁.toPseudoRiemannianMetric c₁ hc₁ (hW₁ hy),
    AtlasChart.metricRate_chart G₁.toPseudoRiemannianMetric c₁ hc₁ (hW₁ hy),
    AtlasChart.metricRate_chart G₁.toPseudoRiemannianMetric c₁ hc₁ (hW₁ hy)] at hk₁
  rw [AtlasChart.metricRate_chart G₂.toPseudoRiemannianMetric c₂ hc₂ (hW₂ hy),
    AtlasChart.metricRate_chart G₂.toPseudoRiemannianMetric c₂ hc₂ (hW₂ hy),
    AtlasChart.metricRate_chart G₂.toPseudoRiemannianMetric c₂ hc₂ (hW₂ hy)] at hk₂
  rw [hfeq] at hk₁
  linarith

/-- Two timelike vectors in a Lorentzian tangent space cannot be orthogonal. -/
private theorem timelike_pair_ne_zero
    {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (p : M)
    {t u : TangentSpace 𝓘(ℝ, Vec4) p}
    (ht : G.form p t t < 0) (hu : G.form p u u < 0) :
    G.form p t u ≠ 0 := by
  intro hz
  obtain ⟨t₀, ht₀, hpos⟩ := G.index_one p
  let α : ℝ := G.form p t₀ t
  let β : ℝ := G.form p t₀ u
  have hα_ne : α ≠ 0 := fun hα => by
    have ht_ne : t ≠ 0 := fun h => by simp [h] at ht
    linarith [hpos t hα ht_ne]
  let w : TangentSpace 𝓘(ℝ, Vec4) p := α • u - β • t
  have hw_orth : G.form p t₀ w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, α, β]; ring
  have hw_nn : 0 ≤ G.form p w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos w hw_orth hw).le
  have hexp : G.form p w w = α ^ 2 * G.form p u u + β ^ 2 * G.form p t t := by
    have hsym : G.form p u t = 0 := by rw [G.symmetric]; exact hz
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hz, hsym]
    ring
  nlinarith [sq_pos_of_ne_zero hα_ne, sq_nonneg β]

end SmoothHelpers

section MetricChange

/-- Pullback identity for `metricMatInChart` under a smooth coordinate diffeomorphism
`u` on `Vec4`: in `c' = c.trans u` coordinates, `g'(u y) = Jinvᵀ * g(y) * Jinv` and
`(g'(u y))⁻¹ = J * g(y)⁻¹ * Jᵀ`, where `J = (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u y)`. -/
private theorem metricMatInChart_change
    {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (u : OpenPartialHomeomorph Vec4 Vec4)
    (hu_sm : ContDiffOn ℝ ∞ (u : Vec4 → Vec4) u.source)
    (hu_smi : ContDiffOn ℝ ∞ (u.symm : Vec4 → Vec4) u.target)
    (hu_sub : u.source ⊆ c.target)
    (hclose : ∀ y ∈ u.source, ‖fderiv ℝ (u : Vec4 → Vec4) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4)
    {y : Vec4} (hy : y ∈ u.source) :
    let c' := c.trans u
    let J := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ (u : Vec4 → Vec4) y)
    let Jinv := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ (u : Vec4 → Vec4) y).inverse
    let g := metricMatInChart G.toPseudoRiemannianMetric c y
    let g' := metricMatInChart G.toPseudoRiemannianMetric c' (u y)
    Jinv * J = 1 ∧ J * Jinv = 1 ∧
      g' = Jinvᵀ * g * Jinv ∧ g'⁻¹ = J * g⁻¹ * Jᵀ := by
  intro c' J Jinv g g'
  obtain ⟨_, hJK, _⟩ := contDiffOn_fderiv_inverse_of_close u.open_source hu_sm hclose
  have hmul : Jinv * J = 1 ∧ J * Jinv = 1 := by
    have hL : (fderiv ℝ (u : Vec4 → Vec4) y).inverse.comp (fderiv ℝ (u : Vec4 → Vec4) y) =
        ContinuousLinearMap.id ℝ Vec4 :=
      ContinuousLinearMap.ext fun v => (hJK y hy v).2
    have hR : (fderiv ℝ (u : Vec4 → Vec4) y).comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse =
        ContinuousLinearMap.id ℝ Vec4 :=
      ContinuousLinearMap.ext fun v => (hJK y hy v).1
    have hmul_clm (A B : Vec4 →L[ℝ] Vec4) :
        (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (A.comp B) =
          (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm A *
            (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm B :=
      map_mul (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm A B
    have hclm_id :
        (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (ContinuousLinearMap.id ℝ Vec4) = 1 :=
      map_one (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm
    exact ⟨by rw [← hmul_clm, hL, hclm_id], by rw [← hmul_clm, hR, hclm_id]⟩
  have hinv_eq : fderiv ℝ (u.symm : Vec4 → Vec4) (u y) = (fderiv ℝ (u : Vec4 → Vec4) y).inverse := by
    have hdu := (hu_sm.contDiffAt (u.open_source.mem_nhds hy)).differentiableAt (by simp)
    have hds := (hu_smi.contDiffAt (u.open_target.mem_nhds (u.map_source hy))).differentiableAt (by simp)
    have hev : (u.symm : Vec4 → Vec4) ∘ u =ᶠ[𝓝 y] _root_.id :=
      Filter.mem_of_superset (u.open_source.mem_nhds hy) fun z hz => u.left_inv hz
    have hcomp := (fderiv_comp y hds hdu).symm.trans (hev.fderiv_eq.trans fderiv_id)
    have := congrArg (fun L : Vec4 →L[ℝ] Vec4 => L.comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse) hcomp
    have h1 : (fderiv ℝ (u : Vec4 → Vec4) y).comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse =
        ContinuousLinearMap.id ℝ Vec4 :=
      ContinuousLinearMap.ext fun v => (hJK y hy v).1
    calc fderiv ℝ (u.symm : Vec4 → Vec4) (u y)
        = (fderiv ℝ (u.symm : Vec4 → Vec4) (u y)).comp ((fderiv ℝ (u : Vec4 → Vec4) y).comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse) := by
          rw [h1, ContinuousLinearMap.comp_id]
      _ = ((fderiv ℝ (u.symm : Vec4 → Vec4) (u y)).comp (fderiv ℝ (u : Vec4 → Vec4) y)).comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = (ContinuousLinearMap.id ℝ Vec4).comp (fderiv ℝ (u : Vec4 → Vec4) y).inverse := this
      _ = (fderiv ℝ (u : Vec4 → Vec4) y).inverse := ContinuousLinearMap.id_comp _
  have hg'_eq : g' = Jinvᵀ * g * Jinv := by
    ext i j
    have hds := ((hu_smi.contDiffAt (u.open_target.mem_nhds (u.map_source hy))).contMDiffAt).mdifferentiableAt (by simp)
    have hcy : u.symm (u y) = y := u.left_inv hy
    have hdc : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) (u.symm (u y)) := by
      rw [hcy]; exact (contMDiffAt_symm_of_mem_maximalAtlas hc (hu_sub hy)).mdifferentiableAt (by simp)
    have hpush (k : Fin 4) :
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c'.symm : Vec4 → M) (u y) (EuclideanSpace.single k 1) : Vec4) =
          ∑ p : Fin 4, Jinv p k • (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) y (EuclideanSpace.single p 1) : Vec4) := by
      have h1 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c'.symm : Vec4 → M) (u y) (EuclideanSpace.single k 1) : Vec4) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) (u.symm (u y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (u.symm : Vec4 → Vec4) (u y) (EuclideanSpace.single k 1)) : Vec4) :=
        mfderiv_comp_apply (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) (I'' := 𝓘(ℝ, Vec4))
          (f := (u.symm : Vec4 → Vec4)) (g := (c.symm : Vec4 → M))
          (u y) hdc hds (EuclideanSpace.single k 1)
      have h2 : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (u.symm : Vec4 → Vec4) (u y) (EuclideanSpace.single k 1) =
          (fderiv ℝ (u : Vec4 → Vec4) y).inverse (EuclideanSpace.single k 1) :=
        congrArg (fun L : Vec4 →L[ℝ] Vec4 => L (EuclideanSpace.single k 1)) (mfderiv_eq_fderiv.trans hinv_eq)
      rw [h1, h2]
      have hvec : (fderiv ℝ (u : Vec4 → Vec4) y).inverse (EuclideanSpace.single k 1) =
          ∑ p : Fin 4, Jinv p k • EuclideanSpace.single p (1 : ℝ) := by
        have heq (i j : Fin 4) : Jinv i j = ((fderiv ℝ (u : Vec4 → Vec4) y).inverse (EuclideanSpace.single j 1)) i := by
          have h := congrArg (fun T : Vec4 →L[ℝ] Vec4 => (T (EuclideanSpace.single j 1)) i)
            ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ (u : Vec4 → Vec4) y).inverse)
          change (Jinv *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _ at h
          simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply] using h
        simpa [heq] using vec4_eq_sum_single ((fderiv ℝ (u : Vec4 → Vec4) y).inverse (EuclideanSpace.single k 1))
      rw [hvec]
      let Lc : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) (u.symm (u y))
      change Lc (∑ p : Fin 4, Jinv p k • EuclideanSpace.single p (1 : ℝ)) = _
      rw [map_sum]
      have hcg : ∀ {a b : Vec4}, a = b → ∀ (v : Vec4),
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) a v : Vec4) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) b v : Vec4) := by rintro _ _ rfl _; rfl
      exact Finset.sum_congr rfl fun p _ => by
        rw [map_smul]
        exact congrArg (Jinv p k • ·) (hcg hcy (EuclideanSpace.single p 1))
    have hpt_eq : c'.symm (u y) = c.symm y := by change c.symm (u.symm (u y)) = c.symm y; rw [hcy]
    have hc'_atlas : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M :=
      OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c'
        (fun p hp => ((hu_sm.contMDiffOn.contMDiffAt (u.open_source.mem_nhds hp.2)).comp p
          (contMDiffAt_of_mem_maximalAtlas hc hp.1)).contMDiffWithinAt)
        (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hc hz.2).comp z
          (hu_smi.contMDiffOn.contMDiffAt (u.open_target.mem_nhds hz.1))).contMDiffWithinAt)
    have huy_tgt' : u y ∈ c'.target :=
      ⟨u.map_source hy, by change u.symm (u y) ∈ c.target; rw [u.left_inv hy]; exact hu_sub hy⟩
    have hg'_def : g' i j = G.form (c'.symm (u y))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c'.symm : Vec4 → M) (u y) (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c'.symm : Vec4 → M) (u y) (EuclideanSpace.single j 1)) :=
      metricInChart_apply_eq_symm G.toPseudoRiemannianMetric c' hc'_atlas huy_tgt'
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [hg'_def, hpush i, hpush j]
    have hcgG : ∀ {a b : M}, a = b → ∀ (v w : Vec4),
        (G.form a : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) v w = (G.form b : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) v w := by
      rintro _ _ rfl _ _; rfl
    let Bm : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (c.symm y)
    have hGm : ∀ (v w : Vec4), (G.form (c'.symm (u y)) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) v w = Bm v w :=
      hcgG hpt_eq
    have hsum_eq (v w : Fin 4 → Vec4) (a b : Fin 4 → ℝ) :
        Bm (∑ p : Fin 4, a p • v p) (∑ q : Fin 4, b q • w q) =
          ∑ p : Fin 4, ∑ q : Fin 4, a p * b q * Bm (v p) (w q) := by
      have h1 : Bm (∑ p : Fin 4, a p • v p) = ∑ p : Fin 4, a p • Bm (v p) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ => map_smul Bm (a p) (v p)
      rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    change (G.form (c'.symm (u y)) : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) _ _ = _
    refine (hGm _ _).trans ?_
    refine (hsum_eq
      (fun p => mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) y (EuclideanSpace.single p 1))
      (fun q => mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) y (EuclideanSpace.single q 1))
      (fun p => Jinv p i) (fun q => Jinv q j)).trans ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    have hg_def : g p q = Bm
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) y (EuclideanSpace.single p 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c.symm : Vec4 → M) y (EuclideanSpace.single q 1)) :=
      metricInChart_apply_eq_symm G.toPseudoRiemannianMetric c hc (hu_sub hy)
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    rw [hg_def]; ring
  have hg'_inv : g'⁻¹ = J * g⁻¹ * Jᵀ := by
    have hdet : g.det ≠ 0 := metricMatInChart_det_ne_zero G.toPseudoRiemannianMetric c hc (hu_sub hy)
    have hprod : g' * (J * g⁻¹ * Jᵀ) = 1 := by
      rw [hg'_eq]
      calc (Jinvᵀ * g * Jinv) * (J * g⁻¹ * Jᵀ)
          = Jinvᵀ * g * (Jinv * J) * g⁻¹ * Jᵀ := by simp only [Matrix.mul_assoc]
        _ = Jinvᵀ * (g * g⁻¹) * Jᵀ := by rw [hmul.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (J * Jinv)ᵀ := by rw [Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one, Matrix.transpose_mul]
        _ = 1 := by rw [hmul.2, Matrix.transpose_one]
    exact Matrix.inv_eq_right_inv hprod
  exact ⟨hmul.1, hmul.2, hg'_eq, hg'_inv⟩

end MetricChange

section WaveBootstrap

/-- Open-and-closed continuity bootstrap of `quasilinear_wave_eq_on_sublevel` up a
hyperboloid cap `K'`, avoiding any global linearity assumption on `H.pack`. -/
private theorem bootstrap_wave_eq_on_hyperboloid {m : ℕ}
    (H : HarmonicVacuumWaveSystem m)
    {Uy : Set Vec4} (oUy : IsOpen Uy)
    {u₁ : Vec4 → Vec4} (hu₁_sm : ContDiffOn ℝ ∞ u₁ Uy)
    (hclose_u₁ : ∀ y ∈ Uy, ‖fderiv ℝ u₁ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4)
    {g₁_y : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {w₁ w₂ : Vec4 → EuclideanSpace ℝ (Fin m)}
    (hw₁_sm : ContDiffOn ℝ 2 w₁ (u₁ '' Uy)) (hw₂_sm : ContDiffOn ℝ 2 w₂ (u₁ '' Uy))
    (hw₁_dom : ∀ z ∈ u₁ '' Uy, (z, w₁ z) ∈ H.dom)
    (hw₂_dom : ∀ z ∈ u₁ '' Uy, (z, w₂ z) ∈ H.dom)
    (hw₁_eq : ∀ z ∈ u₁ '' Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation H.principal H.source w₁ z)
    (hw₂_eq : ∀ z ∈ u₁ '' Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation H.principal H.source w₂ z)
    (hA_match : ∀ y ∈ Uy,
      let Jinv := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse
      Jinv * H.principal (u₁ y, w₁ (u₁ y)) * Jinvᵀ = (g₁_y y)⁻¹)
    {ε c' τ' R_box : ℝ} (hε : 0 < ε) (hc' : 0 < c') (hτ'_def : τ' ^ 2 = (121 / 100 : ℝ) * c')
    (hτ' : 0 < τ') (hτ'_ε : τ' < ε / 2)
    (hR_gt_hyp : (ε + τ') ^ 2 < R_box ^ 2) (hR_pos : 0 < R_box)
    (hbig_all : ∀ y : Vec4, y 0 ∈ Icc (-ε) (τ' / 2) → (∀ j : Fin 3, y j.succ ∈ Icc (-R_box) R_box) → y ∈ Uy)
    (hK'_sub : {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0} ⊆ Uy)
    (hg_inv : ∀ y ∈ Uy, g₁_y y * (g₁_y y)⁻¹ = 1)
    (hg_sym : ∀ y ∈ Uy, (g₁_y y).IsSymm)
    (hginv_sym : ∀ y ∈ Uy, (g₁_y y)⁻¹.IsSymm)
    (hclose₁_inv : ∀ y ∈ Uy, ∀ i j : Fin 4, |(g₁_y y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64)
    (hgauss₁ : ∀ y ∈ {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0},
      ∀ w : Fin 4 → ℝ, Matrix.toBilin' (g₁_y y) (fun i => y i) w = Matrix.toBilin' minkowskiMat (fun i => y i) w)
    (hinit : ∀ x : Vec3, (∑ i : Fin 3, (x i) ^ 2) - (-ε - τ') ^ 2 + c' ≤ 0 →
      w₁ (u₁ (splitChart.symm ((-ε), x))) = w₂ (u₁ (splitChart.symm ((-ε), x))) ∧
        ∀ k : Fin m, chartJet (fun y => w₁ (u₁ y) k - w₂ (u₁ y) k) (splitChart.symm ((-ε), x)) 0 = 0) :
    ∀ y : Vec4, y 0 ∈ Icc (-ε) (τ' / 2) → (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' < 0 →
      w₁ (u₁ y) = w₂ (u₁ y) := by
  let φ' (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c'
  let K' : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ φ' y ≤ 0}
  obtain ⟨oW, hA_sm, hA_sym, hF_sm, hv₁_eq⟩ :=
    diffeo_pullback_wave H oUy hu₁_sm hclose_u₁ hw₁_sm hw₁_dom hw₁_eq
  obtain ⟨_, _, _, _, hv₂_eq⟩ :=
    diffeo_pullback_wave H oUy hu₁_sm hclose_u₁ hw₂_sm hw₂_dom hw₂_eq
  let Jinv (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse
  let A (z : Vec4 × EuclideanSpace ℝ (Fin m)) : Matrix (Fin 4) (Fin 4) ℝ :=
    Jinv z.1 * H.principal (u₁ z.1, z.2) * (Jinv z.1)ᵀ
  let F (q : Vec4 × EuclideanSpace ℝ (Fin m) × (Fin 4 → EuclideanSpace ℝ (Fin m))) : EuclideanSpace ℝ (Fin m) :=
    let dw' (p : Fin 4) : EuclideanSpace ℝ (Fin m) := ∑ a : Fin 4, Jinv q.1 a p • q.2.2 a
    H.source (u₁ q.1, q.2.1, dw') +
      ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4, A (q.1, q.2.1) a b *
        chartJet ((fun _pd_y => chartJet (fun z => u₁ z c) _pd_y b)) q.1 a) • dw' c
  let W : Set (Vec4 × EuclideanSpace ℝ (Fin m)) := {z | z.1 ∈ Uy ∧ (u₁ z.1, z.2) ∈ H.dom}
  let W_sub : Set (Vec4 × EuclideanSpace ℝ (Fin m)) :=
    W ∩ {z | ∀ i j : Fin 4, |A z i j - minkowskiMat i j| < 1 / 16}
  have oW_sub : IsOpen W_sub := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hev_all : ∀ᶠ w in 𝓝 z, ∀ i j : Fin 4, |A w i j - minkowskiMat i j| < 1 / 16 := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      have hcont := ((hA_sm i j).continuousOn.continuousAt (oW.mem_nhds hz.1)).sub (continuousAt_const (y := minkowskiMat i j)) |>.abs
      exact hcont.eventually (Iio_mem_nhds (hz.2 i j))
    exact Filter.inter_mem (oW.mem_nhds hz.1) hev_all
  have hW_sub_W : W_sub ⊆ W := inter_subset_left
  have hv₁_Wsub (y : Vec4) (hy : y ∈ Uy) : (y, w₁ (u₁ y)) ∈ W_sub := by
    refine ⟨⟨hy, hw₁_dom _ ⟨y, hy, rfl⟩⟩, fun i j => ?_⟩
    have heq : A (y, w₁ (u₁ y)) = (g₁_y y)⁻¹ := hA_match y hy
    rw [heq]
    linarith [hclose₁_inv y hy i j]
  have hA_time (z : Vec4 × EuclideanSpace ℝ (Fin m)) (hz : z ∈ W_sub) : A z 0 0 < 0 := by
    have h := (abs_lt.1 (hz.2 0 0)).2
    have h00 : minkowskiMat 0 0 = -1 := by simp [minkowskiMat]
    linarith
  have hA_space (z : Vec4 × EuclideanSpace ℝ (Fin m)) (hz : z ∈ W_sub) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
      0 < ∑ i : Fin 3, ∑ j : Fin 3, A z i.succ j.succ * v i * v j := by
    have hsum_pos : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hdiff : -(1 / 16 : ℝ) * (∑ i : Fin 3, |v i|) ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, (A z i.succ j.succ - minkowskiMat i.succ j.succ) * v i * v j := by
      have : (∑ i : Fin 3, |v i|) ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, |v i| * |v j| := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hterm : -(1 / 16 : ℝ) * (∑ i : Fin 3, |v i|) ^ 2 =
          ∑ i : Fin 3, ∑ j : Fin 3, (-(1 / 16 : ℝ) * (|v i| * |v j|)) := by
        rw [this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hterm]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h1 : |(A z i.succ j.succ - minkowskiMat i.succ j.succ) * v i * v j| ≤ (1 / 16 : ℝ) * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]
        calc |A z i.succ j.succ - minkowskiMat i.succ j.succ| * |v i| * |v j|
            ≤ (1 / 16) * |v i| * |v j| := by gcongr; exact (hz.2 i.succ j.succ).le
          _ = (1 / 16) * (|v i| * |v j|) := by ring
      linarith [neg_abs_le ((A z i.succ j.succ - minkowskiMat i.succ j.succ) * v i * v j)]
    have hcs : (∑ i : Fin 3, |v i|) ^ 2 ≤ 3 * ∑ i : Fin 3, (v i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) (fun i => |v i|)
      simpa [sq_abs] using h
    have hmink : ∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * v i * v j = ∑ i : Fin 3, (v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [minkowskiMat, sq]
      · intro j _ hji; simp [minkowskiMat, Fin.succ_inj, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsplit : ∑ i : Fin 3, ∑ j : Fin 3, A z i.succ j.succ * v i * v j =
        (∑ i : Fin 3, ∑ j : Fin 3, minkowskiMat i.succ j.succ * v i * v j) +
        (∑ i : Fin 3, ∑ j : Fin 3, (A z i.succ j.succ - minkowskiMat i.succ j.succ) * v i * v j) := by
      simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hv₁_sm : ContDiffOn ℝ 2 (w₁ ∘ u₁) Uy := hw₁_sm.comp (hu₁_sm.of_le (by simp)) (mapsTo_image u₁ Uy)
  have hv₂_sm : ContDiffOn ℝ 2 (w₂ ∘ u₁) Uy := hw₂_sm.comp (hu₁_sm.of_le (by simp)) (mapsTo_image u₁ Uy)
  have hφ'_cont : Continuous φ' :=
    ((continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj i.succ).continuous.pow 2)).sub
      (((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).pow 2)).add continuous_const
  let tTop : ℝ := τ' - √c'
  have hτ'_eq : τ' = (11 / 10 : ℝ) * √c' := by
    have : (τ') ^ 2 = ((11 / 10 : ℝ) * √c') ^ 2 := by rw [hτ'_def]; ring_nf; rw [Real.sq_sqrt hc'.le]
    nlinarith [Real.sqrt_nonneg c']
  have htTop_lt : tTop < τ' / 2 := by have := Real.sqrt_pos.2 hc'; linarith
  have htTop_ge : -ε ≤ tTop := by have := Real.sqrt_pos.2 hc'; linarith
  have hK'_cpt : IsCompact K' := by
    refine (isCompact_closedBall (0 : Vec4) (ε + τ' + (ε + τ') + 1)).of_isClosed_subset
      ((isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter (isClosed_le hφ'_cont continuous_const))
      fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : (y 0) ^ 2 ≤ ε ^ 2 := by nlinarith [hy.1.1, hy.1.2, hτ'_ε, hε]
    have hsp : ∑ i : Fin 3, (y i.succ) ^ 2 ≤ (ε + τ') ^ 2 := by
      have : (y 0 - τ') ^ 2 ≤ (ε + τ') ^ 2 := by nlinarith [hy.1.1, hy.1.2, hτ', hε]
      linarith [hy.2]
    have hn : ‖y‖ ^ 2 = (y 0) ^ 2 + ∑ i : Fin 3, (y i.succ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg y]
  -- Connectedness bootstrap on `Icc (-ε) tTop`.
  let Seq : Set (Icc (-ε) tTop) :=
    {T | ∀ t ∈ Icc (-ε) T.1, ∀ x : Vec3, φ' (splitChart.symm (t, x)) < 0 → w₁ (u₁ (splitChart.symm (t, x))) = w₂ (u₁ (splitChart.symm (t, x)))}
  have hcl : IsClosed Seq := by
    refine IsSeqClosed.isClosed fun seq T hseq hlim t ht x hφ => ?_
    by_cases hlt : t < T.1
    · obtain ⟨n, hn⟩ := ((tendsto_subtype_rng.1 hlim).eventually (Ioi_mem_nhds hlt)).exists
      exact hseq n t ⟨ht.1, hn.le⟩ x hφ
    · have ht_eq : t = T.1 := le_antisymm ht.2 (not_lt.1 hlt)
      subst ht_eq
      let s_n (n : ℕ) : ℝ := (seq n).1
      have hφ_ev : ∀ᶠ n in atTop, φ' (splitChart.symm ((s_n n), x)) < 0 :=
        ((hφ'_cont.comp (splitChart.symm.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto.comp
          (tendsto_subtype_rng.1 hlim)).eventually (Iio_mem_nhds hφ)
      have hpt_U : splitChart.symm (T.1, x) ∈ Uy := hK'_sub ⟨⟨T.2.1, T.2.2.trans htTop_lt.le⟩, hφ.le⟩
      have hev_eq : ∀ᶠ n in atTop, w₁ (u₁ (splitChart.symm ((s_n n), x))) = w₂ (u₁ (splitChart.symm ((s_n n), x))) := by
        filter_upwards [hφ_ev] with n hn
        exact hseq n (s_n n) ⟨(seq n).2.1, le_rfl⟩ x hn
      have htend_p : Tendsto (fun n => splitChart.symm ((s_n n), x)) atTop (𝓝 (splitChart.symm (T.1, x))) :=
        (splitChart.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          (tendsto_subtype_rng.1 hlim)
      have ht1 := (hv₁_sm.continuousOn.continuousAt (oUy.mem_nhds hpt_U)).tendsto.comp htend_p
      have ht2 := (hv₂_sm.continuousOn.continuousAt (oUy.mem_nhds hpt_U)).tendsto.comp htend_p
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev_eq.mono fun _ h => h.symm))
  have hne : Seq.Nonempty := ⟨⟨-ε, le_rfl, htTop_ge⟩, fun t ht x hφ => by
    have : t = -ε := le_antisymm ht.2 ht.1
    subst this; exact (hinit x hφ.le).1⟩
  have hopen : IsOpen Seq := by
    rw [isOpen_iff_mem_nhds]
    intro T hT
    by_cases htop : T.1 = tTop
    · filter_upwards with T'
      intro t ht x hφ
      have hT'_le : T'.1 ≤ T.1 := by linarith [T'.2.2, htop]
      exact hT t ⟨ht.1, ht.2.trans hT'_le⟩ x hφ
    have hT_lt : T.1 < tTop := lt_of_le_of_ne T.2.2 htop
    let C_T : Set Vec4 := {y : Vec4 | y 0 = T.1 ∧ φ' y ≤ 0}
    have hC_T_sub : C_T ⊆ K' := fun y hy => ⟨⟨hy.1 ▸ T.2.1, hy.1 ▸ (hT_lt.le.trans htTop_lt.le)⟩, hy.2⟩
    have hT_init (x : Vec3) (hφ : φ' (splitChart.symm (T.1, x)) ≤ 0) :
        w₁ (u₁ (splitChart.symm (T.1, x))) = w₂ (u₁ (splitChart.symm (T.1, x))) ∧
        ∀ k : Fin m, chartJet (fun y => w₁ (u₁ y) k - w₂ (u₁ y) k) (splitChart.symm (T.1, x)) 0 = 0 := by
      by_cases hT0 : T.1 = -ε
      · rw [hT0] at hφ ⊢; exact hinit x hφ
      have hT_gt : -ε < T.1 := lt_of_le_of_ne T.2.1 (Ne.symm hT0)
      have hpt_U : splitChart.symm (T.1, x) ∈ Uy := hK'_sub ⟨⟨T.2.1, hT_lt.le.trans htTop_lt.le⟩, hφ⟩
      -- For every `t ∈ [-ε, T.1)`, `(t - τ')² > (T.1 - τ')²`, so `φ' (splitChart.symm (t, x)) < φ' (splitChart.symm (T.1, x)) ≤ 0`.
      have hstrict_past (t : ℝ) (ht : t ∈ Ico (-ε) T.1) : φ' (splitChart.symm (t, x)) < 0 := by
        have hlt_sq : (T.1 - τ') ^ 2 < (t - τ') ^ 2 := by
          have : t < T.1 := ht.2
          have : T.1 < τ' := by linarith
          nlinarith
        dsimp only [φ'] at hφ ⊢
        simp only [splitChart_symm_zero, splitChart_symm_succ] at hφ ⊢
        linarith
      have hleft_ev : ∀ᶠ t in 𝓝[<] T.1, w₁ (u₁ (splitChart.symm (t, x))) = w₂ (u₁ (splitChart.symm (t, x))) := by
        filter_upwards [inter_mem (Ioo_mem_nhdsLT hT_gt) self_mem_nhdsWithin] with t ⟨ht1, ht2⟩
        exact hT t ⟨ht1.1.le, ht2.le⟩ x (hstrict_past t ⟨ht1.1.le, ht2⟩)
      have hval_eq : w₁ (u₁ (splitChart.symm (T.1, x))) = w₂ (u₁ (splitChart.symm (T.1, x))) := by
        have hp_lim : Tendsto (fun t : ℝ => splitChart.symm (t, x)) (𝓝[<] T.1) (𝓝 (splitChart.symm (T.1, x))) :=
          ((splitChart.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have ht1 := (hv₁_sm.continuousOn.continuousAt (oUy.mem_nhds hpt_U)).tendsto.comp hp_lim
        have ht2 := (hv₂_sm.continuousOn.continuousAt (oUy.mem_nhds hpt_U)).tendsto.comp hp_lim
        exact tendsto_nhds_unique ht1 (ht2.congr' (hleft_ev.mono fun _ h => h.symm))
      refine ⟨hval_eq, fun k => ?_⟩
      have hdiff_t : HasDerivAt (fun t : ℝ => w₁ (u₁ (splitChart.symm (t, x))) k - w₂ (u₁ (splitChart.symm (t, x))) k)
          (chartJet (fun y => w₁ (u₁ y) k - w₂ (u₁ y) k) (splitChart.symm (T.1, x)) 0) T.1 := by
        have hsm_k : ContDiffAt ℝ 2 (fun y => w₁ (u₁ y) k - w₂ (u₁ y) k) (splitChart.symm (T.1, x)) :=
          ((EuclideanSpace.proj k).contDiff.contDiffAt.comp _ (hv₁_sm.contDiffAt (oUy.mem_nhds hpt_U))).sub
            ((EuclideanSpace.proj k).contDiff.contDiffAt.comp _ (hv₂_sm.contDiffAt (oUy.mem_nhds hpt_U)))
        have hp : HasDerivAt (fun t : ℝ => splitChart.symm (t, x)) (EuclideanSpace.single 0 (1 : ℝ)) T.1 := by
          have hlin : (fun t : ℝ => splitChart.symm (t, x)) = fun t => t • EuclideanSpace.single 0 (1 : ℝ) + splitChart.symm (0, x) := by
            funext t; apply splitChart.injective; rw [splitChart.apply_symm_apply, map_add, map_smul, splitChart.apply_symm_apply]
            exact Prod.ext (by simp [EuclideanSpace.single]) (by ext i; simp [EuclideanSpace.single])
          rw [hlin]
          simpa using ((hasDerivAt_id T.1).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add_const (splitChart.symm (0, x))
        exact (hsm_k.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt T.1 hp
      have hzero_d : HasDerivWithinAt (fun t : ℝ => w₁ (u₁ (splitChart.symm (t, x))) k - w₂ (u₁ (splitChart.symm (t, x))) k) 0 (Iio T.1) T.1 :=
        (hasDerivWithinAt_const T.1 (Iio T.1) (0 : ℝ)).congr_of_eventuallyEq
          (hleft_ev.mono fun t ht => by simp [ht]) (by simp [hval_eq])
      exact (hdiff_t.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio T.1)).symm.trans
        (hzero_d.derivWithin (uniqueDiffWithinAt_Iio T.1))
    -- Openness of `W_sub` around compact `C_T × [0, 1]` yields `δT > 0`.
    let Q_open : Set Vec4 := {y ∈ Uy | ∀ s ∈ Icc (0 : ℝ) 1, (y, (1 - s) • w₂ (u₁ y) + s • w₁ (u₁ y)) ∈ W_sub}
    have hQ_open : IsOpen Q_open := by
      refine isOpen_iff_mem_nhds.2 fun y ⟨hyU, hys⟩ => ?_
      let Φ : Vec4 × ℝ → Vec4 × EuclideanSpace ℝ (Fin m) :=
        fun p => (p.1, (1 - p.2) • (w₂ ∘ u₁) p.1 + p.2 • (w₁ ∘ u₁) p.1)
      have hΦ_cont (s : ℝ) : ContinuousAt Φ (y, s) := by
        have hc1 : ContinuousAt (w₁ ∘ u₁) y := hv₁_sm.continuousOn.continuousAt (oUy.mem_nhds hyU)
        have hc2 : ContinuousAt (w₂ ∘ u₁) y := hv₂_sm.continuousOn.continuousAt (oUy.mem_nhds hyU)
        have h1 : ContinuousAt (fun p : Vec4 × ℝ => (w₁ ∘ u₁) p.1) (y, s) :=
          ContinuousAt.comp (g := w₁ ∘ u₁) (f := Prod.fst) hc1 continuousAt_fst
        have h2 : ContinuousAt (fun p : Vec4 × ℝ => (w₂ ∘ u₁) p.1) (y, s) :=
          ContinuousAt.comp (g := w₂ ∘ u₁) (f := Prod.fst) hc2 continuousAt_fst
        exact continuousAt_fst.prodMk
          (((continuousAt_const.sub continuousAt_snd).smul h2).add (continuousAt_snd.smul h1))
      have hopen_pre : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U₁ U₂, IsOpen U₁ ∧ y ∈ U₁ ∧ IsOpen U₂ ∧ s ∈ U₂ ∧ U₁ ×ˢ U₂ ⊆ Φ ⁻¹' W_sub :=
        fun s hs => mem_nhds_prod_iff'.1 ((hΦ_cont s).preimage_mem_nhds (oW_sub.mem_nhds (hys s hs)))
      choose U₁ U₂ oU₁ hyU₁ oU₂ hsU₂ hsub using hopen_pre
      obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover' (fun s hs => U₂ s hs) (fun s hs => (oU₂ s hs).mem_nhds (hsU₂ s hs))
      let V : Set Vec4 := Uy ∩ ⋂ s ∈ F, U₁ s.1 s.2
      have oV : IsOpen V := oUy.inter (isOpen_biInter_finset fun s _ => oU₁ s.1 s.2)
      have hyV : y ∈ V := ⟨hyU, mem_iInter₂.2 fun s _ => hyU₁ s.1 s.2⟩
      refine Filter.mem_of_superset (oV.mem_nhds hyV) fun z ⟨hzU, hzF⟩ => ⟨hzU, fun r hr => ?_⟩
      obtain ⟨s, hsF, hrs⟩ := mem_iUnion₂.1 (hF_cov hr)
      exact hsub s.1 s.2 (show (z, r) ∈ U₁ s.1 s.2 ×ˢ U₂ s.1 s.2 from ⟨mem_iInter₂.1 hzF s hsF, hrs⟩)
    have hC_T_Q : C_T ⊆ Q_open := fun y hy => by
      have hyU : y ∈ Uy := hK'_sub (hC_T_sub hy)
      have heq := (hT_init ((splitChart y).2) (by rw [show splitChart.symm (T.1, (splitChart y).2) = y by rw [← hy.1, show ∀ y : Vec4, splitChart.symm (y 0, (splitChart y).2) = y from fun y => by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y]]; exact hy.2)).1
      rw [show splitChart.symm (T.1, (splitChart y).2) = y by rw [← hy.1, show ∀ y : Vec4, splitChart.symm (y 0, (splitChart y).2) = y from fun y => by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y]] at heq
      refine ⟨hyU, fun s _ => ?_⟩
      have hseg_pt : (1 - s) • w₂ (u₁ y) + s • w₁ (u₁ y) = w₁ (u₁ y) := by
        rw [heq, ← add_smul, sub_add_cancel, one_smul]
      rw [hseg_pt]; exact hv₁_Wsub y hyU
    let K'_hi : Set Vec4 := {y ∈ K' | y 0 ∈ Icc T.1 tTop ∧ y ∉ Q_open}
    have hK'_hi_cpt : IsCompact K'_hi :=
      hK'_cpt.of_isClosed_subset
        (hK'_cpt.isClosed.inter ((isClosed_Icc (a := T.1) (b := tTop) |>.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter hQ_open.isClosed_compl))
        (fun _ hy => hy.1)
    have hδT_ex : ∃ δT > 0, δT ≤ tTop - T.1 ∧
        ∀ y ∈ K', y 0 ∈ Icc T.1 (T.1 + δT) → y ∈ Q_open := by
      by_cases hne_hi : K'_hi.Nonempty
      · obtain ⟨y_min, hy_min, hmin⟩ := hK'_hi_cpt.exists_isMinOn hne_hi (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousOn
        have hgt : T.1 < y_min 0 :=
          lt_of_le_of_ne hy_min.2.1.1 fun heq => hy_min.2.2 (hC_T_Q ⟨heq.symm, hy_min.1.2⟩)
        refine ⟨min ((y_min 0 - T.1) / 2) (tTop - T.1), lt_min (by linarith) (by linarith), min_le_right _ _, fun y hyK hy0 => ?_⟩
        by_contra hnot
        have hmem : y ∈ K'_hi := ⟨hyK, ⟨hy0.1, hy0.2.trans (by linarith [min_le_right ((y_min 0 - T.1) / 2) (tTop - T.1)])⟩, hnot⟩
        have := hmin hmem
        change y_min 0 ≤ y 0 at this
        linarith [hy0.2, min_le_left ((y_min 0 - T.1) / 2) (tTop - T.1)]
      · refine ⟨tTop - T.1, by linarith, le_rfl, fun y hyK hy0 => ?_⟩
        by_contra hnot
        exact hne_hi ⟨y, hyK, ⟨hy0.1, by linarith [hy0.2]⟩, hnot⟩
    obtain ⟨δT, hδT_pos, hδT_le, hQ_step⟩ := hδT_ex
    have hbig : ∀ t ∈ Icc T.1 (T.1 + δT), ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R_box) R_box) → splitChart.symm (t, x) ∈ Uy :=
      fun t ht x hx => hbig_all (splitChart.symm (t, x))
        ⟨by rw [splitChart_symm_zero]; linarith [ht.1, T.2.1], by rw [splitChart_symm_zero]; linarith [ht.2, hδT_le, htTop_lt]⟩
        (fun j => by rw [splitChart_symm_succ]; exact hx j)
    have hseg : ∀ t ∈ Icc T.1 (T.1 + δT), ∀ x : Vec3, (∀ j : Fin 3, x j ∈ Icc (-R_box) R_box) →
        φ' (splitChart.symm (t, x)) ≤ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
        (splitChart.symm (t, x), (1 - s) • w₂ (u₁ (splitChart.symm (t, x))) + s • w₁ (u₁ (splitChart.symm (t, x)))) ∈ W_sub :=
      fun t ht x _ hφ s hs =>
        (hQ_step (splitChart.symm (t, x))
          ⟨⟨by rw [splitChart_symm_zero]; linarith [ht.1, T.2.1], by rw [splitChart_symm_zero]; linarith [ht.2, hδT_le, htTop_lt]⟩, hφ⟩
          ⟨by rw [splitChart_symm_zero]; exact ht.1, by rw [splitChart_symm_zero]; exact ht.2⟩).2 s hs
    have heq_step := quasilinear_wave_eq_on_sublevel oUy oW_sub (show T.1 ≤ T.1 + δT by linarith) hR_pos
      hbig
      (fun t ht x _ hx => by
        obtain ⟨j, hj⟩ := hx
        have h1 : (x j) ^ 2 = R_box ^ 2 := by rw [← sq_abs, hj]
        have hsp : R_box ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 := h1 ▸ Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        have ht_b : (t - τ') ^ 2 ≤ (ε + τ') ^ 2 := by
          have : -(ε + τ') ≤ t - τ' := by linarith [ht.1, T.2.1]
          have : t - τ' ≤ ε + τ' := by linarith [ht.2, hδT_le, htTop_lt]
          nlinarith
        dsimp only [φ']; rw [splitChart_symm_zero]
        have : ∀ i : Fin 3, (splitChart.symm (t, x)) i.succ = x i := fun i => (fun t x i => by rw [splitChart_symm_succ]) t x i
        simp_rw [this]; linarith [hR_gt_hyp])
      (fun a b => (hA_sm a b).mono hW_sub_W)
      (hF_sm.mono fun q hq => hW_sub_W hq)
      (fun z hz => hA_sym z (hW_sub_W hz))
      hA_time hA_space hv₁_sm hv₂_sm hv₁_Wsub
      hv₁_eq hv₂_eq
      (by
        refine ContDiff.contDiffOn ?_
        have hsq (i : Fin 3) : ContDiff ℝ ∞ (fun y : Vec4 => (y i.succ) ^ 2) :=
          (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff.pow 2
        have ht : ContDiff ℝ ∞ (fun y : Vec4 => (y 0 - τ') ^ 2) :=
          ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2
        exact (((ContDiff.sum fun i _ => hsq i).sub ht).add contDiff_const).of_le (by simp))
      (fun t ht x hx hφ0 => by
        have h00_bd : |(g₁_y (splitChart.symm (t, x)))⁻¹ 0 0 + 1| ≤ 1 / 4 := by
          have h00 : minkowskiMat 0 0 = -1 := by simp [minkowskiMat]
          have hb := hclose₁_inv _ (hbig t ht x hx) 0 0
          rw [h00, sub_neg_eq_add] at hb
          linarith only [hb]
        have hmem_K : splitChart.symm (t, x) ∈ {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0} :=
          ⟨⟨by rw [splitChart_symm_zero]; linarith only [ht.1, T.2.1],
            by rw [splitChart_symm_zero]; linarith only [ht.2, hδT_le, htTop_lt]⟩, hφ0.le⟩
        have hlt_τ : (splitChart.symm (t, x)) 0 < τ' := by
          rw [splitChart_symm_zero]; linarith only [ht.2, hδT_le, htTop_lt, hτ']
        exact (exact_hyperboloid_spacelike (gMat := g₁_y) (gInv := fun z => (g₁_y z)⁻¹)
          (hg_inv _ (hbig t ht x hx)) (hg_sym _ (hbig t ht x hx))
          (hginv_sym _ (hbig t ht x hx)) (hgauss₁ _ hmem_K)
          h00_bd hc' hτ'_def hlt_τ hφ0).1)
      (fun t ht x hx hφ0 => by
        have h00_bd : |(g₁_y (splitChart.symm (t, x)))⁻¹ 0 0 + 1| ≤ 1 / 4 := by
          have h00 : minkowskiMat 0 0 = -1 := by simp [minkowskiMat]
          have hb := hclose₁_inv _ (hbig t ht x hx) 0 0
          rw [h00, sub_neg_eq_add] at hb
          linarith only [hb]
        have hmem_K : splitChart.symm (t, x) ∈ {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0} :=
          ⟨⟨by rw [splitChart_symm_zero]; linarith only [ht.1, T.2.1],
            by rw [splitChart_symm_zero]; linarith only [ht.2, hδT_le, htTop_lt]⟩, hφ0.le⟩
        have hlt_τ : (splitChart.symm (t, x)) 0 < τ' := by
          rw [splitChart_symm_zero]; linarith only [ht.2, hδT_le, htTop_lt, hτ']
        change Matrix.toBilin' (A (splitChart.symm (t, x), w₁ (u₁ (splitChart.symm (t, x))))) _ _ < 0
        dsimp only [A, Jinv]
        rw [hA_match _ (hbig t ht x hx)]
        exact (exact_hyperboloid_spacelike (gMat := g₁_y) (gInv := fun z => (g₁_y z)⁻¹)
          (hg_inv _ (hbig t ht x hx)) (hg_sym _ (hbig t ht x hx))
          (hginv_sym _ (hbig t ht x hx)) (hgauss₁ _ hmem_K)
          h00_bd hc' hτ'_def hlt_τ hφ0).2)
      hseg
      (fun x _ hφ => hT_init x hφ)
    have hnbhd : {T' : Icc (-ε) tTop | T'.1 < T.1 + δT} ∈ 𝓝 T :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (show T.1 < T.1 + δT by linarith)
    filter_upwards [hnbhd] with T' hT'
    intro t ht x hφ
    by_cases hle : t ≤ T.1
    · exact hT t ⟨ht.1, hle⟩ x hφ
    have hbox : ∀ j : Fin 3, x j ∈ Icc (-R_box) R_box := fun j => by
      have h1 : (x j) ^ 2 ≤ (t - τ') ^ 2 - c' := by
        have hle' : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        dsimp only [φ'] at hφ; rw [splitChart_symm_zero] at hφ
        have : ∀ i : Fin 3, (splitChart.symm (t, x)) i.succ = x i := fun i => (fun t x i => by rw [splitChart_symm_succ]) t x i
        simp_rw [this] at hφ; linarith
      have ht_b : (t - τ') ^ 2 ≤ (ε + τ') ^ 2 := by
        have : -(ε + τ') ≤ t - τ' := by linarith [ht.1]
        have : t - τ' ≤ ε + τ' := by linarith [ht.2, T'.2.2, htTop_lt]
        nlinarith
      have : |x j| ≤ R_box := by nlinarith [hR_gt_hyp, hR_pos, sq_abs (x j), abs_nonneg (x j)]
      exact abs_le.1 this
    exact heq_step t ⟨(not_le.1 hle).le, ht.2.trans hT'.le⟩ x hbox hφ
  have : PreconnectedSpace (Icc (-ε) tTop) := Subtype.preconnectedSpace isPreconnected_Icc
  have hSeq_univ : Seq = univ := IsClopen.eq_univ ⟨hcl, hopen⟩ hne
  intro y hy0 hφ
  by_cases hle : y 0 ≤ tTop
  · have hmem : (⟨y 0, hy0.1, hle⟩ : Icc (-ε) tTop) ∈ Seq := hSeq_univ ▸ mem_univ _
    simpa [show ∀ y : Vec4, splitChart.symm (y 0, (splitChart y).2) = y from fun y => by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y] using hmem (y 0) ⟨hy0.1, le_rfl⟩ ((splitChart y).2) (by simpa [show ∀ y : Vec4, splitChart.symm (y 0, (splitChart y).2) = y from fun y => by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y] using hφ)
  · exfalso
    have hsp : 0 ≤ ∑ i : Fin 3, (y i.succ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : 0 < τ' - y 0 := by linarith [hy0.2]
    have hlt : τ' - y 0 < √c' := by linarith [not_le.1 hle]
    nlinarith [Real.sq_sqrt hc'.le, Real.sqrt_nonneg c']

/-- Vector equality on a disk slab from componentwise linear wave equations. -/
private theorem vec4_diff_zero_on_disk
    {t₀ δmax r₀ δ₁ : ℝ} (hδmax : 0 < δmax)
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ < δmax / 32) (h2δ₁_lt : 2 * δ₁ < r₀)
    {Sδ U₁ U₂ : Set Vec4} (oSδ : IsOpen Sδ) (oU₁ : IsOpen U₁)
    (hSδ_U₁ : Sδ ⊆ U₁)
    (hsub : {y : Vec4 | |y 0 - t₀| < δmax ∧ ‖(splitChart y).2‖ < r₀ + δmax} ⊆ Sδ)
    {A : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {B : Vec4 → Fin 4 → ℝ}
    {f₁ f₂ : Vec4 → Vec4}
    (hA_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => A y a b) U₂)
    (hSδ_U₂ : Sδ ⊆ U₂)
    (hA_sym : ∀ y ∈ U₂, (A y).IsSymm)
    (hA_close : ∀ y ∈ U₂, ∀ a b : Fin 4, |A y a b - minkowskiMat a b| ≤ 1 / 64)
    (hB_cont : ∀ α, ContinuousOn (fun y => B y α) U₂)
    (hf₁_sm : ContDiffOn ℝ ∞ f₁ U₁)
    (hf₂_sm : ContDiffOn ℝ ∞ f₂ Sδ)
    (hf₁_harm : ∀ y ∈ U₁, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet (fun z => f₁ z k) _pd_y b)) y a =
        ∑ a : Fin 4, B y a * chartJet (fun z => f₁ z k) y a)
    (hf₂_harm : ∀ y ∈ Sδ, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, A y a b * chartJet ((fun _pd_y => chartJet (fun z => f₂ z k) _pd_y b)) y a =
        ∑ a : Fin 4, B y a * chartJet (fun z => f₂ z k) y a)
    (hinit : ∀ x ∈ Metric.ball (0 : Vec3) r₀,
      f₁ (splitChart.symm (t₀, x)) = f₂ (splitChart.symm (t₀, x)) ∧
      ∀ k : Fin 4,
        chartJet (fun y => f₁ y k) (splitChart.symm (t₀, x)) 0 =
          chartJet (fun y => f₂ y k) (splitChart.symm (t₀, x)) 0)
    (hpack_in : ∀ x ∈ Metric.ball (0 : Vec3) r₀, splitChart.symm (t₀, x) ∈ Sδ) :
    ∀ t ∈ Icc (t₀ - δ₁) (t₀ + δ₁), ∀ x : Vec3,
      (∑ i : Fin 3, (x i) ^ 2) < (r₀ - 2 * |t - t₀|) ^ 2 →
      f₁ (splitChart.symm (t, x)) = f₂ (splitChart.symm (t, x)) := by
  have hpd1 (k : Fin 4) (a : Fin 4) (z : Vec4) (hz : z ∈ Sδ) :
      chartJet (fun w => f₁ w k - f₂ w k) z a =
        chartJet (fun w => f₁ w k) z a - chartJet (fun w => f₂ w k) z a := by
    have d1 : DifferentiableAt ℝ (fun w => f₁ w k) z :=
      (((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₁_sm).contDiffAt
        (oU₁.mem_nhds (hSδ_U₁ hz))).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (fun w => f₂ w k) z :=
      (((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₂_sm).contDiffAt
        (oSδ.mem_nhds hz)).differentiableAt (by simp)
    change fderiv ℝ ((fun w => f₁ w k) - (fun w => f₂ w k)) z _ = _
    rw [fderiv_sub d1 d2]; rfl
  have hcomp_k (k : Fin 4) :=
    linear_wave_zero_on_disk hδmax hδ₁ hδ₁_le h2δ₁_lt
      (t₀ := t₀) (r₀ := r₀) (A := A) (B := B) (v := fun y => f₁ y k - f₂ y k)
      (fun a b => ((hA_sm a b).mono (hsub.trans hSδ_U₂)).of_le (by simp))
      (fun y hy0 hys => hA_sym y (hSδ_U₂ (hsub ⟨hy0, hys⟩)))
      (fun y hy0 hys => hA_close y (hSδ_U₂ (hsub ⟨hy0, hys⟩)))
      (fun α => (hB_cont α).mono (hsub.trans hSδ_U₂))
      (((((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₁_sm).mono
          (hsub.trans hSδ_U₁)).sub
        (((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₂_sm).mono hsub)).of_le
        (by simp))
      (fun y hy0 hys => by
        have hyS : y ∈ Sδ := hsub ⟨hy0, hys⟩
        have h1_sm : ContDiffAt ℝ 2 (fun z => f₁ z k) y :=
          (((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₁_sm).contDiffAt
            (oU₁.mem_nhds (hSδ_U₁ hyS))).of_le (by simp)
        have h2_sm : ContDiffAt ℝ 2 (fun z => f₂ z k) y :=
          (((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf₂_sm).contDiffAt
            (oSδ.mem_nhds hyS)).of_le (by simp)
        have hpd2 (a b : Fin 4) :
            chartJet ((fun _pd_y => chartJet (fun w => f₁ w k - f₂ w k) _pd_y b)) y a =
              chartJet ((fun _pd_y => chartJet (fun w => f₁ w k) _pd_y b)) y a -
                chartJet ((fun _pd_y => chartJet (fun w => f₂ w k) _pd_y b)) y a := by
          have hev : (fun _pd_y => chartJet (fun w => f₁ w k - f₂ w k) _pd_y b) =ᶠ[𝓝 y]
              (fun z => chartJet (fun w => f₁ w k) z b - chartJet (fun w => f₂ w k) z b) :=
            Filter.mem_of_superset (oSδ.mem_nhds hyS) fun z hz => hpd1 k b z hz
          let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
          have d1 : DifferentiableAt ℝ ((fun _pd_y => chartJet (fun w => f₁ w k) _pd_y b)) y :=
            (ev.contDiff.contDiffAt.comp y (h1_sm.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
          have d2 : DifferentiableAt ℝ ((fun _pd_y => chartJet (fun w => f₂ w k) _pd_y b)) y :=
            (ev.contDiff.contDiffAt.comp y (h2_sm.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
          change fderiv ℝ ((fun _pd_y => chartJet (fun w => f₁ w k - f₂ w k) _pd_y b)) y _ = _
          rw [hev.fderiv_eq]
          change fderiv ℝ ((fun _pd_y => chartJet (fun w => f₁ w k) _pd_y b) - (fun _pd_y => chartJet (fun w => f₂ w k) _pd_y b)) y _ = _
          rw [fderiv_sub d1 d2]; rfl
        simp_rw [hpd2, hpd1 k _ y hyS, mul_sub, Finset.sum_sub_distrib]
        linarith [hf₁_harm y (hSδ_U₁ hyS) k, hf₂_harm y hyS k])
      (fun x hx => by
        refine ⟨by rw [(hinit x hx).1]; simp, ?_⟩
        rw [hpd1 k 0 (splitChart.symm (t₀, x)) (hpack_in x hx), (hinit x hx).2 k, sub_self])
  intro t ht x hx
  ext k; exact sub_eq_zero.1 (hcomp_k k t ht x hx)

end WaveBootstrap

section HausdorffTheorem

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
  {a : VacuumInitialData X S}

/-- Pullback of harmonic coordinates along a local isometry `C.map`: if `u₂` is harmonic
on `box₂` in `exp₂.symm`, then `u₂ ∘ θ` is harmonic on `Sδ` in `exp₁.symm`. -/
private theorem pullback_harmonic_coords
    {X : Type uX} {S : Type uS}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
    {a : VacuumInitialData X S}
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₁.M → Type _))
    (DM₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _))
    (hmet₁ : D₁.metric.toPseudoRiemannianMetric.Compatible DM₁)
    (htor₁ : DM₁.torsion = 0)
    (hmet₂ : D₂.metric.toPseudoRiemannianMetric.Compatible DM₂)
    (htor₂ : DM₂.torsion = 0)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M) (exp₂ : OpenPartialHomeomorph Vec4 D₂.M)
    (hexp₁_atlas : exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hexp₂_atlas : exp₂.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M)
    {ρ₀ : ℝ} (hball₁ : Metric.ball 0 ρ₀ ⊆ exp₁.source) (hball₂ : Metric.ball 0 ρ₀ ⊆ exp₂.source)
    {box₂ Sδ : Set Vec4} {u₂ : Vec4 → Vec4}
    (hu₂_harm : ∀ y ∈ box₂, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ a b *
          chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a =
        ∑ a : Fin 4,
          (∑ p : Fin 4, ∑ r : Fin 4,
            (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ p r *
              (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₂.symm DM₂
                (exp₂ y) (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
            chartJet (fun z => u₂ z k) y a)
    (hu₂_close : ∀ y ∈ box₂, ‖fderiv ℝ u₂ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (eu₂ euθ : OpenPartialHomeomorph Vec4 Vec4)
    (heu₂_src : eu₂.source = box₂ ∩ Metric.ball 0 ρ₀)
    (heuθ_src : euθ.source = Sδ)
    (heu₂_coe : ∀ y, eu₂ y = u₂ y)
    (heuθ_coe : ∀ y, euθ y = u₂ (exp₂.symm (C.map (exp₁ y))))
    (heu₂_sm : ContDiffOn ℝ ∞ (eu₂ : Vec4 → Vec4) eu₂.source)
    (heu₂_smi : ContDiffOn ℝ ∞ (eu₂.symm : Vec4 → Vec4) eu₂.target)
    (heuθ_sm : ContDiffOn ℝ ∞ (euθ : Vec4 → Vec4) euθ.source)
    (heuθ_smi : ContDiffOn ℝ ∞ (euθ.symm : Vec4 → Vec4) euθ.target)
    (heu₂_sub : eu₂.source ⊆ exp₂.symm.target)
    (heu₂_tgt : eu₂.target = u₂ '' (box₂ ∩ Metric.ball 0 ρ₀))
    (hSδ_ball : Sδ ⊆ Metric.ball 0 ρ₀)
    (hSδ_good : ∀ y ∈ Sδ,
      exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) ∈ exp₂.target ∧
      exp₂.symm (C.map (exp₁ y)) ∈ box₂ ∩ Metric.ball 0 ρ₀ ∧
      ‖fderiv ℝ (u₂ ∘ fun z => exp₂.symm (C.map (exp₁ z))) y - ContinuousLinearMap.id ℝ Vec4‖ < 1 / 4)
    {y : Vec4} (hy : y ∈ Sδ) :
    ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ a b *
          chartJet ((fun _pd_y => chartJet (fun z => u₂ (exp₂.symm (C.map (exp₁ z))) k) _pd_y b)) y a =
        ∑ a : Fin 4,
          (∑ p : Fin 4, ∑ r : Fin 4,
            (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ p r *
              (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₁.symm DM₁
                (exp₁ y) (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
            chartJet (fun z => u₂ (exp₂.symm (C.map (exp₁ z))) k) y a := by
  let θ (z : Vec4) : Vec4 := exp₂.symm (C.map (exp₁ z))
  let c₂' := exp₂.symm.trans eu₂
  let c₁θ := exp₁.symm.trans euθ
  have hc₂'_atlas : c₂' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₂'
      (fun p hp => ((heu₂_sm.contMDiffOn.contMDiffAt (eu₂.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₂_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₂_atlas hz.2).comp z
        (heu₂_smi.contMDiffOn.contMDiffAt (eu₂.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  have hc₁θ_atlas : c₁θ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₁θ
      (fun p hp => ((heuθ_sm.contMDiffOn.contMDiffAt (euθ.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₁_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₁_atlas hz.2).comp z
        (heuθ_smi.contMDiffOn.contMDiffAt (euθ.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  have heq_met : ∀ z ∈ euθ.target,
      AtlasChart.metricInChart D₁.metric.toPseudoRiemannianMetric c₁θ z =
        AtlasChart.metricInChart D₂.metric.toPseudoRiemannianMetric c₂' z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := by simpa [heuθ_src] using (euθ.image_source_eq_target.symm ▸ hz : z ∈ euθ '' euθ.source)
    obtain ⟨hw_C, hw_t2, hw_b2, _⟩ := hSδ_good w hw
    have hw_euθ : w ∈ euθ.source := by rw [heuθ_src]; exact hw
    have hC_src : c₁θ.symm (euθ w) ∈ C.map.source := by
      change exp₁ (euθ.symm (euθ w)) ∈ C.map.source; rw [euθ.left_inv hw_euθ]; exact hw_C
    have hmap_pt : C.map (c₁θ.symm (euθ w)) = c₂'.symm (euθ w) := by
      change C.map (exp₁ (euθ.symm (euθ w))) = exp₂ (eu₂.symm (euθ w))
      rw [euθ.left_inv hw_euθ, heuθ_coe w, ← heu₂_coe (θ w), eu₂.left_inv (by rw [heu₂_src]; exact hw_b2)]
      exact (exp₂.right_inv hw_t2).symm
    have hev_map : (C.map : D₁.M → D₂.M) ∘ c₁θ.symm =ᶠ[𝓝 (euθ w)] c₂'.symm := by
      refine Filter.mem_of_superset (euθ.open_target.mem_nhds (euθ.map_source hw_euθ)) fun q hq => ?_
      have hq_s : euθ.symm q ∈ Sδ := by rw [← heuθ_src]; exact euθ.map_target hq
      obtain ⟨_, hq_t2, hq_b2, _⟩ := hSδ_good _ hq_s
      change C.map (exp₁ (euθ.symm q)) = exp₂ (eu₂.symm q)
      have hq_eq : q = u₂ (θ (euθ.symm q)) := (euθ.right_inv hq).symm.trans (heuθ_coe (euθ.symm q))
      have heu₂_eq : eu₂.symm q = θ (euθ.symm q) := by
        conv_lhs => rw [hq_eq, ← heu₂_coe (θ (euθ.symm q))]
        exact eu₂.left_inv (by rw [heu₂_src]; exact hq_b2)
      rw [heu₂_eq]; exact (exp₂.right_inv hq_t2).symm
    have hw_tgt₁ : euθ w ∈ c₁θ.target :=
      ⟨euθ.map_source hw_euθ, by change euθ.symm (euθ w) ∈ exp₁.source; rw [euθ.left_inv hw_euθ]; exact hball₁ (hSδ_ball hw)⟩
    have hw_tgt₂ : euθ w ∈ c₂'.target := by
      refine ⟨by rw [heu₂_tgt]; exact ⟨θ w, hw_b2, (heuθ_coe w).symm⟩, ?_⟩
      change eu₂.symm (euθ w) ∈ exp₂.source
      rw [heuθ_coe w, ← heu₂_coe (θ w), eu₂.left_inv (by rw [heu₂_src]; exact hw_b2)]
      exact hball₂ hw_b2.2
    ext a b
    rw [metricInChart_apply_eq_symm D₁.metric.toPseudoRiemannianMetric c₁θ hc₁θ_atlas hw_tgt₁ a b,
        metricInChart_apply_eq_symm D₂.metric.toPseudoRiemannianMetric c₂' hc₂'_atlas hw_tgt₂ a b]
    have hiso := (C.isometry.2.2 (c₁θ.symm (euθ w)) hC_src
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁θ.symm : Vec4 → D₁.M) (euθ w) a)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁θ.symm : Vec4 → D₁.M) (euθ w) b)).symm
    rw [hiso]
    have hd1 := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hC_src)).mdifferentiableAt (by simp)
    have hd2 := (contMDiffAt_symm_of_mem_maximalAtlas hc₁θ_atlas hw_tgt₁).mdifferentiableAt (by simp)
    have hmf_c (v : Vec4) :
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (c₁θ.symm (euθ w))
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁θ.symm : Vec4 → D₁.M) (euθ w) v) : Vec4) =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₂'.symm : Vec4 → D₂.M) (euθ w) v : Vec4) := by
      rw [← mfderiv_comp_apply (euθ w) hd1 hd2 v]
      exact congrArg (fun L => (L v : Vec4)) (hev_map.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
    have hcg : ∀ {p q : D₂.M}, p = q → ∀ (x₁ x₂ y₁ y₂ : Vec4), x₁ = x₂ → y₁ = y₂ →
        D₂.metric.form p x₁ y₁ = D₂.metric.form q x₂ y₂ := by rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    exact hcg hmap_pt _ _ _ _ (hmf_c a) (hmf_c b)
  have htgt_sub₂ : euθ.target ⊆ c₂'.target := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := by simpa [heuθ_src] using (euθ.image_source_eq_target.symm ▸ hz : z ∈ euθ '' euθ.source)
    obtain ⟨_, _, hw_b2, _⟩ := hSδ_good w hw
    refine ⟨by rw [heu₂_tgt]; exact ⟨θ w, hw_b2, (heuθ_coe w).symm⟩, ?_⟩
    change eu₂.symm (euθ w) ∈ exp₂.source
    rw [heuθ_coe w, ← heu₂_coe (θ w), eu₂.left_inv (by rw [heu₂_src]; exact hw_b2)]
    exact hball₂ hw_b2.2
  have hcl₂ : ∀ z ∈ eu₂.source, ‖fderiv ℝ (eu₂ : Vec4 → Vec4) z - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4 :=
    fun z hz => by
      rw [show (eu₂ : Vec4 → Vec4) = u₂ from funext heu₂_coe]
      have hz_b : z ∈ box₂ ∩ Metric.ball 0 ρ₀ := by rw [← heu₂_src]; exact hz
      exact (hu₂_close z hz_b.1).trans (by norm_num)
  obtain ⟨_, _, hy_b2, _⟩ := hSδ_good y hy
  have hmem₂ : θ y ∈ eu₂.source := by rw [heu₂_src]; exact hy_b2
  have hwave₂ : ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm (θ y))⁻¹ a b *
          chartJet ((fun _pd_y => chartJet (fun w => (eu₂ : Vec4 → Vec4) w k) _pd_y b)) (θ y) a =
        ∑ a : Fin 4,
          (∑ p : Fin 4, ∑ r : Fin 4,
            (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm (θ y))⁻¹ p r *
              (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₂.symm DM₂
                (exp₂ (θ y)) (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
            chartJet (fun w => (eu₂ : Vec4 → Vec4) w k) (θ y) a := by
    have h := hu₂_harm (θ y) hy_b2.1
    rwa [show (eu₂ : Vec4 → Vec4) = u₂ from funext heu₂_coe]
  have hc₂'_harm : ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₂ (θ y)))⁻¹ a b *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₂' DM₂ (exp₂ (θ y))
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k = 0 := by
    have h := (chart_is_harmonic_iff_wave D₂.metric DM₂ exp₂.symm hexp₂_atlas eu₂ heu₂_sm heu₂_smi
      heu₂_sub hcl₂ hmem₂).2 hwave₂
    rwa [heu₂_coe (θ y)] at h
  have hy_euθ : y ∈ euθ.source := by rw [heuθ_src]; exact hy
  have hz : euθ y ∈ euθ.target := euθ.map_source hy_euθ
  have hc₁θ_harm : ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        (metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁θ (euθ y))⁻¹ a b *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₁θ DM₁ (exp₁ y)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k = 0 := by
    have hsym_eq (a b : Fin 4) :
        AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₁θ DM₁ (exp₁ y)
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₂' DM₂ (exp₂ (θ y))
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
      have h := connectionSymbol_eq_of_isometry_charts D₁.metric D₂.metric DM₁ DM₂ hmet₁ htor₁ hmet₂ htor₂
        c₁θ hc₁θ_atlas c₂' hc₂'_atlas euθ.open_target
        (fun q hq => ⟨hq, hball₁ (hSδ_ball (by rw [← heuθ_src]; exact euθ.map_target hq))⟩)
        htgt_sub₂ heq_met hz (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      have hpt₁ : c₁θ.symm (euθ y) = exp₁ y := by
        change exp₁ (euθ.symm (euθ y)) = exp₁ y; rw [euθ.left_inv hy_euθ]
      have hpt₂ : c₂'.symm (euθ y) = exp₂ (θ y) := by
        change exp₂ (eu₂.symm (euθ y)) = exp₂ (θ y)
        rw [heuθ_coe y, ← heu₂_coe (θ y), eu₂.left_inv hmem₂]
      have hcg₁ : ∀ {p q : D₁.M}, p = q →
          AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₁θ DM₁ p
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
          AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₁θ DM₁ q
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by rintro _ _ rfl; rfl
      have hcg₂ : ∀ {p q : D₂.M}, p = q →
          AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₂' DM₂ p
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
          AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c₂' DM₂ q
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by rintro _ _ rfl; rfl
      exact (hcg₁ hpt₁.symm).trans (h.trans (hcg₂ hpt₂))
    have hm_eq : metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁θ (euθ y) =
        metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₂ (θ y)) := by
      ext i j
      have := congrArg (fun B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (heq_met (euθ y) hz)
      simpa [metricMatInChart, heuθ_coe y] using this
    intro k
    simpa only [hm_eq, hsym_eq] using hc₂'_harm k
  have hclθ : ∀ z ∈ euθ.source, ‖fderiv ℝ (euθ : Vec4 → Vec4) z - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 4 :=
    fun z hz => by
      rw [show (euθ : Vec4 → Vec4) = u₂ ∘ θ from funext heuθ_coe]
      rw [heuθ_src] at hz
      exact (hSδ_good z hz).2.2.2.le
  have hiff := (chart_is_harmonic_iff_wave D₁.metric DM₁ exp₁.symm hexp₁_atlas euθ heuθ_sm heuθ_smi
    (fun z hz => hball₁ (hSδ_ball (by rw [← heuθ_src]; exact hz))) hclθ hy_euθ).1 hc₁θ_harm
  rwa [show (euθ : Vec4 → Vec4) = u₂ ∘ θ from funext heuθ_coe] at hiff

/-- Pure Euclidean connectivity helper: the union of the bottom slab `D_bot` and
the open hyperboloid cap `Sφ'` is connected. -/
private lemma isConnected_slab_union_cap
    {ε δ δ₁ τ' c' r_disk : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ₁_pos : 0 < δ₁)
    (hδ₁_δ : δ₁ ≤ δ / 8) (hδ₁_ε : δ₁ ≤ ε / 8) (hτ' : 0 < τ') (hdisk_c' : (ε + τ') ^ 2 - c' < r_disk ^ 2)
    (hr_disk : r_disk = ε + δ / 4) :
    IsConnected ({y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧
      ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2} ∪
      {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧
        (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' < 0}) := by
  let D_bot : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧
    ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2}
  let φ' (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c'
  let Sφ' : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧ φ' y < 0}
  let U₀ : Set Vec4 := D_bot ∪ Sφ'
  have hp0_D : splitChart.symm ((-ε), 0) ∈ D_bot := ⟨⟨by rw [splitChart_symm_zero]; linarith, by rw [splitChart_symm_zero]; linarith⟩, by
    rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time]; simp_rw [splitChart_symm_succ]; simp; nlinarith [hε_pos, hδ_pos]⟩
  refine ⟨⟨splitChart.symm ((-ε), 0), Or.inl hp0_D⟩, ?_⟩
  intro U V oU oV hsub hU_ne hV_ne
  by_contra hempty
  have hsame (y : Vec4) (hy : y ∈ U₀) : (splitChart.symm ((-ε), 0) ∈ U → y ∈ U) ∧ (splitChart.symm ((-ε), 0) ∈ V → y ∈ V) := by
    have hseg_U₀ (p q : Vec4) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q ∈ U₀) :
        (p ∈ U → q ∈ U) ∧ (p ∈ V → q ∈ V) := by
      let γ : ℝ → Vec4 := fun t => (1 - t) • p + t • q
      have hcont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      by_contra hbad
      have hpre := isPreconnected_Icc (γ ⁻¹' U) (γ ⁻¹' V) (oU.preimage hcont) (oV.preimage hcont)
        (fun t ht => hsub (hseg t ht))
      rcases (not_and_or.1 hbad) with h1 | h2
      · push Not at h1
        have ⟨t, ht, htu, htv⟩ := hpre ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using h1.1⟩
          ⟨1, ⟨zero_le_one, le_rfl⟩, (hsub (hseg 1 ⟨zero_le_one, le_rfl⟩)).resolve_left (by simpa [γ] using h1.2)⟩
        exact hempty ⟨γ t, hseg t ht, htu, htv⟩
      · push Not at h2
        have ⟨t, ht, htu, htv⟩ := hpre
          ⟨1, ⟨zero_le_one, le_rfl⟩, (hsub (hseg 1 ⟨zero_le_one, le_rfl⟩)).resolve_right (by simpa [γ] using h2.2)⟩
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using h2.1⟩
        exact hempty ⟨γ t, hseg t ht, htu, htv⟩
    have hD_path (y : Vec4) (hyD : y ∈ D_bot) : (splitChart.symm ((-ε), 0) ∈ U → y ∈ U) ∧ (splitChart.symm ((-ε), 0) ∈ V → y ∈ V) := by
      have h1 := hseg_U₀ (splitChart.symm ((-ε), 0)) (splitChart.symm ((y 0), 0)) fun t ht => Or.inl <| by
        have ht0 : ((1 - t) • splitChart.symm ((-ε), 0) + t • splitChart.symm ((y 0), 0)) 0 = (1 - t) * (-ε) + t * y 0 := by simp [splitChart_symm_zero]
        have hts (i : Fin 3) : ((1 - t) • splitChart.symm ((-ε), 0) + t • splitChart.symm ((y 0), 0)) i.succ = 0 := by simp [splitChart_symm_succ]
        have hmid1 : -ε - δ₁ < (1 - t) * (-ε) + t * y 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith
          · nlinarith [mul_pos ht_pos (by linarith [hyD.1.1] : 0 < y 0 - (-ε - δ₁)),
              mul_nonneg (sub_nonneg.2 ht.2) hδ₁_pos.le]
        have hmid2 : (1 - t) * (-ε) + t * y 0 < -ε + δ₁ := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · linarith
          · nlinarith [mul_pos ht_pos (by linarith [hyD.1.2] : 0 < -ε + δ₁ - y 0),
              mul_nonneg (sub_nonneg.2 ht.2) hδ₁_pos.le]
        refine ⟨⟨by rw [ht0]; exact hmid1, by rw [ht0]; exact hmid2⟩, ?_⟩
        simp_rw [hts, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
        have hpos : 0 < (ε + δ / 2) - 2 * |((1 - t) • splitChart.symm ((-ε), 0) + t • splitChart.symm ((y 0), 0)) 0 - (-ε)| := by
          rw [ht0]; have : |((1 - t) * (-ε) + t * y 0) - (-ε)| < δ₁ := by
            rw [show (1 - t) * (-ε) + t * y 0 - (-ε) = t * (y 0 - (-ε)) by ring, abs_mul, abs_of_nonneg ht.1]
            have habs : |y 0 - (-ε)| < δ₁ := abs_lt.2 ⟨by linarith [hyD.1.1], by linarith [hyD.1.2]⟩
            exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) habs
          linarith
        exact sq_pos_of_pos hpos
      have h2 := hseg_U₀ (splitChart.symm ((y 0), 0)) y fun t ht => Or.inl <| by
        have ht0 : ((1 - t) • splitChart.symm ((y 0), 0) + t • y) 0 = y 0 := by simp [splitChart_symm_zero]; ring
        have hts (i : Fin 3) : ((1 - t) • splitChart.symm ((y 0), 0) + t • y) i.succ = t * y i.succ := by simp [splitChart_symm_succ]
        refine ⟨by rw [ht0]; exact hyD.1, ?_⟩
        rw [ht0]; simp_rw [hts]
        have hfac : ∑ i : Fin 3, (t * y i.succ) ^ 2 = t ^ 2 * ∑ i : Fin 3, (y i.succ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hfac]
        have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [hyD.2, Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin 3 => (y i.succ) ^ 2) fun _ _ => sq_nonneg _]
      exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
    rcases hy with hyD | hyS
    · exact hD_path y hyD
    · have hbot_D : splitChart.symm ((-ε), (splitChart y).2) ∈ D_bot := by
        refine ⟨⟨by rw [splitChart_symm_zero]; linarith, by rw [splitChart_symm_zero]; linarith⟩, ?_⟩
        rw [splitChart_symm_zero, show |(-ε : ℝ) - (-ε)| = 0 by simp, mul_zero, sub_zero]
        have h1 : ∑ i : Fin 3, (splitChart.symm ((-ε), (splitChart y).2) i.succ) ^ 2 = ∑ i : Fin 3, (y i.succ) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by simp [splitChart_symm_succ]
        have h2 : ∑ i : Fin 3, (y i.succ) ^ 2 < (ε + τ') ^ 2 - c' := by
          have : (y 0 - τ') ^ 2 < (ε + τ') ^ 2 := by nlinarith [hyS.1.1, hyS.1.2]
          linarith [hyS.2]
        rw [hr_disk] at hdisk_c'; rw [h1]; nlinarith
      have h1 := hD_path _ hbot_D
      have h2 := hseg_U₀ (splitChart.symm ((-ε), (splitChart y).2)) y fun t ht => by
        by_cases ht0 : t = 0
        · subst ht0; simpa [U₀] using Or.inl hbot_D
        · right
          have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have h0_eq : ((1 - t) • splitChart.symm ((-ε), (splitChart y).2) + t • y) 0 = (1 - t) * (-ε) + t * y 0 := by simp [splitChart_symm_zero]
          have hs_eq (i : Fin 3) : ((1 - t) • splitChart.symm ((-ε), (splitChart y).2) + t • y) i.succ = y i.succ := by
            simp [splitChart_symm_succ]; ring
          refine ⟨⟨by rw [h0_eq]; nlinarith [ht.2, hyS.1.1], by rw [h0_eq]; nlinarith [ht.2, hyS.1.2]⟩, ?_⟩
          dsimp only [φ']; rw [h0_eq]; simp_rw [hs_eq]
          have hsq_ge : (y 0 - τ') ^ 2 ≤ (((1 - t) * (-ε) + t * y 0) - τ') ^ 2 := by
            have : ((1 - t) * (-ε) + t * y 0) - τ' ≤ y 0 - τ' := by nlinarith [ht.1, ht.2, hyS.1.1]
            have : y 0 - τ' < 0 := by linarith [hyS.1.2]
            nlinarith
          linarith [hyS.2]
      exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  rcases hsub (Or.inl hp0_D) with hU | hV
  · obtain ⟨y, hy, hyV⟩ := hV_ne
    exact hempty ⟨y, hy, (hsame y hy).1 hU, hyV⟩
  · obtain ⟨y, hy, hyU⟩ := hU_ne
    exact hempty ⟨y, hy, hyU, (hsame y hy).2 hV⟩

omit [Nonempty S] in
/-- Helper extracted from `hyperboloid_extension_contradiction`: bootstrap metric
equality in the harmonic charts `c₁', c₂'` up the hyperboloid cap `Sφ'`. -/
private lemma metric_eq_on_hyperboloid {m : ℕ}
    (H : HarmonicVacuumWaveSystem.{uM} m)
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M) (exp₂ : OpenPartialHomeomorph Vec4 D₂.M)
    {ρ₀ : ℝ}
    (hball₁ : Metric.ball 0 ρ₀ ⊆ exp₁.source) (hball₂ : Metric.ball 0 ρ₀ ⊆ exp₂.source)
    (hexp₁_atlas : exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hexp₂_atlas : exp₂.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M)
    (hgauss₁ : ∀ y ∈ exp₁.source, ∀ w : Fin 4 → ℝ,
      Matrix.toBilin' (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y) (fun i => y.ofLp i) w =
        Matrix.toBilin' minkowskiMat (fun i => y.ofLp i) w)
    (hball₁_det : ∀ y ∈ Metric.ball 0 ρ₀,
      (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y).det ≠ 0)
    (hball₁_inv : ∀ y ∈ Metric.ball 0 ρ₀, ∀ i j : Fin 4,
      |(metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64)
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₁.M → Type _))
    (hmet₁ : D₁.metric.toPseudoRiemannianMetric.Compatible DM₁) (htor₁ : DM₁.torsion = 0)
    (DM₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _))
    (hmet₂ : D₂.metric.toPseudoRiemannianMetric.Compatible DM₂) (htor₂ : DM₂.torsion = 0)
    {ε δ δ₁ c' τ' R_box : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ₁_pos : 0 < δ₁)
    (hc' : 0 < c') (hτ'_def : τ' ^ 2 = (121 / 100 : ℝ) * c') (hτ' : 0 < τ') (hτ'_ε : τ' < ε / 2)
    (hR_gt_hyp : (ε + τ') ^ 2 < R_box ^ 2) (hR_pos : 0 < R_box)
    (hdisk_c' : (ε + τ') ^ 2 - c' < (ε + δ / 4) ^ 2)
    {box₁ box₂ Uy D_bot : Set Vec4}
    (oUy : IsOpen Uy) (oD_bot : IsOpen D_bot)
    (hD_bot_def : D_bot = {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧
      ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2})
    (hUy_ball : Uy ⊆ Metric.ball 0 ρ₀) (hUy_box₁ : Uy ⊆ box₁)
    (hD_bot_Uy : D_bot ⊆ Uy)
    (hD_bot_C : ∀ y ∈ D_bot, exp₁ y ∈ C.map.source)
    (hbig_all : ∀ y : Vec4, y 0 ∈ Icc (-ε) (τ' / 2) → (∀ j : Fin 3, y j.succ ∈ Icc (-R_box) R_box) → y ∈ Uy)
    (hK'_Uy : {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0} ⊆ Uy)
    {u₁ u₂ : Vec4 → Vec4}
    (hu₁_sm : ContDiffOn ℝ ∞ u₁ box₁)
    (hu₁_harm : ∀ y ∈ box₁, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ a b *
        chartJet ((fun _pd_y => chartJet (fun z => u₁ z k) _pd_y b)) y a =
      ∑ a : Fin 4,
        (∑ p : Fin 4, ∑ r : Fin 4, (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ p r *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₁.symm DM₁ (exp₁ y)
            (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
        chartJet (fun z => u₁ z k) y a)
    (hu₂_harm : ∀ y ∈ box₂, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ a b *
        chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a =
      ∑ a : Fin 4,
        (∑ p : Fin 4, ∑ r : Fin 4, (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ p r *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₂.symm DM₂ (exp₂ y)
            (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
        chartJet (fun z => u₂ z k) y a)
    (hu₁_close : ∀ y ∈ box₁, ‖fderiv ℝ u₁ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₂_close : ∀ y ∈ box₂, ‖fderiv ℝ u₂ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₁_img_sub : u₁ '' Uy ⊆ u₂ '' (box₂ ∩ Metric.ball 0 ρ₀))
    (eu₁ eu₂ : OpenPartialHomeomorph Vec4 Vec4)
    (heu₁_src : eu₁.source = box₁ ∩ Metric.ball 0 ρ₀)
    (heu₂_src : eu₂.source = box₂ ∩ Metric.ball 0 ρ₀)
    (heu₁_coe : ∀ y : Vec4, eu₁ y = u₁ y) (heu₂_coe : ∀ y : Vec4, eu₂ y = u₂ y)
    (heu₁_sm : ContDiffOn ℝ ∞ (eu₁ : Vec4 → Vec4) eu₁.source)
    (heu₁_smi : ContDiffOn ℝ ∞ (eu₁.symm : Vec4 → Vec4) eu₁.target)
    (heu₂_sm : ContDiffOn ℝ ∞ (eu₂ : Vec4 → Vec4) eu₂.source)
    (heu₂_smi : ContDiffOn ℝ ∞ (eu₂.symm : Vec4 → Vec4) eu₂.target)
    (heu₁_sub : eu₁.source ⊆ exp₁.symm.target) (heu₂_sub : eu₂.source ⊆ exp₂.symm.target)
    (heu₁_tgt : eu₁.target = u₁ '' (box₁ ∩ Metric.ball 0 ρ₀))
    (heu₂_tgt : eu₂.target = u₂ '' (box₂ ∩ Metric.ball 0 ρ₀))
    (hc₁'_atlas : exp₁.symm.trans eu₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hc₂'_atlas : exp₂.symm.trans eu₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M)
    (hagree_Dbot : ∀ y ∈ D_bot, ((exp₁.symm.trans eu₁).trans (exp₂.symm.trans eu₂).symm) (exp₁ y) = C.map (exp₁ y)) :
    ∀ y ∈ {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' < 0},
      metricMatInChart D₁.metric.toPseudoRiemannianMetric (exp₁.symm.trans eu₁) (u₁ y) =
      metricMatInChart D₂.metric.toPseudoRiemannianMetric (exp₂.symm.trans eu₂) (u₁ y) := by
  let g₁ := metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm
  let c₁' := exp₁.symm.trans eu₁
  let c₂' := exp₂.symm.trans eu₂
  let eψ : OpenPartialHomeomorph D₁.M D₂.M := c₁'.trans c₂'.symm
  let w₁_fn : Vec4 → EuclideanSpace ℝ (Fin m) := fun z => H.pack (metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' z)
  let w₂_fn : Vec4 → EuclideanSpace ℝ (Fin m) := fun z => H.pack (metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' z)
  have hW₁_sub : u₁ '' Uy ⊆ c₁'.target := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨by rw [heu₁_tgt]; exact ⟨y, ⟨hUy_box₁ hy, hUy_ball hy⟩, rfl⟩, ?_⟩
    change eu₁.symm (u₁ y) ∈ exp₁.source
    rw [← heu₁_coe y, eu₁.left_inv (heu₁_src.symm ▸ ⟨hUy_box₁ hy, hUy_ball hy⟩)]
    exact hball₁ (hUy_ball hy)
  have hW₂_sub : u₁ '' Uy ⊆ c₂'.target := by
    intro z hz
    obtain ⟨w, hw_s2, rfl⟩ := hu₁_img_sub hz
    refine ⟨by rw [heu₂_tgt]; exact ⟨w, hw_s2, rfl⟩, ?_⟩
    change eu₂.symm (u₂ w) ∈ exp₂.source
    rw [← heu₂_coe w, eu₂.left_inv (heu₂_src.symm ▸ hw_s2)]
    exact hball₂ hw_s2.2
  have oimg₁ : IsOpen (u₁ '' Uy) := (funext heu₁_coe) ▸ eu₁.isOpen_image_of_subset_source oUy
    (heu₁_src.symm ▸ fun y hy => ⟨hUy_box₁ hy, hUy_ball hy⟩)
  have hw₁_sm : ContDiffOn ℝ 2 w₁_fn (u₁ '' Uy) := by
    have hsm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' z i j) (u₁ '' Uy) :=
      fun z hz => ((AtlasChart.metricField_smooth D₁.metric.toPseudoRiemannianMetric c₁' hc₁'_atlas
        (c₁'.map_target (hW₁_sub hz)) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc₁'_atlas (hW₁_sub hz))).contDiffAt.contDiffWithinAt
    exact (H.pack_smooth.comp_contDiffOn (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hsm i j)).of_le (by simp)
  have hw₂_sm : ContDiffOn ℝ 2 w₂_fn (u₁ '' Uy) := by
    have hsm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' z i j) (u₁ '' Uy) :=
      fun z hz => ((AtlasChart.metricField_smooth D₂.metric.toPseudoRiemannianMetric c₂' hc₂'_atlas
        (c₂'.map_target (hW₂_sub hz)) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc₂'_atlas (hW₂_sub hz))).contDiffAt.contDiffWithinAt
    exact (H.pack_smooth.comp_contDiffOn (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => hsm i j)).of_le (by simp)
  have hw₁_eq : ∀ z ∈ u₁ '' Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation H.principal H.source w₁_fn z :=
    H.vacuum_wave D₁.metric D₁.vacuum c₁' hc₁'_atlas DM₁ hmet₁ htor₁ (u₁ '' Uy) oimg₁ hW₁_sub
      (by
        rintro _ ⟨y, hy, rfl⟩
        have hy_e : y ∈ eu₁.source := by rw [heu₁_src]; exact ⟨hUy_box₁ hy, hUy_ball hy⟩
        have hpt : c₁'.symm (u₁ y) = exp₁ y := by
          change exp₁ (eu₁.symm (u₁ y)) = exp₁ y; rw [← heu₁_coe y, eu₁.left_inv hy_e]
        have h := (chart_is_harmonic_iff_wave D₁.metric DM₁ exp₁.symm hexp₁_atlas eu₁ heu₁_sm heu₁_smi
          heu₁_sub (fun z hz => by
            rw [show (eu₁ : Vec4 → Vec4) = u₁ from funext heu₁_coe]
            exact (hu₁_close z (heu₁_src ▸ hz).1).trans (by norm_num))
          hy_e).2 (by rw [show (eu₁ : Vec4 → Vec4) = u₁ from funext heu₁_coe]; exact hu₁_harm y (hUy_box₁ hy))
        rw [heu₁_coe y, show exp₁.symm.symm y = c₁'.symm (u₁ y) from hpt.symm] at h
        exact h)
  have hw₂_eq : ∀ z ∈ u₁ '' Uy, Analysis.HyperbolicPDE.Quasilinear.WaveEquation H.principal H.source w₂_fn z :=
    H.vacuum_wave D₂.metric D₂.vacuum c₂' hc₂'_atlas DM₂ hmet₂ htor₂ (u₁ '' Uy) oimg₁ hW₂_sub
      (by
        intro z hz
        obtain ⟨w, hw_s2, rfl⟩ := hu₁_img_sub hz
        have hw_e : w ∈ eu₂.source := by rw [heu₂_src]; exact hw_s2
        have hpt : c₂'.symm (u₂ w) = exp₂ w := by
          change exp₂ (eu₂.symm (u₂ w)) = exp₂ w; rw [← heu₂_coe w, eu₂.left_inv hw_e]
        have h := (chart_is_harmonic_iff_wave D₂.metric DM₂ exp₂.symm hexp₂_atlas eu₂ heu₂_sm heu₂_smi
          heu₂_sub (fun q hq => by
            rw [show (eu₂ : Vec4 → Vec4) = u₂ from funext heu₂_coe]
            exact (hu₂_close q (heu₂_src ▸ hq).1).trans (by norm_num))
          hw_e).2 (by rw [show (eu₂ : Vec4 → Vec4) = u₂ from funext heu₂_coe]; exact hu₂_harm w hw_s2.1)
        rw [heu₂_coe w, show exp₂.symm.symm w = c₂'.symm (u₂ w) from hpt.symm] at h
        exact h)
  have hboot_w := bootstrap_wave_eq_on_hyperboloid H oUy
    (hu₁_sm.mono hUy_box₁)
    (fun y hy => (hu₁_close y (hUy_box₁ hy)).trans (by norm_num))
    (g₁_y := g₁) (w₁ := w₁_fn) (w₂ := w₂_fn)
    hw₁_sm hw₂_sm
    (fun z hz => H.mem_dom_of_nondeg z _ (metricMatInChart_symm _ _ z) (metricMatInChart_det_ne_zero _ c₁' hc₁'_atlas (hW₁_sub hz)))
    (fun z hz => H.mem_dom_of_nondeg z _ (metricMatInChart_symm _ _ z) (metricMatInChart_det_ne_zero _ c₂' hc₂'_atlas (hW₂_sub hz)))
    hw₁_eq hw₂_eq
    (fun y hy => by
      have hy_e : y ∈ eu₁.source := by rw [heu₁_src]; exact ⟨hUy_box₁ hy, hUy_ball hy⟩
      have hch := metricMatInChart_change D₁.metric exp₁.symm hexp₁_atlas eu₁ heu₁_sm heu₁_smi
        heu₁_sub (fun z hz => by
          rw [show (eu₁ : Vec4 → Vec4) = u₁ from funext heu₁_coe]
          exact (hu₁_close z (heu₁_src ▸ hz).1).trans (by norm_num))
        hy_e
      have hp : H.principal (u₁ y, w₁_fn (u₁ y)) = (metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y))⁻¹ :=
        H.principal_eq_inv _ _ (metricMatInChart_symm _ _ _) (metricMatInChart_det_ne_zero _ c₁' hc₁'_atlas (hW₁_sub ⟨y, hy, rfl⟩))
      rw [hp]
      have hinv_eq : (metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y))⁻¹ =
          (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y) * (g₁ y)⁻¹ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y))ᵀ := by
        simpa only [show (eu₁ : Vec4 → Vec4) = u₁ from funext heu₁_coe] using hch.2.2.2
      have hmulL : (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y) = 1 := by
        simpa only [show (eu₁ : Vec4 → Vec4) = u₁ from funext heu₁_coe] using hch.1
      rw [hinv_eq]
      calc (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y) * (g₁ y)⁻¹ * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y))ᵀ) * ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse)ᵀ
          = ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y)) * (g₁ y)⁻¹ *
              ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y).inverse * (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).symm (fderiv ℝ u₁ y))ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = (g₁ y)⁻¹ := by rw [hmulL, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one])
    hε_pos hc' hτ'_def hτ' hτ'_ε hR_gt_hyp hR_pos hbig_all hK'_Uy
    (fun y hy => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hball₁_det y (hUy_ball hy))))
    (fun y _ => metricMatInChart_symm _ _ y)
    (fun y _ => (metricMatInChart_symm _ _ y).inv)
    (fun y hy => hball₁_inv y (hUy_ball hy))
    (fun y hy => hgauss₁ y (hball₁ (hUy_ball (hK'_Uy hy))))
    (fun x hφ => by
      have hx_D : splitChart.symm ((-ε), x) ∈ D_bot := by
        rw [hD_bot_def]
        refine ⟨⟨by rw [splitChart_symm_zero]; linarith only [hδ₁_pos], by rw [splitChart_symm_zero]; linarith only [hδ₁_pos]⟩, ?_⟩
        rw [splitChart_symm_zero, show |(-ε : ℝ) - (-ε)| = 0 by simp, mul_zero, sub_zero]
        have h1 : ∑ i : Fin 3, (splitChart.symm ((-ε), x) i.succ) ^ 2 ≤ (ε + τ') ^ 2 - c' := by
          have : ∀ i : Fin 3, (splitChart.symm ((-ε), x)) i.succ = x i := fun i => (fun t x i => by rw [splitChart_symm_succ]) (-ε) x i
          simp_rw [this]; linarith only [hφ]
        nlinarith only [h1, hdisk_c', hε_pos, hδ_pos]
      have hev_w : (w₁_fn ∘ u₁) =ᶠ[𝓝 (splitChart.symm ((-ε), x))] (w₂_fn ∘ u₁) := by
        refine Filter.mem_of_superset (oD_bot.mem_nhds hx_D) fun y hy => ?_
        change H.pack (metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y)) =
          H.pack (metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₁ y))
        refine congrArg H.pack ?_
        have hC_src : exp₁ y ∈ C.map.source := hD_bot_C y hy
        ext i j
        have hpt₁ : c₁'.symm (u₁ y) = exp₁ y := by
          change exp₁ (eu₁.symm (u₁ y)) = exp₁ y; rw [← heu₁_coe y, eu₁.left_inv (heu₁_src.symm ▸ ⟨hUy_box₁ (hD_bot_Uy hy), hUy_ball (hD_bot_Uy hy)⟩)]
        have hpt₂ : c₂'.symm (u₁ y) = eψ (exp₁ y) := by
          change c₂'.symm (u₁ y) = c₂'.symm (c₁' (exp₁ y))
          have : c₁' (exp₁ y) = u₁ y := by change eu₁ (exp₁.symm (exp₁ y)) = u₁ y; rw [exp₁.left_inv (hball₁ (hUy_ball (hD_bot_Uy hy))), heu₁_coe]
          rw [this]
        have hpt_C : c₂'.symm (u₁ y) = C.map (exp₁ y) := hpt₂.trans (hagree_Dbot y hy)
        have hev_c : (C.map : D₁.M → D₂.M) ∘ c₁'.symm =ᶠ[𝓝 (u₁ y)] c₂'.symm := by
          have ho : IsOpen (u₁ '' D_bot) := (funext heu₁_coe) ▸ eu₁.isOpen_image_of_subset_source oD_bot
            (heu₁_src.symm ▸ fun z hz => ⟨hUy_box₁ (hD_bot_Uy hz), hUy_ball (hD_bot_Uy hz)⟩)
          refine Filter.mem_of_superset (ho.mem_nhds ⟨y, hy, rfl⟩) fun _ ⟨z, hz, hzu⟩ => ?_
          subst hzu
          have hc1z : c₁'.symm (u₁ z) = exp₁ z := by
            change exp₁ (eu₁.symm (u₁ z)) = exp₁ z; rw [← heu₁_coe z, eu₁.left_inv (heu₁_src.symm ▸ ⟨hUy_box₁ (hD_bot_Uy hz), hUy_ball (hD_bot_Uy hz)⟩)]
          have hc2z : c₂'.symm (u₁ z) = eψ (exp₁ z) := by
            change c₂'.symm (u₁ z) = c₂'.symm (c₁' (exp₁ z))
            have : c₁' (exp₁ z) = u₁ z := by change eu₁ (exp₁.symm (exp₁ z)) = u₁ z; rw [exp₁.left_inv (hball₁ (hUy_ball (hD_bot_Uy hz))), heu₁_coe]
            rw [this]
          exact (congrArg C.map hc1z).trans ((hagree_Dbot z hz).symm.trans hc2z.symm)
        have hmf_eq (v : Vec4) :
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (c₁'.symm (u₁ y))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) v) : Vec4) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₂'.symm : Vec4 → D₂.M) (u₁ y) v : Vec4) := by
          have hd1 := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hpt₁.symm ▸ hC_src))).mdifferentiableAt (by simp)
          have hd2 := (contMDiffAt_symm_of_mem_maximalAtlas hc₁'_atlas (hW₁_sub ⟨y, hD_bot_Uy hy, rfl⟩)).mdifferentiableAt (by simp)
          rw [← mfderiv_comp_apply (u₁ y) hd1 hd2 v]
          have hm : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((C.map : D₁.M → D₂.M) ∘ c₁'.symm) (u₁ y) =
              mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₂'.symm : Vec4 → D₂.M) (u₁ y) :=
            hev_c.mfderiv_eq
          exact congrArg (fun (L : Vec4 →L[ℝ] Vec4) => L v) hm
        have hu₁_tgt_c1 : u₁ y ∈ c₁'.target := hW₁_sub ⟨y, hD_bot_Uy hy, rfl⟩
        have hu₁_tgt_c2 : u₁ y ∈ c₂'.target := hW₂_sub ⟨y, hD_bot_Uy hy, rfl⟩
        dsimp only [metricMatInChart, Matrix.of_apply]
        rw [metricInChart_apply_eq_symm D₁.metric.toPseudoRiemannianMetric c₁' hc₁'_atlas hu₁_tgt_c1,
            metricInChart_apply_eq_symm D₂.metric.toPseudoRiemannianMetric c₂' hc₂'_atlas hu₁_tgt_c2]
        rw [← C.isometry.2.2 (c₁'.symm (u₁ y)) (hpt₁.symm ▸ hC_src)]
        have hcg : ∀ {p q : D₂.M}, p = q → ∀ (a₁ a₂ b₁ b₂ : Vec4), a₁ = a₂ → b₁ = b₂ →
            D₂.metric.form p a₁ b₁ = D₂.metric.form q a₂ b₂ := by rintro _ _ rfl _ _ _ _ rfl rfl; rfl
        exact hcg ((congrArg C.map hpt₁).trans hpt_C.symm) _ _ _ _
          (hmf_eq (EuclideanSpace.single i 1)) (hmf_eq (EuclideanSpace.single j 1))
      refine ⟨hev_w.self_of_nhds, fun k => ?_⟩
      have hev_k : (fun y => w₁_fn (u₁ y) k - w₂_fn (u₁ y) k) =ᶠ[𝓝 (splitChart.symm ((-ε), x))] fun _ => (0 : ℝ) :=
        hev_w.mono fun y hy => by
          dsimp only
          have hk : w₁_fn (u₁ y) k = w₂_fn (u₁ y) k :=
            congrArg (fun v : EuclideanSpace ℝ (Fin m) => v k) hy
          exact sub_eq_zero.2 hk
      change fderiv ℝ (fun y => w₁_fn (u₁ y) k - w₂_fn (u₁ y) k) (splitChart.symm ((-ε), x)) (EuclideanSpace.single 0 1) = 0
      rw [hev_k.fderiv_eq, fderiv_const_apply]; simp)
  intro y hy
  have heq_p := hboot_w y ⟨hy.1.1.le, hy.1.2.le⟩ hy.2
  have h1 := H.unpack_pack_symm _ (metricMatInChart_symm D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y))
  have h2 := H.unpack_pack_symm _ (metricMatInChart_symm D₂.metric.toPseudoRiemannianMetric c₂' (u₁ y))
  exact h1.symm.trans ((congrArg H.unpack heq_p).trans h2)

/-- Pure Euclidean image inclusion `u₁ '' Uy ⊆ u₂ '' (box₂ ∩ ball 0 ρ₀)` for
near-identity harmonic coordinate maps anchored at `splitChart.symm ((-ε), 0`.) -/
private lemma u₁_image_subset_u₂_image
    {ρ₀ ε δ₁₀ δ₂₀ r_ball : ℝ} {u₁ u₂ : Vec4 → Vec4} {Uy : Set Vec4}
    (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ₀ / 32) (hε_δ1 : ε ≤ δ₁₀ / 32) (hε_δ2 : ε ≤ δ₂₀ / 32)
    (hr_ball : 0 < r_ball) (hr_ball_ρ : r_ball ≤ ρ₀ / 2) (hr_ball_δ2 : r_ball ≤ δ₂₀ / 2)
    (hε_rb : ε ≤ r_ball / 32)
    (hUy_box₁ : Uy ⊆ {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀})
    (hUy_bounds : ∀ y ∈ Uy, y 0 ∈ Ioo (-ε - ε / 8) (ε / 4 + ε / 8) ∧ (splitChart y).2 ∈ Metric.ball 0 (4 * ε))
    (hu₁_sm : ContDiffOn ℝ ∞ u₁ {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀})
    (hu₂_sm : ContDiffOn ℝ ∞ u₂ {y : Vec4 | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀})
    (hu₁_close : ∀ y ∈ {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀},
      ‖fderiv ℝ u₁ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₂_close : ∀ y ∈ {y : Vec4 | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀},
      ‖fderiv ℝ u₂ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₁_p₀ : u₁ (splitChart.symm ((-ε), 0)) = splitChart.symm ((-ε), 0))
    (hu₂_p₀ : u₂ (splitChart.symm ((-ε), 0)) = splitChart.symm ((-ε), 0)) :
    u₁ '' Uy ⊆ u₂ '' ({y : Vec4 | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀) := by
  let box₁ : Set Vec4 := {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀}
  let box₂ : Set Vec4 := {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀}
  have obox₁ : IsOpen box₁ := (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
    (Metric.isOpen_ball.preimage spacePart_continuous)
  have obox₂ : IsOpen box₂ := (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
    (Metric.isOpen_ball.preimage spacePart_continuous)
  have hconv₁ : Convex ℝ box₁ :=
    ((convex_Ioo (-ε - δ₁₀) δ₁₀).linear_preimage (EuclideanSpace.proj (0 : Fin 4)).toLinearMap).inter
      ((convex_ball (0 : Vec3) δ₁₀).linear_preimage
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
          (LinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj i.succ).toLinearMap)))
  let p₀ : Vec4 := splitChart.symm ((-ε), 0)
  have hp₀_box₁ : p₀ ∈ box₁ := ⟨⟨by rw [splitChart_symm_zero]; linarith only [hε_pos, hε_δ1], by rw [splitChart_symm_zero]; linarith only [hε_pos, hε_δ1]⟩,
    by rw [splitChart.apply_symm_apply, Metric.mem_ball, dist_zero_right, norm_zero]; linarith only [hε_pos, hε_δ1]⟩
  have hcb_ball : Metric.closedBall p₀ r_ball ⊆ Metric.ball 0 ρ₀ := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hnp : ‖p₀‖ = ε := by
      have hsq : ‖p₀‖ ^ 2 = ε ^ 2 := by
        have h0' : p₀ 0 = -ε := by rw [splitChart_symm_zero]
        have hs' (i : Fin 3) : p₀ i.succ = 0 := by rw [splitChart_symm_succ]; rfl
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [h0', hs', Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg p₀, hε_pos]
    calc ‖z‖ ≤ ‖p₀‖ + ‖z - p₀‖ := norm_le_insert' z p₀
      _ ≤ ε + r_ball := by linarith only [hnp, hz]
      _ < ρ₀ := by linarith only [hε_ρ, hr_ball_ρ, hε_pos]
  have hcb_box₂ : Metric.closedBall p₀ r_ball ⊆ box₂ := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h0 : |z 0 - p₀ 0| ≤ ‖z - p₀‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - p₀) 0
    have hs : ‖(splitChart z).2‖ ≤ ‖z - p₀‖ := by
      have hsq : ‖(splitChart z).2‖ ^ 2 ≤ ‖z - p₀‖ ^ 2 := by
        conv_lhs => rw [EuclideanSpace.norm_sq_eq]
        conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have : ∑ i : Fin 3, ‖(splitChart z).2 i‖ ^ 2 = ∑ i : Fin 3, ‖(z - p₀) i.succ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by simp [p₀, splitChart_symm_succ]
        rw [this]; linarith only [sq_nonneg ‖(z - p₀) 0‖]
      nlinarith only [hsq, norm_nonneg ((splitChart z).2), norm_nonneg (z - p₀)]
    have hp0 : p₀ 0 = -ε := by rw [splitChart_symm_zero]
    refine ⟨⟨by linarith only [(abs_le.1 (h0.trans hz)).1, hp0, hr_ball_δ2, hε_δ2, hε_pos],
        by linarith only [(abs_le.1 (h0.trans hz)).2, hp0, hr_ball_δ2, hε_δ2, hε_pos]⟩,
      by rw [Metric.mem_ball, dist_zero_right]; linarith only [hs, hz, hr_ball_δ2, hε_δ2, hε_pos]⟩
  have hball_img : Metric.ball p₀ (r_ball / 2) ⊆ u₂ '' Metric.ball p₀ r_ball := by
    have h := ball_subset_image_of_fderiv_close (p := p₀) hr_ball
      (fun z hz => (hu₂_sm.contDiffAt (obox₂.mem_nhds (hcb_box₂ hz))).differentiableAt (by simp))
      (fun z hz => (hu₂_close z (hcb_box₂ hz)).trans (by norm_num))
    simpa only [show u₂ p₀ = p₀ from hu₂_p₀] using h
  rintro _ ⟨y, hy, rfl⟩
  have hlip := (dist_bounds_of_fderiv_close hconv₁ (by norm_num : (0 : ℝ) ≤ 1 / 64)
    (fun z hz => (hu₁_sm.contDiffAt (obox₁.mem_nhds hz)).differentiableAt (by simp)) hu₁_close).2.2
    y (hUy_box₁ hy) p₀ hp₀_box₁
  have hyb := hUy_bounds y hy
  have hny : ‖y - p₀‖ < 6 * ε := by
    have hsq : ‖y - p₀‖ ^ 2 = (y 0 + ε) ^ 2 + ‖(splitChart y).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      have h0 : ‖(y - p₀) 0‖ ^ 2 = (y 0 + ε) ^ 2 := by simp [p₀, splitChart_symm_zero, Real.norm_eq_abs, sq_abs]
      have hs : ∑ i : Fin 3, ‖(y - p₀) i.succ‖ ^ 2 = ∑ i : Fin 3, ‖(splitChart y).2 i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [p₀, splitChart_symm_succ]
      rw [h0, hs]
    have h0 : (y 0 + ε) ^ 2 ≤ ((3 / 2 : ℝ) * ε) ^ 2 := by nlinarith only [hyb.1.1, hyb.1.2, hε_pos]
    have hs : ‖(splitChart y).2‖ < 4 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hyb.2
    nlinarith only [hsq, h0, hs, norm_nonneg (y - p₀), norm_nonneg ((splitChart y).2), hε_pos]
  have hin : u₁ y ∈ Metric.ball p₀ (r_ball / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, show u₁ y - p₀ = u₁ y - u₁ p₀ by rw [show u₁ p₀ = p₀ from hu₁_p₀]]
    linarith only [hlip, hny, hε_rb, hε_pos]
  obtain ⟨z, hz, hzu⟩ := hball_img hin
  exact ⟨z, ⟨hcb_box₂ (Metric.ball_subset_closedBall hz), hcb_ball (Metric.ball_subset_closedBall hz)⟩, hzu⟩

omit [Nonempty S] in
/-- A chart transition `c₁' ≫ₕ c₂'.symm` restricted to `exp₁ '' (D_bot ∪ Sφ')` is a
local isometry when it agrees with `C.map` on `exp₁ '' D_bot` and the metric matrices
agree in harmonic coordinates on `Sφ'`. -/
private lemma localIsometry_of_metric_eq_and_slab
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M)
    (c₁' : OpenPartialHomeomorph D₁.M Vec4) (c₂' : OpenPartialHomeomorph D₂.M Vec4)
    {u₁ : Vec4 → Vec4} {Uy D_bot Sφ' : Set Vec4} {ρ₀ : ℝ}
    (hball₁ : Metric.ball 0 ρ₀ ⊆ exp₁.source)
    (hUy_ball : Uy ⊆ Metric.ball 0 ρ₀)
    (hD_bot_Uy : D_bot ⊆ Uy) (hSφ'_Uy : Sφ' ⊆ Uy)
    (oD_bot : IsOpen D_bot)
    (hc₁'_atlas : c₁' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hc₂'_atlas : c₂' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M)
    (hc₁'_y : ∀ y ∈ Uy, c₁' (exp₁ y) = u₁ y)
    (heψ_src_U₀ : exp₁ '' Uy ⊆ (c₁'.trans c₂'.symm).source)
    (hD_bot_C : ∀ y ∈ D_bot, exp₁ y ∈ C.map.source)
    (hagree_Dbot : ∀ y ∈ D_bot, (c₁'.trans c₂'.symm) (exp₁ y) = C.map (exp₁ y))
    (hboot : ∀ y ∈ Sφ', metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y) =
      metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₁ y))
    (eψ_U : OpenPartialHomeomorph D₁.M D₂.M)
    (heψ_U_src : eψ_U.source = exp₁ '' (D_bot ∪ Sφ'))
    (heψ_U_sub_src : eψ_U.source ⊆ (c₁'.trans c₂'.symm).source)
    (heψ_U_sub_tgt : eψ_U.target ⊆ (c₁'.trans c₂'.symm).target)
    (heψ_U_coe : ∀ p ∈ eψ_U.source, eψ_U p = (c₁'.trans c₂'.symm) p)
    (heψ_U_symm_coe : ∀ q ∈ eψ_U.target, eψ_U.symm q = (c₁'.trans c₂'.symm).symm q) :
    D₁.metric.IsLocalIsometry D₂.metric eψ_U := by
  have hsm_f : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (eψ_U : D₁.M → D₂.M) eψ_U.source := fun p hp => by
    have hp' : p ∈ c₁'.source ∧ c₁' p ∈ c₂'.target := heψ_U_sub_src hp
    have hsm : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ ((c₁'.trans c₂'.symm : OpenPartialHomeomorph D₁.M D₂.M) : D₁.M → D₂.M) p :=
      (contMDiffAt_symm_of_mem_maximalAtlas hc₂'_atlas hp'.2).comp p
        (contMDiffAt_of_mem_maximalAtlas hc₁'_atlas hp'.1)
    exact (hsm.congr_of_eventuallyEq (Filter.mem_of_superset (eψ_U.open_source.mem_nhds hp) heψ_U_coe)).contMDiffWithinAt
  have hsm_i : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (eψ_U.symm : D₂.M → D₁.M) eψ_U.target := fun q hq => by
    have hq' : q ∈ c₂'.source ∧ c₂' q ∈ c₁'.target := heψ_U_sub_tgt hq
    have hsm : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (((c₁'.trans c₂'.symm).symm : OpenPartialHomeomorph D₂.M D₁.M) : D₂.M → D₁.M) q :=
      (contMDiffAt_symm_of_mem_maximalAtlas hc₁'_atlas hq'.2).comp q
        (contMDiffAt_of_mem_maximalAtlas hc₂'_atlas hq'.1)
    exact (hsm.congr_of_eventuallyEq (Filter.mem_of_superset (eψ_U.open_target.mem_nhds hq) heψ_U_symm_coe)).contMDiffWithinAt
  refine ⟨hsm_f, hsm_i, fun p hp v w => ?_⟩
  obtain ⟨y, hyU₀, rfl⟩ := heψ_U_src ▸ hp
  rcases hyU₀ with hyD | hyS
  · have hEq_D (z : Vec4) (hz : z ∈ D_bot) : eψ_U (exp₁ z) = C.map (exp₁ z) :=
      (heψ_U_coe (exp₁ z) (heψ_U_src ▸ ⟨z, Or.inl hz, rfl⟩)).trans (hagree_Dbot z hz)
    have hev : (eψ_U : D₁.M → D₂.M) =ᶠ[𝓝 (exp₁ y)] C.map :=
      Filter.mem_of_superset ((exp₁.isOpen_image_of_subset_source oD_bot (hD_bot_Uy.trans (hUy_ball.trans hball₁))).mem_nhds ⟨y, hyD, rfl⟩)
        fun _ ⟨z, hz, hzx⟩ => hzx ▸ hEq_D z hz
    have hmf := hev.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4))
    have hcg : ∀ {a b : D₂.M}, a = b → ∀ (x₁ x₂ y₁ y₂ : Vec4), x₁ = x₂ → y₁ = y₂ →
        D₂.metric.form a x₁ y₁ = D₂.metric.form b x₂ y₂ := by rintro _ _ rfl _ _ _ _ rfl rfl; rfl
    exact (hcg (hEq_D y hyD) _ _ _ _ (congrArg (fun (L : Vec4 →L[ℝ] Vec4) => L v) hmf)
      (congrArg (fun (L : Vec4 →L[ℝ] Vec4) => L w) hmf)).trans
      (C.isometry.2.2 (exp₁ y) (hD_bot_C y hyD) v w)
  · have hmat := hboot y hyS
    have hmem : exp₁ y ∈ (c₁'.trans c₂'.symm).source := heψ_src_U₀ ⟨y, hSφ'_Uy hyS, rfl⟩
    have hc1_eq : c₁' (exp₁ y) = u₁ y := hc₁'_y y (hSφ'_Uy hyS)
    have hpt₁ : c₁'.symm (u₁ y) = exp₁ y := by rw [← hc1_eq, c₁'.left_inv hmem.1]
    have hpt₂ : c₂'.symm (u₁ y) = eψ_U (exp₁ y) :=
      (show c₂'.symm (u₁ y) = c₂'.symm (c₁' (exp₁ y)) by rw [hc1_eq]).trans (heψ_U_coe (exp₁ y) hp).symm
    have hu₁_tgt : u₁ y ∈ c₁'.target := hc1_eq ▸ c₁'.map_source hmem.1
    have hu₂_tgt : u₁ y ∈ c₂'.target := hc1_eq ▸ hmem.2
    have hpush (z : Vec4) :
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) (exp₁ y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) z) : Vec4) =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₂'.symm : Vec4 → D₂.M) (u₁ y) z : Vec4) := by
      have ho : IsOpen (c₁'.target ∩ c₁'.symm ⁻¹' eψ_U.source) :=
        c₁'.continuousOn_invFun.isOpen_inter_preimage c₁'.open_target eψ_U.open_source
      have hev : (eψ_U : D₁.M → D₂.M) ∘ c₁'.symm =ᶠ[𝓝 (u₁ y)] c₂'.symm :=
        Filter.mem_of_superset (ho.mem_nhds ⟨hu₁_tgt, by change c₁'.symm (u₁ y) ∈ eψ_U.source; rw [hpt₁]; exact hp⟩)
          fun q ⟨hq1, hq2⟩ => (heψ_U_coe (c₁'.symm q) hq2).trans (by
            change c₂'.symm (c₁' (c₁'.symm q)) = c₂'.symm q; rw [c₁'.right_inv hq1])
      have hd1 := (hsm_f.contMDiffAt (eψ_U.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
      have hd2 := (contMDiffAt_symm_of_mem_maximalAtlas hc₁'_atlas hu₁_tgt).mdifferentiableAt (by simp)
      have h1 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((eψ_U : D₁.M → D₂.M) ∘ c₁'.symm) (u₁ y) z : Vec4) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) (c₁'.symm (u₁ y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) z) : Vec4) :=
        mfderiv_comp_apply (u₁ y) (hpt₁.symm ▸ hd1) hd2 z
      have h0 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) (exp₁ y)
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) z) : Vec4) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) (c₁'.symm (u₁ y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) z) : Vec4) :=
        congrArg (fun (q : D₁.M) => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) q
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y) z) : Vec4)) hpt₁.symm
      have hm : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((eψ_U : D₁.M → D₂.M) ∘ c₁'.symm) (u₁ y) =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₂'.symm : Vec4 → D₂.M) (u₁ y) := hev.mfderiv_eq
      exact h0.trans (h1.symm.trans (congrArg (fun (L : Vec4 →L[ℝ] Vec4) => L z) hm))
    let L₁ : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (u₁ y)
    let Le : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) (exp₁ y)
    let a₁ : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) v
    let a₂ : Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) w
    have hre (x : Vec4) : L₁ (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) x) = x := by
      have hev : (c₁'.symm : Vec4 → D₁.M) ∘ c₁' =ᶠ[𝓝 (exp₁ y)] _root_.id :=
        Filter.mem_of_superset (c₁'.open_source.mem_nhds hmem.1) fun q hq => c₁'.left_inv hq
      have hd1 := (contMDiffAt_symm_of_mem_maximalAtlas hc₁'_atlas hu₁_tgt).mdifferentiableAt (by simp)
      have hd2 := (contMDiffAt_of_mem_maximalAtlas hc₁'_atlas hmem.1).mdifferentiableAt (by simp)
      have h1 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((c₁'.symm : Vec4 → D₁.M) ∘ c₁') (exp₁ y) x : Vec4) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (c₁' (exp₁ y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) x) : Vec4) :=
        mfderiv_comp_apply (exp₁ y) (hc1_eq.symm ▸ hd1) hd2 x
      have h2 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((c₁'.symm : Vec4 → D₁.M) ∘ c₁') (exp₁ y) x : Vec4) = x := by
        rw [hev.mfderiv_eq, mfderiv_id]
        change x = x; rfl
      have h3 : L₁ (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) x) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) (c₁' (exp₁ y))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) x) : Vec4) :=
        congrArg (fun (q : Vec4) => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁'.symm : Vec4 → D₁.M) q
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (c₁' : D₁.M → Vec4) (exp₁ y) x) : Vec4)) hc1_eq.symm
      exact h3.trans (h1.symm.trans h2)
    have hv_eq : (v : Vec4) = ∑ i : Fin 4, a₁ i • L₁ (EuclideanSpace.single i 1) := by
      have h1 := (hre v).symm.trans (congrArg L₁ (vec4_eq_sum_single a₁))
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul L₁ (a₁ i) _
    have hw_eq : (w : Vec4) = ∑ j : Fin 4, a₂ j • L₁ (EuclideanSpace.single j 1) := by
      have h1 := (hre w).symm.trans (congrArg L₁ (vec4_eq_sum_single a₂))
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul L₁ (a₂ j) _
    have hbilin {B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ} (u₁v u₂v : Fin 4 → Vec4) (c₁v c₂v : Fin 4 → ℝ) :
        B (∑ i : Fin 4, c₁v i • u₁v i) (∑ j : Fin 4, c₂v j • u₂v j) =
          ∑ i : Fin 4, ∑ j : Fin 4, c₁v i * c₂v j * B (u₁v i) (u₂v j) := by
      have h1 : B (∑ i : Fin 4, c₁v i • u₁v i) = ∑ i : Fin 4, c₁v i • B (u₁v i) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul B (c₁v i) (u₁v i)
      rw [h1, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    have hLe_sum (cv : Fin 4 → ℝ) :
        Le (∑ i : Fin 4, cv i • L₁ (EuclideanSpace.single i 1)) =
          ∑ i : Fin 4, cv i • Le (L₁ (EuclideanSpace.single i 1)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul Le (cv i) _
    have hcg1 : ∀ {p₁ p₂ : D₁.M}, p₁ = p₂ → ∀ (x y : Vec4), D₁.metric.form p₁ x y = D₁.metric.form p₂ x y := by rintro _ _ rfl _ _; rfl
    have hcg2 : ∀ {p₁ p₂ : D₂.M}, p₁ = p₂ → ∀ (x y : Vec4), D₂.metric.form p₁ x y = D₂.metric.form p₂ x y := by rintro _ _ rfl _ _; rfl
    let B₁ : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form (exp₁ y)
    let B₂ : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₂.metric.form (eψ_U (exp₁ y))
    change B₂ (Le v) (Le w) = B₁ v w
    rw [hv_eq, hw_eq, hLe_sum a₁, hLe_sum a₂,
      hbilin (B := B₂) _ _ a₁ a₂, hbilin (B := B₁) _ _ a₁ a₂]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hL2 : B₂ (Le (L₁ (EuclideanSpace.single i 1))) (Le (L₁ (EuclideanSpace.single j 1))) =
        metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₁ y) i j := by
      rw [show Le (L₁ (EuclideanSpace.single i 1)) = _ from hpush _,
          show Le (L₁ (EuclideanSpace.single j 1)) = _ from hpush _]
      dsimp only [metricMatInChart, Matrix.of_apply]
      exact (hcg2 hpt₂.symm _ _).trans
        (metricInChart_apply_eq_symm D₂.metric.toPseudoRiemannianMetric c₂' hc₂'_atlas hu₂_tgt _ _).symm
    have hL1 : B₁ (L₁ (EuclideanSpace.single i 1)) (L₁ (EuclideanSpace.single j 1)) =
        metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y) i j := by
      dsimp only [metricMatInChart, Matrix.of_apply]
      exact (hcg1 hpt₁.symm _ _).trans
        (metricInChart_apply_eq_symm D₁.metric.toPseudoRiemannianMetric c₁' hc₁'_atlas hu₁_tgt _ _).symm
    rw [hL2, hL1, congrFun (congrFun hmat i) j]

omit [Nonempty S] in
/-- A local isometry on a connected domain `exp₁ '' U₀` that agrees with a time-orientation-
preserving map `C.map` on an open subset `exp₁ '' D_bot` preserves time orientation everywhere. -/
private lemma preserves_of_connected_and_slab
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M)
    (eψ_U : OpenPartialHomeomorph D₁.M D₂.M)
    {U₀ D_bot : Set Vec4} {y₀ : Vec4}
    (oD_bot : IsOpen D_bot) (hD_bot_U₀ : D_bot ⊆ U₀) (hU₀_src : U₀ ⊆ exp₁.source)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hU₀_conn : IsConnected U₀)
    (heψ_U_src : eψ_U.source = exp₁ '' U₀)
    (hiso_ψ : D₁.metric.IsLocalIsometry D₂.metric eψ_U)
    (hy₀_D : y₀ ∈ D_bot)
    (hD_bot_C : ∀ y ∈ D_bot, exp₁ y ∈ C.map.source)
    (hagree_Dbot : ∀ y ∈ D_bot, eψ_U (exp₁ y) = C.map (exp₁ y)) :
    D₁.orient.Preserves D₂.orient eψ_U := by
  let P_pos : Set D₁.M := eψ_U.source ∩ {p | D₂.metric.form (eψ_U p) (D₂.orient.field (eψ_U p))
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) p (D₁.orient.field p)) < 0}
  let P_neg : Set D₁.M := eψ_U.source ∩ {p | 0 < D₂.metric.form (eψ_U p) (D₂.orient.field (eψ_U p))
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) p (D₁.orient.field p))}
  have oP_pos : IsOpen P_pos := D₁.orient.isOpen_preserving_locus D₂.orient eψ_U hiso_ψ
  have oP_neg : IsOpen P_neg := by
    have ho := D₁.orient.isOpen_preserving_locus (reverseTime D₂.orient) eψ_U hiso_ψ
    convert ho using 1; ext p; simp [P_neg, reverseTime, map_neg]
  have hcov : eψ_U.source ⊆ P_pos ∪ P_neg := fun p hp => by
    have htl : D₂.metric.form (eψ_U p) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) p (D₁.orient.field p))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (eψ_U : D₁.M → D₂.M) p (D₁.orient.field p)) < 0 := by
      rw [hiso_ψ.2.2 p hp]; exact D₁.orient.timelike p
    have hne := timelike_pair_ne_zero D₂.metric (eψ_U p) (D₂.orient.timelike (eψ_U p)) htl
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  have hconn_src : IsPreconnected eψ_U.source :=
    heψ_U_src ▸ hU₀_conn.isPreconnected.image exp₁ (hsm₁.continuousOn.mono hU₀_src)
  have hy₀_pos : exp₁ y₀ ∈ P_pos := by
    refine ⟨heψ_U_src ▸ ⟨y₀, hD_bot_U₀ hy₀_D, rfl⟩, ?_⟩
    have hev : (eψ_U : D₁.M → D₂.M) =ᶠ[𝓝 (exp₁ y₀)] C.map :=
      Filter.mem_of_superset ((exp₁.isOpen_image_of_subset_source oD_bot (hD_bot_U₀.trans hU₀_src)).mem_nhds ⟨y₀, hy₀_D, rfl⟩)
        fun _ ⟨z, hz, hzx⟩ => hzx ▸ hagree_Dbot z hz
    have hmf := congrArg (fun (L : Vec4 →L[ℝ] Vec4) => L (D₁.orient.field (exp₁ y₀)))
      (hev.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
    have hcg : ∀ {a b : D₂.M}, a = b → ∀ (x₁ x₂ : Vec4), x₁ = x₂ →
        D₂.metric.form a (D₂.orient.field a) x₁ = D₂.metric.form b (D₂.orient.field b) x₂ := by rintro _ _ rfl _ _ rfl; rfl
    exact (hcg (hagree_Dbot y₀ hy₀_D) _ _ hmf).trans_lt (C.preserves_orient _ (hD_bot_C y₀ hy₀_D))
  by_cases hneg_ne : (eψ_U.source ∩ P_neg).Nonempty
  · obtain ⟨p, _, hp1, hp2⟩ := hconn_src P_pos P_neg oP_pos oP_neg hcov ⟨_, hy₀_pos.1, hy₀_pos⟩ hneg_ne
    simp only [P_pos, P_neg, mem_inter_iff, mem_ofPred_eq] at hp1 hp2
    linarith only [hp1.2, hp2.2]
  · intro p hp
    rcases hcov hp with h1 | h2
    · exact h1.2
    · exact absurd ⟨p, hp, h2⟩ hneg_ne

/-- Step 9 helper: choose nested hyperboloid parameters `c < c'`, `τ < τ'` fitting inside
the bottom disk of radius `ε + δ / 4`. -/
private lemma exists_hyperboloid_params {ε δ : ℝ} (hε_pos : 0 < ε) (hδ_pos : 0 < δ) :
    ∃ c c' τ τ' : ℝ, 0 < c ∧ 0 < c' ∧ c < c' ∧ 0 < τ ∧ 0 < τ' ∧
      τ ^ 2 = (121 / 100 : ℝ) * c ∧ τ' ^ 2 = (121 / 100 : ℝ) * c' ∧
      τ < ε / 2 ∧ τ' < ε / 2 ∧ (ε + τ') ^ 2 - c' < (ε + δ / 4) ^ 2 := by
  let α : ℝ := min (ε / 4) (δ / 16)
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := α ^ 2 / 4
  let c₁ : ℝ := α ^ 2 / 2
  refine ⟨c₀, c₁, (11 / 10 : ℝ) * √c₀, (11 / 10 : ℝ) * √c₁,
    by positivity, by positivity, by dsimp [c₀, c₁]; nlinarith only [sq_pos_of_pos hα],
    by positivity, by positivity,
    by ring_nf; rw [Real.sq_sqrt (by positivity)],
    by ring_nf; rw [Real.sq_sqrt (by positivity)],
    ?_, ?_, ?_⟩
  · have hsq_eq : √c₀ = α / 2 := by rw [← Real.sqrt_sq (by positivity : 0 ≤ α / 2)]; congr 1; dsimp [c₀]; ring
    have hα_ε : α ≤ ε / 4 := min_le_left _ _
    rw [hsq_eq]; linarith only [hα_ε, hε_pos]
  · have hsq_le : √c₁ ≤ α := by rw [← Real.sqrt_sq hα.le]; apply Real.sqrt_le_sqrt; dsimp [c₁]; nlinarith only [sq_nonneg α]
    have hα_ε : α ≤ ε / 4 := min_le_left _ _
    linarith only [hsq_le, hα_ε, hε_pos]
  · have hsq_le : √c₁ ≤ α := by rw [← Real.sqrt_sq hα.le]; apply Real.sqrt_le_sqrt; dsimp [c₁]; nlinarith only [sq_nonneg α]
    have hα_δ : α ≤ δ / 16 := min_le_right _ _
    have hα_ε : α ≤ ε / 4 := min_le_left _ _
    have hτ'_le : (11 / 10 : ℝ) * √c₁ ≤ (11 / 10 : ℝ) * α := by linarith only [hsq_le]
    dsimp only [c₁]
    nlinarith only [hτ'_le, hα_δ, hα_ε, hε_pos, hδ_pos, hα, sq_nonneg α, Real.sqrt_nonneg c₁]

omit [Nonempty S] in
/-- Step 12 helper: apply `common_extension_of_hyperboloid_isometry` on the inner
hyperboloid cap `K` inside `U₀ = D_bot ∪ Sφ'` to contradict maximality of `C`. -/
private theorem contradict_max_via_hyperboloid
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (hmax : ∀ C' : CommonSubdev D₁ D₂,
      C.map.source ⊆ C'.map.source → (∀ p ∈ C.map.source, C'.map p = C.map p) →
        C'.map.source = C.map.source)
    {r₁ : D₁.M} (hr₁_fr : r₁ ∈ frontier C.map.source)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M) (exp₂ : OpenPartialHomeomorph Vec4 D₂.M)
    (eψ_U : OpenPartialHomeomorph D₁.M D₂.M)
    (c₁' : OpenPartialHomeomorph D₁.M Vec4) (c₂' : OpenPartialHomeomorph D₂.M Vec4)
    (eu₂ : OpenPartialHomeomorph Vec4 Vec4)
    {u₁ u₂ : Vec4 → Vec4} {Uy D_bot Sφ' : Set Vec4}
    {ρ₀ ε δ₂₀ δ δ₁ c c' τ τ' : ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ₁_pos : 0 < δ₁)
    (hc : 0 < c) (hc_lt : c < c') (hτ : 0 < τ) (hτ' : 0 < τ')
    (hτ_def : τ ^ 2 = (121 / 100 : ℝ) * c) (hτ'_def : τ' ^ 2 = (121 / 100 : ℝ) * c')
    (hτ_ε : τ < ε / 2) (hdisk_c' : (ε + τ') ^ 2 - c' < (ε + δ / 4) ^ 2)
    (hball₁ : Metric.ball 0 ρ₀ ⊆ exp₁.source)
    (hexp₁_0 : exp₁ 0 = r₁)
    (hexp₁_atlas : exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hfut₁ : exp₁ '' Metric.ball 0 ρ₀ ⊆ D₁.orient.chronologicalFuture (range D₁.marking.map))
    (hfut₂ : exp₂ '' Metric.ball 0 ρ₀ ⊆ D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hgauss₁ : ∀ y ∈ exp₁.source, ∀ w : Fin 4 → ℝ,
      Matrix.toBilin' (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y) (fun i => y.ofLp i) w =
        Matrix.toBilin' minkowskiMat (fun i => y.ofLp i) w)
    (hball₁_prop : ∀ y ∈ Metric.ball 0 ρ₀,
      (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y).det ≠ 0 ∧
      (∀ i j : Fin 4, |metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
      (∀ i j : Fin 4, |(metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
      D₁.orient.FutureTimelikeAt (exp₁ y) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp₁ y (EuclideanSpace.single 0 1)))
    (hD_bot_def : D_bot = {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧ ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2})
    (hSφ'_def : Sφ' = {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' < 0})
    (hU₀_open : IsOpen (D_bot ∪ Sφ'))
    (hU₀_Uy : D_bot ∪ Sφ' ⊆ Uy) (hUy_ball : Uy ⊆ Metric.ball 0 ρ₀)
    (hiso_ψ : D₁.metric.IsLocalIsometry D₂.metric eψ_U)
    (hori_ψ : D₁.orient.Preserves D₂.orient eψ_U)
    (heψ_U_src : eψ_U.source = exp₁ '' (D_bot ∪ Sφ'))
    (heψ_U_eq_c : ∀ p ∈ eψ_U.source, eψ_U p = c₂'.symm (c₁' p))
    (hc₁'_y : ∀ y ∈ Uy, c₁' (exp₁ y) = u₁ y)
    (heu₂_src : eu₂.source = {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀)
    (heu₂_coe : ∀ y : Vec4, eu₂ y = u₂ y)
    (hc₂'_symm_eq : ∀ z : Vec4, c₂'.symm z = exp₂ (eu₂.symm z))
    (hu₁_img_sub : u₁ '' Uy ⊆ u₂ '' ({y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀))
    (hD_bot_C : ∀ y ∈ D_bot, exp₁ y ∈ C.map.source)
    (hagree_Dbot : ∀ y ∈ D_bot, eψ_U (exp₁ y) = C.map (exp₁ y)) :
    False := by
  have hττ' : τ < τ' := by nlinarith only [hτ_def, hτ'_def, hc_lt, hτ, hτ']
  have hsub_c : (ε + τ) ^ 2 - c < (ε + τ') ^ 2 - c' := by
    have h1 : c' - c = (100 / 121 : ℝ) * (τ' ^ 2 - τ ^ 2) := by linarith only [hτ_def, hτ'_def]
    have h2 : 0 < (τ' - τ) * (2 * ε + (21 / 121 : ℝ) * (τ' + τ)) :=
      mul_pos (by linarith only [hττ']) (by linarith only [hε_pos, hτ, hτ'])
    nlinarith only [h1, h2]
  have hK_U₀ : {y : Vec4 | y 0 ∈ Icc (-ε) (τ / 2) ∧ (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c ≤ 0} ⊆ D_bot ∪ Sφ' := by
    intro y ⟨hy0, hφ⟩
    by_cases hbot : y 0 = -ε
    · left
      rw [hD_bot_def]
      refine ⟨⟨by linarith only [hbot, hδ₁_pos], by linarith only [hbot, hδ₁_pos]⟩, ?_⟩
      have h2 : ∑ i : Fin 3, (y i.succ) ^ 2 ≤ (ε + τ) ^ 2 - c := by rw [hbot] at hφ; linarith only [hφ]
      simpa [hbot] using lt_of_le_of_lt h2 (by nlinarith only [hsub_c, hdisk_c', hε_pos, hδ_pos])
    · right
      rw [hSφ'_def]
      refine ⟨⟨lt_of_le_of_ne hy0.1 (Ne.symm hbot), lt_of_le_of_lt hy0.2 (by linarith only [hττ'])⟩, ?_⟩
      have hsc : √c ≤ τ - y 0 := by
        have hsp : 0 ≤ ∑ i : Fin 3, (y i.succ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hpos : 0 ≤ τ - y 0 := by linarith only [hy0.2, hτ]
        nlinarith only [hφ, hsp, hpos, Real.sq_sqrt hc.le, Real.sqrt_nonneg c]
      have hsc_eq : √c = (10 / 11 : ℝ) * τ := by
        nlinarith only [hτ_def, Real.sq_sqrt hc.le, Real.sqrt_nonneg c, hτ]
      have hdiff_c : c' - c = (100 / 121 : ℝ) * (τ' - τ) * (τ' + τ) := by linarith only [hτ_def, hτ'_def]
      have hterm : 0 < (τ' - τ) * (2 * (τ - y 0) - (200 / 121 : ℝ) * τ + (21 / 121 : ℝ) * (τ' - τ)) :=
        mul_pos (by linarith only [hττ']) (by linarith only [hsc, hsc_eq, hττ', hτ])
      have hφ_diff : ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c') -
          ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c) < 0 := by
        have halg : ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c') -
            ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c) =
            -((τ' - τ) * (2 * (τ - y 0) - (200 / 121 : ℝ) * τ + (21 / 121 : ℝ) * (τ' - τ))) := by
          linear_combination hdiff_c
        linarith only [halg, hterm]
      linarith only [hφ, hφ_diff]
  let R : ℝ := ε + τ + 1
  have hR_gt : ε + τ < R := by dsimp only [R]; linarith only []
  let δ' : ℝ := min (min (δ₁ / 2) (τ / 4)) (δ / 16)
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_lt : δ' < τ / 2 + ε := by linarith only [((min_le_left _ _).trans (min_le_right _ _) : δ' ≤ τ / 4), hτ, hε_pos]
  have hbot_D : ∀ y : Vec4, y 0 = -ε → (∑ i : Fin 3, (y i.succ) ^ 2) - (-ε - τ) ^ 2 + c ≤ 0 → y ∈ D_bot :=
    fun y hy0 hφ => by
      rw [hD_bot_def]
      refine ⟨⟨by linarith only [hy0, hδ₁_pos], by linarith only [hy0, hδ₁_pos]⟩, ?_⟩
      rw [hy0, show |(-ε : ℝ) - (-ε)| = 0 by simp, mul_zero, sub_zero]
      nlinarith only [hφ, hsub_c, hdisk_c', hε_pos, hδ_pos]
  have hcol_D : ∀ y : Vec4, y 0 ∈ Ioo (-ε) (τ / 2) → (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c < 0 →
      y 0 < -ε + δ' → y ∈ D_bot := fun y hy0 hφ hlt => by
    rw [hD_bot_def]
    have hδ'1 : δ' ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ'd : δ' ≤ δ / 16 := min_le_right _ _
    have hy_sq : (y 0 - τ) ^ 2 < (ε + τ) ^ 2 := by nlinarith only [hy0.1, hy0.2, hτ, hε_pos]
    refine ⟨⟨by linarith only [hy0.1, hδ₁_pos], by linarith only [hlt, hδ'1, hδ₁_pos]⟩, ?_⟩
    have habs : |y 0 - (-ε)| < δ' := abs_lt.2 ⟨by linarith only [hy0.1, hδ'_pos], by linarith only [hlt]⟩
    nlinarith only [hφ, hy_sq, hsub_c, hdisk_c', habs, hδ'd, hδ_pos, hε_pos]
  obtain ⟨C', hC'_src, hC'_eq⟩ := common_extension_of_hyperboloid_isometry C
    (exp₁ := exp₁) (eψ := eψ_U) (U₀ := D_bot ∪ Sφ')
    hε_pos hc hτ_def hτ hτ_ε hR_gt hδ'_pos hδ'_lt hU₀_open
    (hU₀_Uy.trans (hUy_ball.trans hball₁)) hexp₁_atlas hsm₁ hK_U₀
    (fun y hy => (hball₁_prop y (hUy_ball (hU₀_Uy hy))).2.1)
    (fun y hy => (hball₁_prop y (hUy_ball (hU₀_Uy hy))).2.2.1)
    (fun y hy => (hball₁_prop y (hUy_ball (hU₀_Uy hy))).2.2.2)
    (fun y hy => hgauss₁ y (hball₁ (hUy_ball (hU₀_Uy (hK_U₀ hy)))))
    hiso_ψ hori_ψ (heψ_U_src.symm.subset)
    (by rintro _ ⟨y, ⟨hy0, hφ⟩, rfl⟩; exact hD_bot_C y (hbot_D y hy0 hφ))
    (by rintro _ ⟨y, hy, rfl⟩; exact hfut₁ ⟨y, hUy_ball (hU₀_Uy (hK_U₀ hy)), rfl⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      have hyU := hU₀_Uy (hK_U₀ hy)
      obtain ⟨z, hz_s2, hzu⟩ := hu₁_img_sub ⟨y, hyU, rfl⟩
      have hmem : exp₁ y ∈ eψ_U.source := heψ_U_src ▸ ⟨y, hK_U₀ hy, rfl⟩
      have hpt : eψ_U (exp₁ y) = exp₂ z := by
        rw [heψ_U_eq_c (exp₁ y) hmem, hc₁'_y y hyU, ← hzu, hc₂'_symm_eq, ← heu₂_coe z,
          eu₂.left_inv (heu₂_src.symm ▸ hz_s2)]
      change eψ_U (exp₁ y) ∈ _
      rw [hpt]; exact hfut₂ ⟨z, hz_s2.2, rfl⟩)
    (fun y ⟨hy0, hφ⟩ hlt => ⟨hD_bot_C y (hcol_D y hy0 hφ hlt), hagree_Dbot y (hcol_D y hy0 hφ hlt)⟩)
    (fun y ⟨hy0, hφ⟩ => hagree_Dbot y (hbot_D y hy0 hφ))
  have hEq_src := hmax C' (by rw [hC'_src]; exact subset_union_left) hC'_eq
  have hr₁_in : r₁ ∈ C'.map.source := by
    rw [hC'_src]; right
    refine ⟨0, ⟨⟨by change -ε < (0 : ℝ); linarith only [hε_pos],
        by change (0 : ℝ) < τ / 2; linarith only [hτ]⟩, ?_⟩, hexp₁_0⟩
    have : (∑ i : Fin 3, ((0 : Vec4) i.succ) ^ 2) - ((0 : Vec4) 0 - τ) ^ 2 + c = -(21 / 100 : ℝ) * c := by
      simp; linarith only [hτ_def]
    rw [this]; linarith only [hc]
  rw [hEq_src] at hr₁_in
  exact hr₁_fr.2 (by rwa [C.map.open_source.interior_eq])

/-- Pure Euclidean inclusions and openness for the hyperboloid cap `Sφ'`, closed cap `K'`,
bottom slab `D_bot`, and outer box `Uy`. -/
private lemma hyperboloid_sets_geometry
    {ρ₀ ε δ₁₀ δmax δ δ₁ c' τ' : ℝ}
    (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ₀ / 32) (hε_δ1 : ε ≤ δ₁₀ / 32)
    (hδmax_pos : 0 < δmax) (hδmax_ε : δmax ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ δmax / 2)
    (_hδ₁_pos : 0 < δ₁) (hδ₁_max_le : δ₁ ≤ δmax / 128) (hδ₁_δ : δ₁ ≤ δ / 8)
    (hδ₁_ε : δ₁ ≤ ε / 8) (hc' : 0 < c') (hτ' : 0 < τ') (hτ'_ε : τ' < ε / 2) :
    let R_box : ℝ := ε + τ' + ε / 4
    let Uy : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - ε / 8) (ε / 4 + ε / 8) ∧ (splitChart y).2 ∈ Metric.ball 0 (4 * ε)}
    let box₁ : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀}
    let Sδ : Set Vec4 := {y : Vec4 | |y 0 + ε| < δmax ∧ ‖(splitChart y).2‖ < ε + δmax}
    let φ' (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c'
    let K' : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-ε) (τ' / 2) ∧ φ' y ≤ 0}
    let Sφ' : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧ φ' y < 0}
    let D_bot : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧ ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2}
    IsOpen Uy ∧ IsOpen D_bot ∧ IsOpen (D_bot ∪ Sφ') ∧
      Uy ⊆ Metric.ball 0 ρ₀ ∧ Uy ⊆ box₁ ∧
      (∀ y : Vec4, y 0 ∈ Icc (-ε) (τ' / 2) → (∀ j : Fin 3, y j.succ ∈ Icc (-R_box) R_box) → y ∈ Uy) ∧
      (ε + τ') ^ 2 < R_box ^ 2 ∧ 0 < R_box ∧
      Sφ' ⊆ Uy ∧ K' ⊆ Uy ∧ D_bot ⊆ Sδ ∧ D_bot ⊆ Uy ∧ D_bot ∪ Sφ' ⊆ Uy := by
  intro R_box Uy box₁ Sδ φ' K' Sφ' D_bot
  have oUy : IsOpen Uy := (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
    (Metric.isOpen_ball.preimage spacePart_continuous)
  have oD_bot : IsOpen D_bot :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj i.succ).continuous.pow 2))
        ((continuous_const.sub (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).abs)).pow 2))
  have hU₀_open : IsOpen (D_bot ∪ Sφ') :=
    oD_bot.union ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (isOpen_Iio.preimage (((continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj i.succ).continuous.pow 2)).sub
        (((EuclideanSpace.proj (0 : Fin 4)).continuous.sub continuous_const).pow 2)).add continuous_const)))
  have hUy_ball : Uy ⊆ Metric.ball 0 ρ₀ := fun y ⟨hy0, hys⟩ => by
    rw [Metric.mem_ball, dist_zero_right] at hys ⊢
    have hn : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitChart y).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp [Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space, Real.norm_eq_abs, sq_abs]
    have h0 : (y 0) ^ 2 ≤ ((9 / 8 : ℝ) * ε) ^ 2 := by nlinarith only [hy0.1, hy0.2, hε_pos]
    nlinarith only [hn, h0, hys, hε_pos, hε_ρ, norm_nonneg y, norm_nonneg ((splitChart y).2)]
  have hUy_box₁ : Uy ⊆ box₁ := fun y ⟨hy0, hys⟩ =>
    ⟨⟨by linarith only [hy0.1, hε_pos, hε_δ1], by linarith only [hy0.2, hε_pos, hε_δ1]⟩,
      by rw [Metric.mem_ball, dist_zero_right] at hys ⊢; linarith only [hys, hε_pos, hε_δ1]⟩
  have hR_pos : 0 < R_box := by dsimp only [R_box]; linarith only [hε_pos, hτ']
  have hR_gt_hyp : (ε + τ') ^ 2 < R_box ^ 2 := by dsimp only [R_box]; nlinarith only [hε_pos, hτ']
  have hbig_all : ∀ y : Vec4, y 0 ∈ Icc (-ε) (τ' / 2) → (∀ j : Fin 3, y j.succ ∈ Icc (-R_box) R_box) → y ∈ Uy :=
    fun y hy0 hx => by
      refine ⟨⟨by linarith only [hy0.1, hε_pos], by linarith only [hy0.2, hτ'_ε, hε_pos]⟩, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hRb : R_box < (7 / 4 : ℝ) * ε := by dsimp only [R_box]; linarith only [hτ'_ε, hε_pos]
      have hsq : ‖(splitChart y).2‖ ^ 2 ≤ 3 * R_box ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin 3, ‖(splitChart y).2 i‖ ^ 2
            ≤ ∑ _i : Fin 3, R_box ^ 2 := Finset.sum_le_sum fun i _ => by
              change ‖y i.succ‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]; have hab : |y i.succ| ≤ R_box := abs_le.2 (hx i); nlinarith only [hab, abs_nonneg (y i.succ), hR_pos]
          _ = 3 * R_box ^ 2 := by simp
      nlinarith only [hsq, hRb, hR_pos, norm_nonneg ((splitChart y).2), hε_pos]
  have hSφ'_Uy : Sφ' ⊆ Uy := fun y hy => hbig_all y ⟨hy.1.1.le, hy.1.2.le⟩ fun j => by
    have h1 : (y j.succ) ^ 2 < (y 0 - τ') ^ 2 := by
      have hs := Finset.single_le_sum (fun i _ => sq_nonneg (y i.succ)) (Finset.mem_univ j)
      have hφ : (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' < 0 := hy.2
      exact lt_of_le_of_lt hs (by linarith only [hφ, hc'])
    have h2 : (y 0 - τ') ^ 2 ≤ (ε + τ') ^ 2 := by nlinarith only [hy.1.1, hy.1.2, hε_pos, hτ']
    have h3 : |y j.succ| ≤ R_box := by nlinarith only [h1, h2, hR_gt_hyp, hR_pos, sq_abs (y j.succ), abs_nonneg (y j.succ)]
    exact abs_le.1 h3
  have hK'_Uy : K' ⊆ Uy := fun y hy => hbig_all y hy.1 fun j => by
    have h1 : (y j.succ) ^ 2 ≤ (y 0 - τ') ^ 2 := by
      have hs := Finset.single_le_sum (fun i _ => sq_nonneg (y i.succ)) (Finset.mem_univ j)
      have hφ : (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c' ≤ 0 := hy.2
      exact hs.trans (by linarith only [hφ, hc'])
    have h2 : (y 0 - τ') ^ 2 ≤ (ε + τ') ^ 2 := by nlinarith only [hy.1.1, hy.1.2, hε_pos, hτ']
    have h3 : |y j.succ| ≤ R_box := by nlinarith only [h1, h2, hR_gt_hyp, hR_pos, sq_abs (y j.succ), abs_nonneg (y j.succ)]
    exact abs_le.1 h3
  have hD_bot_Sδ : D_bot ⊆ Sδ := fun y hy => by
    have h0 : |y 0 + ε| < δ₁ := abs_lt.2 ⟨by linarith only [hy.1.1], by linarith only [hy.1.2]⟩
    have hrad_pos : 0 < (ε + δ / 2) - 2 * |y 0 - (-ε)| := by
      have h0' : |y 0 - (-ε)| < δ₁ := by simpa [sub_neg_eq_add] using h0
      linarith only [h0', hδ₁_δ, hδ_pos, hε_pos]
    have hns : ‖(splitChart y).2‖ < (ε + δ / 2) - 2 * |y 0 - (-ε)| := by
      have hsq : ‖(splitChart y).2‖ ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa [Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space, Real.norm_eq_abs, sq_abs] using hy.2
      nlinarith only [hsq, hrad_pos, norm_nonneg ((splitChart y).2)]
    have habs_nn : 0 ≤ |y 0 - (-ε)| := abs_nonneg _
    refine ⟨by linarith only [h0, hδ₁_max_le, hδmax_pos], by linarith only [hns, hδ_le, hδmax_pos, habs_nn]⟩
  have hD_bot_Uy : D_bot ⊆ Uy := fun y hy => by
    have hS := hD_bot_Sδ hy
    refine ⟨⟨by linarith only [hy.1.1, hδ₁_ε, hε_pos], by linarith only [hy.1.2, hδ₁_ε, hε_pos]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hS.2, hδmax_ε, hε_pos]
  exact ⟨oUy, oD_bot, hU₀_open, hUy_ball, hUy_box₁, hbig_all, hR_gt_hyp, hR_pos,
    hSφ'_Uy, hK'_Uy, hD_bot_Sδ, hD_bot_Uy, union_subset hD_bot_Uy hSφ'_Uy⟩

omit [Nonempty S] in
/-- Steps 9–12 of `not_future_frontier_pair`: given harmonic coordinate charts
matching on a bottom slab around `{-ε} × closedBall 0 ε`, bootstrap the vacuum
wave equation up a hyperboloid cap and extend `C` past `r₁`. -/
private theorem hyperboloid_extension_contradiction {m : ℕ}
    (H : HarmonicVacuumWaveSystem.{uM} m)
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (hmax : ∀ C' : CommonSubdev D₁ D₂,
      C.map.source ⊆ C'.map.source → (∀ p ∈ C.map.source, C'.map p = C.map p) →
        C'.map.source = C.map.source)
    {r₁ : D₁.M} (hr₁_fr : r₁ ∈ frontier C.map.source)
    (exp₁ : OpenPartialHomeomorph Vec4 D₁.M) (exp₂ : OpenPartialHomeomorph Vec4 D₂.M)
    {ρ₀ : ℝ} (_hρ₀ : 0 < ρ₀)
    (hball₁ : Metric.ball 0 ρ₀ ⊆ exp₁.source) (hball₂ : Metric.ball 0 ρ₀ ⊆ exp₂.source)
    (hexp₁_0 : exp₁ 0 = r₁)
    (hexp₁_atlas : exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hexp₂_atlas : exp₂.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hfut₁ : exp₁ '' Metric.ball 0 ρ₀ ⊆ D₁.orient.chronologicalFuture (range D₁.marking.map))
    (hfut₂ : exp₂ '' Metric.ball 0 ρ₀ ⊆ D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hgauss₁ : ∀ y ∈ exp₁.source, ∀ w : Fin 4 → ℝ,
      Matrix.toBilin' (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y) (fun i => y.ofLp i) w =
        Matrix.toBilin' minkowskiMat (fun i => y.ofLp i) w)
    (hball₁_prop : ∀ y ∈ Metric.ball 0 ρ₀,
      (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y).det ≠ 0 ∧
      (∀ i j : Fin 4, |metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
      (∀ i j : Fin 4, |(metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
      D₁.orient.FutureTimelikeAt (exp₁ y) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp₁ y (EuclideanSpace.single 0 1)))
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₁.M → Type _))
    (hmet₁ : D₁.metric.toPseudoRiemannianMetric.Compatible DM₁) (htor₁ : DM₁.torsion = 0)
    (DM₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _))
    (hmet₂ : D₂.metric.toPseudoRiemannianMetric.Compatible DM₂) (htor₂ : DM₂.torsion = 0)
    {ε δ₁₀ δ₂₀ r_ball δmax δ δ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ₀ / 32) (hε_δ1 : ε ≤ δ₁₀ / 32) (hε_δ2 : ε ≤ δ₂₀ / 32)
    (hr_ball : 0 < r_ball) (hr_ball_ρ : r_ball ≤ ρ₀ / 2) (hr_ball_δ2 : r_ball ≤ δ₂₀ / 2)
    (hε_rb : ε ≤ r_ball / 32)
    (hδmax_pos : 0 < δmax) (hδmax_ε : δmax ≤ ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ δmax / 2)
    (hδ₁_pos : 0 < δ₁) (hδ₁_max_le : δ₁ ≤ δmax / 128) (hδ₁_δ : δ₁ ≤ δ / 8)
    (hδ₁_ε : δ₁ ≤ ε / 8) (_hδ₁_δ2 : δ₁ ≤ δ₂₀ / 8)
    {u₁ u₂ : Vec4 → Vec4}
    (hu₁_sm : ContDiffOn ℝ ∞ u₁ {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀})
    (hu₂_sm : ContDiffOn ℝ ∞ u₂ {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀})
    (hu₁_harm : ∀ y ∈ {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀}, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ a b *
        chartJet ((fun _pd_y => chartJet (fun z => u₁ z k) _pd_y b)) y a =
      ∑ a : Fin 4,
        (∑ p : Fin 4, ∑ r : Fin 4, (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ p r *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₁.symm DM₁ (exp₁ y)
            (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
        chartJet (fun z => u₁ z k) y a)
    (hu₂_harm : ∀ y ∈ {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀}, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ a b *
        chartJet ((fun _pd_y => chartJet (fun z => u₂ z k) _pd_y b)) y a =
      ∑ a : Fin 4,
        (∑ p : Fin 4, ∑ r : Fin 4, (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ p r *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₂.symm DM₂ (exp₂ y)
            (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) a) *
        chartJet (fun z => u₂ z k) y a)
    (hu₁_close : ∀ y ∈ {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀},
      ‖fderiv ℝ u₁ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₂_close : ∀ y ∈ {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀},
      ‖fderiv ℝ u₂ y - ContinuousLinearMap.id ℝ Vec4‖ ≤ 1 / 64)
    (hu₁_p₀ : u₁ (splitChart.symm ((-ε), 0)) = splitChart.symm ((-ε), 0))
    (hu₂_p₀ : u₂ (splitChart.symm ((-ε), 0)) = splitChart.symm ((-ε), 0))
    (eu₁ eu₂ : OpenPartialHomeomorph Vec4 Vec4)
    (heu₁_src : eu₁.source = {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀} ∩ Metric.ball 0 ρ₀)
    (heu₂_src : eu₂.source = {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀)
    (heu₁_coe : ∀ y : Vec4, eu₁ y = u₁ y) (heu₂_coe : ∀ y : Vec4, eu₂ y = u₂ y)
    (heu₁_sm : ContDiffOn ℝ ∞ (eu₁ : Vec4 → Vec4) eu₁.source)
    (heu₁_smi : ContDiffOn ℝ ∞ (eu₁.symm : Vec4 → Vec4) eu₁.target)
    (heu₂_sm : ContDiffOn ℝ ∞ (eu₂ : Vec4 → Vec4) eu₂.source)
    (heu₂_smi : ContDiffOn ℝ ∞ (eu₂.symm : Vec4 → Vec4) eu₂.target)
    (heu₁_sub : eu₁.source ⊆ exp₁.symm.target) (heu₂_sub : eu₂.source ⊆ exp₂.symm.target)
    (heu₁_tgt : eu₁.target = u₁ '' ({y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀} ∩ Metric.ball 0 ρ₀))
    (heu₂_tgt : eu₂.target = u₂ '' ({y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀))
    (hslab_C : ∀ y : Vec4, |y 0 + ε| < δmax ∧ ‖(splitChart y).2‖ < ε + δmax →
      exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) ∈ exp₂.target ∧
      exp₂.symm (C.map (exp₁ y)) ∈ {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀} ∩ Metric.ball 0 ρ₀)
    (heq_bot : ∀ t ∈ Icc (-ε - δ₁) (-ε + δ₁), ∀ x : Vec3,
      (∑ i : Fin 3, (x i) ^ 2) < ((ε + δ / 2) - 2 * |t - (-ε)|) ^ 2 →
      u₁ (splitChart.symm (t, x)) = u₂ (exp₂.symm (C.map (exp₁ (splitChart.symm (t, x)))))) : False := by
  classical
  let box₂ : Set Vec4 := {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀}
  let θ (y : Vec4) : Vec4 := exp₂.symm (C.map (exp₁ y))
  let c₁' := exp₁.symm.trans eu₁
  let c₂' := exp₂.symm.trans eu₂
  have hc₁'_atlas : c₁' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₁'
      (fun p hp => ((heu₁_sm.contMDiffOn.contMDiffAt (eu₁.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₁_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₁_atlas hz.2).comp z
        (heu₁_smi.contMDiffOn.contMDiffAt (eu₁.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  have hc₂'_atlas : c₂' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₂'
      (fun p hp => ((heu₂_sm.contMDiffOn.contMDiffAt (eu₂.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₂_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₂_atlas hz.2).comp z
        (heu₂_smi.contMDiffOn.contMDiffAt (eu₂.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  -- Step 9: Choose tiny `c < c'` with `τ = (11/10)√c`, `τ' = (11/10)√c'`, so `0 ∈ Sφ` and `K ⊆ K' ⊆ U₀`.
  obtain ⟨c, c', τ, τ', hc, hc', hc_lt, hτ, hτ', hτ_def, hτ'_def, hτ_ε, hτ'_ε, hdisk_c'⟩ :=
    exists_hyperboloid_params hε_pos hδ_pos
  -- Step 10: Define `Uy`, `R_box`, `D_bot`, `Sφ'`, `U₀`, and run `bootstrap_wave_eq_on_hyperboloid`.
  let R_box : ℝ := ε + τ' + ε / 4
  let Uy : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - ε / 8) (ε / 4 + ε / 8) ∧ (splitChart y).2 ∈ Metric.ball 0 (4 * ε)}
  let φ' (y : Vec4) : ℝ := (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ') ^ 2 + c'
  let Sφ' : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε) (τ' / 2) ∧ φ' y < 0}
  let D_bot : Set Vec4 := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₁) (-ε + δ₁) ∧ ∑ i : Fin 3, (y i.succ) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2}
  let U₀ : Set Vec4 := D_bot ∪ Sφ'
  obtain ⟨oUy, oD_bot, hU₀_open, hUy_ball, hUy_box₁, hbig_all, hR_gt_hyp, hR_pos,
    hSφ'_Uy, hK'_Uy, hD_bot_Sδ, hD_bot_Uy, hU₀_Uy⟩ :=
    hyperboloid_sets_geometry (δ₁₀ := δ₁₀) (c' := c')
      hε_pos hε_ρ hε_δ1 hδmax_pos hδmax_ε hδ_pos hδ_le hδ₁_pos hδ₁_max_le hδ₁_δ hδ₁_ε hc' hτ' hτ'_ε
  -- Show `u₁ '' Uy ⊆ u₂ '' (box₂ ∩ ball 0 ρ₀)`.
  have hu₁_img_sub : u₁ '' Uy ⊆ u₂ '' (box₂ ∩ Metric.ball 0 ρ₀) :=
    u₁_image_subset_u₂_image hε_pos hε_ρ hε_δ1 hε_δ2 hr_ball hr_ball_ρ hr_ball_δ2 hε_rb
      hUy_box₁ (fun _ hy => hy) hu₁_sm hu₂_sm hu₁_close hu₂_close hu₁_p₀ hu₂_p₀
  let eψ : OpenPartialHomeomorph D₁.M D₂.M := c₁'.trans c₂'.symm
  have heψ_src_U₀ : exp₁ '' Uy ⊆ eψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz_s2, hzu⟩ := hu₁_img_sub ⟨y, hy, rfl⟩
    have hc1_src : exp₁ y ∈ c₁'.source := ⟨exp₁.map_source (hball₁ (hUy_ball hy)), by
      change exp₁.symm (exp₁ y) ∈ eu₁.source; rw [exp₁.left_inv (hball₁ (hUy_ball hy)), heu₁_src]; exact ⟨hUy_box₁ hy, hUy_ball hy⟩⟩
    have hc1_eq : c₁' (exp₁ y) = u₁ y := by
      change eu₁ (exp₁.symm (exp₁ y)) = u₁ y; rw [exp₁.left_inv (hball₁ (hUy_ball hy)), heu₁_coe]
    have hu2_tgt : u₁ y ∈ c₂'.target := by
      rw [← hzu]
      refine ⟨?_, ?_⟩
      · rw [heu₂_tgt]; exact ⟨z, hz_s2, rfl⟩
      · change eu₂.symm (u₂ z) ∈ exp₂.source; rw [← heu₂_coe z, eu₂.left_inv (heu₂_src.symm ▸ hz_s2)]; exact hball₂ hz_s2.2
    exact ⟨hc1_src, by change c₁' (exp₁ y) ∈ c₂'.target; rw [hc1_eq]; exact hu2_tgt⟩
  have hagree_Dbot : ∀ y ∈ D_bot, eψ (exp₁ y) = C.map (exp₁ y) := fun y hy => by
    have hg := hslab_C y (hD_bot_Sδ hy)
    have heq_y : u₁ y = u₂ (θ y) := by
      have hsp : ∑ i : Fin 3, ((splitChart y).2 i) ^ 2 < ((ε + δ / 2) - 2 * |y 0 - (-ε)|) ^ 2 := hy.2
      simpa [show ∀ y : Vec4, splitChart.symm (y 0, (splitChart y).2) = y from fun y => by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y] using heq_bot (y 0) ⟨hy.1.1.le, hy.1.2.le⟩ ((splitChart y).2) hsp
    have hC_in_c2 : C.map (exp₁ y) ∈ c₂'.source :=
      ⟨hg.2.1, by rw [heu₂_src]; exact hg.2.2⟩
    change c₂'.symm (c₁' (exp₁ y)) = C.map (exp₁ y)
    have hc1_eq : c₁' (exp₁ y) = u₁ y := by
      change eu₁ (exp₁.symm (exp₁ y)) = u₁ y; rw [exp₁.left_inv (hball₁ (hUy_ball (hD_bot_Uy hy))), heu₁_coe]
    have hc2_eq : c₂' (C.map (exp₁ y)) = u₂ (θ y) := by
      change eu₂ (exp₂.symm (C.map (exp₁ y))) = u₂ (θ y); rw [heu₂_coe]
    rw [hc1_eq, heq_y, ← hc2_eq, c₂'.left_inv hC_in_c2]
  -- Apply `metric_eq_on_hyperboloid` to obtain metric equality on `Sφ'`.
  have hboot : ∀ y ∈ Sφ', metricMatInChart D₁.metric.toPseudoRiemannianMetric c₁' (u₁ y) =
      metricMatInChart D₂.metric.toPseudoRiemannianMetric c₂' (u₁ y) :=
    metric_eq_on_hyperboloid H C exp₁ exp₂ hball₁ hball₂ hexp₁_atlas hexp₂_atlas hgauss₁
      (fun y hy => (hball₁_prop y hy).1)
      (fun y hy => (hball₁_prop y hy).2.2.1)
      DM₁ hmet₁ htor₁ DM₂ hmet₂ htor₂
      hε_pos hδ_pos hδ₁_pos hc' hτ'_def hτ' hτ'_ε hR_gt_hyp hR_pos hdisk_c'
      oUy oD_bot rfl hUy_ball hUy_box₁ hD_bot_Uy
      (fun y hy => (hslab_C y (hD_bot_Sδ hy)).1)
      hbig_all hK'_Uy hu₁_sm hu₁_harm hu₂_harm hu₁_close hu₂_close hu₁_img_sub
      eu₁ eu₂ heu₁_src heu₂_src heu₁_coe heu₂_coe heu₁_sm heu₁_smi heu₂_sm heu₂_smi
      heu₁_sub heu₂_sub heu₁_tgt heu₂_tgt hc₁'_atlas hc₂'_atlas hagree_Dbot
  -- Step 11: Restrict `eψ` to `exp₁ '' U₀`, verify local isometry & orientation preservation.
  let eψ_U : OpenPartialHomeomorph D₁.M D₂.M :=
    eψ.restrOpen (exp₁ '' U₀) (exp₁.isOpen_image_of_subset_source hU₀_open (hU₀_Uy.trans (hUy_ball.trans hball₁)))
  have heψ_U_src : eψ_U.source = exp₁ '' U₀ :=
    inter_eq_right.2 ((image_mono hU₀_Uy).trans heψ_src_U₀)
  have hiso_ψ : D₁.metric.IsLocalIsometry D₂.metric eψ_U :=
    localIsometry_of_metric_eq_and_slab C exp₁ c₁' c₂' hball₁ hUy_ball hD_bot_Uy hSφ'_Uy oD_bot
      hc₁'_atlas hc₂'_atlas
      (fun y hy => by change eu₁ (exp₁.symm (exp₁ y)) = u₁ y; rw [exp₁.left_inv (hball₁ (hUy_ball hy)), heu₁_coe])
      heψ_src_U₀
      (fun y hy => (hslab_C y (hD_bot_Sδ hy)).1)
      hagree_Dbot hboot eψ_U heψ_U_src
      (inter_subset_left)
      (by rintro q ⟨hq, _⟩; exact hq)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hU₀_conn : IsConnected U₀ :=
    isConnected_slab_union_cap hε_pos hδ_pos hδ₁_pos hδ₁_δ hδ₁_ε hτ' hdisk_c' rfl
  have hori_ψ : D₁.orient.Preserves D₂.orient eψ_U :=
    preserves_of_connected_and_slab C exp₁ eψ_U oD_bot subset_union_left
      (hU₀_Uy.trans (hUy_ball.trans hball₁)) hsm₁ hU₀_conn heψ_U_src hiso_ψ
      (show splitChart.symm ((-ε), 0) ∈ D_bot from ⟨⟨by rw [splitChart_symm_zero]; linarith only [hδ₁_pos], by rw [splitChart_symm_zero]; linarith only [hδ₁_pos]⟩,
        by rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_time]; simp_rw [splitChart_symm_succ]; simp; nlinarith [hε_pos, hδ_pos]⟩)
      (fun y hy => (hslab_C y (hD_bot_Sδ hy)).1)
      hagree_Dbot
  -- Step 12: Apply `common_extension_of_hyperboloid_isometry` and contradict maximality of `C`.
  exact contradict_max_via_hyperboloid C hmax hr₁_fr exp₁ exp₂ eψ_U c₁' c₂' eu₂
    (δ₂₀ := δ₂₀)
    hε_pos hδ_pos hδ₁_pos hc hc_lt hτ hτ' hτ_def hτ'_def hτ_ε hdisk_c'
    hball₁ hexp₁_0 hexp₁_atlas hsm₁ hfut₁ hfut₂ hgauss₁ hball₁_prop
    rfl rfl hU₀_open hU₀_Uy hUy_ball hiso_ψ hori_ψ heψ_U_src
    (fun _ _ => rfl)
    (fun y hy => by change eu₁ (exp₁.symm (exp₁ y)) = u₁ y; rw [exp₁.left_inv (hball₁ (hUy_ball hy)), heu₁_coe])
    heu₂_src heu₂_coe (fun _ => rfl) hu₁_img_sub
    (fun y hy => (hslab_C y (hD_bot_Sδ hy)).1)
    hagree_Dbot

/-- No maximal common globally hyperbolic subdevelopment can have a frontier pair
in the chronological future of the initial hypersurface. -/
private theorem not_future_frontier_pair {m : ℕ}
    (H : HarmonicVacuumWaveSystem.{uM} m)
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (hmax : ∀ C' : CommonSubdev D₁ D₂,
      C.map.source ⊆ C'.map.source → (∀ p ∈ C.map.source, C'.map p = C.map p) →
        C'.map.source = C.map.source)
    {p₁ : D₁.M} {p₂ : D₂.M}
    (hp₁ : p₁ ∈ frontier C.map.source)
    (hp₁F : p₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map))
    (hp₂F : p₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hcl : InGraphClosure C.map p₁ p₂) : False := by
  classical
  -- Step 1: Minimal frontier pair and matching Gaussian normal coordinates on the past cone.
  obtain ⟨r₁, r₂, exp₁, exp₂, ρ₀, hr₁_fr, _, _, _, _, hρ₀, hball₁, hball₂, hexp₁_0, _,
    hexp₁_atlas, hexp₂_atlas, hsm₁, hsm₂, hfut₁, hfut₂, hg₁_0, hg₂_0, hgauss₁, _,
    hball₁_prop, hball₂_prop, hcone_eq⟩ :=
    normal_charts_past_cone_eq C hp₁ hp₁F hp₂F hcl
  obtain ⟨DM₁, hmet₁, htor₁⟩ := AtlasConnection.existsCompatibleTorsionFree D₁.metric.toPseudoRiemannianMetric
  obtain ⟨DM₂, hmet₂, htor₂⟩ := AtlasConnection.existsCompatibleTorsionFree D₂.metric.toPseudoRiemannianMetric
  let g₁ := metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm
  let g₂ := metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm
  let B₁ (q : Vec4) (α : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ r : Fin 4, (g₁ q)⁻¹ p r *
      (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₁.symm DM₁ (exp₁ q)
        (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) α
  let B₂ (q : Vec4) (α : Fin 4) : ℝ :=
    ∑ p : Fin 4, ∑ r : Fin 4, (g₂ q)⁻¹ p r *
      (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis exp₂.symm DM₂ (exp₂ q)
        (EuclideanSpace.single p 1) (EuclideanSpace.single r 1)) α
  have hg₁_sm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => g₁ y i j) (Metric.ball 0 ρ₀) := fun y hy =>
    ((AtlasChart.metricField_smooth D₁.metric.toPseudoRiemannianMetric exp₁.symm hexp₁_atlas
      (exp₁.map_source (hball₁ hy))
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).comp y
      (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds (hball₁ hy)))).contDiffAt.contDiffWithinAt
  have hg₂_sm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => g₂ y i j) (Metric.ball 0 ρ₀) := fun y hy =>
    ((AtlasChart.metricField_smooth D₂.metric.toPseudoRiemannianMetric exp₂.symm hexp₂_atlas
      (exp₂.map_source (hball₂ hy))
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).comp y
      (hsm₂.contMDiffAt (exp₂.open_source.mem_nhds (hball₂ hy)))).contDiffAt.contDiffWithinAt
  have hg₁_inv_sm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => (g₁ y)⁻¹ i j) (Metric.ball 0 ρ₀) :=
    contDiffOn_matrix_inv_entry Metric.isOpen_ball hg₁_sm (fun y hy => (hball₁_prop y hy).1) i j
  have hg₂_inv_sm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => (g₂ y)⁻¹ i j) (Metric.ball 0 ρ₀) :=
    contDiffOn_matrix_inv_entry Metric.isOpen_ball hg₂_sm (fun y hy => (hball₂_prop y hy).1) i j
  have hB₁_sm (α : Fin 4) : ContDiffOn ℝ ∞ (fun y => B₁ y α) (Metric.ball 0 ρ₀) :=
    harmonic_B_smooth D₁.metric DM₁ hmet₁ htor₁ exp₁.symm hexp₁_atlas hball₁ hg₁_inv_sm α
  have hB₂_sm (α : Fin 4) : ContDiffOn ℝ ∞ (fun y => B₂ y α) (Metric.ball 0 ρ₀) :=
    harmonic_B_smooth D₂.metric DM₂ hmet₂ htor₂ exp₂.symm hexp₂_atlas hball₂ hg₂_inv_sm α
  -- Step 2: Obtain perturbed harmonic coordinate solvers on both sides (`η = 1 / 64`).
  have hmink_inv : minkowskiMat⁻¹ = minkowskiMat :=
    Matrix.inv_eq_right_inv (by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        (simp [minkowskiMat]; try (change (1 : ℝ) * 1 = 1; norm_num)))
  obtain ⟨ε₁₀, δ₁₀, hε₁₀, hδ₁₀, hsolv₁⟩ :=
    exists_harmonic_coords_with_perturbed_data Metric.isOpen_ball (Metric.mem_ball_self hρ₀)
      hg₁_inv_sm (fun y _ => (metricMatInChart_symm _ _ y).inv)
      (by show (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm 0)⁻¹ = minkowskiMat
          rw [hg₁_0]; exact hmink_inv) hB₁_sm (by norm_num : (0 : ℝ) < 1 / 64)
  obtain ⟨ε₂₀, δ₂₀, hε₂₀, hδ₂₀, hsolv₂⟩ :=
    exists_harmonic_coords_with_perturbed_data Metric.isOpen_ball (Metric.mem_ball_self hρ₀)
      hg₂_inv_sm (fun y _ => (metricMatInChart_symm _ _ y).inv)
      (by show (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm 0)⁻¹ = minkowskiMat
          rw [hg₂_0]; exact hmink_inv) hB₂_sm (by norm_num : (0 : ℝ) < 1 / 64)
  -- Step 3: Choose `ε` small enough that both boxes contain `Uy` and `u₁ '' Uy ⊆ u₂ '' ball p₀ r_ball`.
  let r_ball : ℝ := min (ρ₀ / 2) (min (δ₁₀ / 2) (δ₂₀ / 2))
  have hr_ball : 0 < r_ball := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ε : ℝ := min (min (ε₁₀ / 2) (ε₂₀ / 2)) (min (ρ₀ / 32) (min (δ₁₀ / 32) (min (δ₂₀ / 32) (r_ball / 32))))
  have hε_pos : 0 < ε := by positivity
  have hε_1 : ε ∈ Ioo 0 ε₁₀ := ⟨hε_pos, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)⟩
  have hε_2 : ε ∈ Ioo 0 ε₂₀ := ⟨hε_pos, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)⟩
  have hε_ρ : ε ≤ ρ₀ / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ1 : ε ≤ δ₁₀ / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_δ2 : ε ≤ δ₂₀ / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_rb : ε ≤ r_ball / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Step 4: Solve `u₂` first with zero perturbation `w₀ = 0, w₁ = 0`.
  obtain ⟨N₂, μ₂, hμ₂, hget₂⟩ := hsolv₂ ε hε_2
  obtain ⟨u₂, hu₂_sm, hu₂_harm, hu₂_init, hu₂_close⟩ :=
    hget₂ 0 0 contDiff_const contDiff_const (fun _ _ _ => ⟨by simp [hμ₂.le], by simp [hμ₂.le]⟩)
  let box₂ : Set Vec4 := {y | y 0 ∈ Ioo (-ε - δ₂₀) δ₂₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₂₀}
  have obox₂ : IsOpen box₂ := (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
    (Metric.isOpen_ball.preimage spacePart_continuous)
  have hconv₂ : Convex ℝ box₂ :=
    ((convex_Ioo (-ε - δ₂₀) δ₂₀).linear_preimage (EuclideanSpace.proj (0 : Fin 4)).toLinearMap).inter
      ((convex_ball (0 : Vec3) δ₂₀).linear_preimage
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
          (LinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj i.succ).toLinearMap)))
  -- Step 5: Open convex slab `S_δ` around the compact past-cone disk `Kε = {-ε} × closedBall 0 ε`.
  let S_good : Set Vec4 := {y : Vec4 | y ∈ Metric.ball 0 ρ₀ ∧ y ∈ box₂ ∧ exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) ∈ exp₂.target}
  have hS_good_open : IsOpen S_good := by
    have h1 : IsOpen (exp₁.source ∩ exp₁ ⁻¹' C.map.source) :=
      exp₁.continuousOn.isOpen_inter_preimage exp₁.open_source C.map.open_source
    have h2 : IsOpen ((exp₁.source ∩ exp₁ ⁻¹' C.map.source) ∩ (C.map ∘ exp₁) ⁻¹' exp₂.target) :=
      (C.map.continuousOn.comp (exp₁.continuousOn.mono inter_subset_left) (fun _ h => h.2)).isOpen_inter_preimage h1 exp₂.open_target
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    exact Filter.mem_of_superset
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy.1)
        (Filter.inter_mem (obox₂.mem_nhds hy.2.1) (h2.mem_nhds ⟨⟨hball₁ hy.1, hy.2.2.1⟩, hy.2.2.2⟩)))
      fun z ⟨hz1, hz2, hz3⟩ => ⟨hz1, hz2, hz3.1.2, hz3.2⟩
  let Kε : Set Vec4 := (fun x : Vec3 => splitChart.symm ((-ε), x)) '' Metric.closedBall 0 ε
  have hKε_cpt : IsCompact Kε :=
    (isCompact_closedBall (0 : Vec3) ε).image (splitChart.symm.continuous.comp (continuous_const.prodMk continuous_id))
  let θ (y : Vec4) : Vec4 := exp₂.symm (C.map (exp₁ y))
  have hKε_good : Kε ⊆ S_good := by
    rintro _ ⟨x, hx, rfl⟩
    have hnx : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hny : ‖splitChart.symm ((-ε), x)‖ < ρ₀ := by
      have hsq : ‖splitChart.symm ((-ε), x)‖ ^ 2 = ε ^ 2 + ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
        simp [splitChart_symm_zero, splitChart_symm_succ, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, hnx, hε_pos, hε_ρ, hρ₀, norm_nonneg (splitChart.symm ((-ε), x)), norm_nonneg x]
    have hmem_ρ : splitChart.symm ((-ε), x) ∈ Metric.ball 0 ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hny
    have hcone : (splitChart.symm ((-ε), x)) 0 ≤ -‖(splitChart (splitChart.symm ((-ε), x))).2‖ := by
      rw [splitChart_symm_zero, splitChart.apply_symm_apply]; linarith
    have hne : splitChart.symm ((-ε), x) ≠ 0 := fun h => by have := congrArg (fun z : Vec4 => z 0) h; simp [splitChart_symm_zero] at this; linarith
    obtain ⟨hsrc, heq⟩ := hcone_eq _ hmem_ρ hcone hne
    have hbox : splitChart.symm ((-ε), x) ∈ box₂ := ⟨⟨by rw [splitChart_symm_zero]; linarith, by rw [splitChart_symm_zero]; linarith⟩,
      by rw [splitChart.apply_symm_apply, Metric.mem_ball, dist_zero_right]; linarith⟩
    exact ⟨hmem_ρ, hbox, hsrc, heq ▸ exp₂.map_source (hball₂ hmem_ρ)⟩
  have hθ_sm : ContDiffOn ℝ ∞ θ S_good := fun y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) y :=
      hsm₁.contMDiffAt (exp₁.open_source.mem_nhds (hball₁ hy.1))
    have h2 : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (C.map : D₁.M → D₂.M) (exp₁ y) :=
      C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds hy.2.2.1)
    have h3 : ContMDiffAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₂.symm : D₂.M → Vec4) (C.map (exp₁ y)) :=
      contMDiffAt_of_mem_maximalAtlas hexp₂_atlas hy.2.2.2
    exact (h3.comp y (h2.comp y h1)).contDiffAt.contDiffWithinAt
  let S_good2 : Set Vec4 := {y ∈ S_good | θ y ∈ box₂ ∩ Metric.ball 0 ρ₀ ∧ ‖fderiv ℝ (u₂ ∘ θ) y - ContinuousLinearMap.id ℝ Vec4‖ < 1 / 4}
  have hKε_θ_id (x : Vec3) (hx : x ∈ Metric.closedBall (0 : Vec3) ε) :
      θ (splitChart.symm ((-ε), x)) = splitChart.symm ((-ε), x) := by
    have hy := hKε_good ⟨x, hx, rfl⟩
    have hcone : (splitChart.symm ((-ε), x)) 0 ≤ -‖(splitChart (splitChart.symm ((-ε), x))).2‖ := by
      have : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [splitChart_symm_zero, splitChart.apply_symm_apply]; linarith
    have hne : splitChart.symm ((-ε), x) ≠ 0 := fun h => by have := congrArg (fun z : Vec4 => z 0) h; simp [splitChart_symm_zero] at this; linarith
    obtain ⟨_, heq⟩ := hcone_eq _ hy.1 hcone hne
    change exp₂.symm (C.map (exp₁ (splitChart.symm ((-ε), x)))) = splitChart.symm ((-ε), x)
    rw [heq, exp₂.left_inv (hball₂ hy.1)]
  have hKε_θ_fd (x : Vec3) (hx : x ∈ Metric.closedBall (0 : Vec3) ε) :
      fderiv ℝ θ (splitChart.symm ((-ε), x)) = ContinuousLinearMap.id ℝ Vec4 := by
    have hnx : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hfd_cont : ContinuousAt (fderiv ℝ θ) (splitChart.symm ((-ε), x)) :=
      ((hθ_sm.contDiffAt (hS_good_open.mem_nhds (hKε_good ⟨x, hx, rfl⟩))).fderiv_right (m := ∞) (by simp)).continuousAt
    have htend_x : Tendsto (fun n : ℕ => splitChart.symm ((-ε), ((1 - 1 / ((n : ℝ) + 2)) • x))) atTop (𝓝 (splitChart.symm ((-ε), x))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          exact hc.congr fun n => by dsimp only [Function.comp_apply]; push_cast; ring
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hcont : Continuous (fun z : Vec3 => splitChart.symm ((-ε), z)) :=
        splitChart.symm.continuous.comp (continuous_const.prodMk continuous_id)
      exact (hcont.continuousAt.tendsto.comp (h1.smul_const x)).congr (fun n => rfl) |>.trans_eq (by simp)
    have hev_id : ∀ᶠ n : ℕ in atTop, fderiv ℝ θ (splitChart.symm ((-ε), ((1 - 1 / ((n : ℝ) + 2)) • x))) = ContinuousLinearMap.id ℝ Vec4 := by
      refine Filter.Eventually.of_forall fun n => ?_
      let α : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have hdiv_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      have hdiv_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith only [hn0]
      have hα_pos : 0 < α := by dsimp only [α]; linarith only [hdiv_lt]
      have hα_lt : α < 1 := by dsimp only [α]; linarith only [hdiv_pos]
      let y_n : Vec4 := splitChart.symm ((-ε), (α • x))
      have hcone_strict : y_n 0 < -‖(splitChart y_n).2‖ := by
        dsimp only [y_n]
        rw [splitChart_symm_zero, splitChart.apply_symm_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        have hmul : α * ‖x‖ < ε := by
          have h1 : α * ‖x‖ ≤ α * ε := mul_le_mul_of_nonneg_left hnx hα_pos.le
          have h2 : α * ε < 1 * ε := mul_lt_mul_of_pos_right hα_lt hε_pos
          linarith only [h1, h2]
        linarith only [hmul]
      have ho_cone : IsOpen {z : Vec4 | z ∈ Metric.ball 0 ρ₀ ∧ z 0 < -‖(splitChart z).2‖} :=
        Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (0 : Fin 4)).continuous (continuous_norm.comp spacePart_continuous).neg)
      have hy_n_mem : y_n ∈ {z : Vec4 | z ∈ Metric.ball 0 ρ₀ ∧ z 0 < -‖(splitChart z).2‖} := by
        refine ⟨?_, hcone_strict⟩
        have hsq : ‖y_n‖ ^ 2 = ε ^ 2 + ‖α • x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
          simp [y_n, splitChart_symm_zero, splitChart_symm_succ, Real.norm_eq_abs, sq_abs]
        have hax : ‖α • x‖ ≤ ε := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
          exact (mul_le_of_le_one_left (norm_nonneg x) hα_lt.le).trans hnx
        have hsq_lt : ‖y_n‖ ^ 2 < ρ₀ ^ 2 := by
          have hax2 : ‖α • x‖ ^ 2 ≤ ε ^ 2 := by nlinarith only [hax, norm_nonneg (α • x), hε_pos]
          nlinarith only [hsq, hax2, hε_ρ, hε_pos, hρ₀]
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith only [hsq_lt, norm_nonneg y_n, hρ₀]
      have hev_eq : θ =ᶠ[𝓝 y_n] _root_.id := Filter.mem_of_superset (ho_cone.mem_nhds hy_n_mem) fun z ⟨hzb, hzc⟩ => by
        have hzne : z ≠ 0 := fun h => by
          subst h; simp at hzc
        obtain ⟨_, heq⟩ := hcone_eq z hzb hzc.le hzne
        change exp₂.symm (C.map (exp₁ z)) = z
        rw [heq]; exact exp₂.left_inv (hball₂ hzb)
      exact hev_eq.fderiv_eq.trans fderiv_id
    exact tendsto_nhds_unique (hfd_cont.tendsto.comp htend_x) (tendsto_const_nhds.congr' (hev_id.mono fun _ h => h.symm))
  have hKε_good2 : Kε ⊆ S_good2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hgood := hKε_good ⟨x, hx, rfl⟩
    have hθ_eq := hKε_θ_id x hx
    have hθ_in_box : θ (splitChart.symm ((-ε), x)) ∈ box₂ := by rw [hθ_eq]; exact hgood.2.1
    have hθ_in_ball : θ (splitChart.symm ((-ε), x)) ∈ Metric.ball 0 ρ₀ := by rw [hθ_eq]; exact hgood.1
    refine ⟨hgood, ⟨hθ_in_box, hθ_in_ball⟩, ?_⟩
    have hdθ := (hθ_sm.contDiffAt (hS_good_open.mem_nhds hgood)).differentiableAt (by simp)
    have hdu₂ : DifferentiableAt ℝ u₂ (θ (splitChart.symm ((-ε), x))) :=
      (hu₂_sm.contDiffAt (obox₂.mem_nhds hθ_in_box)).differentiableAt (by simp)
    have hfd : fderiv ℝ (u₂ ∘ θ) (splitChart.symm ((-ε), x)) = fderiv ℝ u₂ (splitChart.symm ((-ε), x)) := by
      rw [fderiv_comp _ hdu₂ hdθ, hKε_θ_fd x hx, ContinuousLinearMap.comp_id, hθ_eq]
    rw [hfd]
    exact lt_of_le_of_lt (hu₂_close _ hgood.2.1) (by norm_num)
  have hS_good2_open : IsOpen S_good2 := isOpen_iff_mem_nhds.2 fun y ⟨hy1, hy2, hy3⟩ => by
    have hθ_c := (hθ_sm.contDiffAt (hS_good_open.mem_nhds hy1)).continuousAt
    have hθ_box : ∀ᶠ z in 𝓝 y, θ z ∈ box₂ ∩ Metric.ball 0 ρ₀ := hθ_c.preimage_mem_nhds ((obox₂.inter Metric.isOpen_ball).mem_nhds hy2)
    have hcomp_sm : ContDiffAt ℝ ∞ (u₂ ∘ θ) y :=
      (hu₂_sm.contDiffAt (obox₂.mem_nhds hy2.1)).comp y (hθ_sm.contDiffAt (hS_good_open.mem_nhds hy1))
    have hfd_c : ContinuousAt (fun z => ‖fderiv ℝ (u₂ ∘ θ) z - ContinuousLinearMap.id ℝ Vec4‖) y :=
      ((hcomp_sm.fderiv_right (m := ∞) (by simp)).continuousAt.sub continuousAt_const).norm
    exact Filter.inter_mem (hS_good_open.mem_nhds hy1) (Filter.inter_mem hθ_box (hfd_c.eventually (Iio_mem_nhds hy3)))
  -- Extract a uniform open slab `Sδ ⊆ S_good2` around compact `Kε`.
  have hδmax_ex : ∃ δmax : ℝ, 0 < δmax ∧ δmax ≤ min (min (δ₁₀ / 4) (δ₂₀ / 4)) ε ∧
      {y : Vec4 | |y 0 + ε| < δmax ∧ ‖(splitChart y).2‖ < ε + δmax} ⊆ S_good2 := by
    have hball_ex (y : Vec4) (hy : y ∈ Kε) : ∃ r > 0, Metric.ball y (2 * r) ⊆ S_good2 := by
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hS_good2_open y (hKε_good2 hy)
      exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀] using hsub⟩
    choose r hr_pos hr_sub using hball_ex
    obtain ⟨F, hF_cov⟩ := hKε_cpt.elim_nhds_subcover' (fun y hy => Metric.ball y (r y hy))
      (fun y hy => Metric.ball_mem_nhds y (hr_pos y hy))
    have hF_ne : F.Nonempty := by
      obtain ⟨p, hpF, _⟩ := mem_iUnion₂.1 (hF_cov (⟨0, Metric.mem_closedBall_self hε_pos.le, rfl⟩ : splitChart.symm ((-ε), 0) ∈ Kε))
      exact ⟨p, hpF⟩
    let r_min : ℝ := F.inf' hF_ne fun p => r p.1 p.2
    have hr_min : 0 < r_min := (Finset.lt_inf'_iff hF_ne).2 fun p _ => hr_pos p.1 p.2
    refine ⟨min (min (min (δ₁₀ / 4) (δ₂₀ / 4)) ε) (r_min / 2), by positivity, min_le_left _ _, fun y ⟨hy0, hys⟩ => ?_⟩
    have hd_lt : ∃ z ∈ Kε, dist y z < r_min := by
      by_cases hle : ‖(splitChart y).2‖ ≤ ε
      · refine ⟨splitChart.symm ((-ε), (splitChart y).2), ⟨(splitChart y).2, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub_eq : y - splitChart.symm ((-ε), (splitChart y).2) = (y 0 + ε) • EuclideanSpace.single 0 (1 : ℝ) := by
          apply splitChart.injective; rw [map_sub, map_smul, splitChart.apply_symm_apply]
          exact Prod.ext (by simp [EuclideanSpace.single]) (by ext i; simp [EuclideanSpace.single])
        have hns1 : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Vec4)‖ = 1 := by
          have hsq : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Vec4)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
          nlinarith only [hsq, norm_nonneg (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Vec4)]
        rw [hsub_eq, norm_smul, Real.norm_eq_abs, hns1, mul_one]
        exact lt_of_lt_of_le hy0 (by linarith only [min_le_right (min (min (δ₁₀ / 4) (δ₂₀ / 4)) ε) (r_min / 2), hr_min])
      · push Not at hle
        let x₀ : Vec3 := (ε / ‖(splitChart y).2‖) • (splitChart y).2
        have hnx₀ : ‖x₀‖ = ε := by
          have hp : 0 < ‖(splitChart y).2‖ := by linarith only [hle, hε_pos]
          simp [x₀, norm_smul, abs_of_pos hε_pos, div_mul_cancel₀ _ hp.ne']
        refine ⟨splitChart.symm ((-ε), x₀), ⟨x₀, by simp [Metric.mem_closedBall, dist_zero_right, hnx₀], rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖y - splitChart.symm ((-ε), x₀)‖ ^ 2 = (y 0 + ε) ^ 2 + (‖(splitChart y).2‖ - ε) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          have h0 : ‖(y - splitChart.symm ((-ε), x₀)) 0‖ ^ 2 = (y 0 + ε) ^ 2 := by simp [splitChart_symm_zero, Real.norm_eq_abs, sq_abs]
          have hs : ∑ i : Fin 3, ‖(y - splitChart.symm ((-ε), x₀)) i.succ‖ ^ 2 = ‖(splitChart y).2 - x₀‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by simp [splitChart_symm_succ]
          have hdiff : (splitChart y).2 - x₀ = (1 - ε / ‖(splitChart y).2‖) • (splitChart y).2 := by
            dsimp only [x₀]; rw [sub_smul, one_smul]
          have hsp_eq : ‖(splitChart y).2 - x₀‖ = ‖(splitChart y).2‖ - ε := by
            have hp : 0 < ‖(splitChart y).2‖ := by linarith only [hle, hε_pos]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by rw [sub_pos, div_lt_one hp]; exact hle)]
            field_simp
          rw [h0, hs, hsp_eq]
        have hδr : min (min (min (δ₁₀ / 4) (δ₂₀ / 4)) ε) (r_min / 2) ≤ r_min / 2 := min_le_right _ _
        have hsp_lt : ‖(splitChart y).2‖ - ε < r_min / 2 := by linarith only [hys, hδr]
        have hy0_lt : |y 0 + ε| < r_min / 2 := by linarith only [hy0, hδr]
        have hsq_lt : ‖y - splitChart.symm ((-ε), x₀)‖ ^ 2 < r_min ^ 2 := by
          have h1 : (y 0 + ε) ^ 2 < (r_min / 2) ^ 2 := by
            rw [← sq_abs (y 0 + ε)]; nlinarith only [hy0_lt, abs_nonneg (y 0 + ε)]
          have h2 : (‖(splitChart y).2‖ - ε) ^ 2 < (r_min / 2) ^ 2 := by
            nlinarith only [hsp_lt, hle]
          nlinarith only [hsq, h1, h2]
        nlinarith only [hsq_lt, norm_nonneg (y - splitChart.symm ((-ε), x₀)), hr_min]
    obtain ⟨z, hzK, hdz⟩ := hd_lt
    obtain ⟨p, hpF, hzp⟩ := mem_iUnion₂.1 (hF_cov hzK)
    refine hr_sub p.1 p.2 ?_
    rw [Metric.mem_ball] at hzp ⊢
    have hp_le : r_min ≤ r p.1 p.2 := Finset.inf'_le (fun q => r q.1 q.2) hpF
    linarith only [dist_triangle y z p.1, hdz, hzp, hp_le]
  obtain ⟨δmax, hδmax_pos, hδmax_lt, hslab_sub⟩ := hδmax_ex
  let Sδ : Set Vec4 := {y : Vec4 | |y 0 + ε| < δmax ∧ ‖(splitChart y).2‖ < ε + δmax}
  have oSδ : IsOpen Sδ :=
    (isOpen_Iio.preimage ((EuclideanSpace.proj (0 : Fin 4)).continuous.add continuous_const).abs).inter
      (isOpen_Iio.preimage (continuous_norm.comp spacePart_continuous))
  have hSδ_conv : Convex ℝ Sδ := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have h0 : (a • y₁ + b • y₂) 0 + ε = a * (y₁ 0 + ε) + b * (y₂ 0 + ε) := by
        have : (a • y₁ + b • y₂) 0 = a * y₁ 0 + b * y₂ 0 := rfl
        rw [this]; calc a * y₁ 0 + b * y₂ 0 + ε = a * y₁ 0 + b * y₂ 0 + (a + b) * ε := by rw [hab, one_mul]
          _ = a * (y₁ 0 + ε) + b * (y₂ 0 + ε) := by ring
      rw [h0]
      calc |a * (y₁ 0 + ε) + b * (y₂ 0 + ε)|
          ≤ |a * (y₁ 0 + ε)| + |b * (y₂ 0 + ε)| := abs_add_le _ _
        _ = a * |y₁ 0 + ε| + b * |y₂ 0 + ε| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * δmax + b * δmax := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simpa using hy₂.1
            · nlinarith only [hy₁.1, hy₂.1, ha', hb]
        _ = δmax := by rw [← add_mul, hab, one_mul]
    · have hs : (splitChart (a • y₁ + b • y₂)).2 = a • (splitChart y₁).2 + b • (splitChart y₂).2 := by
        ext i; simp [Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.split_space]
      rw [hs]
      calc ‖a • (splitChart y₁).2 + b • (splitChart y₂).2‖
          ≤ ‖a • (splitChart y₁).2‖ + ‖b • (splitChart y₂).2‖ := norm_add_le _ _
        _ = a * ‖(splitChart y₁).2‖ + b * ‖(splitChart y₂).2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (ε + δmax) + b * (ε + δmax) := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simpa using hy₂.2
            · nlinarith only [hy₁.2, hy₂.2, ha', hb]
        _ = ε + δmax := by rw [← add_mul, hab, one_mul]
  have hSδ_u₂θ_sm : ContDiffOn ℝ ∞ (u₂ ∘ θ) Sδ := fun y hy =>
    ((hu₂_sm.contDiffAt (obox₂.mem_nhds (hslab_sub hy).2.1.1)).comp y
      (hθ_sm.contDiffAt (hS_good_open.mem_nhds (hslab_sub hy).1))).contDiffWithinAt
  -- Step 6: Extract boundary difference `h₀, h₁` on `ball 0 (ε + δmax)`, cutoff with small jets.
  let h₀ (x : Vec3) : Vec4 := u₂ (θ (splitChart.symm ((-ε), x))) - splitChart.symm ((-ε), x)
  let h₁ (x : Vec3) : Vec4 := WithLp.toLp 2 fun k =>
    chartJet (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) 0 - (if k = 0 then 1 else 0)
  have hp_maps : MapsTo (fun x : Vec3 => splitChart.symm ((-ε), x)) (Metric.ball 0 (ε + δmax)) Sδ := fun x hx =>
    ⟨by rw [splitChart_symm_zero]; simp [hδmax_pos], by rw [splitChart.apply_symm_apply]; simpa [Metric.mem_ball, dist_zero_right] using hx⟩
  have hh₀_sm : ContDiffOn ℝ ∞ h₀ (Metric.ball 0 (ε + δmax)) :=
    (hSδ_u₂θ_sm.comp (splitChart.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn hp_maps).sub
      (splitChart.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hh₁_sm : ContDiffOn ℝ ∞ h₁ (Metric.ball 0 (ε + δmax)) := by
    have hcomp_k (k : Fin 4) : ContDiffOn ℝ ∞ (fun x : Vec3 =>
        chartJet (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) 0 - (if k = 0 then 1 else 0)) (Metric.ball 0 (ε + δmax)) := by
      have hk_sm : ContDiffOn ℝ ∞ (fun y => u₂ (θ y) k) Sδ :=
        (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hSδ_u₂θ_sm
      have hpd_sm : ContDiffOn ℝ ∞ ((fun _pd_y => chartJet (fun y => u₂ (θ y) k) _pd_y 0)) Sδ := fun y hy => by
        let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)
        exact (ev.contDiff.contDiffAt.comp y ((hk_sm.contDiffAt (oSδ.mem_nhds hy)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
      exact (hpd_sm.comp (splitChart.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn hp_maps).sub contDiffOn_const
    exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 hcomp_k)
  have hh₀_zero : ∀ x ∈ Metric.closedBall (0 : Vec3) ε, h₀ x = 0 := fun x hx => by
    dsimp only [h₀]
    rw [hKε_θ_id x hx]
    have hx_δ2 : x ∈ Metric.ball (0 : Vec3) δ₂₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]; linarith
    rw [(hu₂_init x hx_δ2).1]; simp
  have hh₁_zero : ∀ x ∈ Metric.closedBall (0 : Vec3) ε, h₁ x = 0 := fun x hx => by
    ext k
    change chartJet (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) 0 - (if k = 0 then 1 else 0) = 0
    have hy_good := hKε_good ⟨x, hx, rfl⟩
    have hθ_eq := hKε_θ_id x hx
    have hθ_in_box : θ (splitChart.symm ((-ε), x)) ∈ box₂ := by rw [hθ_eq]; exact hy_good.2.1
    have hdθ := (hθ_sm.contDiffAt (hS_good_open.mem_nhds hy_good)).differentiableAt (by simp)
    have hdu₂ : DifferentiableAt ℝ u₂ (θ (splitChart.symm ((-ε), x))) :=
      (hu₂_sm.contDiffAt (obox₂.mem_nhds hθ_in_box)).differentiableAt (by simp)
    have hpk := (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := u₂ (θ (splitChart.symm ((-ε), x))))
    have hfd_comp : fderiv ℝ (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) = fderiv ℝ (fun y => u₂ y k) (splitChart.symm ((-ε), x)) := by
      have h1 := ((hpk.comp (θ (splitChart.symm ((-ε), x))) hdu₂.hasFDerivAt).comp (splitChart.symm ((-ε), x)) hdθ.hasFDerivAt).fderiv
      have hdu₂' : DifferentiableAt ℝ u₂ (splitChart.symm ((-ε), x)) :=
        (hu₂_sm.contDiffAt (obox₂.mem_nhds hy_good.2.1)).differentiableAt (by simp)
      have h2 := ((EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := u₂ (splitChart.symm ((-ε), x))) |>.comp _
        hdu₂'.hasFDerivAt).fderiv
      have h1' : fderiv ℝ (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) =
          (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).comp ((fderiv ℝ u₂ (θ (splitChart.symm ((-ε), x)))).comp (fderiv ℝ θ (splitChart.symm ((-ε), x)))) := by
        simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using h1
      have h2' : fderiv ℝ (fun y => u₂ y k) (splitChart.symm ((-ε), x)) =
          (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).comp (fderiv ℝ u₂ (splitChart.symm ((-ε), x))) := h2
      rw [h1', hKε_θ_fd x hx, ContinuousLinearMap.comp_id, hθ_eq, h2']
    change fderiv ℝ (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) (EuclideanSpace.single 0 1) - _ = 0
    rw [hfd_comp]
    have hx_δ2 : x ∈ Metric.ball (0 : Vec3) δ₂₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hinit_k := (hu₂_init x hx_δ2).2 k
    change fderiv ℝ (fun y => u₂ y k) (splitChart.symm ((-ε), x)) (EuclideanSpace.single 0 1) = _ at hinit_k
    rw [hinit_k]; simp
  obtain ⟨N₁, μ₁, hμ₁, hget₁⟩ := hsolv₁ ε hε_1
  obtain ⟨δ₀c, w₀, hδ₀c, hδ₀c_le, hw₀_sm, hw₀_eq, _, hw₀_zero, hw₀_jet⟩ :=
    exists_cutoff_small_jets hε_pos hδmax_pos hh₀_sm hh₀_zero N₁ hμ₁
  obtain ⟨δ₁c, w₁, hδ₁c, hδ₁c_le, hw₁_sm, hw₁_eq, _, _, hw₁_jet⟩ :=
    exists_cutoff_small_jets hε_pos hδmax_pos hh₁_sm hh₁_zero N₁ hμ₁
  let δ : ℝ := min δ₀c δ₁c
  have hδ_pos : 0 < δ := lt_min hδ₀c hδ₁c
  have hδ_le : δ ≤ δmax / 2 := (min_le_left _ _).trans hδ₀c_le
  have hδmax_δ1 : δmax ≤ δ₁₀ / 4 := (hδmax_lt.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδmax_δ2 : δmax ≤ δ₂₀ / 4 := (hδmax_lt.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδmax_ε : δmax ≤ ε := hδmax_lt.trans (min_le_right _ _)
  -- Step 7: Solve `u₁` matching `u₂ ∘ θ` and its `∂₀` on `{-ε} × ball 0 (ε + δ / 2)`.
  obtain ⟨u₁, hu₁_sm, hu₁_harm, hu₁_init, hu₁_close⟩ :=
    hget₁ w₀ w₁ hw₀_sm hw₁_sm (fun r hr x => ⟨hw₀_jet r hr x, hw₁_jet r hr x⟩)
  let box₁ : Set Vec4 := {y | y 0 ∈ Ioo (-ε - δ₁₀) δ₁₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₁₀}
  have obox₁ : IsOpen box₁ := (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
    (Metric.isOpen_ball.preimage spacePart_continuous)
  have hconv₁ : Convex ℝ box₁ :=
    ((convex_Ioo (-ε - δ₁₀) δ₁₀).linear_preimage (EuclideanSpace.proj (0 : Fin 4)).toLinearMap).inter
      ((convex_ball (0 : Vec3) δ₁₀).linear_preimage
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
          (LinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj i.succ).toLinearMap)))
  -- Step 8: Promote `u₁`, `u₂`, `u₂ ∘ θ` to `OpenPartialHomeomorph`s (restricted to `ball 0 ρ₀`).
  obtain ⟨eu₁_raw, heu₁r_src, _, heu₁r_coe, heu₁r_sm, heu₁r_smi⟩ :=
    partialHomeomorph_of_fderiv_close obox₁ hconv₁ hu₁_sm (fun y hy => (hu₁_close y hy).trans (by norm_num))
  obtain ⟨eu₂_raw, heu₂r_src, _, heu₂r_coe, heu₂r_sm, heu₂r_smi⟩ :=
    partialHomeomorph_of_fderiv_close obox₂ hconv₂ hu₂_sm (fun y hy => (hu₂_close y hy).trans (by norm_num))
  obtain ⟨euθ, heuθ_src, _, heuθ_coe, heuθ_sm, heuθ_smi⟩ :=
    partialHomeomorph_of_fderiv_close oSδ hSδ_conv hSδ_u₂θ_sm (fun y hy => (hslab_sub hy).2.2.le)
  let eu₁ : OpenPartialHomeomorph Vec4 Vec4 := eu₁_raw.restrOpen (Metric.ball 0 ρ₀) Metric.isOpen_ball
  let eu₂ : OpenPartialHomeomorph Vec4 Vec4 := eu₂_raw.restrOpen (Metric.ball 0 ρ₀) Metric.isOpen_ball
  have heu₁_src : eu₁.source = box₁ ∩ Metric.ball 0 ρ₀ := by change eu₁_raw.source ∩ Metric.ball 0 ρ₀ = _; rw [heu₁r_src]
  have heu₂_src : eu₂.source = box₂ ∩ Metric.ball 0 ρ₀ := by change eu₂_raw.source ∩ Metric.ball 0 ρ₀ = _; rw [heu₂r_src]
  have heu₁_coe (y : Vec4) : eu₁ y = u₁ y := heu₁r_coe y
  have heu₂_coe (y : Vec4) : eu₂ y = u₂ y := heu₂r_coe y
  have heu₁_sm : ContDiffOn ℝ ∞ (eu₁ : Vec4 → Vec4) eu₁.source := heu₁r_sm.mono inter_subset_left
  have heu₁_smi : ContDiffOn ℝ ∞ (eu₁.symm : Vec4 → Vec4) eu₁.target := heu₁r_smi.mono fun _ h => h.1
  have heu₂_sm : ContDiffOn ℝ ∞ (eu₂ : Vec4 → Vec4) eu₂.source := heu₂r_sm.mono inter_subset_left
  have heu₂_smi : ContDiffOn ℝ ∞ (eu₂.symm : Vec4 → Vec4) eu₂.target := heu₂r_smi.mono fun _ h => h.1
  have heu₁_sub : eu₁.source ⊆ exp₁.symm.target := heu₁_src.symm ▸ inter_subset_right.trans hball₁
  have heu₂_sub : eu₂.source ⊆ exp₂.symm.target := heu₂_src.symm ▸ inter_subset_right.trans hball₂
  have heu₁_tgt : eu₁.target = u₁ '' (box₁ ∩ Metric.ball 0 ρ₀) := by
    rw [← eu₁.image_source_eq_target, heu₁_src]; ext z; simp [heu₁_coe]
  have heu₂_tgt : eu₂.target = u₂ '' (box₂ ∩ Metric.ball 0 ρ₀) := by
    rw [← eu₂.image_source_eq_target, heu₂_src]; ext z; simp [heu₂_coe]
  have hSδ_ball : Sδ ⊆ Metric.ball 0 ρ₀ := fun y hy => (hslab_sub hy).1.1
  have hSδ_box₁ : Sδ ⊆ box₁ := fun y ⟨hy0, hys⟩ =>
    ⟨⟨by linarith [(abs_lt.1 hy0).1], by linarith [(abs_lt.1 hy0).2]⟩,
      by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  let c₁' := exp₁.symm.trans eu₁
  let c₂' := exp₂.symm.trans eu₂
  have hc₁'_atlas : c₁' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₁'
      (fun p hp => ((heu₁_sm.contMDiffOn.contMDiffAt (eu₁.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₁_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₁_atlas hz.2).comp z
        (heu₁_smi.contMDiffOn.contMDiffAt (eu₁.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  have hc₂'_atlas : c₂' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c₂'
      (fun p hp => ((heu₂_sm.contMDiffOn.contMDiffAt (eu₂.open_source.mem_nhds hp.2)).comp p
        (contMDiffAt_of_mem_maximalAtlas hexp₂_atlas hp.1)).contMDiffWithinAt)
      (fun z hz => ((contMDiffAt_symm_of_mem_maximalAtlas hexp₂_atlas hz.2).comp z
        (heu₂_smi.contMDiffOn.contMDiffAt (eu₂.open_target.mem_nhds hz.1))).contMDiffWithinAt)
  -- `u₂ ∘ θ` satisfies the harmonic wave equation in chart `exp₁.symm` on `Sδ`.
  have hu₂θ_harm : ∀ y ∈ Sδ, ∀ k : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4, (g₁ y)⁻¹ a b * chartJet ((fun _pd_y => chartJet (fun z => u₂ (θ z) k) _pd_y b)) y a =
        ∑ a : Fin 4, B₁ y a * chartJet (fun z => u₂ (θ z) k) y a :=
    fun _ hy => pullback_harmonic_coords C DM₁ DM₂ hmet₁ htor₁ hmet₂ htor₂ exp₁ exp₂
      hexp₁_atlas hexp₂_atlas hball₁ hball₂ hu₂_harm hu₂_close eu₂ euθ heu₂_src heuθ_src
      heu₂_coe heuθ_coe heu₂_sm heu₂_smi heuθ_sm heuθ_smi heu₂_sub heu₂_tgt hSδ_ball
      (fun z hz => ⟨(hslab_sub hz).1.2.2.1, (hslab_sub hz).1.2.2.2, (hslab_sub hz).2.1, (hslab_sub hz).2.2⟩)
      hy
  let δ₁ : ℝ := min (min (δmax / 128) (δ / 8)) (min (ε / 8) (δ₂₀ / 8))
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hδ₁_max : δ₁ < (δmax / 2) / 32 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have heq_bot : ∀ t ∈ Icc (-ε - δ₁) (-ε + δ₁), ∀ x : Vec3,
      (∑ i : Fin 3, (x i) ^ 2) < ((ε + δ / 2) - 2 * |t - (-ε)|) ^ 2 →
      u₁ (splitChart.symm (t, x)) = u₂ (θ (splitChart.symm (t, x))) :=
    vec4_diff_zero_on_disk (half_pos hδmax_pos) hδ₁_pos hδ₁_max
      (by have hδ1_ε : δ₁ ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith)
      oSδ obox₁ hSδ_box₁
      (fun y ⟨hy0, hys⟩ => ⟨by rw [sub_neg_eq_add] at hy0; linarith, by linarith⟩)
      hg₁_inv_sm hSδ_ball
      (fun y _ => (metricMatInChart_symm _ _ y).inv)
      (fun y hy => (hball₁_prop y hy).2.2.1)
      (fun α => (hB₁_sm α).continuousOn)
      hu₁_sm hSδ_u₂θ_sm hu₁_harm hu₂θ_harm
      (fun x hx => by
        have hx_δ1 : x ∈ Metric.ball (0 : Vec3) δ₁₀ := by
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith
        have hx_c0 : x ∈ Metric.ball (0 : Vec3) (ε + δ₀c / 2) := by
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith [min_le_left δ₀c δ₁c]
        have hx_c1 : x ∈ Metric.ball (0 : Vec3) (ε + δ₁c / 2) := by
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith [min_le_right δ₀c δ₁c]
        have h1 := hu₁_init x hx_δ1
        refine ⟨by rw [h1.1, hw₀_eq x hx_c0]; dsimp only [h₀]; simp, fun k => ?_⟩
        rw [h1.2 k, hw₁_eq x hx_c1]
        dsimp only [Function.comp_apply]
        change (if k = 0 then (1 : ℝ) else 0) +
          (chartJet (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) 0 - (if k = 0 then 1 else 0)) =
          chartJet (fun y => u₂ (θ y) k) (splitChart.symm ((-ε), x)) 0
        ring)
      (fun x hx => hp_maps (by rw [Metric.mem_ball, dist_zero_right] at hx ⊢; linarith))
  exact hyperboloid_extension_contradiction H C hmax hr₁_fr exp₁ exp₂ hρ₀ hball₁ hball₂ hexp₁_0
    hexp₁_atlas hexp₂_atlas hsm₁ hfut₁ hfut₂ hgauss₁ hball₁_prop DM₁ hmet₁ htor₁ DM₂ hmet₂ htor₂
    hε_pos hε_ρ hε_δ1 hε_δ2 hr_ball (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    hε_rb hδmax_pos hδmax_ε hδ_pos hδ_le hδ₁_pos
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    hu₁_sm hu₂_sm hu₁_harm hu₂_harm hu₁_close hu₂_close
    (by
      have h0_mem : (0 : Vec3) ∈ Metric.ball 0 δ₁₀ := by rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity
      rw [(hu₁_init 0 h0_mem).1, hw₀_zero 0 (Metric.mem_closedBall_self hε_pos.le), add_zero])
    (by
      have h0_mem : (0 : Vec3) ∈ Metric.ball 0 δ₂₀ := by rw [Metric.mem_ball, dist_zero_right, norm_zero]; positivity
      rw [(hu₂_init 0 h0_mem).1]; simp)
    eu₁ eu₂ heu₁_src heu₂_src heu₁_coe heu₂_coe heu₁_sm heu₁_smi heu₂_sm heu₂_smi
    heu₁_sub heu₂_sub heu₁_tgt heu₂_tgt
    (fun y hy => ⟨(hslab_sub hy).1.2.2.1, (hslab_sub hy).1.2.2.2, hslab_sub hy |>.2.1⟩)
    heq_bot

/-- If `C : CommonSubdev D₁ D₂` is a maximal common globally hyperbolic subdevelopment
for a 4D vacuum Einstein system admitting a `HarmonicVacuumWaveSystem`, then the
glued manifold `GluedSpace C` is Hausdorff. -/
theorem GluedSpace.t2Space_of_maximal {m : ℕ}
    (H : HarmonicVacuumWaveSystem.{uM} m)
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    (hmax : ∀ C' : CommonSubdev D₁ D₂,
      C.map.source ⊆ C'.map.source → (∀ p ∈ C.map.source, C'.map p = C.map p) →
        C'.map.source = C.map.source) :
    T2Space (GluedSpace C) := by
  by_contra hnot
  obtain ⟨p₁, p₂, hp₁, _, hcl, hside⟩ := frontier_pair_of_not_t2 C hnot
  rcases hside with ⟨hp₁F, hp₂F⟩ | ⟨hp₁P, hp₂P⟩
  · exact not_future_frontier_pair H C hmax hp₁ hp₁F hp₂F hcl
  · refine not_future_frontier_pair H C.timeReverse (fun C' hsub heq => ?_) hp₁
      (by change p₁ ∈ (reverseTime D₁.orient).chronologicalFuture (range D₁.marking.map)
          rwa [reverseTime_chronologicalFuture])
      (by change p₂ ∈ (reverseTime D₂.orient).chronologicalFuture (range D₂.marking.map)
          rwa [reverseTime_chronologicalFuture]) hcl
    have hrev₁ : reverseTime (reverseTime D₁.orient) = D₁.orient := by
      cases D₁.orient; simp [reverseTime]
    have hrev₂ : reverseTime (reverseTime D₂.orient) = D₂.orient := by
      cases D₂.orient; simp [reverseTime]
    let C'_fwd : CommonSubdev D₁ D₂ :=
      { map := C'.map
        isometry := C'.isometry
        preserves_orient := fun x hx => by
          let _ := D₁.top; let _ := D₁.charted; let _ := D₂.top; let _ := D₂.charted
          let f₁ : Vec4 := D₁.orient.field x
          let f₂ : Vec4 := D₂.orient.field (C'.map x)
          let L : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C'.map x
          let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₂.metric.form (C'.map x)
          have h : B (-f₂) (L (-f₁)) < 0 := C'.preserves_orient x hx
          rwa [L.map_neg, B.map_neg, neg_apply, (B f₂).map_neg, neg_neg] at h
        marking_sub := C'.marking_sub
        fixes_marking := C'.fixes_marking
        fixes_normal := fun s => by
          let _ := D₁.top; let _ := D₁.charted; let _ := D₂.top; let _ := D₂.charted
          let n₁ : Vec4 := D₁.marking.normal s
          let n₂ : Vec4 := D₂.marking.normal s
          let L : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) C'.map (D₁.marking.map s)
          have h : L (-n₁) = -n₂ := C'.fixes_normal s
          rw [L.map_neg n₁] at h
          exact neg_injective h
        cauchy_source := by
          have h := reverseTime_isCauchyOn (reverseTime D₁.orient) C'.cauchy_source
          exact hrev₁ ▸ h
        cauchy_target := by
          have h := reverseTime_isCauchyOn (reverseTime D₂.orient) C'.cauchy_target
          exact hrev₂ ▸ h }
    exact hmax C'_fwd hsub heq

end HausdorffTheorem

end TruthMines.Core.Geometry.Lorentzian.MGHD
