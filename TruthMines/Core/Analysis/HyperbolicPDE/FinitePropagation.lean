module

public import TruthMines.Core.Analysis.HyperbolicPDE.WaveMultiplier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Local energy inequality and finite speed of propagation

Scale a smooth transition on the moving front and pass to an open sublevel by dominated
convergence. A continuous nonnegative energy with zero integral on an open region of a
full-support measure vanishes throughout that region. Integrating velocity along time
lines recovers vanishing of displacement. This is a domain-of-dependence statement and
does not assume or assert an existence theorem.

See B. Yan, *Partial Differential Equations*, §4.5, Theorem 4.19.
-/

@[expose] public section
open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Analysis.HyperbolicPDE
noncomputable section
variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (G : WaveCoefficients I (M := S))

private def coneBand (s R c : ℝ) (ψ : S → ℝ) (r : ℝ) (x : S) := R - c*(r-s) - ψ x
private def coneWeight (s R c : ℝ) (ψ : S → ℝ) (r : ℝ) (x : S) :=
  Real.smoothTransition (coneBand s R c ψ r x)
private def coneRate (s R c : ℝ) (ψ : S → ℝ) (r : ℝ) (x : S) :=
  (-c) * deriv Real.smoothTransition (coneBand s R c ψ r x)

omit [IsManifold I ∞ S] in
private theorem cone_multiplier_regular {T : Set ℝ} (s R c : ℝ) (ψ : S → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) :
    MultiplierRegularityOn (I := I) T (coneWeight s R c ψ) (coneRate s R c ψ) := by
  have hband : Continuous (Function.uncurry (coneBand s R c ψ)) :=
    (continuous_const.sub (continuous_const.mul (continuous_fst.sub continuous_const))).sub
      (hψ.continuous.comp continuous_snd)
  have hθ : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨?_, ?_, (hθ.continuous.comp hband).continuousOn,
    (continuous_const.mul ((hθ.continuous_deriv (by norm_num)).comp hband)).continuousOn⟩
  · intro t _ x
    have hb : HasDerivAt (fun r => coneBand s R c ψ r x) (-c) t := by
      convert ((hasDerivAt_const t R).sub
        (((hasDerivAt_id t).sub_const s).const_mul c)).sub_const (ψ x) using 1 <;> simp [coneBand]
    have h := (hθ.differentiable (by norm_num) (coneBand s R c ψ t x)).hasDerivAt.comp t hb
    simpa [coneWeight, coneRate, Function.comp_def, mul_comm] using h
  · intro t _
    have hrough : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x => coneBand s R c ψ t x) :=
      contMDiff_const.sub hψ
    exact (Real.smoothTransition.contDiff (n := 1)).contMDiff.comp hrough

omit [IsManifold I ∞ S] in
private theorem cone_spatialD (s R c : ℝ) (ψ : S → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) (r : ℝ) (x : S) :
    spatialD I (coneWeight s R c ψ r) x =
      -(deriv Real.smoothTransition (coneBand s R c ψ r x)) • spatialD I ψ x := by
  let q := coneBand s R c ψ r x
  have hb : HasMFDerivAt I 𝓘(ℝ, ℝ) (coneBand s R c ψ r) x (- spatialD I ψ x) := by
    have z := (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (R-c*(r-s)) x).sub
      ((hψ.mdifferentiable (by simp) x).hasMFDerivAt)
    apply z.congr_mfderiv
    ext w
    change 0 - spatialD I ψ x w = -(spatialD I ψ x w)
    ring
  have hθ : DifferentiableAt ℝ Real.smoothTransition q :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) q
  have h := (hθ.hasFDerivAt.hasMFDerivAt.comp x hb).mfderiv
  change spatialD I (Real.smoothTransition ∘ coneBand s R c ψ r) x = _
  rw [spatialD, h]
  ext w
  change fderiv ℝ Real.smoothTransition q (-(spatialD I ψ x w)) =
    (-deriv Real.smoothTransition q) * spatialD I ψ x w
  rw [fderiv_eq_smul_deriv]
  simp only [smul_eq_mul]
  ring

private theorem cone_power_bound {T : Set ℝ} (K s R c : ℝ) (hc : 0 ≤ c) (ψ : S → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ) (hg : GrowthControlledOn G T K)
    (speed : ∀ t ∈ T, ∀ x, G.form t x (spatialD I ψ x) (spatialD I ψ x) ≤ c^2 * G.mass t x)
    (u v f : ℝ → S → ℝ) (r : ℝ) (hr : r ∈ T) (x : S)
    (noSource : ψ x < R - c*(r-s) → f r x = 0) :
    multiplierPower G u v f (coneWeight s R c ψ) (coneRate s R c ψ) r x ≤
      K * (coneWeight s R c ψ r x * energyDensity G u v r x) := by
  let W := coneWeight s R c ψ r x
  let D := deriv Real.smoothTransition (coneBand s R c ψ r x)
  let e := energyDensity G u v r x
  let P := powerDensity G u v (fun _ _ => 0) r x
  let p := spatialD I (u r) x
  let q := spatialD I ψ x
  have hW : 0 ≤ W := Real.smoothTransition.nonneg _
  have hD : 0 ≤ D := Real.smoothTransition.monotone.deriv_nonneg
  have hp : P ≤ K * e := homogeneous_power_le_energy G hg u v r hr x
  have hflux : v r x * G.form r x p q ≤ c * e :=
    (le_abs_self _).trans <| flux_cone_bound G r x (v r x) c p q hc (speed r hr x)
  have work : W * powerDensity G u v f r x = W * P := by
    by_cases hx : ψ x < R-c*(r-s)
    · simp [powerDensity, noSource hx, P]
    · have hz : W = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))
      simp [hz]
  have fact : multiplierPower G u v f (coneWeight s R c ψ) (coneRate s R c ψ) r x =
      W * P + D * (v r x * G.form r x p q - c * e) := by
    unfold multiplierPower
    rw [cone_spatialD s R c ψ hψ r x]
    simp only [map_smul, smul_eq_mul]
    change W * powerDensity G u v f r x + ((-c) * D) * e - v r x * ((-D) * G.form r x p q) = _
    rw [work]
    ring
  rw [fact]
  change _ ≤ K * (W * e)
  nlinarith only [mul_le_mul_of_nonneg_left hp hW, mul_nonpos_of_nonneg_of_nonpos hD (sub_nonpos.mpr hflux)]

variable [MeasurableSpace S] (μ : Measure S) [CompactSpace S] [BorelSpace S] [IsFiniteMeasure μ]

private theorem weighted_cone_estimate {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → S → ℝ}
    (hr : WaveRegularityOn G T u v b) (hw : IsWeakWaveOn G μ T u v b f)
    (K R c : ℝ) (hc : 0 ≤ c) (hg : GrowthControlledOn G T K)
    (ψ : S → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (speed : ∀ t ∈ T, ∀ x, G.form t x (spatialD I ψ x) (spatialD I ψ x) ≤ c^2 * G.mass t x)
    (s t : ℝ) (hst : s ≤ t) (hin : Icc s t ⊆ T)
    (noSource : ∀ r ∈ Icc s t, EqOn (f r) (fun _ => 0) {x | ψ x < R-c*(r-s)}) :
    (∫ x, coneWeight s R c ψ t x * energyDensity G u v t x ∂μ) ≤
    Real.exp (K*(t-s)) * ∫ x, coneWeight s R c ψ s x * energyDensity G u v s x ∂μ := by
  let χ := coneWeight s R c ψ
  let χ' := coneRate s R c ψ
  let W := fun r => ∫ x, χ r x * energyDensity G u v r x ∂μ
  let P := fun r => ∫ x, multiplierPower G u v f χ χ' r x ∂μ
  have hχ : MultiplierRegularityOn (I := I) T χ χ' := cone_multiplier_regular s R c ψ hψ
  have hb (r : ℝ) (hrT : r ∈ T) := multiplier_balance G μ hT hr hw hχ hrT
  apply energy_le_of_derivative_bound W P K s t (fun r hrT => (hb r hrT).2) _ hst hin
  intro r hrI
  have hrT := hin hrI
  have hi : Integrable (fun x => χ r x * energyDensity G u v r x) μ :=
    (continuous_spatial_slice (F := fun r x => χ r x * energyDensity G u v r x)
      (hχ.joint.mul hr.energy_cont) hrT).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    P r ≤ ∫ x, K * (χ r x * energyDensity G u v r x) ∂μ :=
      integral_mono (hb r hrT).1 (hi.const_mul K) (fun x => cone_power_bound G K s R c hc ψ hψ hg speed u v f r hrT x (fun hx => noSource r hrI hx))
    _ = K * W r := integral_const_mul _ _

private theorem cutoff_integral_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] (a b : X → ℝ)
    (ha : Continuous a) (hb : Continuous b) :
    Tendsto (fun n : ℕ => ∫ x, Real.smoothTransition ((n : ℝ)*a x) * b x ∂μ)
      atTop (𝓝 (∫ x in {x | 0 < a x}, b x ∂μ)) := by
  have hs : MeasurableSet {x | 0 < a x} := (isOpen_lt continuous_const ha).measurableSet
  rw [← integral_indicator hs]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖b x‖)
  · exact fun n => ((Real.smoothTransition.continuous.comp (continuous_const.mul ha)).mul hb).aestronglyMeasurable
  · exact (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · apply Eventually.of_forall
    intro x
    by_cases hx : 0 < a x
    · have hxi : x ∈ {y | 0 < a y} := hx
      rw [indicator_of_mem hxi]
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / a x)
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => b x) atTop (𝓝 (b x))).congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hna : 1 ≤ (n : ℝ) * a x := (div_le_iff₀ hx).mp (hN.trans (by exact_mod_cast hn))
      simp [Real.smoothTransition.one_of_one_le hna]
    · have hxi : x ∉ {y | 0 < a y} := hx
      rw [indicator_of_notMem hxi]
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      exact Eventually.of_forall fun n => by
        change 0 = Real.smoothTransition ((n : ℝ) * a x) * b x
        rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg n) (le_of_not_gt hx)), zero_mul]

/-- The local energy in a shrinking open sublevel is controlled by its initial local
energy. The forcing need vanish only on the open moving region, may be nonzero outside,
and no regularity of the level boundary or zero boundary-measure hypothesis is required. -/
theorem sublevel_energy_estimate {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → S → ℝ}
    (hr : WaveRegularityOn G T u v b) (hw : IsWeakWaveOn G μ T u v b f)
    (K R c : ℝ) (hc : 0 ≤ c) (hg : GrowthControlledOn G T K)
    (ψ : S → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (speed : ∀ r ∈ T, ∀ x, G.form r x (spatialD I ψ x) (spatialD I ψ x) ≤ c^2 * G.mass r x)
    (s t : ℝ) (hst : s ≤ t) (hin : Icc s t ⊆ T)
    (noSource : ∀ r ∈ Icc s t, EqOn (f r) (fun _ => 0) {x | ψ x < R-c*(r-s)}) :
    (∫ x in {x | ψ x < R-c*(t-s)}, energyDensity G u v t x ∂μ) ≤
      Real.exp (K*(t-s)) * ∫ x in {x | ψ x < R}, energyDensity G u v s x ∂μ := by
  let en := energyDensity G u v
  let A := fun (n : ℕ) (r : ℝ) =>
    ∫ x, Real.smoothTransition ((n : ℝ)*coneBand s R c ψ r x) * en r x ∂μ
  have hl (r : ℝ) (h : r ∈ T) : Tendsto (fun n => A n r) atTop
      (𝓝 (∫ x in {x | ψ x < R-c*(r-s)}, en r x ∂μ)) := by
    have h1 : Continuous (coneBand s R c ψ r) := continuous_const.sub hψ.continuous
    have h2 := cutoff_integral_tendsto μ (coneBand s R c ψ r) (en r) h1
      (continuous_spatial_slice hr.energy_cont h)
    simpa only [coneBand, sub_pos, A] using h2
  have hcmp (n : ℕ) : A n t ≤ Real.exp (K*(t-s)) * A n s := by
    let m : ℝ := n
    let ψm := fun y => m * ψ y
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hψm : ContMDiff I 𝓘(ℝ, ℝ) 1 ψm := contMDiff_const.mul hψ
    have hd (y : S) : spatialD I ψm y = m • spatialD I ψ y :=
      const_smul_mfderiv (hψ.mdifferentiable (by simp) y) m
    have hsm (r : ℝ) (hrT : r ∈ T) (x : S) :
        G.form r x (spatialD I ψm x) (spatialD I ψm x) ≤ (m*c)^2 * G.mass r x := by
      rw [hd]
      simp only [map_smul, smul_apply, smul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (speed r hrT x) (sq_nonneg m)]
    have hsrc (r : ℝ) (hrI : r ∈ Icc s t) :
        EqOn (f r) (fun _ => 0) {x | ψm x < m*R - (m*c)*(r-s)} := by
      intro x hx
      change m * ψ x < m*R - (m*c)*(r-s) at hx
      have hx' : m * ψ x < m * (R-c*(r-s)) := by linarith only [hx]
      rcases hm.eq_or_lt with hz | hpos
      · simp [← hz] at hx'
      · exact noSource r hrI ((mul_lt_mul_iff_right₀ hpos).mp hx')
    have h := weighted_cone_estimate G μ hT hr hw K (m*R) (m*c) (mul_nonneg hm hc) hg
      ψm hψm hsm s t hst hin hsrc
    have hscale (r : ℝ) (x : S) :
        coneWeight s (m*R) (m*c) ψm r x = Real.smoothTransition (m * coneBand s R c ψ r x) := by
      unfold coneWeight coneBand
      congr 1
      dsimp [ψm]
      ring
    simpa only [hscale, A, m, en] using h
  have hs := hl s (hin (left_mem_Icc.mpr hst))
  have ht := hl t (hin (right_mem_Icc.mpr hst))
  have hz := le_of_tendsto_of_tendsto' ht
    ((tendsto_const_nhds (x := Real.exp (K*(t-s)))).mul hs) hcmp
  simpa [en] using hz

omit [MeasurableSpace S] [CompactSpace S] [BorelSpace S] [IsManifold I ∞ S] in
private theorem energy_nonneg (u v : ℝ → S → ℝ) (r : ℝ) (x : S) :
    0 ≤ energyDensity G u v r x := by
  exact div_nonneg (add_nonneg (mul_nonneg (G.mass_pos _ _).le (sq_nonneg _))
    (G.form_nonneg _ _ _)) (by norm_num)

omit [MeasurableSpace S] [CompactSpace S] [BorelSpace S] [IsManifold I ∞ S] in
private theorem velocity_zero_of_energy {u v : ℝ → S → ℝ} {r : ℝ} {x : S}
    (h : energyDensity G u v r x = 0) : v r x = 0 := by
  have hm := G.mass_pos r x
  have hp := G.form_nonneg r x (spatialD I (u r) x)
  have hz : G.mass r x * (v r x)^2 = 0 := by
    unfold energyDensity at h
    nlinarith only [h, hp, mul_nonneg hm.le (sq_nonneg (v r x))]
  exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp hz).resolve_left hm.ne')

/-- A regular scalar wave with zero Cauchy data on one open sublevel and zero forcing
in the swept-out region has zero displacement and zero velocity on the final open sublevel.
The measure is assumed positive on nonempty open sets only for this pointwise upgrade. -/
theorem waveFiniteSpeedOfPropagation [Measure.IsOpenPosMeasure μ]
    {T : Set ℝ} (hT : IsOpen T) {u v b f : ℝ → S → ℝ}
    (hr : WaveRegularityOn G T u v b) (hw : IsWeakWaveOn G μ T u v b f)
    (K R c : ℝ) (hc : 0 ≤ c) (hg : GrowthControlledOn G T K)
    (ψ : S → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) 1 ψ)
    (speed : ∀ r ∈ T, ∀ x, G.form r x (spatialD I ψ x) (spatialD I ψ x) ≤ c^2 * G.mass r x)
    (s t : ℝ) (hst : s ≤ t) (hin : Icc s t ⊆ T)
    (noSource : ∀ r ∈ Icc s t, EqOn (f r) (fun _ => 0) {x | ψ x < R-c*(r-s)})
    (u₀ : EqOn (u s) (fun _ => 0) {x | ψ x < R})
    (v₀ : EqOn (v s) (fun _ => 0) {x | ψ x < R}) :
    EqOn (u t) (fun _ => 0) {x | ψ x < R-c*(t-s)} ∧
    EqOn (v t) (fun _ => 0) {x | ψ x < R-c*(t-s)} := by
  let U := fun r => {x | ψ x < R-c*(r-s)}
  have hU (r : ℝ) : IsOpen (U r) := isOpen_lt hψ.continuous continuous_const
  have hU₀ : IsOpen {x | ψ x < R} := isOpen_lt hψ.continuous continuous_const
  have einit : (∫ x in {x | ψ x < R}, energyDensity G u v s x ∂μ) = 0 := by
    calc
      _ = ∫ x in {x | ψ x < R}, (0 : ℝ) ∂μ := by
        apply setIntegral_congr_fun hU₀.measurableSet
        intro x hx
        have hconst : u s =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [hU₀.mem_nhds hx] with y hy
          exact u₀ hy
        have hdx : spatialD I (u s) x = 0 := by
          unfold spatialD
          exact ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x).congr_of_eventuallyEq_abuse hconst).mfderiv
        simp [energyDensity, hdx, v₀ hx]
      _ = 0 := by simp
  have hv (r : ℝ) (h : r ∈ Icc s t) : EqOn (v r) (fun _ => 0) (U r) := by
    have hi : Icc s r ⊆ T := fun _ ha => hin ⟨ha.1, ha.2.trans h.2⟩
    have hb := sublevel_energy_estimate G μ hT hr hw K R c hc hg ψ hψ speed s r h.1 hi
      (fun q hq => noSource q ⟨hq.1, hq.2.trans h.2⟩)
    rw [einit, mul_zero] at hb
    have hcE := continuous_spatial_slice hr.energy_cont (hin h)
    have hInt := hcE.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hz : (∫ x in U r, energyDensity G u v r x ∂μ) = 0 :=
      le_antisymm hb (integral_nonneg (energy_nonneg G u v r))
    have hae : energyDensity G u v r =ᵐ[μ.restrict (U r)] (fun _ => 0) :=
      (integral_eq_zero_iff_of_nonneg (energy_nonneg G u v r) hInt.integrableOn).mp hz
    have he := Measure.eqOn_open_of_ae_eq hae (hU r) hcE.continuousOn continuousOn_const
    exact fun x hx => velocity_zero_of_energy G (he hx)
  refine ⟨?_, hv t (right_mem_Icc.mpr hst)⟩
  intro x hx
  have hxr (r : ℝ) (h : r ∈ Icc s t) : x ∈ U r := by
    change ψ x < R-c*(t-s) at hx
    change ψ x < R-c*(r-s)
    exact lt_of_lt_of_le hx (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 s) hc) R)
  have hx₀ : ψ x < R := by simpa [U] using hxr s (left_mem_Icc.mpr hst)
  have hzero (r : ℝ) (h : r ∈ Icc s t) :
      HasDerivAt (fun τ => u τ x) 0 r := by
    simpa only [hv r h (hxr r h)] using hr.velocity r (hin h) x
  rcases hst.eq_or_lt with heq | hlt
  · simpa [heq] using u₀ hx₀
  · have hcD : ContinuousOn (fun τ => u τ x) (Icc s t) := fun r h =>
      (hzero r h).continuousAt.continuousWithinAt
    have hdD (r : ℝ) (h : r ∈ Ioo s t) := hzero r (Ioo_subset_Icc_self h)
    obtain ⟨r, hr₀, hsl⟩ := exists_hasDerivAt_eq_slope (fun τ => u τ x)
      (fun _ => 0) hlt hcD hdD
    change 0 = (u t x-u s x)/(t-s) at hsl
    have heq' : u t x = u s x := by
      have := (div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    exact heq'.trans (u₀ hx₀)

end
end TruthMines.Core.Analysis.HyperbolicPDE
