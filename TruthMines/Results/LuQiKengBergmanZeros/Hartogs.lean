module

public import TruthMines.Results.LuQiKengBergmanZeros.BergmanProps

/-!
# Hartogs Reduction for Weighted Bergman Kernels on the Unit Disk (Lemma 2.2)

This module proves Lemma 2.2 of `papers/lu-qi-keng-bergman-kernel-zeros/main.tex` and applies
it to the convex domain family `D_{a,e}`:

1. `unitDisk`, `hartogsDomain φ`, `IsHartogsWeight φ`, and `weightedDiskMeasure φ`
   (the measure `(2π)⁻¹ φ(z)² dA(z)` on `𝔻`, matching `φ² dm` with `dm = dA / (2π)`).
2. `weightedSubspace φ`, `weightedSubspace_isClosed`, `weightedEvalCLM`, `weightedKernelFun`,
   and `weightedKernel φ p q`: the weighted Bergman space $H_\varphi$ and its reproducing
   kernel $k_\varphi(p, q)$, constructed cleanly by lifting into $A^2(\Omega_\varphi)$ via
   the scaled isometry `hartogsLift`.
3. `bergmanKernel_hartogsDomain`: for any Hartogs weight `φ` and `p, q ∈ 𝔻`,
   `bergmanKernel (hartogsDomain φ) (p, 0) (q, 0) = weightedKernel φ p q / (2 * π^2)`.
4. `fiberRadius a e`, `isHartogsWeight_fiberRadius`, `bergmanDomain_eq_hartogsDomain`, and
   `bergmanKernel_bergmanDomain_eq_weightedKernel`: reduction of `K_{D_{a,e}}((p,0), (q,0))`
   to the weighted Bergman kernel of `𝔻` with fiber radius
   `f_{a,e}(z) = min (1 - ‖z‖) (1 - a * e - (1 - e) * |Im z|)`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Unit disk, Hartogs domains, and weighted disk measure -/

/-- The open unit disk `𝔻 = {z ∈ ℂ : ‖z‖ < 1}`. -/
def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

lemma isOpen_unitDisk : IsOpen unitDisk := Metric.isOpen_ball

lemma measurableSet_unitDisk : MeasurableSet unitDisk := isOpen_unitDisk.measurableSet

/-- The Hartogs domain over `𝔻` with fiber radius `φ`:
`Ω_φ = {(z, w) ∈ ℂ² : z ∈ 𝔻 ∧ ‖w‖ < φ z}`. -/
def hartogsDomain (φ : ℂ → ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ unitDisk ∧ ‖p.2‖ < φ p.1}

/-- Regularity hypotheses for a Hartogs fiber weight `φ : 𝔻 → (0, ∞)` in Lemma 2.2:
continuous, strictly positive, and bounded above on `𝔻`. -/
structure IsHartogsWeight (φ : ℂ → ℝ) : Prop where
  continuousOn : ContinuousOn φ unitDisk
  pos : ∀ z ∈ unitDisk, 0 < φ z
  bounded : ∃ M : ℝ, ∀ z ∈ unitDisk, φ z ≤ M

lemma isOpen_hartogsDomain {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) :
    IsOpen (hartogsDomain φ) := by
  rw [isOpen_iff_mem_nhds]
  intro ⟨z, w⟩ ⟨hz, hw⟩
  have hφ_at : ContinuousAt φ z := hφ.continuousOn.continuousAt (isOpen_unitDisk.mem_nhds hz)
  have hcont : ContinuousAt (fun p : ℂ × ℂ ↦ ‖p.2‖ - φ p.1) (z, w) :=
    (continuous_norm.comp continuous_snd).continuousAt.sub
      (hφ_at.comp continuous_fst.continuousAt)
  have hlt : ‖w‖ - φ z < 0 := sub_neg.mpr hw
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.1 ∈ unitDisk :=
    continuous_fst.continuousAt.eventually (isOpen_unitDisk.mem_nhds hz)
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), ‖p.2‖ - φ p.1 < 0 :=
    hcont.eventually (Iio_mem_nhds hlt)
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨hp1, sub_neg.mp hp2⟩

lemma mem_hartogsDomain_zero {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {z : ℂ} (hz : z ∈ unitDisk) :
    (z, (0 : ℂ)) ∈ hartogsDomain φ :=
  ⟨hz, by simpa using hφ.pos z hz⟩

/-- Helper: indicator of a function continuous on an open set is measurable. -/
lemma measurable_indicator_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} (hs : IsOpen s) {f : α → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  intro t ht
  have hsub : MeasurableSet ((s.domRestrict f) ⁻¹' t) := (hf.domRestrict.measurable) ht
  rw [MeasurableSpace.measurableSet_comap] at hsub
  rcases hsub with ⟨u, hu, heq⟩
  have h1 : s ∩ f ⁻¹' t = s ∩ u := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      have : (⟨x, hx⟩ : s) ∈ (s.domRestrict f) ⁻¹' t := hfx
      rw [← heq] at this
      exact ⟨hx, this⟩
    · rintro ⟨hx, hxu⟩
      have : (⟨x, hx⟩ : s) ∈ ((↑) : s → α) ⁻¹' u := hxu
      rw [heq] at this
      exact ⟨hx, this⟩
  have hpre : s.indicator f ⁻¹' t =
      (s ∩ f ⁻¹' t) ∪ (sᶜ ∩ if (0 : β) ∈ t then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · by_cases h0 : (0 : β) ∈ t <;> simp [hx, h0]
  rw [hpre, h1]
  refine (hs.measurableSet.inter hu).union (hs.measurableSet.compl.inter ?_)
  by_cases h0 : (0 : β) ∈ t <;> simp [h0]

/-- Density `(2π)⁻¹ φ(z)²` on `unitDisk`, zero outside `unitDisk`. -/
noncomputable def weightDensity (φ : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  unitDisk.indicator (fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (φ z) ^ 2)) z

lemma measurable_weightDensity {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) :
    Measurable (weightDensity φ) := by
  apply measurable_indicator_of_continuousOn isOpen_unitDisk
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (hφ.continuousOn.pow 2))

lemma weightDensity_ne_top (φ : ℂ → ℝ) (z : ℂ) : weightDensity φ z ≠ ⊤ := by
  by_cases hz : z ∈ unitDisk <;> simp [weightDensity, hz]

lemma weightDensity_ne_zero {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {z : ℂ} (hz : z ∈ unitDisk) :
    weightDensity φ z ≠ 0 := by
  simp only [weightDensity, Set.indicator_of_mem hz]
  have hpos : 0 < (2 * Real.pi)⁻¹ * (φ z) ^ 2 := by
    have := hφ.pos z hz
    positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- The weighted area measure `φ(z)² dm(z) = (2π)⁻¹ φ(z)² dA(z)` on the unit disk `𝔻`. -/
noncomputable def weightedDiskMeasure (φ : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict unitDisk).withDensity (weightDensity φ)

lemma ae_weightedDiskMeasure_iff {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {P : ℂ → Prop} :
    (∀ᵐ z ∂weightedDiskMeasure φ, P z) ↔ (∀ᵐ z ∂volume.restrict unitDisk, P z) := by
  rw [weightedDiskMeasure, ae_withDensity_iff (measurable_weightDensity hφ)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_unitDisk] with z hz hmem
    exact hz (weightDensity_ne_zero hφ hmem)
  · intro h
    filter_upwards [h] with z hz _
    exact hz

lemma integral_weightedDiskMeasure {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) (g : ℂ → ℂ) :
    ∫ z, g z ∂(weightedDiskMeasure φ) =
      ∫ z in unitDisk, ((2 * Real.pi)⁻¹ * (φ z) ^ 2 : ℝ) • g z := by
  rw [weightedDiskMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_weightDensity hφ)
      (Filter.Eventually.of_forall fun z ↦ (weightDensity_ne_top φ z).lt_top)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z hz ↦ ?_)
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * (φ z) ^ 2 := by positivity
  simp only [weightDensity, Set.indicator_of_mem hz, ENNReal.toReal_ofReal hnonneg]

/-- An a.e. property on `unitDisk` lifts to an a.e. property on `hartogsDomain φ` via `Prod.fst`. -/
lemma ae_hartogsDomain_fst {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂volume.restrict unitDisk, P z) :
    ∀ᵐ p : ℂ × ℂ ∂volume.restrict (hartogsDomain φ), P p.1 := by
  have hopen := isOpen_hartogsDomain hφ
  rw [ae_restrict_iff' hopen.measurableSet, ae_iff]
  have hnull_z : volume {z | z ∈ unitDisk ∧ ¬ P z} = 0 := by
    have h1 := (ae_restrict_iff' measurableSet_unitDisk).mp hP
    simpa [ae_iff, not_imp] using h1
  have hsub : {p : ℂ × ℂ | ¬(p ∈ hartogsDomain φ → P p.1)} ⊆
      {z | z ∈ unitDisk ∧ ¬ P z} ×ˢ Set.univ := by
    intro p hp
    simp only [Set.mem_ofPred_eq, not_imp] at hp
    exact ⟨⟨hp.1.1, hp.2⟩, trivial⟩
  refine measure_mono_null hsub ?_
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hnull_z, zero_mul]

/-! ### Tonelli / Fubini on Hartogs domains and the lift isometry -/

private lemma aemeasurable_indicator_of_restrict {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Zero β]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f : α → β}
    (hf : AEMeasurable f (μ.restrict s)) : AEMeasurable (s.indicator f) μ := by
  refine ⟨s.indicator (hf.mk f), hf.measurable_mk.indicator hs, ?_⟩
  have h1 := (ae_restrict_iff' hs).mp hf.ae_eq_mk
  filter_upwards [h1] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs, hx hxs]
  · simp [hxs]

lemma lintegral_hartogsDomain {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {g : ℂ × ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (hartogsDomain φ))) :
    ∫⁻ p in hartogsDomain φ, g p =
      ∫⁻ z in unitDisk, ∫⁻ w in Metric.ball (0 : ℂ) (φ z), g (z, w) := by
  have hopen : IsOpen (hartogsDomain φ) := isOpen_hartogsDomain hφ
  rw [← MeasureTheory.lintegral_indicator hopen.measurableSet,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod _ (by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact aemeasurable_indicator_of_restrict hopen.measurableSet hg)]
  rw [← MeasureTheory.lintegral_indicator measurableSet_unitDisk]
  refine MeasureTheory.lintegral_congr (fun z ↦ ?_)
  by_cases hz : z ∈ unitDisk
  · simp only [Set.indicator_of_mem hz]
    rw [← MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine MeasureTheory.lintegral_congr (fun w ↦ ?_)
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (φ z)
    · have hp : (z, w) ∈ hartogsDomain φ := ⟨hz, by simpa [Metric.mem_ball] using hw⟩
      simp [hw, hp]
    · have hp : (z, w) ∉ hartogsDomain φ := fun h ↦ hw (by simpa [Metric.mem_ball] using h.2)
      simp [hw, hp]
  · simp only [Set.indicator_of_notMem hz]
    have hzero : ∀ w : ℂ, (hartogsDomain φ).indicator g (z, w) = 0 := fun w ↦
      Set.indicator_of_notMem (fun h ↦ hz h.1) _
    simp [hzero]

lemma integral_hartogsDomain {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {g : ℂ × ℂ → ℂ}
    (hg : IntegrableOn g (hartogsDomain φ)) :
    ∫ p in hartogsDomain φ, g p =
      ∫ z in unitDisk, ∫ w in Metric.ball (0 : ℂ) (φ z), g (z, w) := by
  have hopen : IsOpen (hartogsDomain φ) := isOpen_hartogsDomain hφ
  rw [← MeasureTheory.integral_indicator hopen.measurableSet,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ (by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact hg.integrable_indicator hopen.measurableSet)]
  rw [← MeasureTheory.integral_indicator measurableSet_unitDisk]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ unitDisk
  · simp only [Set.indicator_of_mem hz]
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (φ z)
    · have hp : (z, w) ∈ hartogsDomain φ := ⟨hz, by simpa [Metric.mem_ball] using hw⟩
      simp [hw, hp]
    · have hp : (z, w) ∉ hartogsDomain φ := fun h ↦ hw (by simpa [Metric.mem_ball] using h.2)
      simp [hw, hp]
  · simp only [Set.indicator_of_notMem hz]
    have hzero : ∀ w : ℂ, (hartogsDomain φ).indicator g (z, w) = 0 := fun w ↦
      Set.indicator_of_notMem (fun h ↦ hz h.1) _
    simp [hzero]

lemma lintegral_hartogsDomain_fst {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {h : ℂ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict unitDisk)) :
    ∫⁻ p in hartogsDomain φ, h p.1 =
      ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ z, h z ∂(weightedDiskMeasure φ) := by
  have hfst_ae : AEMeasurable (fun p : ℂ × ℂ ↦ h p.1) (volume.restrict (hartogsDomain φ)) :=
    ⟨fun p ↦ hh.mk h p.1, hh.measurable_mk.comp measurable_fst, ae_hartogsDomain_fst hφ hh.ae_eq_mk⟩
  rw [lintegral_hartogsDomain hφ hfst_ae]
  have hinner : ∀ z ∈ unitDisk,
      ∫⁻ _ in Metric.ball (0 : ℂ) (φ z), h z =
        ENNReal.ofReal (2 * Real.pi ^ 2) * (weightDensity φ z * h z) := by
    intro z hz
    rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Complex.volume_ball]
    have hφpos : 0 < φ z := hφ.pos z hz
    have hpi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      simp [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
      rfl
    rw [hpi, ← ENNReal.ofReal_pow hφpos.le, ← ENNReal.ofReal_mul (by positivity)]
    simp only [weightDensity, Set.indicator_of_mem hz]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have halg : (2 * Real.pi ^ 2) * ((2 * Real.pi)⁻¹ * (φ z) ^ 2) = (φ z) ^ 2 * Real.pi := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]
    rw [halg, mul_comm]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_unitDisk hinner,
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [weightedDiskMeasure,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
      (measurable_weightDensity hφ).aemeasurable hh]
  rfl

lemma eLpNorm_hartogsLift {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (weightedDiskMeasure φ)) :
    eLpNorm (fun p : ℂ × ℂ ↦ g p.1) 2 (volume.restrict (hartogsDomain φ)) =
      ENNReal.ofReal (Real.sqrt 2 * Real.pi) * eLpNorm g 2 (weightedDiskMeasure φ) := by
  have hg_vol : AEStronglyMeasurable g (volume.restrict unitDisk) :=
    ⟨hg.mk g, hg.stronglyMeasurable_mk, (ae_weightedDiskMeasure_iff hφ).mp hg.ae_eq_mk⟩
  have hfst_meas : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ g p.1)
      (volume.restrict (hartogsDomain φ)) :=
    ⟨fun p ↦ hg_vol.mk g p.1, hg_vol.stronglyMeasurable_mk.comp_measurable measurable_fst,
      ae_hartogsDomain_fst hφ hg_vol.ae_eq_mk⟩
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hfst_meas,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg,
    eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm]
  have hmeas : AEMeasurable (fun z : ℂ ↦ ‖g z‖ₑ ^ (2 : ℝ)) (volume.restrict unitDisk) :=
    hg_vol.enorm.pow_const (2 : ℝ)
  have hlin := lintegral_hartogsDomain_fst hφ hmeas
  simp only [ENNReal.toReal_ofNat]
  rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]

lemma memLp_hartogsLift_iff {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (weightedDiskMeasure φ)) :
    MemLp (fun p : ℂ × ℂ ↦ g p.1) 2 (volume.restrict (hartogsDomain φ)) ↔
      MemLp g 2 (weightedDiskMeasure φ) := by
  have heq := eLpNorm_hartogsLift hφ hg
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt 2 * Real.pi) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hc_ne_top : ENNReal.ofReal (Real.sqrt 2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MemLp, MemLp, heq]
  constructor
  · intro h
    by_contra htop
    push Not at htop
    have htop' : eLpNorm g 2 (weightedDiskMeasure φ) = ⊤ := top_unique htop
    rw [htop', ENNReal.mul_top hc_pos.ne'] at h
    exact lt_irrefl ⊤ h
  · intro h
    exact ENNReal.mul_lt_top hc_ne_top.lt_top h

/-- Lift an element of `L²(𝔻, φ² dm)` to a `w`-independent element of `L²(Ω_φ)`. -/
noncomputable def hartogsLiftLp {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : Lp ℂ 2 (weightedDiskMeasure φ)) : Lp ℂ 2 (volume.restrict (hartogsDomain φ)) :=
  ((memLp_hartogsLift_iff hφ (Lp.aestronglyMeasurable g)).mpr (Lp.memLp g)).toLp
    (fun p : ℂ × ℂ ↦ (g : ℂ → ℂ) p.1)

lemma hartogsLiftLp_ae_eq {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : Lp ℂ 2 (weightedDiskMeasure φ)) :
    (hartogsLiftLp hφ g : ℂ × ℂ → ℂ) =ᵐ[volume.restrict (hartogsDomain φ)]
      fun p : ℂ × ℂ ↦ (g : ℂ → ℂ) p.1 :=
  MemLp.coeFn_toLp _

lemma norm_hartogsLiftLp {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : Lp ℂ 2 (weightedDiskMeasure φ)) :
    ‖hartogsLiftLp hφ g‖ = (Real.sqrt 2 * Real.pi) * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (hartogsLiftLp_ae_eq hφ g),
    eLpNorm_hartogsLift hφ (Lp.aestronglyMeasurable g),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma hartogsLiftLp_sub {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g h : Lp ℂ 2 (weightedDiskMeasure φ)) :
    hartogsLiftLp hφ (g - h) = hartogsLiftLp hφ g - hartogsLiftLp hφ h := by
  apply Lp.ext
  have hsub_ae : (fun p : ℂ × ℂ ↦ ((g - h : Lp ℂ 2 (weightedDiskMeasure φ)) : ℂ → ℂ) p.1) =ᵐ[
      volume.restrict (hartogsDomain φ)]
      fun p : ℂ × ℂ ↦ (g : ℂ → ℂ) p.1 - (h : ℂ → ℂ) p.1 :=
    ae_hartogsDomain_fst hφ ((ae_weightedDiskMeasure_iff hφ).mp (Lp.coeFn_sub g h))
  filter_upwards [hartogsLiftLp_ae_eq hφ (g - h), hsub_ae,
    Lp.coeFn_sub (hartogsLiftLp hφ g) (hartogsLiftLp hφ h),
    hartogsLiftLp_ae_eq hφ g, hartogsLiftLp_ae_eq hφ h] with p hp1 hp2 hp3 hp4 hp5
  rw [hp1, hp2, hp3, Pi.sub_apply, hp4, hp5]

/-! ### The weighted Bergman space `H_φ` and its reproducing kernel `k_φ` -/

/-- The weighted Bergman space $H_\varphi$ of holomorphic functions on `𝔻` square-integrable
against `φ² dm`. -/
def weightedSubspace (φ : ℂ → ℝ) : Submodule ℂ (Lp ℂ 2 (weightedDiskMeasure φ)) where
  carrier := {g | ∃ G : ℂ → ℂ, DifferentiableOn ℂ G unitDisk ∧
    (g : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ] G}
  zero_mem' := ⟨0, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 (weightedDiskMeasure φ)⟩
  add_mem' := by
    rintro g h ⟨G, hG, hEqG⟩ ⟨H, hH, hEqH⟩
    refine ⟨G + H, hG.add hH, ?_⟩
    filter_upwards [Lp.coeFn_add g h, hEqG, hEqH] with z hz hGz hHz
    change ((g + h : Lp ℂ 2 (weightedDiskMeasure φ)) : ℂ → ℂ) z = G z + H z
    rw [hz, Pi.add_apply, hGz, hHz]
  smul_mem' := by
    rintro c g ⟨G, hG, hEqG⟩
    refine ⟨c • G, hG.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c g, hEqG] with z hz hGz
    simp [hz, hGz]

/-- Canonical holomorphic representative of an element `g : weightedSubspace φ`. -/
noncomputable def weightedRepFun {φ : ℂ → ℝ} (g : weightedSubspace φ) : ℂ → ℂ :=
  Classical.choose g.2

lemma weightedRepFun_differentiableOn {φ : ℂ → ℝ} (g : weightedSubspace φ) :
    DifferentiableOn ℂ (weightedRepFun g) unitDisk :=
  (Classical.choose_spec g.2).1

lemma weightedRepFun_ae_eq {φ : ℂ → ℝ} (g : weightedSubspace φ) :
    (g.1 : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ] weightedRepFun g :=
  (Classical.choose_spec g.2).2

lemma eqOn_unitDisk_of_ae_eq {F G : ℂ → ℂ} (hF : ContinuousOn F unitDisk)
    (hG : ContinuousOn G unitDisk) (hEq : F =ᵐ[volume.restrict unitDisk] G) :
    Set.EqOn F G unitDisk := by
  intro z hz
  by_contra hne
  have hcont : ContinuousOn (fun w ↦ F w - G w) unitDisk := hF.sub hG
  have hopen_nhd : ∀ᶠ w in 𝓝[unitDisk] z, F w - G w ≠ 0 :=
    (hcont z hz).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
  rw [nhdsWithin_eq_nhds.mpr (isOpen_unitDisk.mem_nhds hz)] at hopen_nhd
  rcases Metric.eventually_nhds_iff.mp hopen_nhd with ⟨ε, hε, hball⟩
  let U := unitDisk ∩ Metric.ball z ε
  have hU_pos : 0 < volume U :=
    (isOpen_unitDisk.inter Metric.isOpen_ball).measure_pos volume ⟨z, hz, Metric.mem_ball_self hε⟩
  have hU_zero : volume U = 0 := by
    have hsub : U ⊆ {w | w ∈ unitDisk ∧ F w ≠ G w} :=
      fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, sub_ne_zero.mp (hball hw2)⟩
    have hmeas0 : volume {w | w ∈ unitDisk ∧ F w ≠ G w} = 0 := by
      have h1 := (ae_restrict_iff' measurableSet_unitDisk).mp hEq
      simpa [ae_iff, not_imp] using h1
    exact measure_mono_null hsub hmeas0
  exact hU_pos.ne' hU_zero

lemma weightedRepFun_eq_of_differentiableOn {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : weightedSubspace φ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G unitDisk)
    (hEq : (g.1 : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ] G) {z : ℂ} (hz : z ∈ unitDisk) :
    weightedRepFun g z = G z := by
  have hae : weightedRepFun g =ᵐ[volume.restrict unitDisk] G :=
    (ae_weightedDiskMeasure_iff hφ).mp ((weightedRepFun_ae_eq g).symm.trans hEq)
  exact eqOn_unitDisk_of_ae_eq (weightedRepFun_differentiableOn g).continuousOn hG.continuousOn hae hz

lemma weightedRepFun_add {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g h : weightedSubspace φ) {z : ℂ} (hz : z ∈ unitDisk) :
    weightedRepFun (g + h) z = weightedRepFun g z + weightedRepFun h z := by
  have hdiff := (weightedRepFun_differentiableOn g).add (weightedRepFun_differentiableOn h)
  have hEq : ((g + h : weightedSubspace φ).1 : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ]
      (weightedRepFun g + weightedRepFun h) := by
    filter_upwards [Lp.coeFn_add g.1 h.1, weightedRepFun_ae_eq g, weightedRepFun_ae_eq h] with w hw hg hh
    change ((g.1 + h.1 : Lp ℂ 2 (weightedDiskMeasure φ)) : ℂ → ℂ) w =
      weightedRepFun g w + weightedRepFun h w
    rw [hw, Pi.add_apply, hg, hh]
  exact weightedRepFun_eq_of_differentiableOn hφ (g + h) hdiff hEq hz

lemma weightedRepFun_smul {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (c : ℂ) (g : weightedSubspace φ) {z : ℂ} (hz : z ∈ unitDisk) :
    weightedRepFun (c • g) z = c * weightedRepFun g z := by
  have hdiff := (weightedRepFun_differentiableOn g).const_smul c
  have hEq : ((c • g : weightedSubspace φ).1 : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ]
      (c • weightedRepFun g) := by
    filter_upwards [Lp.coeFn_smul c g.1, weightedRepFun_ae_eq g] with w hw hg
    simp [hw, hg]
  simpa [Pi.smul_apply, smul_eq_mul] using
    weightedRepFun_eq_of_differentiableOn hφ (c • g) hdiff hEq hz

/-- Construct an element of `weightedSubspace φ` from an explicit holomorphic $L^2(\varphi^2 dm)$
function. -/
noncomputable def toWeightedSubspace {φ : ℂ → ℝ} (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G unitDisk) (hMem : MemLp G 2 (weightedDiskMeasure φ)) :
    weightedSubspace φ :=
  ⟨hMem.toLp G, G, hG, hMem.coeFn_toLp⟩

lemma weightedRepFun_toWeightedSubspace {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G unitDisk) (hMem : MemLp G 2 (weightedDiskMeasure φ))
    {z : ℂ} (hz : z ∈ unitDisk) :
    weightedRepFun (toWeightedSubspace G hG hMem) z = G z :=
  weightedRepFun_eq_of_differentiableOn hφ (toWeightedSubspace G hG hMem) hG hMem.coeFn_toLp hz

/-- Lift an element of `H_φ` to `A²(Ω_φ)`. -/
noncomputable def hartogsLift {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : weightedSubspace φ) : bergmanSubspace (hartogsDomain φ) :=
  ⟨hartogsLiftLp hφ g.1, fun p ↦ weightedRepFun g p.1,
    (weightedRepFun_differentiableOn g).comp differentiableOn_fst (fun _ hp ↦ hp.1),
    (hartogsLiftLp_ae_eq hφ g.1).trans
      (ae_hartogsDomain_fst hφ ((ae_weightedDiskMeasure_iff hφ).mp (weightedRepFun_ae_eq g)))⟩

lemma bergmanRepFun_hartogsLift {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    (g : weightedSubspace φ) {p : ℂ × ℂ} (hp : p ∈ hartogsDomain φ) :
    bergmanRepFun (hartogsLift hφ g) p = weightedRepFun g p.1 :=
  bergmanRepFun_eq_of_differentiableOn (isOpen_hartogsDomain hφ) (hartogsLift hφ g)
    ((weightedRepFun_differentiableOn g).comp differentiableOn_fst (fun _ hq ↦ hq.1))
    ((hartogsLiftLp_ae_eq hφ g.1).trans
      (ae_hartogsDomain_fst hφ ((ae_weightedDiskMeasure_iff hφ).mp (weightedRepFun_ae_eq g)))) hp

/-- `H_φ` is a closed subspace of `L²(𝔻, φ² dm)` (hence a Hilbert space). -/
theorem weightedSubspace_isClosed {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ) :
    IsClosed (weightedSubspace φ : Set (Lp ℂ 2 (weightedDiskMeasure φ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  have hopen := isOpen_hartogsDomain hφ
  have hlift_lim : Tendsto (fun n ↦ hartogsLiftLp hφ (u n)) atTop (𝓝 (hartogsLiftLp hφ g)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    have heq : (fun n ↦ dist (hartogsLiftLp hφ (u n)) (hartogsLiftLp hφ g)) =
        fun n ↦ (Real.sqrt 2 * Real.pi) * dist (u n) g := by
      ext n
      rw [dist_eq_norm, dist_eq_norm, ← hartogsLiftLp_sub, norm_hartogsLiftLp]
    rw [heq]
    simpa using hlim.const_mul (Real.sqrt 2 * Real.pi)
  have hmem_A2 : hartogsLiftLp hφ g ∈ bergmanSubspace (hartogsDomain φ) :=
    (bergmanSubspace_isClosed hopen).mem_of_tendsto hlift_lim
      (Filter.Eventually.of_forall fun n ↦ (hartogsLift hφ ⟨u n, hu n⟩).2)
  let F_elem : bergmanSubspace (hartogsDomain φ) := ⟨hartogsLiftLp hφ g, hmem_A2⟩
  let F := bergmanRepFun F_elem
  let G : ℂ → ℂ := fun z ↦ F (z, 0)
  have hG_diff : DifferentiableOn ℂ G unitDisk :=
    (bergmanRepFun_differentiableOn F_elem).comp
      (differentiableOn_id.prodMk (differentiableOn_const 0))
      (fun z hz ↦ mem_hartogsDomain_zero hφ hz)
  -- F is independent of w on hartogsDomain φ
  have hF_indep : ∀ p ∈ hartogsDomain φ, F p = G p.1 := by
    intro p hp
    have hp0 : (p.1, (0 : ℂ)) ∈ hartogsDomain φ := mem_hartogsDomain_zero hφ hp.1
    have hlim_sub : Tendsto (fun n ↦ hartogsLift hφ ⟨u n, hu n⟩) atTop (𝓝 F_elem) :=
      tendsto_subtype_rng.mpr hlift_lim
    have hlim_p : Tendsto (fun n ↦ bergmanEvalCLM _ hopen p hp (hartogsLift hφ ⟨u n, hu n⟩))
        atTop (𝓝 (F p)) :=
      (bergmanEvalCLM _ hopen p hp).continuous.tendsto F_elem |>.comp hlim_sub
    have hlim_p0 : Tendsto (fun n ↦ bergmanEvalCLM _ hopen (p.1, 0) hp0 (hartogsLift hφ ⟨u n, hu n⟩))
        atTop (𝓝 (F (p.1, 0))) :=
      (bergmanEvalCLM _ hopen (p.1, 0) hp0).continuous.tendsto F_elem |>.comp hlim_sub
    have heq_n : ∀ n, bergmanEvalCLM _ hopen p hp (hartogsLift hφ ⟨u n, hu n⟩) =
        bergmanEvalCLM _ hopen (p.1, 0) hp0 (hartogsLift hφ ⟨u n, hu n⟩) := fun n ↦ by
      simp only [bergmanEvalCLM_apply]
      rw [bergmanRepFun_hartogsLift hφ _ hp, bergmanRepFun_hartogsLift hφ _ hp0]
    simp_rw [heq_n] at hlim_p
    exact tendsto_nhds_unique hlim_p hlim_p0
  -- Hence (g : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ] G
  have hEqG : (g : ℂ → ℂ) =ᵐ[weightedDiskMeasure φ] G := by
    have hdiff_ae : (fun p : ℂ × ℂ ↦ (g : ℂ → ℂ) p.1 - G p.1) =ᵐ[volume.restrict (hartogsDomain φ)] 0 := by
      filter_upwards [ae_restrict_mem hopen.measurableSet,
        hartogsLiftLp_ae_eq hφ g, bergmanRepFun_ae_eq F_elem] with p hp h1 h2
      have hFp : (hartogsLiftLp hφ g : ℂ × ℂ → ℂ) p = F p := h2
      rw [h1] at hFp
      simp [hFp, hF_indep p hp]
    have hG_meas : AEStronglyMeasurable G (weightedDiskMeasure φ) := by
      have hG_vol : AEStronglyMeasurable G (volume.restrict unitDisk) :=
        hG_diff.continuousOn.aestronglyMeasurable measurableSet_unitDisk
      exact ⟨hG_vol.mk G, hG_vol.stronglyMeasurable_mk,
        (ae_weightedDiskMeasure_iff hφ).mpr hG_vol.ae_eq_mk⟩
    have hzero_lift : eLpNorm (fun p : ℂ × ℂ ↦ ((g : ℂ → ℂ) - G) p.1) 2
        (volume.restrict (hartogsDomain φ)) = 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).mpr hdiff_ae
    rw [eLpNorm_hartogsLift hφ ((Lp.aestronglyMeasurable g).sub hG_meas)] at hzero_lift
    have hc_ne : ENNReal.ofReal (Real.sqrt 2 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hzero_g : eLpNorm (fun z ↦ (g : ℂ → ℂ) z - G z) 2 (weightedDiskMeasure φ) = 0 :=
      (mul_eq_zero.mp hzero_lift).resolve_left hc_ne
    have hsub_ae := (eLpNorm_eq_zero_iff (by norm_num)).mp hzero_g
    filter_upwards [hsub_ae] with z hz
    exact sub_eq_zero.mp hz
  exact ⟨G, hG_diff, hEqG⟩

/-- Bounded point evaluation functional `g ↦ (weightedRepFun g) p` on `H_φ`. -/
noncomputable def weightedEvalCLM (φ : ℂ → ℝ) (hφ : IsHartogsWeight φ)
    (p : ℂ) (hp : p ∈ unitDisk) : weightedSubspace φ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ weightedRepFun g p
      map_add' := fun g h ↦ weightedRepFun_add hφ g h hp
      map_smul' := fun c g ↦ by simp [weightedRepFun_smul hφ c g hp] }
    (‖bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0)
      (mem_hartogsDomain_zero hφ hp)‖ * (Real.sqrt 2 * Real.pi))
    (fun g ↦ by
      have hp0 := mem_hartogsDomain_zero hφ hp
      have h1 : weightedRepFun g p =
          bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0) hp0
            (hartogsLift hφ g) :=
        (bergmanRepFun_hartogsLift hφ g hp0).symm
      change ‖weightedRepFun g p‖ ≤ _
      rw [h1]
      calc
        ‖bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0) hp0 (hartogsLift hφ g)‖
          ≤ ‖bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0) hp0‖ *
              ‖hartogsLift hφ g‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0) hp0‖ *
              ((Real.sqrt 2 * Real.pi) * ‖g‖) := by
            change _ = _ * ((Real.sqrt 2 * Real.pi) * ‖g.1‖)
            rw [← norm_hartogsLiftLp hφ g.1]; rfl
        _ = (‖bergmanEvalCLM (hartogsDomain φ) (isOpen_hartogsDomain hφ) (p, 0) hp0‖ *
              (Real.sqrt 2 * Real.pi)) * ‖g‖ := by ring)

@[simp]
lemma weightedEvalCLM_apply {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {p : ℂ} (hp : p ∈ unitDisk) (g : weightedSubspace φ) :
    weightedEvalCLM φ hφ p hp g = weightedRepFun g p := rfl

/-- Riesz representer `k_q ∈ H_φ` of point evaluation at `q ∈ 𝔻`. -/
noncomputable def weightedKernelFun (φ : ℂ → ℝ) (hφ : IsHartogsWeight φ)
    (q : ℂ) (hq : q ∈ unitDisk) : weightedSubspace φ :=
  letI : CompleteSpace (weightedSubspace φ) := (weightedSubspace_isClosed hφ).completeSpace_coe
  (InnerProductSpace.toDual ℂ (weightedSubspace φ)).symm (weightedEvalCLM φ hφ q hq)

lemma inner_weightedKernelFun {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {q : ℂ} (hq : q ∈ unitDisk) (g : weightedSubspace φ) :
    inner ℂ (weightedKernelFun φ hφ q hq) g = weightedRepFun g q := by
  let _ : CompleteSpace (weightedSubspace φ) := (weightedSubspace_isClosed hφ).completeSpace_coe
  exact InnerProductSpace.toDual_symm_apply

/-- Reproducing kernel `k_φ(p, q)` of the weighted Bergman space `H_φ`. -/
noncomputable def weightedKernel (φ : ℂ → ℝ) (p q : ℂ) : ℂ :=
  open Classical in
  if h : IsHartogsWeight φ ∧ p ∈ unitDisk ∧ q ∈ unitDisk then
    weightedRepFun (weightedKernelFun φ h.1 q h.2.2) p
  else 0

lemma weightedKernel_eq {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    weightedKernel φ p q = weightedRepFun (weightedKernelFun φ hφ q hq) p := by
  classical
  simp [weightedKernel, hφ, hp, hq]

lemma weightedKernel_eq_inner {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    weightedKernel φ p q = inner ℂ (weightedKernelFun φ hφ p hp) (weightedKernelFun φ hφ q hq) := by
  rw [weightedKernel_eq hφ hp hq, inner_weightedKernelFun hφ hp]

lemma weightedKernel_conj_symm (φ : ℂ → ℝ) (p q : ℂ) :
    weightedKernel φ p q = starRingEnd ℂ (weightedKernel φ q p) := by
  classical
  by_cases h : IsHartogsWeight φ ∧ p ∈ unitDisk ∧ q ∈ unitDisk
  · rcases h with ⟨hφ, hp, hq⟩
    rw [weightedKernel_eq_inner hφ hp hq, weightedKernel_eq_inner hφ hq hp, inner_conj_symm]
  · have h' : ¬(IsHartogsWeight φ ∧ q ∈ unitDisk ∧ p ∈ unitDisk) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1, h3, h2⟩
    simp [weightedKernel, h, h']

/-- Uniqueness of the weighted reproducing kernel `k_φ`. -/
theorem weightedKernel_unique_reproducing {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {q : ℂ} (hq : q ∈ unitDisk) {K : ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ K unitDisk) (hK_mem : MemLp K 2 (weightedDiskMeasure φ))
    (hrep : ∀ g : weightedSubspace φ,
      weightedRepFun g q = ∫ z, starRingEnd ℂ (K z) * weightedRepFun g z ∂(weightedDiskMeasure φ))
    {p : ℂ} (hp : p ∈ unitDisk) :
    K p = weightedKernel φ p q := by
  let k : weightedSubspace φ := toWeightedSubspace K hK_diff hK_mem
  have hk_inner : ∀ g : weightedSubspace φ, inner ℂ k g = inner ℂ (weightedKernelFun φ hφ q hq) g := by
    intro g
    rw [inner_weightedKernelFun hφ hq g, hrep g]
    change inner ℂ k.1 g.1 = _
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_weightedDiskMeasure_iff hφ |>.mpr (ae_restrict_mem measurableSet_unitDisk),
      weightedRepFun_ae_eq k, weightedRepFun_ae_eq g] with z hz hk hg
    rw [hk, hg, weightedRepFun_toWeightedSubspace hφ hK_diff hK_mem hz, RCLike.inner_apply']
  have hk_eq : k = weightedKernelFun φ hφ q hq := ext_inner_right ℂ hk_inner
  calc
    K p = weightedRepFun k p := (weightedRepFun_toWeightedSubspace hφ hK_diff hK_mem hp).symm
    _ = weightedRepFun (weightedKernelFun φ hφ q hq) p := by rw [hk_eq]
    _ = weightedKernel φ p q := (weightedKernel_eq hφ hp hq).symm

/-! ### Fiber mean-value limits and Hartogs reduction (Lemma 2.2) -/

/-- For `f` holomorphic on `ball 0 r` and continuous on its closure,
`π r² ‖f 0‖² ≤ ∫_{ball 0 r} ‖f w‖²`. -/
lemma disk_L2_meanValue_le {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r)) :
    Real.pi * r ^ 2 * ‖f 0‖ ^ 2 ≤ ∫ w in Metric.ball (0 : ℂ) r, ‖f w‖ ^ 2 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
  have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) r) := by
    simpa [closure_ball (0 : ℂ) hr.ne'] using hf.continuousOn
  have hf_int : IntegrableOn f (Metric.ball (0 : ℂ) r) :=
    (hf_cont.integrableOn_compact hcomp).mono_set Metric.ball_subset_closedBall
  have hsq_int : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (Metric.ball (0 : ℂ) r) :=
    ((hf_cont.norm.pow 2).integrableOn_compact hcomp).mono_set Metric.ball_subset_closedBall
  have hcross_int : IntegrableOn (fun w ↦ 2 * (starRingEnd ℂ (f 0) * f w).re) (Metric.ball (0 : ℂ) r) :=
    ((Complex.reCLM.integrable_comp (hf_int.const_mul (starRingEnd ℂ (f 0)))).const_mul 2)
  have hconst_int : IntegrableOn (fun _ : ℂ ↦ ‖f 0‖ ^ 2) (Metric.ball (0 : ℂ) r) :=
    integrableOn_const (measure_ball_lt_top.ne)
  have halg : ∀ w : ℂ, ‖f w - f 0‖ ^ 2 =
      ‖f w‖ ^ 2 - 2 * (starRingEnd ℂ (f 0) * f w).re + ‖f 0‖ ^ 2 := by
    intro w
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hnonneg : 0 ≤ ∫ w in Metric.ball (0 : ℂ) r, ‖f w - f 0‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ ↦ sq_nonneg _)
  have hexp : ∫ w in Metric.ball (0 : ℂ) r, ‖f w - f 0‖ ^ 2 =
      (∫ w in Metric.ball (0 : ℂ) r, ‖f w‖ ^ 2) -
      (∫ w in Metric.ball (0 : ℂ) r, 2 * (starRingEnd ℂ (f 0) * f w).re) +
      (∫ _ in Metric.ball (0 : ℂ) r, ‖f 0‖ ^ 2) := by
    have hsub_int : IntegrableOn (fun w ↦ ‖f w‖ ^ 2 - 2 * (starRingEnd ℂ (f 0) * f w).re)
        (Metric.ball (0 : ℂ) r) := hsq_int.sub hcross_int
    simp_rw [halg]
    rw [MeasureTheory.integral_add hsub_int hconst_int, MeasureTheory.integral_sub hsq_int hcross_int]
  have hcross_val :
      ∫ w in Metric.ball (0 : ℂ) r, 2 * (starRingEnd ℂ (f 0) * f w).re =
        2 * (Real.pi * r ^ 2 * ‖f 0‖ ^ 2) := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hre : ∫ w in Metric.ball (0 : ℂ) r, (starRingEnd ℂ (f 0) * f w).re =
        (∫ w in Metric.ball (0 : ℂ) r, starRingEnd ℂ (f 0) * f w).re :=
      Complex.reCLM.integral_comp_comm (hf_int.const_mul (starRingEnd ℂ (f 0)))
    rw [hre, MeasureTheory.integral_const_mul, disk_meanValue hr hf, Complex.real_smul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hconst_val :
      ∫ _ in Metric.ball (0 : ℂ) r, ‖f 0‖ ^ 2 = Real.pi * r ^ 2 * ‖f 0‖ ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    have hpi : (↑NNReal.pi : ℝ≥0∞).toReal = Real.pi := by simp
    rw [hpi]
    ring
  rw [hexp, hcross_val, hconst_val] at hnonneg
  linarith

/-- Limit of the disk mean value property as `r ↑ R` for an integrable holomorphic function on
`ball 0 R`. -/
lemma disk_fiber_meanValue_limit {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hint : IntegrableOn f (Metric.ball (0 : ℂ) R)) :
    ∫ w in Metric.ball (0 : ℂ) R, f w = (Real.pi * R ^ 2 : ℝ) • f 0 := by
  let r : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * R
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr this
      linarith
    exact mul_pos h1 hR
  have hr_lt : ∀ n, r n < R := fun n ↦ by
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    calc r n = (1 - 1 / ((n : ℝ) + 2)) * R := rfl
      _ < 1 * R := mul_lt_mul_of_pos_right h1 hR
      _ = R := one_mul R
  have hr_tend : Tendsto r atTop (𝓝 R) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa [r] using h1.mul_const R
  let g : ℕ → ℂ → ℂ := fun n ↦ (Metric.ball (0 : ℂ) (r n)).indicator f
  have hval : ∀ n, ∫ w in Metric.ball (0 : ℂ) R, g n w = (Real.pi * (r n) ^ 2 : ℝ) • f 0 := by
    intro n
    have hsub : Metric.ball (0 : ℂ) (r n) ⊆ Metric.ball (0 : ℂ) R :=
      Metric.ball_subset_ball (hr_lt n).le
    rw [MeasureTheory.setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr hsub]
    have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (r n)) := by
      refine ⟨hf.mono hsub, ?_⟩
      rw [closure_ball (0 : ℂ) (hr_pos n).ne']
      exact hf.continuousOn.mono (Metric.closedBall_subset_ball (hr_lt n))
    exact disk_meanValue (hr_pos n) hdiff
  have hlim1 : Tendsto (fun n ↦ ∫ w in Metric.ball (0 : ℂ) R, g n w) atTop
      (𝓝 ((Real.pi * R ^ 2 : ℝ) • f 0)) := by
    simp_rw [hval]
    have h1 : Tendsto (fun n ↦ Real.pi * (r n) ^ 2) atTop (𝓝 (Real.pi * R ^ 2)) :=
      (hr_tend.pow 2).const_mul Real.pi
    exact h1.smul tendsto_const_nhds
  have hlim2 : Tendsto (fun n ↦ ∫ w in Metric.ball (0 : ℂ) R, g n w) atTop
      (𝓝 (∫ w in Metric.ball (0 : ℂ) R, f w)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun w ↦ ‖f w‖) ?_ hint.norm ?_ ?_
    · intro n
      exact (hf.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet).indicator
        Metric.isOpen_ball.measurableSet
    · intro n
      refine Filter.Eventually.of_forall (fun w ↦ ?_)
      by_cases hw : w ∈ Metric.ball (0 : ℂ) (r n)
      · simp [g, hw]
      · simp [g, hw]
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
      have hw_lt : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
      have hev : ∀ᶠ n in atTop, ‖w‖ < r n := hr_tend.eventually (Ioi_mem_nhds hw_lt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have hw' : w ∈ Metric.ball (0 : ℂ) (r n) := by simpa [Metric.mem_ball] using hn
      simp [g, hw']
  exact tendsto_nhds_unique hlim2 hlim1

/-- Limit of the disk $L^2$ mean value inequality as `r ↑ R`. -/
lemma disk_fiber_L2_le {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (Metric.ball (0 : ℂ) R)) :
    Real.pi * R ^ 2 * ‖f 0‖ ^ 2 ≤ ∫ w in Metric.ball (0 : ℂ) R, ‖f w‖ ^ 2 := by
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      Real.pi * r ^ 2 * ‖f 0‖ ^ 2 ≤ ∫ w in Metric.ball (0 : ℂ) R, ‖f w‖ ^ 2 := by
    intro r ⟨hr0, hrR⟩
    have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) := by
      refine ⟨hf.mono (Metric.ball_subset_ball hrR.le), ?_⟩
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact hf.continuousOn.mono (Metric.closedBall_subset_ball hrR)
    have h1 := disk_L2_meanValue_le hr0 hdiff
    have h2 : ∫ w in Metric.ball (0 : ℂ) r, ‖f w‖ ^ 2 ≤ ∫ w in Metric.ball (0 : ℂ) R, ‖f w‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Metric.ball_subset_ball hrR.le))
    exact h1.trans h2
  have htend : Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2 * ‖f 0‖ ^ 2)
      (𝓝[<] R) (𝓝 (Real.pi * R ^ 2 * ‖f 0‖ ^ 2)) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.pi * r ^ 2 * ‖f 0‖ ^ 2) := by fun_prop
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR) hle)

/-- **Lemma 2.2 (Hartogs reduction)**: For any Hartogs weight `φ` on `𝔻` and `p, q ∈ 𝔻`,
the Bergman kernel of `Ω_φ = hartogsDomain φ` on the slice `{w = 0}` equals
`weightedKernel φ p q / (2 * π^2)`. -/
theorem bergmanKernel_hartogsDomain {φ : ℂ → ℝ} (hφ : IsHartogsWeight φ)
    {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    bergmanKernel (hartogsDomain φ) (p, 0) (q, 0) =
      weightedKernel φ p q / (2 * (Real.pi : ℂ) ^ 2) := by
  have hopen := isOpen_hartogsDomain hφ
  have hp0 : (p, (0 : ℂ)) ∈ hartogsDomain φ := mem_hartogsDomain_zero hφ hp
  have hq0 : (q, (0 : ℂ)) ∈ hartogsDomain φ := mem_hartogsDomain_zero hφ hq
  -- Candidate Riesz representer for point evaluation at (q, 0) in A²(Ω_φ)
  let kq : weightedSubspace φ := weightedKernelFun φ hφ q hq
  let K_cand : bergmanSubspace (hartogsDomain φ) :=
    ((2 * (Real.pi : ℂ) ^ 2)⁻¹) • hartogsLift hφ kq
  -- Prove K_cand reproduces every F ∈ A²(Ω_φ) at (q, 0)
  have hrepro : ∀ F : bergmanSubspace (hartogsDomain φ),
      inner ℂ K_cand F = inner ℂ (bergmanKernelFun (hartogsDomain φ) hopen (q, 0) hq0) F := by
    intro F
    rw [inner_bergmanKernelFun hopen hq0 F]
    let F_rep := bergmanRepFun F
    have hF_diff : DifferentiableOn ℂ F_rep (hartogsDomain φ) := bergmanRepFun_differentiableOn F
    have hF_mem : MemLp F_rep 2 (volume.restrict (hartogsDomain φ)) :=
      (Lp.memLp F.1).ae_eq (bergmanRepFun_ae_eq F)
    have hF_sq_int : IntegrableOn (fun x : ℂ × ℂ ↦ ‖F_rep x‖ ^ 2) (hartogsDomain φ) :=
      hF_mem.norm.integrable_sq
    -- Almost every fiber z ∈ unitDisk has F_rep(z, ·) ∈ L²(ball 0 (φ z))
    have hfiber_sq_ae : ∀ᵐ z ∂volume.restrict unitDisk,
        IntegrableOn (fun w ↦ ‖F_rep (z, w)‖ ^ 2) (Metric.ball (0 : ℂ) (φ z)) := by
      have hind_int : Integrable ((hartogsDomain φ).indicator (fun x : ℂ × ℂ ↦ ‖F_rep x‖ ^ 2))
          (volume.prod volume) := by
        rw [← MeasureTheory.Measure.volume_eq_prod]
        exact hF_sq_int.integrable_indicator hopen.measurableSet
      have hpr := hind_int.prod_right_ae
      have hres := ae_restrict_of_ae (s := unitDisk) hpr
      filter_upwards [hres, ae_restrict_mem measurableSet_unitDisk] with z hz hmem
      have heq : (fun w ↦ (hartogsDomain φ).indicator (fun x : ℂ × ℂ ↦ ‖F_rep x‖ ^ 2) (z, w)) =
          (Metric.ball (0 : ℂ) (φ z)).indicator (fun w ↦ ‖F_rep (z, w)‖ ^ 2) := by
        ext w
        by_cases hw : w ∈ Metric.ball (0 : ℂ) (φ z)
        · have hx : (z, w) ∈ hartogsDomain φ := ⟨hmem, by simpa [Metric.mem_ball] using hw⟩
          simp [hw, hx]
        · have hx : (z, w) ∉ hartogsDomain φ := fun h ↦ hw (by simpa [Metric.mem_ball] using h.2)
          simp [hw, hx]
      rw [heq] at hz
      exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hz
    -- Slice F0(z) := F_rep(z, 0) belongs to weightedSubspace φ
    let F0_fun : ℂ → ℂ := fun z ↦ F_rep (z, 0)
    have hF0_diff : DifferentiableOn ℂ F0_fun unitDisk :=
      hF_diff.comp (differentiableOn_id.prodMk (differentiableOn_const 0))
        (fun z hz ↦ mem_hartogsDomain_zero hφ hz)
    have hF0_mem : MemLp F0_fun 2 (weightedDiskMeasure φ) := by
      have hF0_meas_vol : AEStronglyMeasurable F0_fun (volume.restrict unitDisk) :=
        hF0_diff.continuousOn.aestronglyMeasurable measurableSet_unitDisk
      have hF0_meas : AEStronglyMeasurable F0_fun (weightedDiskMeasure φ) :=
        ⟨hF0_meas_vol.mk F0_fun, hF0_meas_vol.stronglyMeasurable_mk,
          (ae_weightedDiskMeasure_iff hφ).mpr hF0_meas_vol.ae_eq_mk⟩
      rw [MemLp, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hF0_meas,
        eLpNorm'_eq_lintegral_enorm]
      simp only [ENNReal.toReal_ofNat]
      have hbound : ∫⁻ z, ‖F0_fun z‖ₑ ^ (2 : ℝ) ∂(weightedDiskMeasure φ) < ⊤ := by
        have hF_meas : AEStronglyMeasurable F_rep (volume.restrict (hartogsDomain φ)) :=
          hF_diff.continuousOn.aestronglyMeasurable hopen.measurableSet
        have hlin_F : ∫⁻ x in hartogsDomain φ, ‖F_rep x‖ₑ ^ (2 : ℝ) < ⊤ := by
          have h1 : eLpNorm F_rep 2 (volume.restrict (hartogsDomain φ)) < ⊤ := hF_mem
          rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hF_meas,
            eLpNorm'_eq_lintegral_enorm] at h1
          simp only [ENNReal.toReal_ofNat] at h1
          by_contra htop
          push Not at htop
          have htop' : ∫⁻ x in hartogsDomain φ, ‖F_rep x‖ₑ ^ (2 : ℝ) = ⊤ := top_unique htop
          rw [htop', ENNReal.top_rpow_of_pos (by norm_num)] at h1
          exact lt_irrefl ⊤ h1
        have hF_enorm_ae : AEMeasurable (fun x : ℂ × ℂ ↦ ‖F_rep x‖ₑ ^ (2 : ℝ))
            (volume.restrict (hartogsDomain φ)) :=
          (hF_diff.continuousOn.aestronglyMeasurable hopen.measurableSet).enorm.pow_const (2 : ℝ)
        rw [lintegral_hartogsDomain hφ hF_enorm_ae] at hlin_F
        have hpoint : ∀ᵐ z ∂volume.restrict unitDisk,
            ENNReal.ofReal (2 * Real.pi ^ 2) * (weightDensity φ z * ‖F0_fun z‖ₑ ^ (2 : ℝ)) ≤
              ∫⁻ w in Metric.ball (0 : ℂ) (φ z), ‖F_rep (z, w)‖ₑ ^ (2 : ℝ) := by
          filter_upwards [hfiber_sq_ae, ae_restrict_mem measurableSet_unitDisk] with z hsq hz
          have hslice_diff : DifferentiableOn ℂ (fun w ↦ F_rep (z, w)) (Metric.ball (0 : ℂ) (φ z)) :=
            hF_diff.comp ((differentiableOn_const z).prodMk differentiableOn_id)
              (fun w hw ↦ ⟨hz, by simpa [Metric.mem_ball] using hw⟩)
          have hle := disk_fiber_L2_le (hφ.pos z hz) hslice_diff hsq
          have hLHS : ENNReal.ofReal (2 * Real.pi ^ 2) * (weightDensity φ z * ‖F0_fun z‖ₑ ^ (2 : ℝ)) =
              ENNReal.ofReal (Real.pi * (φ z) ^ 2 * ‖F0_fun z‖ ^ 2) := by
            simp only [weightDensity, Set.indicator_of_mem hz]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have halg : (2 * Real.pi ^ 2) * ((2 * Real.pi)⁻¹ * (φ z) ^ 2) = Real.pi * (φ z) ^ 2 := by
              have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
              field_simp [hpi_ne]
            rw [halg, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            norm_num
          have hRHS : ENNReal.ofReal (∫ w in Metric.ball (0 : ℂ) (φ z), ‖F_rep (z, w)‖ ^ 2) =
              ∫⁻ w in Metric.ball (0 : ℂ) (φ z), ‖F_rep (z, w)‖ₑ ^ (2 : ℝ) := by
            rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsq
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
            refine MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun w _ ↦ ?_)
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
            norm_num
          rw [hLHS, ← hRHS]
          exact ENNReal.ofReal_le_ofReal hle
        have hle_int :
            ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ z, ‖F0_fun z‖ₑ ^ (2 : ℝ) ∂(weightedDiskMeasure φ) ≤
              ∫⁻ z in unitDisk, ∫⁻ w in Metric.ball (0 : ℂ) (φ z), ‖F_rep (z, w)‖ₑ ^ (2 : ℝ) := by
          have h1 : ENNReal.ofReal (2 * Real.pi ^ 2) *
              ∫⁻ z, ‖F0_fun z‖ₑ ^ (2 : ℝ) ∂(weightedDiskMeasure φ) =
              ∫⁻ z in unitDisk, ENNReal.ofReal (2 * Real.pi ^ 2) *
                (weightDensity φ z * ‖F0_fun z‖ₑ ^ (2 : ℝ)) := by
            rw [weightedDiskMeasure,
              MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
                (measurable_weightDensity hφ).aemeasurable (hF0_meas_vol.enorm.pow_const (2 : ℝ)),
              ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rfl
          rw [h1]
          exact MeasureTheory.lintegral_mono_ae hpoint
        have hprod_lt : ENNReal.ofReal (2 * Real.pi ^ 2) *
            ∫⁻ z, ‖F0_fun z‖ₑ ^ (2 : ℝ) ∂(weightedDiskMeasure φ) < ⊤ :=
          hle_int.trans_lt hlin_F
        have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi ^ 2) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        by_contra htop
        push Not at htop
        have htop' : ∫⁻ z, ‖F0_fun z‖ₑ ^ (2 : ℝ) ∂(weightedDiskMeasure φ) = ⊤ := top_unique htop
        rw [htop', ENNReal.mul_top hc_pos.ne'] at hprod_lt
        exact lt_irrefl ⊤ hprod_lt
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hbound.ne
    let F0 : weightedSubspace φ := toWeightedSubspace F0_fun hF0_diff hF0_mem
    -- Compute inner ℂ (hartogsLift hφ kq) F = (2 * π^2) * inner ℂ kq F0
    have hinner_lift : inner ℂ (hartogsLift hφ kq) F = (2 * (Real.pi : ℂ) ^ 2) * inner ℂ kq F0 := by
      change inner ℂ (hartogsLift hφ kq).1 F.1 = (2 * (Real.pi : ℂ) ^ 2) * inner ℂ kq.1 F0.1
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have hLHS_ae :
          ∫ x in hartogsDomain φ, inner ℂ ((hartogsLift hφ kq).1 x) (F.1 x) =
            ∫ x in hartogsDomain φ, starRingEnd ℂ (weightedRepFun kq x.1) * F_rep x := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hopen.measurableSet,
          bergmanRepFun_ae_eq (hartogsLift hφ kq), bergmanRepFun_ae_eq F] with x hx h1 h2
        rw [h1, h2, bergmanRepFun_hartogsLift hφ kq hx, RCLike.inner_apply']
      have hLHS_int : IntegrableOn (fun x : ℂ × ℂ ↦ starRingEnd ℂ (weightedRepFun kq x.1) * F_rep x)
          (hartogsDomain φ) := by
        have h1 : Integrable (fun x : ℂ × ℂ ↦ inner ℂ ((hartogsLift hφ kq).1 x) (F.1 x))
            (volume.restrict (hartogsDomain φ)) := MeasureTheory.L2.integrable_inner _ _
        refine h1.congr ?_
        filter_upwards [ae_restrict_mem hopen.measurableSet,
          bergmanRepFun_ae_eq (hartogsLift hφ kq), bergmanRepFun_ae_eq F] with x hx hK hF'
        rw [hK, hF', bergmanRepFun_hartogsLift hφ kq hx, RCLike.inner_apply']
      rw [hLHS_ae, integral_hartogsDomain hφ hLHS_int]
      have hfiber_val : ∀ᵐ z ∂volume.restrict unitDisk,
          (∫ w in Metric.ball (0 : ℂ) (φ z), starRingEnd ℂ (weightedRepFun kq z) * F_rep (z, w)) =
            starRingEnd ℂ (weightedRepFun kq z) * ((Real.pi * (φ z) ^ 2 : ℝ) • F0_fun z) := by
        filter_upwards [hfiber_sq_ae, ae_restrict_mem measurableSet_unitDisk] with z hsq hz
        rw [MeasureTheory.integral_const_mul]
        congr 1
        have hslice_diff : DifferentiableOn ℂ (fun w ↦ F_rep (z, w)) (Metric.ball (0 : ℂ) (φ z)) :=
          hF_diff.comp ((differentiableOn_const z).prodMk differentiableOn_id)
            (fun w hw ↦ ⟨hz, by simpa [Metric.mem_ball] using hw⟩)
        have hslice_int : IntegrableOn (fun w ↦ F_rep (z, w)) (Metric.ball (0 : ℂ) (φ z)) := by
          have hdom : IntegrableOn (fun w ↦ (1 : ℝ) + ‖F_rep (z, w)‖ ^ 2)
              (Metric.ball (0 : ℂ) (φ z)) :=
            (integrableOn_const (measure_ball_lt_top.ne)).add hsq
          refine hdom.mono'
            (hslice_diff.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
            (Filter.Eventually.of_forall fun w ↦ ?_)
          nlinarith [sq_nonneg (‖F_rep (z, w)‖ - 1), norm_nonneg (F_rep (z, w))]
        exact disk_fiber_meanValue_limit (hφ.pos z hz) hslice_diff hslice_int
      rw [MeasureTheory.integral_congr_ae hfiber_val]
      -- Rewrite RHS via integral_weightedDiskMeasure
      have hRHS_ae :
          ∫ z, inner ℂ (kq.1 z) (F0.1 z) ∂(weightedDiskMeasure φ) =
            ∫ z, starRingEnd ℂ (weightedRepFun kq z) * F0_fun z ∂(weightedDiskMeasure φ) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ae_weightedDiskMeasure_iff hφ |>.mpr (ae_restrict_mem measurableSet_unitDisk),
          weightedRepFun_ae_eq kq, weightedRepFun_ae_eq F0] with z hz h1 h2
        rw [h1, h2, weightedRepFun_toWeightedSubspace hφ hF0_diff hF0_mem hz, RCLike.inner_apply']
      rw [hRHS_ae, integral_weightedDiskMeasure hφ, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_unitDisk (fun z _ ↦ ?_)
      simp only [Complex.real_smul]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast
      field_simp [hpi_ne]
    -- Conclude inner ℂ K_cand F = F_rep (q, 0)
    have hconj_real : starRingEnd ℂ ((2 * (Real.pi : ℂ) ^ 2)⁻¹) = (2 * (Real.pi : ℂ) ^ 2)⁻¹ := by
      simp [map_inv₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]
    have hpi_ne : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    change inner ℂ (((2 * (Real.pi : ℂ) ^ 2)⁻¹) • (hartogsLift hφ kq).1) F.1 = F_rep (q, 0)
    rw [inner_smul_left, hconj_real]
    change (2 * (Real.pi : ℂ) ^ 2)⁻¹ * inner ℂ (hartogsLift hφ kq) F = F_rep (q, 0)
    rw [hinner_lift, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul,
      inner_weightedKernelFun hφ hq F0, weightedRepFun_toWeightedSubspace hφ hF0_diff hF0_mem hq]
  have hK_eq : K_cand = bergmanKernelFun (hartogsDomain φ) hopen (q, 0) hq0 :=
    ext_inner_right ℂ hrepro
  rw [bergmanKernel_eq hopen hp0 hq0, ← hK_eq]
  change bergmanRepFun (((2 * (Real.pi : ℂ) ^ 2)⁻¹) • hartogsLift hφ kq) (p, 0) = _
  rw [bergmanRepFun_smul hopen _ _ hp0, bergmanRepFun_hartogsLift hφ kq hp0,
    ← weightedKernel_eq hφ hp hq, div_eq_inv_mul]

/-! ### Application to the convex domain family `D_{a,e}` -/

/-- The fiber radius function `f_{a,e}(z) = min (1 - ‖z‖) (1 - a * e - (1 - e) * |Im z|)`
representing `D_{a,e}` as a Hartogs domain over the unit disk `𝔻`. -/
noncomputable def fiberRadius (a e : ℝ) (z : ℂ) : ℝ :=
  min (1 - ‖z‖) (1 - a * e - (1 - e) * |z.im|)

lemma isHartogsWeight_fiberRadius {a e : ℝ} (ha1 : a < 1) (he0 : 0 < e) (he1 : e < 1) :
    IsHartogsWeight (fiberRadius a e) where
  continuousOn := by
    unfold fiberRadius
    exact (continuous_const.sub continuous_norm).min
      (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_im)))
      |>.continuousOn
  pos := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h1e : 0 < 1 - e := by linarith
    have h1 : 0 < 1 - ‖z‖ := by linarith
    have h2 : 0 < 1 - a * e - (1 - e) * |z.im| := by nlinarith
    exact lt_min h1 h2
  bounded := ⟨1, fun z _ ↦ (min_le_left _ _).trans (by linarith [norm_nonneg z])⟩

lemma bergmanDomain_eq_hartogsDomain (a e : ℝ) :
    bergmanDomain a e = hartogsDomain (fiberRadius a e) := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [unitDisk, Metric.mem_ball, dist_zero_right]
      linarith [norm_nonneg w]
    · exact lt_min (by linarith) (by linarith)
  · rintro ⟨hz, hw⟩
    have h1 : ‖w‖ < 1 - ‖z‖ := lt_of_lt_of_le hw (min_le_left _ _)
    have h2 : ‖w‖ < 1 - a * e - (1 - e) * |z.im| := lt_of_lt_of_le hw (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

/-- Hartogs reduction applied to `D_{a,e}`:
`K_{D_{a,e}}((p, 0), (q, 0)) = k_{f_{a,e}}(p, q) / (2 * π^2)`. -/
theorem bergmanKernel_bergmanDomain_eq_weightedKernel {a e : ℝ}
    (ha1 : a < 1) (he0 : 0 < e) (he1 : e < 1) {p q : ℂ} (hp : p ∈ unitDisk) (hq : q ∈ unitDisk) :
    bergmanKernel (bergmanDomain a e) (p, 0) (q, 0) =
      weightedKernel (fiberRadius a e) p q / (2 * (Real.pi : ℂ) ^ 2) := by
  rw [bergmanDomain_eq_hartogsDomain a e]
  exact bergmanKernel_hartogsDomain (isHartogsWeight_fiberRadius ha1 he0 he1) hp hq

end TruthMines.LuQiKengBergmanZeros
