/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.RapidConvolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => normOneGL n K
local notation "Q" => normOneAutomorphicQuotient n K
local notation "H" => MonoidHom.range (rationalNormOneGL n K)
local notation "π" => inverseCoset H
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
local notation "ν" => normOneAutomorphicMeasure n μ

private theorem compact_projection_le {A : Set G} (hA : IsCompact A) :
    ∃ M : ℕ,(μ.restrict A).map π ≤ (M:ℝ≥0∞) • ν := by
  obtain ⟨M,hM⟩ := compact_lintegral_multiplicity μ hA
  refine ⟨M,Measure.le_iff.mpr fun s hs=>?_⟩
  have h := hM (s.indicator (fun _=>1)) (measurable_const.indicator hs)
  rw [←lintegral_map (measurable_const.indicator hs) (measurable_inverseCoset H)] at h
  change (∫⁻ q,s.indicator 1 q ∂(μ.restrict A).map π) ≤ (M:ℝ≥0∞)*∫⁻ q,s.indicator 1 q ∂ν at h
  rw [lintegral_indicator_one hs,lintegral_indicator_one hs] at h
  simpa [Measure.smul_apply] using h

private theorem compact_projection_qmp {A : Set G} (hA : IsCompact A) :
    QuasiMeasurePreserving π (μ.restrict A) ν := by
  obtain ⟨_,h⟩ := compact_projection_le μ hA
  exact ⟨measurable_inverseCoset H,Measure.absolutelyContinuous_of_le_smul h⟩

private theorem integrableOn_lift {A : Set G} (hA : IsCompact A) (x : normOneL2 n μ) :
    IntegrableOn (x ∘ π) A μ := by
  obtain ⟨M,hM⟩ := compact_projection_le μ hA
  have hx : Integrable x ν := (Lp.memLp x).integrable (by norm_num)
  have hx' : Integrable x ((μ.restrict A).map π) :=
    (hx.smul_measure (c:=M) (by simp)).mono_measure hM
  exact (integrable_map_measure (Lp.stronglyMeasurable x).aestronglyMeasurable
    (measurable_inverseCoset H).aemeasurable).mp hx'

/-- The ordinary convolution integral using the actual Petersson class. In
inverse-coset notation right translation is precomposition by inverse left
translation, so this formula is independent of the chosen coset lift. -/
def quotientConvolution (T : RestrictedGLTest n K) (x : normOneL2 n μ) (q : Q) : ℂ :=
  ∫ h : G,T.eval h.val*x (h⁻¹ • q) ∂μ

private def kernelIntegrand (T : RestrictedGLTest n K) (x : normOneL2 n μ) (g h : G) : ℂ :=
  T.eval (g.val⁻¹*h.val)*x (π h)

private theorem quotientConvolution_kernel (T : RestrictedGLTest n K)
    (x : normOneL2 n μ) (g : G) :
    quotientConvolution μ T x (π g)=∫ h,kernelIntegrand μ T x g h ∂μ := by
  have h := integral_mul_left_eq_self (μ:=μ) (kernelIntegrand μ T x g) g
  simpa only [kernelIntegrand,quotientConvolution,Subgroup.coe_mul,inv_mul_cancel_left,
    inverseCoset_mul] using h

/-- A left-invariant convolution test gives a right-fixed representative
on the actual norm-one automorphic quotient. -/
theorem quotientConvolution_right_fixed_of_test
    (T : RestrictedGLTest n K) (x : normOneL2 n μ) (k g : G)
    (hk : ∀ h : AdelicGL n K,T.eval (k⁻¹.val*h)=T.eval h) :
    quotientConvolution μ T x (π (g*k))=quotientConvolution μ T x (π g) := by
  rw [quotientConvolution_kernel,quotientConvolution_kernel]
  apply integral_congr_ae
  filter_upwards [] with h
  unfold kernelIntegrand
  rw [Subgroup.coe_mul,_root_.mul_inv_rev,mul_assoc]
  change T.eval (k⁻¹.val*(g.val⁻¹*h.val))*x (π h)=_
  rw [hk]

private theorem kernel_zero_outside (T : RestrictedGLTest n K) (x : normOneL2 n μ)
    {A : Set G} {g : G} (hg : g∈A) {h : G} (hh : h∉A*T.normOneSupport) :
    kernelIntegrand μ T x g h=0 := by
  have h' : g⁻¹*h∉T.normOneSupport := fun ht=>hh ⟨g,hg,g⁻¹*h,ht,by simp⟩
  change T.eval (g⁻¹*h).val*x (π h)=0
  rw [T.normOneSupport_eq_zero h',zero_mul]

private theorem kernel_restrict (T : RestrictedGLTest n K) (x : normOneL2 n μ)
    {A : Set G} (hA : IsCompact A) {g : G} (hg : g∈A) :
    quotientConvolution μ T x (π g)=
        ∫ h in A*T.normOneSupport,kernelIntegrand μ T x g h ∂μ := by
  rw [quotientConvolution_kernel,←integral_indicator (hA.mul T.isCompact_normOneSupport).measurableSet]
  apply integral_congr_ae
  filter_upwards [] with h
  by_cases hh : h∈A*T.normOneSupport
  · rw [indicator_of_mem hh]
  · rw [indicator_of_notMem hh,kernel_zero_outside μ T x hg hh]

private theorem test_bound (T : RestrictedGLTest n K) :
    ∃ B≥0,∀ g : G,‖T.eval g.val‖≤B := by
  obtain ⟨B,hB⟩ := T.isCompact_normOneSupport.exists_bound_of_continuousOn
    (T.continuous.comp continuous_subtype_val).continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun g=>?_⟩
  by_cases h : g∈T.normOneSupport
  · exact (hB g h).trans (le_max_right _ _)
  · rw [T.normOneSupport_eq_zero h,norm_zero];exact le_max_left _ _

set_option maxHeartbeats 1000000 in
private theorem kernel_bound_on_compact (T : RestrictedGLTest n K) {A : Set G}
    (hA : IsCompact A) :
    ∃ B≥0,∀ x : normOneL2 n μ,∀ g∈A,
      ‖quotientConvolution μ T x (π g)‖≤B*‖x‖ := by
  let C := A*T.normOneSupport
  have hC : IsCompact C := hA.mul T.isCompact_normOneSupport
  obtain ⟨M,hM⟩ := compact_lintegral_multiplicity μ hC
  obtain ⟨B,hB,hTB⟩ := test_bound T
  let L := (ν univ) ^ (1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal)
  have hL : L≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨B*(M:ℝ)*L.toReal,by positivity,?_⟩
  intro x g hg
  have hb : ∫⁻ q,‖x q‖ₑ ∂ν ≤ ‖x‖ₑ*L := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p:=1) (q:=2) (by norm_num) (Lp.aestronglyMeasurable x)
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable x),←Lp.enorm_def] at h
    exact h
  have h := calc
    ‖quotientConvolution μ T x (π g)‖ₑ
      = ‖∫ h in C,kernelIntegrand μ T x g h ∂μ‖ₑ := by rw [kernel_restrict μ T x hA hg]
    _ ≤ ∫⁻ h in C,‖kernelIntegrand μ T x g h‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ h in C,ENNReal.ofReal B*‖x (π h)‖ₑ ∂μ := by
      apply lintegral_mono
      intro h
      change ‖T.eval (g.val⁻¹*h.val)*x (π h)‖ₑ≤ENNReal.ofReal B*‖x (π h)‖ₑ
      rw [enorm_mul]
      gcongr
      simpa only [←ofReal_norm,Subgroup.coe_mul,Subgroup.coe_inv] using ENNReal.ofReal_le_ofReal (hTB (g⁻¹*h))
    _ = ENNReal.ofReal B*∫⁻ h in C,‖x (π h)‖ₑ ∂μ :=
      lintegral_const_mul _ ((Lp.stronglyMeasurable x).enorm.comp (measurable_inverseCoset H))
    _ ≤ ENNReal.ofReal B*((M:ℝ≥0∞)*(‖x‖ₑ*L)) :=
      by gcongr; exact (hM _ (Lp.stronglyMeasurable x).enorm).trans (by gcongr)
  have ht : ENNReal.ofReal B*((M:ℝ≥0∞)*(‖x‖ₑ*L))≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top enorm_ne_top hL))
  have hh := ENNReal.toReal_mono ht h
  simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hB,ENNReal.toReal_natCast,mul_assoc,mul_left_comm,mul_comm]
    using hh

private theorem integrable_kernel (T : RestrictedGLTest n K) (x : normOneL2 n μ)
    {C : Set G} (hC : IsCompact C) (g : G) :
    Integrable (kernelIntegrand μ T x g) (μ.restrict C) := by
  obtain ⟨B,hB,hTB⟩ := test_bound T
  have hI := integrableOn_lift μ hC x
  have hMeas : StronglyMeasurable (kernelIntegrand μ T x g) :=
    (T.continuous.comp (continuous_const.mul continuous_subtype_val)).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable x).comp_measurable (measurable_inverseCoset H))
  apply Integrable.mono' (hI.norm.const_mul B) hMeas.aestronglyMeasurable
  filter_upwards [] with h
  rw [kernelIntegrand,norm_mul]
  exact mul_le_mul_of_nonneg_right (hTB (g⁻¹*h)) (norm_nonneg _)

theorem continuous_quotientConvolution (T : RestrictedGLTest n K) (x : normOneL2 n μ) :
    Continuous (quotientConvolution μ T x) := by
  apply (isOpenMap_inverseCoset H).isQuotientMap (continuous_inverseCoset H)
    (inverseCoset_surj H) |>.continuous_iff.mpr
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨A,hA,hAg⟩ := exists_compact_mem_nhds g
  let C := A*T.normOneSupport
  have hC : IsCompact C := hA.mul T.isCompact_normOneSupport
  obtain ⟨B,hB,hTB⟩ := test_bound T
  have hI := integrableOn_lift μ hC x
  apply ContinuousAt.congr (f:=fun z=>∫ h in C,kernelIntegrand μ T x z h ∂μ)
  · apply continuousAt_of_dominated (bound:=fun h=>B*‖x (π h)‖)
    · exact Eventually.of_forall fun z=>(integrable_kernel μ T x hC z).aestronglyMeasurable
    · apply Eventually.of_forall
      intro z
      filter_upwards [] with h
      rw [kernelIntegrand,norm_mul]
      exact mul_le_mul_of_nonneg_right (hTB (z⁻¹*h)) (norm_nonneg _)
    · exact hI.norm.const_mul _
    · exact Eventually.of_forall fun h=>((T.continuous.comp
        ((continuous_subtype_val.inv).mul continuous_const)).mul continuous_const).continuousAt
  · filter_upwards [hAg] with z hz
    exact (kernel_restrict μ T x hA hz).symm

/-- The actual scalar convolution representative is additive in the Petersson class. -/
theorem quotientConvolution_add (T : RestrictedGLTest n K)
    (x y : normOneL2 n μ) (q : Q) :
    quotientConvolution μ T (x+y) q=quotientConvolution μ T x q+quotientConvolution μ T y q := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  let A : Set G := {g}
  let C := A*T.normOneSupport
  have hA : IsCompact A := isCompact_singleton
  have hC : IsCompact C := hA.mul T.isCompact_normOneSupport
  have hg : g∈A := mem_singleton _
  rw [kernel_restrict μ T (x+y) hA hg,kernel_restrict μ T x hA hg,kernel_restrict μ T y hA hg,
    ←integral_add (integrable_kernel μ T x hC g) (integrable_kernel μ T y hC g)]
  apply integral_congr_ae
  filter_upwards [(compact_projection_qmp μ hC).ae_eq_comp (Lp.coeFn_add x y)] with h hh
  change (x+y) (π h)=x (π h)+y (π h) at hh
  simp only [kernelIntegrand,hh,mul_add,Pi.add_apply]

/-- The actual scalar convolution representative is complex-linear in the Petersson class. -/
theorem quotientConvolution_smul (T : RestrictedGLTest n K)
    (a : ℂ) (x : normOneL2 n μ) (q : Q) :
    quotientConvolution μ T (a • x) q=a • quotientConvolution μ T x q := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  let A : Set G := {g}
  let C := A*T.normOneSupport
  have hA : IsCompact A := isCompact_singleton
  have hC : IsCompact C := hA.mul T.isCompact_normOneSupport
  have hg : g∈A := mem_singleton _
  rw [kernel_restrict μ T (a • x) hA hg,kernel_restrict μ T x hA hg,←integral_smul]
  apply integral_congr_ae
  filter_upwards [(compact_projection_qmp μ hC).ae_eq_comp (Lp.coeFn_smul a x)] with h hh
  change (a • x) (π h)=a • x (π h) at hh
  simp only [kernelIntegrand,hh,smul_eq_mul,Pi.smul_apply]
  ring

theorem continuous_quotientConvolution_input (T : RestrictedGLTest n K) (q : Q) :
    Continuous fun x : normOneL2 n μ=>quotientConvolution μ T x q := by
  let L : normOneL2 n μ →ₗ[ℂ] ℂ :=
    { toFun := fun x=>quotientConvolution μ T x q
      map_add' := fun x y=>quotientConvolution_add μ T x y q
      map_smul' := fun a x=>quotientConvolution_smul μ T a x q }
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  obtain ⟨B,_,hB⟩ := kernel_bound_on_compact μ T (isCompact_singleton (x:=g))
  exact (L.mkContinuous B (fun x=>hB x g (mem_singleton _))).continuous

theorem quotientConvolution_cuspToL2 (T : RestrictedGLTest n K)
    (φ : squareIntegrableCusp μ) (g : G) :
    quotientConvolution μ T (cuspToL2 μ φ) (π g)=cuspConvolution μ T φ.val.val g.val := by
  let A : Set G := {g}
  let C := A*T.normOneSupport
  have hA : IsCompact A := isCompact_singleton
  have hC : IsCompact C := hA.mul T.isCompact_normOneSupport
  have hg : g∈A := mem_singleton _
  rw [kernel_restrict μ T (cuspToL2 μ φ) hA hg,cuspConvolution_kernel]
  rw [←integral_indicator hC.measurableSet]
  apply integral_congr_ae
  have hh := (compact_projection_qmp μ hC).ae_eq_comp (cuspToL2_ae μ φ)
  have hh' := (ae_restrict_iff' hC.measurableSet).mp hh
  filter_upwards [hh'] with h hh
  by_cases hc : h∈C
  · rw [indicator_of_mem hc,kernelIntegrand]
    have hh₀ := hh hc
    change cuspToL2 μ φ (π h)=descentCusp φ.val (π h) at hh₀
    rw [hh₀,descentCusp_inverseCoset]
  · rw [indicator_of_notMem hc]
    have ht : g⁻¹*h∉T.normOneSupport := fun ht=>hc ⟨g,hg,g⁻¹*h,ht,by simp⟩
    change 0=T.eval (g⁻¹*h).val*φ.val.val h.val
    rw [T.normOneSupport_eq_zero ht,zero_mul]

set_option maxHeartbeats 1000000 in
private theorem quotient_L1_le_L2 :
    ∃ L≥0,∀ φ : squareIntegrableCusp μ,
      (∫ q,‖descentCusp φ.val q‖ ∂ν) ≤ L*‖cuspToL2 μ φ‖ := by
  let C := (ν univ) ^ (1/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal)
  have hC : C≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro φ
  let x := cuspToL2 μ φ
  have hx := (Lp.memLp x).integrable (by norm_num)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p:=1) (q:=2) (by norm_num) (Lp.aestronglyMeasurable x)
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable x),←Lp.enorm_def,
    ←ofReal_integral_norm_eq_lintegral_enorm hx] at h
  have he : (∫ q,‖x q‖ ∂ν)=(∫ q,‖descentCusp φ.val q‖ ∂ν) :=
    integral_congr_ae (by filter_upwards [cuspToL2_ae μ φ] with q hq; rw [show x q=_ from hq])
  rw [he] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hC) h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),
    ENNReal.toReal_mul,toReal_enorm,mul_comm] using ht

private theorem quotientConvolution_weighted_of_dense
    (T : RestrictedGLTest n K) (g : G) (a B : ℝ)
    (hbound : ∀ φ : squareIntegrableCusp μ,
      ‖cuspConvolution μ T φ.val.val g.val‖*a≤B*‖cuspToL2 μ φ‖)
    (x : normOneL2 n μ) (hx : x∈cuspidalHilbertSubmodule μ) :
    ‖quotientConvolution μ T x (π g)‖*a≤B*‖x‖ := by
  change x∈closure (LinearMap.range (cuspToL2 μ) : Set _) at hx
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hx
  choose φ hφ using hu
  have hv := ((continuous_quotientConvolution_input μ T (π g)).tendsto x).comp hu'
  apply le_of_tendsto_of_tendsto (hv.norm.mul tendsto_const_nhds)
    (tendsto_const_nhds.mul hu'.norm)
  apply Eventually.of_forall
  intro i
  change ‖quotientConvolution μ T (u i) (π g)‖*a≤B*‖u i‖
  rw [←hφ i,quotientConvolution_cuspToL2]
  exact hbound (φ i)

/-- The native Siegel chamber estimate holds uniformly on the entire
closed cusp Hilbert space, before any conversion to quotient height. -/
theorem quotientConvolution_rapid_on_siegel {r : ℕ} (hr : 0<r)
    (μ : Measure (normOneGL (r+1) K)) [μ.IsHaarMeasure]
    (T : RestrictedGLTest (r+1) K)
    {U : Set ((Pattern.full (r+1)).grp (Adele K))}
    {V : Set (Fin (r+1)→Idele K)} (hU : IsCompact U) (hV : IsCompact V)
    (c : ℝ) (m : ℕ) :
    ∃ B≥0,∀ x : normOneL2 (r+1) μ,x∈cuspidalHilbertSubmodule μ →
      ∀ g : normOneGL (r+1) K,∀ u∈U,∀ q : normOneTorus (r+1) K,q.val∈V →
      ∀ s : Fin (r+1)→ℝ, (∑ i,s i=0) →
      (∀ i j : Fin (r+1),i.val+1=j.val→c≤s i-s j) →
      ∀ k∈adelicCompactGL (r+1) K,g.val=u.val*ideleDiag q.val*siegelDiagonal s*k →
      ‖quotientConvolution μ T x (inverseCoset (rationalNormOneGL (r+1) K).range g)‖*
        chamberBeta s^m ≤ B*‖x‖ := by
  obtain ⟨E,hE,hrapid⟩ := cuspConvolution_rapid_on_siegel hr μ T hU hV c m
  obtain ⟨L,hL,hL1⟩ := quotient_L1_le_L2 μ
  refine ⟨E*L,mul_nonneg hE hL,?_⟩
  intro x hx g u hu q hq s hs hch k hk hg
  apply quotientConvolution_weighted_of_dense μ T g _ _ _ x hx
  intro φ
  have hI : Integrable (descentCusp φ.val) _ := MemLp.integrable (by norm_num) φ.property
  have h := hrapid φ g u hu q hq s hs hch k hk hg
  rw [←ofReal_integral_norm_eq_lintegral_enorm hI] at h
  let A := ∫ z,‖descentCusp φ.val z‖ ∂normOneAutomorphicMeasure (r+1) μ
  have hA : 0≤A := integral_nonneg fun _=>norm_nonneg _
  have hβ := pow_pos (chamberBeta_pos s) m
  have hfin : ENNReal.ofReal E*ENNReal.ofReal A*ENNReal.ofReal ((chamberBeta s^m)⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have h' := ENNReal.toReal_mono hfin h
  have hnorm : ‖cuspConvolution μ T φ.val.val g.val‖≤E*A*(chamberBeta s^m)⁻¹ := by
    simpa only [ENNReal.toReal_mul,toReal_enorm,ENNReal.toReal_ofReal hE,ENNReal.toReal_ofReal hA,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hβ.le)] using h'
  calc
    _ ≤ E*A*(chamberBeta s^m)⁻¹*chamberBeta s^m :=
      mul_le_mul_of_nonneg_right hnorm hβ.le
    _ = E*A := by rw [mul_assoc,inv_mul_cancel₀ hβ.ne',mul_one]
    _ ≤ E*L*‖cuspToL2 μ φ‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL1 φ) hE

/-- The intrinsic quotient height estimate on the entire closed cusp space. -/
theorem quotientConvolution_rapid_higher {r : ℕ} (hr : 0<r)
    (μ : Measure (normOneGL (r+1) K)) [μ.IsHaarMeasure]
    (T : RestrictedGLTest (r+1) K) (m : ℕ) :
    ∃ B≥0,∀ x : normOneL2 (r+1) μ,x∈cuspidalHilbertSubmodule μ →
      ∀ g : normOneGL (r+1) K,‖quotientConvolution μ T x
        (inverseCoset (rationalNormOneGL (r+1) K).range g)‖*quotientGLHeight g.val^m ≤ B*‖x‖ := by
  obtain ⟨C,hC,hbound⟩ := cuspConvolution_rapid_bound hr μ T m
  obtain ⟨L,hL,hL1⟩ := quotient_L1_le_L2 μ
  refine ⟨C*L,mul_nonneg hC hL,?_⟩
  intro x hx g
  apply quotientConvolution_weighted_of_dense μ T g _ _ _ x hx
  intro φ
  exact (hbound φ g).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL1 φ) hC)

/-- Goldfeld--Jacquet, Theorem 8.3 on the norm-one quotient: the
continuous representative has a uniform weighted bound by the original
Petersson L2 norm, also in rank one. -/
theorem quotientConvolution_rapid (hn : 0<n)
    (T : RestrictedGLTest n K) (m : ℕ) :
    ∃ B≥0,∀ x : normOneL2 n μ,x∈cuspidalHilbertSubmodule μ →
      ∀ g : G,‖quotientConvolution μ T x (π g)‖*quotientGLHeight g.val^m≤B*‖x‖ := by
  cases n with
  | zero => omega
  | succ r =>
    by_cases hr : r=0
    · subst r
      let : CompactSpace (normOneAutomorphicQuotient 1 K) :=
        compactSpace_normOneAutomorphicQuotient_one K
      let Γ := (rationalNormOneGL 1 K).range
      obtain ⟨C,hC,hcov⟩ := exists_compact_lift Γ
        (isCompact_univ : IsCompact (univ : Set (normOneAutomorphicQuotient 1 K)))
      obtain ⟨A,hA,hbound⟩ := kernel_bound_on_compact μ T hC
      obtain ⟨B,hB,hheight⟩ := quotientGLHeight_bounded_on_compact
        (isCompact_univ : IsCompact (univ : Set (normOneAutomorphicQuotient 1 K)))
      refine ⟨A*B^m,mul_nonneg hA (pow_nonneg hB _),fun x _ g=>?_⟩
      obtain ⟨g',hg',heq⟩ := hcov (mem_univ (inverseCoset Γ g))
      change ‖quotientConvolution μ T x (inverseCoset Γ g)‖*quotientGLHeight g.val^m≤_
      rw [←heq]
      calc
        _ ≤ (A*‖x‖)*B^m := mul_le_mul (hbound x g' hg')
          (pow_le_pow_left₀ (quotientGLHeight_pos _).le (hheight g (mem_univ _)) _)
          (pow_nonneg (quotientGLHeight_pos _).le _) (mul_nonneg hA (norm_nonneg _))
        _ = _ := by ring
    · exact quotientConvolution_rapid_higher (Nat.pos_of_ne_zero hr) μ T m

private theorem integrable_quotientConvolution (T : RestrictedGLTest n K)
    (x : normOneL2 n μ) (q : Q) :
    Integrable (fun h : G=>T.eval h.val*x (h⁻¹ • q)) μ := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  let A : Set G := {g}
  let C := A*T.normOneSupport
  have hC : IsCompact C := isCompact_singleton.mul T.isCompact_normOneSupport
  have hI := (integrable_indicator_iff hC.measurableSet).mpr (integrable_kernel μ T x hC g)
  have hK : Integrable (kernelIntegrand μ T x g) μ := by
    apply hI.congr
    filter_upwards [] with h
    by_cases hh : h∈C
    · rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh,kernel_zero_outside μ T x (mem_singleton g) hh]
  have h := (measurePreserving_mul_left μ g).integrable_comp_of_integrable hK
  simpa only [Function.comp_def,kernelIntegrand,Subgroup.coe_mul,inv_mul_cancel_left,inverseCoset_mul] using h

theorem quotientConvolution_finiteSum_eq_sum {ι : Type*}
    (S : Finset ι) (a : ι→ℂ) (T : ι→RestrictedGLTest n K)
    (x : normOneL2 n μ) (q : Q) :
    (∫ h : G,(∑ i∈S,a i*(T i).eval h.val)*x (h⁻¹ • q) ∂μ)=
      ∑ i∈S,a i*quotientConvolution μ (T i) x q := by
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum S (fun i _=>(integrable_quotientConvolution μ (T i) x q).const_mul _)]
  simp_rw [integral_const_mul,quotientConvolution]

/-- The same rapid decrease theorem for the compact smooth test space
presented as finite linear combinations of restricted tensor tests. The
left side is the integral against the actual sum of test functions. -/
theorem quotientConvolution_finiteSum_rapid {ι : Type*} (hn : 0<n)
    (S : Finset ι) (a : ι→ℂ) (T : ι→RestrictedGLTest n K) (m : ℕ) :
    ∃ B≥0,∀ x : normOneL2 n μ,x∈cuspidalHilbertSubmodule μ →
      let F := fun q : Q=>∫ h : G,(∑ i∈S,a i*(T i).eval h.val)*x (h⁻¹ • q) ∂μ
      Continuous F ∧ ∀ g : G,‖F (π g)‖*quotientGLHeight g.val^m≤B*‖x‖ := by
  choose B hB₀ hB using fun i=>quotientConvolution_rapid μ hn (T i) m
  refine ⟨∑ i∈S,‖a i‖*B i,Finset.sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) (hB₀ i),?_⟩
  intro x hx
  dsimp only
  simp_rw [quotientConvolution_finiteSum_eq_sum μ S a T x]
  refine ⟨continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_quotientConvolution μ (T i) x)),fun g=>?_⟩
  have hH := pow_nonneg (quotientGLHeight_pos g.val).le m
  calc
    _ ≤ (∑ i∈S,‖a i*quotientConvolution μ (T i) x (π g)‖)*quotientGLHeight g.val^m :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hH
    _ ≤ _ := by
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB i x hx g) (norm_nonneg _)

/-- Feed the smoothed vector into the existing global Rankin--Selberg
integrals with all height moments, not an extra moment hypothesis. -/
def GlobalRapidInput.ofClosedCuspConvolution (hn : 0<n) (T : RestrictedGLTest n K)
    (x : normOneL2 n μ) (hx : x∈cuspidalHilbertSubmodule μ) : GlobalRapidInput μ := by
  let F := quotientConvolution μ T x
  let φ : AdelicGL n K→ℂ := fun g=>F (π (normOneProjection hn g))
  have hc := continuous_quotientConvolution μ T x
  have hdecay (m : ℕ) : ∃ B : ℝ,∀ g : G,‖quotientConvolution μ T x (π g)‖*quotientGLHeight g.val^m≤B := by
    obtain ⟨B,_,hB⟩ := quotientConvolution_rapid μ hn T m
    exact ⟨B*‖x‖,hB x hx⟩
  have he (g : G) : φ g.val=F (π g) := by dsimp only [φ];rw [normOneProjection_normOne]
  have hcont : Continuous (fun g : G=>φ g.val) := (hc.comp (continuous_inverseCoset H)).congr (fun g=>(he g).symm)
  refine ⟨φ,hcont,?_,?_⟩
  · intro γ g
    let u := rationalNormOneGL n K γ
    have hu : normOneProjection hn (rationalGL n K γ)=u := normOneProjection_normOne hn u
    dsimp only [φ]
    rw [map_mul,hu,inverseCoset_subgroup_mul H ⟨u,γ,rfl⟩]
  · obtain ⟨B,hB⟩ := hdecay 0
    have hL : Integrable F ν := by
      apply Integrable.mono' (integrable_const B) hc.aestronglyMeasurable
      filter_upwards [] with q
      obtain ⟨g,rfl⟩ := inverseCoset_surj H q
      simpa only [pow_zero,mul_one] using hB g
    change Integrable F ((μ.restrict (exactDomain H)).map π) at hL
    have hI := (integrable_map_measure hc.aestronglyMeasurable
      (measurable_inverseCoset H).aemeasurable).mp hL
    apply hasQuotientHeightMoments_of_pointwise_decay μ φ hcont
    · simpa only [IntegrableOn,Function.comp_def,he] using hI
    · simpa only [he] using hdecay

set_option maxHeartbeats 1000000 in
/-- The full real-split-center-invariant lift of the convolution of a vector
in the closed cusp space is genuinely cuspidal. Compact parabolic quotient
integration commutes with the limit from the dense space of cusp forms. -/
theorem closedCuspConvolution_cuspidal (hn : 0<n)
    (T : RestrictedGLTest n K) (x : normOneL2 n μ) (hx : x∈cuspidalHilbertSubmodule μ) :
    IsCuspidalAutomorphicFunction
      (fun g=>quotientConvolution μ T x (π (normOneProjection hn g))) := by
  let F := quotientConvolution μ T x
  let φ : AdelicGL n K→ℂ := fun g=>F (π (normOneProjection hn g))
  have hc : Continuous φ := (continuous_quotientConvolution μ T x).comp
    ((continuous_inverseCoset H).comp (continuous_normOneProjection hn))
  have hleft : IsLeftRationalGLInvariant φ := by
    intro γ g
    let u := rationalNormOneGL n K γ
    have hu : normOneProjection hn (rationalGL n K γ)=u := normOneProjection_normOne hn u
    dsimp only [φ]
    rw [map_mul,hu,inverseCoset_subgroup_mul H ⟨u,γ,rfl⟩]
  apply (isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero hc hleft).mpr
  intro p hp1 hpn g
  let pat := maximalParabolicPattern n p
  let U := pat.grp (Adele K)
  let D := fundamentalDomain pat K
  let νU := (adelicHaar pat K).restrict D
  obtain ⟨C,hC,hsub⟩ := fundamentalDomain_subset_compact (K:=K) pat
  letI : IsFiniteMeasure νU := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt hC.measure_lt_top⟩
  let y (u : U) : G := normOneProjection hn (u.val*g)
  have hy : Continuous y := (continuous_normOneProjection hn).comp
    (continuous_subtype_val.mul continuous_const)
  have huv (u : U) : (y u).val=u.val*(normOneProjection hn g).val := by
    have hdu : determinantModulus n K u.val=1 := by
      change unitModule K (Gn.det u.val)=1
      rw [show Gn.det u.val=1 from Units.ext u.property.det,map_one]
    let v : G := ⟨u.val,hdu⟩
    change (normOneProjection hn (v.val*g)).val=_
    rw [map_mul,normOneProjection_normOne]
    rfl
  let A := y '' C
  obtain ⟨B,hB,hbound⟩ := kernel_bound_on_compact μ T (hC.image hy)
  change x∈closure (LinearMap.range (cuspToL2 μ) : Set _) at hx
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_seq_limit.mp hx
  choose f hf using hw
  obtain ⟨L,hL⟩ := (Metric.isBounded_range_of_tendsto w hw').exists_norm_le
  let J (i : ℕ) (u : U) := quotientConvolution μ T (w i) (π (y u))
  have hzero (i : ℕ) : (∫ u,J i u ∂νU)=0 := by
    have he (u : U) : J i u=cuspConvolution μ T (f i).val.val
        (u.val*(normOneProjection hn g).val) := by
      change quotientConvolution μ T (w i) (π (y u))=_
      rw [←hf i,quotientConvolution_cuspToL2,huv]
    simp_rw [he]
    exact (cuspConvolution_cuspidal μ T (f i).val.property).maximalConstantTerm_eq_zero
      hp1 hpn _
  have hlim : Tendsto (fun i=>∫ u,J i u ∂νU) atTop (𝓝 (∫ u,φ (u.val*g) ∂νU)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*L)
    · intro i
      exact ((continuous_quotientConvolution μ T (w i)).comp
        ((continuous_inverseCoset H).comp hy)).aestronglyMeasurable
    · exact integrable_const _
    · intro i
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalDomain pat K)] with u hu
      exact (hbound (w i) (y u) ⟨u,hsub hu,rfl⟩).trans
        (mul_le_mul_of_nonneg_left (hL (w i) ⟨i,rfl⟩) hB)
    · filter_upwards [] with u
      exact ((continuous_quotientConvolution_input μ T (π (y u))).tendsto x).comp hw'
  simp_rw [hzero] at hlim
  change (∫ u,φ (u.val*g) ∂νU)=0
  exact tendsto_nhds_unique hlim tendsto_const_nhds


end TruthMines.Core.NumberTheory.Automorphic.Global
end
end
