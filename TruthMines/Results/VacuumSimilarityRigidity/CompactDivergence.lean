module

public import TruthMines.Results.VacuumSimilarityRigidity.Current
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
import Mathlib.Tactic.Linarith

/-! # Compact truncation and the chart divergence theorem -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-! ## A smooth compact truncation with a one-sided derivative -/

section

/-- Smooth cutoff, zero below a and one above 2a. -/
def ramp (a x : ℝ) := Real.smoothTransition (x / a - 1)

theorem ramp_smooth (a : ℝ) : ContDiff ℝ ∞ (ramp a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)

theorem ramp_range (a x : ℝ) : 0 ≤ ramp a x ∧ ramp a x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ramp_zero {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : ramp a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one ha).mpr hx))

theorem ramp_one {a x : ℝ} (ha : 0 < a) (hx : 2*a ≤ x) : ramp a x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h := (le_div_iff₀ ha).mpr hx
    linarith)

theorem ramp_mono {a : ℝ} (ha : 0 < a) : Monotone (ramp a) :=
  fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right h ha.le) 1)

omit [IsManifold I₄ ∞ M] in
theorem ramp_deriv {s : M → ℝ} {p : M} (ds : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) s p)
    {a : ℝ} (ha : 0 < a) (v : TangentSpace I₄ p) (h : 0 ≤ mvfderiv I₄ s p v) :
    0 ≤ mvfderiv I₄ (ramp a ∘ s) p v := by
  have dr := ((ramp_smooth a).contMDiff (s p)).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_apply p dr ds]
  change (0 : ℝ) ≤ mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (ramp a) (s p) (mvfderiv I₄ s p v)
  rw [mfderiv_eq_fderiv]
  change 0 ≤ fderiv ℝ (ramp a) (s p) (mvfderiv I₄ s p v)
  rw [fderiv_eq_smul_deriv, smul_eq_mul]
  exact mul_nonneg h (ramp_mono ha).deriv_nonneg

omit [IsManifold I₄ ∞ M] in
theorem same_deriv {p : M} {f k : M → ℝ} (h : f =ᶠ[𝓝 p] k) :
    mvfderiv I₄ f p = mvfderiv I₄ k p := by
  change mfderiv I₄ 𝓘(ℝ,ℝ) f p = mfderiv I₄ 𝓘(ℝ,ℝ) k p
  exact h.mfderiv_eq

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} (r : Region g D)

def cut (a : ℝ) : M → ℝ :=
  r.domain.indicator ((r.φ * (ramp a ∘ r.s)) * r.h)

theorem cut_local (a : ℝ) {p : M} (hp : p ∈ r.domain) :
    cut r a =ᶠ[𝓝 p] (r.φ * (ramp a ∘ r.s)) * r.h :=
  (r.domain_open.eventually_mem hp).mono fun _ h => Set.indicator_of_mem h _

theorem cut_compact [T2Space M] {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (cut r a) ∧ tsupport (cut r a) ⊆ r.domain := by
  obtain ⟨K, hk, hu, hk'⟩ := r.truncate a ha
  have hs : tsupport (cut r a) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro p hp
    change cut r a p ≠ 0 at hp
    by_cases h : p ∈ r.domain
    · rw [(cut_local r a h).eq_of_nhds, Pi.mul_apply, Pi.mul_apply, Function.comp_apply] at hp
      apply hk' p h
      · exact (r.φ_range p).1.lt_of_ne (fun e => hp (by rw [← e,zero_mul,zero_mul]))
      · by_contra! hlt
        exact hp (by rw [ramp_zero ha hlt.le, mul_zero, zero_mul])
    · exact (hp (Set.indicator_of_notMem h _)).elim
  exact ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hu⟩

omit [IsManifold I₄ ∞ M] [ChartedSpace V M] in
theorem locally_zero {f : M → ℝ} {p : M} (h : p ∉ tsupport f) :
    f =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with q hq
  exact image_eq_zero_of_notMem_tsupport hq

theorem cut_smooth [T2Space M] {a : ℝ} (ha : 0 < a) :
    ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ (cut r a) := by
  intro p
  by_cases hp : p ∈ r.domain
  · have nh := r.domain_open.mem_nhds hp
    have ds := (r.smooth_s p hp).contMDiffAt nh
    have dh := (r.smooth_h p hp).contMDiffAt nh
    have df := ((ramp_smooth a).contMDiff (r.s p)).comp p ds
    exact (((r.smooth_φ p).mul df).mul dh).congr_of_eventuallyEq (cut_local r a hp)
  · have h := mt (@(cut_compact r ha).2 p) hp
    exact contMDiffAt_const.congr_of_eventuallyEq (locally_zero h)

end

/-! ## The signed volume integral in one chart of a noncompact spacetime -/

section

open NullOptics
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

theorem expansion_smul (D : Conn) {f : M → ℝ} {X : Fld} {p : M}
    (df : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p)
    (dx : MDifferentiableAt I₄ (I₄).tangent (T% X) p) :
    expansion D (f • X) p = f p * expansion D X p + mvfderiv I₄ f p (X p) := by
  unfold expansion
  have he : (D (f • X) p).toLinearMap = f p • (D X p).toLinearMap +
      (mvfderiv I₄ f p).toLinearMap.smulRight (X p) := by
    rw [D.isCovariantDerivativeOnUniv.leibniz dx df]
    rfl
  rw [he, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

theorem expansion_vanishes (D : Conn) {f : M → ℝ} {X : Fld} {p : M}
    (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f) (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X))
    (hp : p ∉ tsupport f) : expansion D (f • X) p = 0 := by
  have he := locally_zero hp
  rw [expansion_smul D ((df p).mdifferentiableAt (by simp)) ((dx p).mdifferentiableAt (by simp)),
    same_deriv he, he.eq_of_nhds, mvfderiv_const]
  simp

omit [IsManifold I₄ ∞ M] in
theorem support_times (f : M → ℝ) (X : Fld) : tsupport (f • X) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro p hp
  by_contra h
  exact hp (by simp [image_eq_zero_of_notMem_tsupport h])

variable [T2Space M]

include hc ht in
theorem continuous_expansion {X : Fld} (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) :
    Continuous (expansion D X) := by
  have h := dx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : metricDivergence g.toPseudoRiemannianMetric X = expansion D X :=
    funext fun _ => metricDivergence_eq_covDivergence admissibleModel_boundaryless
      g.toPseudoRiemannianMetric D hc ht h BoundarylessManifold.isInteriorPoint
  rw [← he]
  exact metricDivergence_continuous admissibleModel_boundaryless _ h

include hc ht in
theorem continuous_directional {f : M → ℝ} {X : Fld} (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f)
    (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) :
    Continuous (fun p => mvfderiv I₄ f p (X p)) := by
  have he : (fun p => mvfderiv I₄ f p (X p)) = expansion D (f • X) - f * expansion D X := by
    funext p
    rw [Pi.sub_apply, Pi.mul_apply, expansion_smul D ((df p).mdifferentiableAt (by simp))
      ((dx p).mdifferentiableAt (by simp)), add_sub_cancel_left]
  rw [he]
  exact (continuous_expansion hc ht (X := f • X) (df.smul_section dx)).sub
    (df.continuous.mul (continuous_expansion hc ht dx))

variable [MeasurableSpace M] [BorelSpace M]

include hc ht in
theorem integral_divergence {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {X : Fld}
    (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X)) (hk : HasCompactSupport X)
    (hu : tsupport X ⊆ e.source) :
    ∫ p, expansion D X p ∂(chartMeasure g.toPseudoRiemannianMetric e) = 0 := by
  let m := g.toPseudoRiemannianMetric
  have h := dx.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [chartMeasure_integral_eq_chartIntegral m he (continuous_expansion hc ht dx),
    ← chart_divergence_integral_eq_zero_boundaryless m he h hk hu]
  refine setIntegral_congr_fun (measurableSet_extend_target e) fun y hy => ?_
  have hp := (e.extend I₄).map_target hy
  rw [e.extend_source] at hp
  rw [← metricDivergence_eq_chartDivergence admissibleModel_boundaryless m he h hp,
    metricDivergence_eq_covDivergence admissibleModel_boundaryless m D hc ht h
      BoundarylessManifold.isInteriorPoint]

include hc ht in
theorem integrable_divergence {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {f : M → ℝ} {X : Fld}
    (df : ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ f) (dx : ContMDiff I₄ (I₄).tangent ∞ (T% X))
    (hk : HasCompactSupport f) (hu : tsupport f ⊆ e.source) :
    Integrable (expansion D (f • X)) (chartMeasure g.toPseudoRiemannianMetric e) := by
  have hs : tsupport (expansion D (f • X)) ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro p hp
    by_contra h
    exact hp (expansion_vanishes D df dx h)
  exact chartMeasure_integrable_of_hasCompactSupport _ he
    (continuous_expansion hc ht (X := f • X) (df.smul_section dx))
    (hk.isCompact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hu)

end

end TruthMines.Results.VacuumSimilarityRigidity
