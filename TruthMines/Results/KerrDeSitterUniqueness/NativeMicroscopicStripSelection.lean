/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralInterior
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralInterior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # The common microscopic-strip centre

The weight W(t)=1/(1+t²) has bounded total mass. Fubini selects
a single centre in a fixed angular interval for the sum of the
actual logarithmic L¹ and source/Dirichlet densities. The choice
is independent of the conformal length. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness

def microscopicWeight (s : ℝ) : ℝ := (1+s^2)⁻¹

theorem microscopicWeight_pos (s : ℝ) : 0<microscopicWeight s := by
  unfold microscopicWeight
  positivity

theorem microscopicWeight_le_one (s : ℝ) : microscopicWeight s≤1 := by
  unfold microscopicWeight
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])

theorem microscopicWeight_continuous : Continuous microscopicWeight := by
  unfold microscopicWeight
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun s=>by change 1+s^2≠0; positivity)

def microscopicCentreWeight (ell c t : ℝ) : ℝ :=
  microscopicWeight ((t-c)/ell)/ell

theorem microscopicCentreWeight_nonneg {ell : ℝ} (h : 0<ell) (c t : ℝ) :
    0≤microscopicCentreWeight ell c t :=
  div_nonneg (microscopicWeight_pos _).le h.le

theorem microscopicCentreWeight_le {ell : ℝ} (h : 0<ell) (c t : ℝ) :
    microscopicCentreWeight ell c t≤ell⁻¹ := by
  unfold microscopicCentreWeight
  simpa [one_div] using div_le_div_of_nonneg_right (microscopicWeight_le_one ((t-c)/ell)) h.le

theorem microscopicCentreWeight_continuous (ell : ℝ) :
    Continuous (fun q:ℝ×ℝ=>microscopicCentreWeight ell q.1 q.2) := by
  unfold microscopicCentreWeight
  exact (microscopicWeight_continuous.comp ((continuous_snd.sub continuous_fst).div_const ell)).div_const ell

/-- The exact one-dimensional arctangent antiderivative bounds the
centre-averaging weight by π on any interval, with no lower bound on ell. -/
theorem microscopicCentreWeight_integral_le {ell a b : ℝ} (_h : 0<ell) (hab : a≤b) (t : ℝ) :
    (∫ c in Icc a b,microscopicCentreWeight ell c t)≤Real.pi := by
  have C : Continuous (fun c=>microscopicCentreWeight ell c t) :=
    (microscopicCentreWeight_continuous ell).comp (continuous_id.prodMk continuous_const)
  have D (c:ℝ) : HasDerivAt (fun z=>Real.arctan ((z-t)/ell)) (microscopicCentreWeight ell c t) c := by
    have H := (Real.hasDerivAt_arctan ((c-t)/ell)).comp c
      (((hasDerivAt_id c).sub (hasDerivAt_const c t)).div_const ell)
    change HasDerivAt (fun z=>Real.arctan ((z-t)/ell)) _ c at H
    convert H using 1
    unfold microscopicCentreWeight microscopicWeight
    rw [show (t-c)/ell= -((c-t)/ell) by ring,neg_sq]
    ring
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _=>D c) (C.intervalIntegrable _ _)]
  linarith only [Real.arctan_lt_pi_div_two ((b-t)/ell),Real.neg_pi_div_two_lt_arctan ((a-t)/ell)]

def microscopicCentreMoment (m : Measure OrbitPlane) (ell : ℝ)
    (F : OrbitPlane→ℝ) (c : ℝ) : ℝ :=
  ∫ z,microscopicCentreWeight ell c z.2*F z ∂m

private theorem microscopic_weight_integrable {m : Measure OrbitPlane} {ell : ℝ}
    (h : 0<ell) {F : OrbitPlane→ℝ} (hf : Integrable F m) (c : ℝ) :
    Integrable (fun z=>microscopicCentreWeight ell c z.2*F z) m := by
  have hc : Continuous (fun z:OrbitPlane=>microscopicCentreWeight ell c z.2) :=
    (microscopicCentreWeight_continuous ell).comp (continuous_const.prodMk continuous_snd)
  apply (hf.norm.const_mul ell⁻¹).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with z
  change ‖microscopicCentreWeight ell c z.2*F z‖≤ell⁻¹*‖F z‖
  rw [norm_mul,Real.norm_of_nonneg (microscopicCentreWeight_nonneg h _ _)]
  exact mul_le_mul_of_nonneg_right (microscopicCentreWeight_le h _ _) (norm_nonneg _)

/-- The selection theorem applies to the true integrated density of
the strip, not to a normalized probability or a chosen centre map. -/
theorem microscopicCentre_select {m : Measure OrbitPlane} [SFinite m]
    {ell a b C : ℝ} (hell : 0<ell) (hab : a<b) (hC : 0≤C)
    {F : OrbitPlane→ℝ} (hf : Integrable F m) (hn : 0≤ᵐ[m] F)
    (hF : (∫ z,F z ∂m)≤C) :
    ∃ c∈Icc a b, microscopicCentreMoment m ell F c≤Real.pi*C/(b-a)+1 := by
  let ν := volume.restrict (Icc a b)
  have : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let G : OrbitPlane×ℝ→ℝ := fun q=>microscopicCentreWeight ell q.2 q.1.2*F q.1
  have Wc : Continuous (fun q:OrbitPlane×ℝ=>microscopicCentreWeight ell q.2 q.1.2) :=
    (microscopicCentreWeight_continuous ell).comp (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst))
  have Hf : Integrable (fun q:OrbitPlane×ℝ=>F q.1) (m.prod ν) := hf.comp_fst ν
  have Gi : Integrable G (m.prod ν) := by
    apply (Hf.norm.const_mul ell⁻¹).mono' (Wc.aestronglyMeasurable.mul Hf.aestronglyMeasurable)
    filter_upwards with q
    change ‖microscopicCentreWeight ell q.2 q.1.2*F q.1‖≤ell⁻¹*‖F q.1‖
    rw [norm_mul,Real.norm_of_nonneg (microscopicCentreWeight_nonneg hell _ _)]
    exact mul_le_mul_of_nonneg_right (microscopicCentreWeight_le hell _ _) (norm_nonneg _)
  have outi : Integrable (microscopicCentreMoment m ell F) ν := Gi.integral_prod_right
  have Ini : Integrable (fun z=>∫ c,G (z,c) ∂ν) m := Gi.integral_prod_left
  have Fub : (∫ c,microscopicCentreMoment m ell F c ∂ν)=∫ z,∫ c,G (z,c) ∂ν ∂m := by
    exact (integral_prod_symm G Gi).symm.trans (integral_prod G Gi)
  have upper : (∫ c,microscopicCentreMoment m ell F c ∂ν)≤Real.pi*C := by
    rw [Fub]
    calc _≤∫ z,Real.pi*F z ∂m:=
      integral_mono_ae Ini (hf.const_mul _) (by
        filter_upwards [hn] with z hz
        change (∫ c,microscopicCentreWeight ell c z.2*F z ∂ν)≤Real.pi*F z
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (microscopicCentreWeight_integral_le hell hab.le z.2) hz)
      _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hF Real.pi_pos.le
  by_contra! no
  let B := Real.pi*C/(b-a)+1
  have Bi : Integrable (fun _ : ℝ=>B) ν := integrable_const _
  have low : (∫ _ : ℝ,B ∂ν)≤∫ c,microscopicCentreMoment m ell F c ∂ν := by
    apply integral_mono_ae Bi outi
    filter_upwards [show ∀ᵐ c ∂ν,c∈Icc a b from ae_restrict_mem measurableSet_Icc] with c hc
    exact (no c hc).le
  have mass : (∫ _ : ℝ,B ∂ν)=(b-a)*B := by
    change (∫ _ in Icc a b,B)=(b-a)*B
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_const]
    rfl
  rw [mass] at low
  have eq : (b-a)*B=Real.pi*C+(b-a) := by
    unfold B
    field_simp [(sub_pos.mpr hab).ne']
  rw [eq] at low
  linarith only [low,upper,hab]

theorem microscopicInterior_nonneg (S : Space) (T : GlobalTwist S) (p : OrbitPlane) :
    0≤compactnessInteriorDensity S T p := by
  let A := actualTargetBackground S T
  change 0≤|A.p p|+|A.q p|+conformalDot S.μ A.p A.p p+(∑ i:Fin 2,(targetB S.μ A i p)^2)+targetPotential A p
  unfold conformalDot
  have hp : 0≤targetPotential A p := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  rw [←pow_two,←pow_two]
  positivity

/-- Apply the common-centre theorem to the exact actual native
density of (6.9), for a fixed nonempty centre interval I₀. -/
theorem microscopicActualCentre_select {Λ J a b u v : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (ha : 0<a) (hab : a≤b) (hb : b<Real.pi)
    (_hu : a<u) (huv : u<v) (_hv : v<b) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
      ∃ c∈Icc u v,
      (∫ z in Icc (0:ℝ) Real.pi ×ˢ Icc a b,
        microscopicCentreWeight (S.μ*Real.pi) c z.2*compactnessInteriorDensity S T z)≤C := by
  obtain ⟨C,hC,H⟩ := compactness_interior_strip_bounds hΛ hJ ha hab hb
  refine ⟨Real.pi*C/(v-u)+1,by positivity,?_⟩
  intro S T hS hT
  have h := (H S T hS hT).1
  let R := Icc (0:ℝ) Real.pi ×ˢ Icc a b
  let F := compactnessInteriorDensity S T
  have I : Integrable F (volume.restrict R) := strip_integrable S T ha hb
  obtain ⟨c,hc,hm⟩ := microscopicCentre_select (m:=volume.restrict R) (ell:=S.μ*Real.pi)
    (mul_pos S.μ_pos Real.pi_pos) huv hC.le I (ae_of_all _ (microscopicInterior_nonneg S T)) h
  exact ⟨c,hc,hm⟩

end TruthMines.Results.KerrDeSitterUniqueness
