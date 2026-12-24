module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickTubeSubmean

/-! # The two-constants theorem and uniqueness from a positive-measure time patch

The harmonic weight is the explicit product Cauchy probability. Regularization
and real-power continuity also cover zero constants or endpoint weights. -/

@[expose] public section

noncomputable section
open Set _root_.MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

open ComplexTime Poisson

/-- Removing the positive regularization preserves zero errors and also the two
extreme harmonic weights. The real convention is `0 ^ (0 : ℝ) = 1`. -/
private theorem regularized_two_constants {c ε M p : ℝ} (hc : 0≤c) (hε : 0≤ε) (hM : 0≤M)
    (hp : 0≤p) (hq : p≤1) (h : ∀ k : ℝ, 0≤k → Real.log (1+k*c) ≤
      p*Real.log (1+k*ε) + (1-p)*Real.log (1+k*M)) : c ≤ ε^p*M^(1-p) := by
  have step (s : ℝ) (hs : 0<s) : s+c ≤ (s+ε)^p*(s+M)^(1-p) := by
    have eq (x : ℝ) (hx : 0≤x) : Real.log (1+s⁻¹*x) = -Real.log s + Real.log (s+x) := by
      rw [← Real.log_inv,← Real.log_mul (inv_ne_zero hs.ne') (by positivity)]
      congr 1
      field_simp
    have g := h (s⁻¹) (inv_nonneg.mpr hs.le)
    rw [eq c hc,eq ε hε,eq M hM] at g
    have g' : Real.log (s+c) ≤ Real.log (s+ε)*p+Real.log (s+M)*(1-p) := by linarith only [g]
    rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),←Real.exp_add,
      ←Real.exp_log (by positivity : 0<s+c)]
    exact Real.exp_le_exp.mpr g'
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have spin (x : ℝ) : Tendsto (fun n => d n+x) atTop (𝓝 x) := by
    simpa only [zero_add] using hd.add_const x
  apply le_of_tendsto_of_tendsto' (spin c)
    (((Real.continuous_rpow_const hp).continuousAt.tendsto.comp (spin ε)).mul
    ((Real.continuous_rpow_const (sub_nonneg.mpr hq)).continuousAt.tendsto.comp (spin M)))
  exact fun n => step (d n) (by dsimp [d]; positivity)

/-- The exact harmonic weight of a measurable observation set; all bounds may be
almost everywhere, not pointwise. -/
private theorem measured_two_constants {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E) {B : X → ℝ} {ε M c : ℝ}
    (hc : 0≤c) (hε : 0≤ε) (hM : 0≤M) (hb : ∀ᵐ x ∂μ, 0≤B x)
    (hes : ∀ᵐ x ∂μ.restrict E, B x≤ε) (hms : ∀ᵐ x ∂μ.restrict Eᶜ, B x≤M)
    (hi : ∀ k : ℝ, 0≤k → Integrable (fun x => Real.log (1+k*B x)) μ)
    (hle : ∀ k : ℝ, 0≤k → Real.log (1+k*c) ≤ ∫ x, Real.log (1+k*B x) ∂μ) :
    c ≤ ε^(μ.real E)*M^(1-μ.real E) := by
  apply regularized_two_constants hc hε hM ENNReal.toReal_nonneg measureReal_le_one
  intro k hk
  have go (D : Set X) (C : ℝ) (he : ∀ᵐ x ∂μ.restrict D, B x≤C) :
      (∫ x in D, Real.log (1+k*B x) ∂μ) ≤ μ.real D * Real.log (1+k*C) := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (hi k hk).restrict (integrable_const _)
    filter_upwards [he,ae_restrict_of_ae hb] with x hx hx0
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx hk) _
  have l := add_le_add (go E ε hes) (go Eᶜ M hms)
  rw [integral_add_compl hE (hi k hk),measureReal_compl hE,probReal_univ] at l
  exact (hle k hk).trans l

/-- Absolute continuity of finite product laws, using the genuine product-measure
decomposition even for the empty family. -/
private theorem pi_ac (n : ℕ) (μ ν : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty μ (fun _ => (0:ℝ)),Measure.pi_of_empty ν (fun _ => (0:ℝ))]
  | succ n ih =>
    let iso := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have mμ := (measurePreserving_piFinSuccAbove μ 0).symm
    have mν := (measurePreserving_piFinSuccAbove ν 0).symm
    have th := ih (fun j => μ j.succ) (fun j => ν j.succ) (fun j => h j.succ)
    have ac := ((h 0).prod th).map iso.measurable
    have em : Measure.map iso ((μ 0).prod (Measure.pi fun j : Fin n => μ j.succ)) = Measure.pi μ := by
      simpa only [iso,Fin.zero_succAbove] using mμ.map_eq
    have en : Measure.map iso ((ν 0).prod (Measure.pi fun j : Fin n => ν j.succ)) = Measure.pi ν := by
      simpa only [iso,Fin.zero_succAbove] using mν.map_eq
    rw [em,en] at ac
    exact ac

/-- For strictly positive widths, product Cauchy harmonic measure and Lebesgue
measure have exactly the same null sets, including nonrectangular sets. -/
theorem cauchy_pi_equivalent_volume (n : ℕ) (a : Fin n → ℝ≥0) (t : Fin n → ℝ)
    (ha : ∀ i, a i≠0) :
    let m := Measure.pi (fun i => cauchyMeasure (t i) (a i))
    ((volume : Measure (Fin n → ℝ)) ≪ m) ∧ (m ≪ volume) := by
  dsimp only
  rw [volume_pi]
  constructor
  · exact pi_ac n _ _ fun i => by
      rw [cauchyMeasure_of_scale_ne_zero _ (ha i)]
      exact withDensity_absolutelyContinuous' ((measurable_cauchyPDF _ _).aemeasurable)
        (Eventually.of_forall fun u => (ENNReal.ofReal_pos.mpr (cauchyPDF_pos _ (ha i) u)).ne')
  · exact pi_ac n _ _ fun i => by
      rw [cauchyMeasure_of_scale_ne_zero _ (ha i)]
      apply withDensity_absolutelyContinuous


/-- Nevanlinna's two-constants estimate on the right half-plane and its finite
products, including Dirac factors on mixed faces. The harmonic weight is taken
under the actual product Cauchy law, and the two error bounds are only a.e. -/
theorem half_plane_two_constants {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (tube openHalf n)) (hc : ContinuousOn F (tube closedHalf n))
    {C : ℝ} (hC : ∀ z ∈ tube openHalf n, ‖F z‖≤C)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    {ε M : ℝ} (hε : 0≤ε) (hM : 0≤M) :
    let ν := Measure.pi (fun i => cauchyMeasure (t i) (a i))
    let B := fun u : Fin n → ℝ => ‖F (fun i => timePoint 0 (u i))‖
    (∀ᵐ u ∂ν.restrict E, B u≤ε) → (∀ᵐ u ∂ν.restrict Eᶜ, B u≤M) →
      ‖F (fun i => timePoint (a i) (t i))‖ ≤ ε^(ν.real E)*M^(1-ν.real E) := by
  intro ν B he hm
  apply measured_two_constants hE (norm_nonneg _) hε hM (Eventually.of_forall fun _ => norm_nonneg _) he hm
  · exact fun k hk => (product_log_submean hF hc hC a t hk).1
  · exact fun k hk => (product_log_submean hF hc hC a t hk).2

/-- The boundary trace on any measurable patch of positive ordinary Lebesgue
measure determines every genuinely interior value. Its complement may have
infinite measure and the patch need not contain a product or an open point. -/
theorem zero_of_boundary_patch {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (tube openHalf n)) (hc : ContinuousOn F (tube closedHalf n))
    {C : ℝ} (hC : ∀ z ∈ tube openHalf n, ‖F z‖≤C)
    (a : Fin n → ℝ≥0) (ha : ∀ i, a i≠0) (t : Fin n → ℝ)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hpos : 0<volume E)
    (hz : ∀ᵐ u ∂volume.restrict E, F (fun i => timePoint 0 (u i)) = 0) :
    F (fun i => timePoint (a i) (t i)) = 0 := by
  let ν := Measure.pi (fun i => cauchyMeasure (t i) (a i))
  have ac := cauchy_pi_equivalent_volume n a t ha
  have ne : ν E≠0 := fun h => hpos.ne' (ac.1 h)
  have hp : 0<ν.real E := ENNReal.toReal_pos ne (measure_ne_top _ _)
  have he : ∀ᵐ u ∂ν.restrict E, ‖F (fun i => timePoint 0 (u i))‖≤0 := by
    filter_upwards [(ac.2.restrict E).ae_le hz] with u e
    simp [e]
  have hm (u : Fin n → ℝ) : ‖F (fun i => timePoint 0 (u i))‖≤max C 0 :=
    (bound_closed hc hC (fun i => show 0≤(timePoint 0 (u i)).re by simp)).trans (le_max_left _ _)
  have z := half_plane_two_constants hF hc hC a t hE le_rfl (le_max_right C 0) he (Eventually.of_forall hm)
  change ‖_‖ ≤ (0:ℝ)^(ν.real E)*(max C 0)^(1-ν.real E) at z
  simpa only [Real.zero_rpow hp.ne',zero_mul,norm_le_zero_iff] using z

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
