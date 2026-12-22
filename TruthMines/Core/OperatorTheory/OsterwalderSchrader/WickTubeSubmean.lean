module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickBoundarySubmean
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPolySampling
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickPoissonWords

/-! # Logarithmic harmonic majorization on a product of positive-time half-planes

First move all coordinates inside the domain of holomorphy by one common shift.
One-variable boundary submeans and positive Fubini give the product comparison
there. Only then let the shift decrease to zero. In particular, no mixed-face
holomorphy of a merely continuous extension is assumed. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure

open _root_.MeasureTheory ProbabilityTheory Set Filter ComplexTime Poisson
open scoped Topology NNReal

/-- The bounded regularization permits zeros and makes the limiting integral ordinary. -/
def regLog (k : ℝ) (w : ℂ) : ℝ := Real.log (1+k*‖w‖)

theorem regLog_continuous {k : ℝ} (hk : 0≤k) : Continuous (regLog k) := by
  unfold regLog
  apply Continuous.log (by fun_prop)
  intro x
  positivity

theorem regLog_bound {M k : ℝ} (hk : 0≤k) {z : ℂ} (hz : ‖z‖≤M) :
    ‖regLog k z‖ ≤ Real.log (1+k*M) := by
  have m := mul_nonneg hk (norm_nonneg z)
  rw [regLog,Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  exact Real.log_le_log (by linarith) (by linarith [mul_le_mul_of_nonneg_left hz hk])

private theorem regLog_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Continuous f)
    {M k : ℝ} (hk : 0≤k) (hm : ∀ x, ‖f x‖≤ M) : Integrable (fun x => regLog k (f x)) μ :=
  Integrable.of_bound (((regLog_continuous hk).comp hf).aestronglyMeasurable) _
    (Eventually.of_forall fun x => regLog_bound hk (hm x))

private def wider (δ : ℝ) : Set ℂ := {z | -δ < z.re}

private theorem cw {δ : ℝ} (hδ : 0<δ) : closedHalf ⊆ wider δ := by
  intro z h
  change 0≤ z.re at h
  change -δ< z.re
  linarith

private theorem oc : openHalf ⊆ closedHalf := fun _ (h : 0<_ ) => h.le

private theorem positive_grid {n : ℕ} (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    (fun i => timePoint (a i) (t i)) ∈ tube closedHalf n :=
  fun i => show 0≤(timePoint (a i) (t i)).re by simp

private theorem continuous_boundary {n : ℕ} : Continuous (fun (u : Fin n → ℝ) i => timePoint 0 (u i)) := by
  unfold timePoint
  fun_prop

private theorem shifted_product (n : ℕ) {F : (Fin n → ℂ) → ℂ} {δ M k : ℝ}
    (hδ : 0<δ) (hk : 0≤k) (hF : DifferentiableOn ℂ F (tube (wider δ) n))
    (hm : ∀ z ∈ tube closedHalf n, ‖F z‖≤M) (a : Fin n → ℝ≥0) (t : Fin n → ℝ) :
    regLog k (F (fun i => timePoint (a i) (t i))) ≤ ∫ u : Fin n → ℝ,
      regLog k (F (fun i => timePoint 0 (u i))) ∂(Measure.pi fun i => cauchyMeasure (t i) (a i)) := by
  induction n with
  | zero =>
    have e (u : Fin 0→ℝ) : (fun i => timePoint 0 (u i)) = (fun i => timePoint (a i) (t i)) :=
      Subsingleton.elim _ _
    simp only [e,integral_const,probReal_univ,one_smul,le_refl]
  | succ n ih =>
    let A := fun i : Fin n => a i.succ
    let τ := fun i : Fin n => t i.succ
    let v := fun i : Fin n => timePoint (A i) (τ i)
    let b := fun (u : Fin (n+1) → ℝ) i => timePoint 0 (u i)
    let Z := fun u => regLog k (F (b u))
    have hv : v ∈ tube closedHalf n := positive_grid A τ
    have hw : v ∈ tube (wider δ) n := fun i => cw hδ (hv i)
    have headDiff : DifferentiableOn ℂ (fun z : ℂ => F (Fin.cons z v)) openHalf :=
      hF.comp (diff_cons_head v).differentiableOn fun _ h => cons_mem (cw hδ (oc h)) hw
    have headC : ContinuousOn (fun z : ℂ => F (Fin.cons z v)) closedHalf :=
      hF.continuousOn.comp (diff_cons_head v).continuous.continuousOn fun _ h => cons_mem (cw hδ h) hw
    have hhead := half_log headDiff headC (fun z hz => hm _ (cons_mem (oc hz) hv)) (a 0) (t 0) hk
    have hbi (u : Fin (n+1)→ℝ) : b u ∈ tube closedHalf (n+1) := positive_grid (fun _ => 0) u
    have hc : Continuous (fun u => F (b u)) := hF.continuousOn.comp_continuous continuous_boundary
      (fun u i => cw hδ (hbi u i))
    have hi : Integrable Z (Measure.pi fun i => cauchyMeasure (t i) (a i)) :=
      regLog_integrable hc hk (fun u => hm _ (hbi u))
    obtain ⟨hinner,split⟩ := cauchy_pi_cons a t Z hi
    have tail_est (s : ℝ) :
        regLog k (F (Fin.cons (timePoint 0 s) v)) ≤ ∫ u : Fin n → ℝ,
          Z (Fin.cons s u) ∂(Measure.pi fun i => cauchyMeasure (τ i) (A i)) := by
      have hs : timePoint 0 s ∈ closedHalf := show 0≤(timePoint 0 s).re by simp
      have dh : DifferentiableOn ℂ (fun y => F (Fin.cons (timePoint 0 s) y)) (tube (wider δ) n) :=
        hF.comp (diff_cons_tail _ _).differentiableOn fun _ h => cons_mem (cw hδ hs) h
      have z (u : Fin n → ℝ) : b (Fin.cons s u) =
          Fin.cons (timePoint 0 s) (fun i => timePoint 0 (u i)) := by
        funext i
        exact Fin.cases (by simp [b]) (fun j => by simp [b]) i
      simpa only [Z,z] using ih dh (fun y hy => hm _ (cons_mem hs hy)) A τ
    have ce : Fin.cons (timePoint (a 0) (t 0)) v = (fun i => timePoint (a i) (t i)) := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp [v,A,τ]) i
    change regLog k (F _) ≤ ∫ u, Z u ∂_
    rw [←ce, split]
    exact hhead.trans (integral_mono_of_nonneg (Eventually.of_forall fun s => Real.log_nonneg
      (by linarith [mul_nonneg hk (norm_nonneg (F (Fin.cons (timePoint 0 s) v)))]))
        hinner (Eventually.of_forall tail_est))


private def damp (j : ℕ) : ℝ := 1/((j:ℝ)+1)

private theorem damp_pos (j : ℕ) : 0<damp j := by unfold damp; positivity

private theorem damp_tendsto : Tendsto damp atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private def shift {n : ℕ} (d : ℝ) (z : Fin n → ℂ) : Fin n → ℂ := fun i => (d:ℂ)+z i

private theorem shift_open {n : ℕ} {z : Fin n → ℂ} {d : ℝ} (hd : 0<d)
    (hz : z ∈ tube closedHalf n) : shift d z ∈ tube openHalf n := by
  intro i
  change 0<((d:ℂ)+z i).re
  have h : 0≤ (z i).re := hz i
  simp only [Complex.add_re,Complex.ofReal_re]
  linarith

private theorem shift_cv {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hc : ContinuousOn F (tube closedHalf n)) {z : Fin n → ℂ} (hz : z ∈ tube closedHalf n) :
    Tendsto (fun j => F (shift (damp j) z)) atTop (𝓝 (F z)) := by
  have lc : Continuous (fun d : ℝ => shift d z) := by unfold shift; fun_prop
  have cv : Tendsto (fun j => shift (damp j) z) atTop (𝓝 z) := by
    have e := (lc.tendsto 0).comp damp_tendsto
    change Tendsto (fun j => shift (damp j) z) atTop (𝓝 (shift 0 z)) at e
    rwa [show shift 0 z = z by funext i; simp [shift]] at e
  apply (hc z hz).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨cv,Eventually.of_forall fun j i => oc (shift_open (damp_pos j) hz i)⟩

/-- A uniform holomorphic bound also controls the stated continuous trace; no
boundedness of a representative outside its tube is needed. -/
theorem bound_closed {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hc : ContinuousOn F (tube closedHalf n))
    {M : ℝ} (hm : ∀ z ∈ tube openHalf n, ‖F z‖≤M) {z : Fin n → ℂ}
    (hz : z ∈ tube closedHalf n) : ‖F z‖≤M :=
  le_of_tendsto_of_tendsto' (shift_cv hc hz).norm tendsto_const_nhds fun j => hm _ (shift_open (damp_pos j) hz)

theorem product_log_submean {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (tube openHalf n)) (hc : ContinuousOn F (tube closedHalf n))
    {M : ℝ} (hm : ∀ z ∈ tube openHalf n, ‖F z‖≤M)
    (a : Fin n → ℝ≥0) (t : Fin n → ℝ) {k : ℝ} (hk : 0≤k) :
    let ν := Measure.pi (fun i => cauchyMeasure (t i) (a i))
    let f := fun u : Fin n → ℝ => regLog k (F (fun i => timePoint 0 (u i)))
    Integrable f ν ∧ regLog k (F (fun i => timePoint (a i) (t i))) ≤ ∫ u, f u ∂ν := by
  let ν := Measure.pi (fun i => cauchyMeasure (t i) (a i))
  let u0 := fun (u : Fin n → ℝ) i => timePoint 0 (u i)
  let z := fun i => timePoint (a i) (t i)
  let f := fun (u : Fin n → ℝ) => regLog k (F (u0 u))
  have bu (u : Fin n → ℝ) : u0 u ∈ tube closedHalf n := positive_grid (fun _=>0) u
  have bcz : z ∈ tube closedHalf n := positive_grid a t
  have hBc := regLog_integrable (hc.comp_continuous continuous_boundary bu) hk (fun u => bound_closed hc hm (bu u)) (μ:=ν)
  refine ⟨hBc,?_⟩
  let Fj := fun j (z : Fin n → ℂ) => F (shift (damp j) z)
  have hir (j : ℕ) : DifferentiableOn ℂ (Fj j) (tube (wider (damp j)) n) := by
    have d : Differentiable ℂ (shift (n:=n) (damp j)) := by unfold shift; fun_prop
    apply hF.comp d.differentiableOn
    intro z hz i
    have g : -damp j < (z i).re := hz i
    change 0<((damp j:ℂ)+z i).re
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith
  have hb (j : ℕ) (z) (hz : z ∈ tube closedHalf n) : ‖Fj j z‖≤M := hm _ (shift_open (damp_pos j) hz)
  have hlc (j : ℕ) : Continuous (fun u => Fj j (u0 u)) :=
    (hir j).continuousOn.comp_continuous continuous_boundary fun u i => cw (damp_pos j) (bu u i)
  have right : Tendsto (fun j => ∫ u, regLog k (Fj j (u0 u)) ∂ν) atTop (𝓝 (∫ u, f u ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Real.log (1+k*M))
      (fun j => ((regLog_continuous hk).comp (hlc j)).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall fun u => regLog_bound hk (hb j _ (bu u)))
      (Eventually.of_forall fun u => (regLog_continuous hk).continuousAt.tendsto.comp (shift_cv hc (bu u)))
  have left : Tendsto (fun j => regLog k (Fj j z)) atTop (𝓝 (regLog k (F z))) :=
    (regLog_continuous hk).continuousAt.tendsto.comp (shift_cv hc bcz)
  exact le_of_tendsto_of_tendsto' left right (fun j => shifted_product n (damp_pos j) hk (hir j) (hb j) a t)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.HarmonicMeasure
