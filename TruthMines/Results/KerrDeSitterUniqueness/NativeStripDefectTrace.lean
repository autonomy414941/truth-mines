/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripMeanClosure

/-! # Constant strong traces with a vanishing coordinate-gradient defect

This is the conditional trace identification in the product rectangle:
the trace of a bulk Cauchy sequence is Cauchy in L¹. A second field
has negligible mean-subtracted defect, so its centered convergence
in measure identifies the first trace as a spatial constant.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

private theorem trace_dist_toL1_eq_abs {μ : Measure ℝ} {f g : ℝ→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g)=∫x,|f x-g x| ∂μ := by
  rw [dist_eq_norm,←Integrable.toL1_sub f g hf hg,Integrable.norm_toL1_eq_lintegral_enorm,
    ←ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

private theorem trace_cauchy_strong_limit {a b : ℝ} (f : ℕ→ℝ→ℝ) (hf : ∀n,Continuous (f n))
    (hC : ∀eps>(0:ℝ),∃N:ℕ,∀n m,N≤n→N≤m→(∫x in Icc a b,|f n x-f m x|)<eps) :
    ∃ v : ℝ→ℝ, IntegrableOn v (Icc a b) ∧
      Tendsto (fun n=>∫x in Icc a b,|f n x-v x|) atTop (𝓝 0) ∧
      TendstoInMeasure (volume.restrict (Icc a b)) f atTop v := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hi (n : ℕ) : Integrable (f n) μ := (hf n).continuousOn.integrableOn_compact isCompact_Icc
  let F : ℕ→Lp ℝ 1 μ := fun n=>(hi n).toL1 (f n)
  have HC : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro eps heps
    obtain ⟨N,hN⟩ := hC eps heps
    refine ⟨N,?_⟩
    intro n hn m hm
    change dist ((hi n).toL1 (f n)) ((hi m).toL1 (f m))<eps
    rw [trace_dist_toL1_eq_abs (hi n) (hi m)]
    exact hN n m hn hm
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete HC
  let v : ℝ→ℝ := V
  have hv : Integrable v μ := L1.integrable_coeFn V
  have hv' : hv.toL1 v=V := Integrable.toL1_coeFn V hv
  have E (n : ℕ) : dist (F n) V=∫x in Icc a b,|f n x-v x| := by
    calc
      _ = dist (F n) (hv.toL1 v) := by rw [hv']
      _ = _ := trace_dist_toL1_eq_abs (hi n) hv
  have hL := tendsto_iff_dist_tendsto_zero.mp hV
  simp_rw [E] at hL
  have hM : TendstoInMeasure μ (fun n=>(F n : ℝ→ℝ)) atTop v :=
    tendstoInMeasure_of_tendsto_Lp hV
  exact ⟨v,hv,hL,TendstoInMeasure.congr_left (fun n=>(hi n).coeFn_toL1) hM⟩

private theorem trace_sub_zero_inMeasure {μ : Measure ℝ} (f g : ℕ→ℝ→ℝ)
    (hf : TendstoInMeasure μ f atTop (fun _=>0))
    (hg : TendstoInMeasure μ g atTop (fun _=>0)) :
    TendstoInMeasure μ (fun n x=>f n x-g n x) atTop (fun _=>0) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro eps heps
  have hp : 0<eps/2 := half_pos heps
  have H := (hf (eps/2) hp).add (hg (eps/2) hp)
  rw [zero_add] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun _=>zero_le) ?_
  intro n
  refine (measure_mono (t:={x|eps/2≤‖f n x-(0:ℝ)‖}∪{x|eps/2≤‖g n x-(0:ℝ)‖}) ?_).trans
    (measure_union_le _ _)
  intro x hx
  by_contra h
  rw [mem_union,not_or] at h
  have h₁ : |f n x|<eps/2 := by
    have H₁ : ¬eps/2≤‖f n x-(0:ℝ)‖ := h.1
    simpa only [sub_zero,Real.norm_eq_abs,not_le] using H₁
  have h₂ : |g n x|<eps/2 := by
    have H₂ : ¬eps/2≤‖g n x-(0:ℝ)‖ := h.2
    simpa only [sub_zero,Real.norm_eq_abs,not_le] using H₂
  have hx' : eps≤|f n x-g n x| := by
    change eps≤‖f n x-g n x-(0:ℝ)‖ at hx
    simpa only [sub_zero,Real.norm_eq_abs] using hx
  linarith [abs_sub (f n x) (g n x)]

/-- On a true product rectangle, actual Cauchy values and transverse
derivatives yield a strong trace limit. If the difference from a second
field has vanishing quadratic gradient energies and that field's trace,
minus some spatial constants, converges to zero in measure, the actual
strong trace limit is a constant. No bound on the spatial constants
is assumed. -/
theorem trace_strong_constant_of_vanishing_defect
    (u W : ℕ→OrbitPlane→ℝ) (hu : ∀n,ContDiff ℝ ∞ (u n)) (hW : ∀n,ContDiff ℝ ∞ (W n))
    {a b ell edge : ℝ} (hab : a<b) (hell : 0<ell) (he : edge∈Icc 0 ell)
    (c : ℕ→ℝ)
    (hval : ∀eps>(0:ℝ),∃N:ℕ,∀n m,N≤n→N≤m→(∫p in rect a b ell,|u n p-u m p|)<eps)
    (hder : ∀eps>(0:ℝ),∃N:ℕ,∀n m,N≤n→N≤m→
      (∫p in rect a b ell,|orbD 1 (u n) p-orbD 1 (u m) p|)<eps)
    (hD0 : Tendsto (fun n=>∫p in rect a b ell,(orbD 0 (W n-u n) p)^2) atTop (𝓝 0))
    (hD1 : Tendsto (fun n=>∫p in rect a b ell,(orbD 1 (W n-u n) p)^2) atTop (𝓝 0))
    (htrace : TendstoInMeasure (volume.restrict (Icc a b))
      (fun n x=>W n (x,edge)-c n) atTop (fun _=>0)) :
    ∃ C:ℝ,Tendsto (fun n=>∫x in Icc a b,|u n (x,edge)-C|) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let f (n : ℕ) (x : ℝ) := u n (x,edge)
  have hf (n : ℕ) : Continuous (f n) :=
    (hu n).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨v,hv,hL,hM⟩ := trace_cauchy_strong_limit f hf (trace_cauchy u hu hab hell he hval hder)
  let D (n : ℕ) : OrbitPlane→ℝ := W n-u n
  have hD (n : ℕ) : ContDiff ℝ ∞ (D n) := (hW n).sub (hu n)
  let d (n : ℕ) : ℝ := mean a b ell (D n)
  have hDtrace : TendstoInMeasure μ (fun n x=>D n (x,edge)-d n) atTop (fun _=>0) :=
    tendstoInMeasure_of_traceL1 _ a b
      (fun n=>((hD n).continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
      (trace_mean_tendsto_zero_of_sq D hD hab hell he hD0 hD1)
  have hc' : TendstoInMeasure μ (fun n x=>f n x-(c n-d n)) atTop (fun _=>0) := by
    have H := trace_sub_zero_inMeasure (fun n x=>W n (x,edge)-c n)
      (fun n x=>D n (x,edge)-d n) htrace hDtrace
    have E : (fun n x=>(W n (x,edge)-c n)-(D n (x,edge)-d n)) =
        fun n x=>f n x-(c n-d n) := by
      funext n x
      unfold D f
      simp only [Pi.sub_apply]
      ring
    rw [E] at H
    exact H
  have hμ : μ≠0 := by
    intro H
    have J := congrArg (fun m : Measure ℝ=>m.real univ) H
    change (volume.restrict (Icc a b)).real univ=(0:Measure ℝ).real univ at J
    rw [measureReal_def,Measure.restrict_apply_univ,←measureReal_def,
      Real.volume_real_Icc_of_le hab.le] at J
    simp at J
    linarith
  obtain ⟨C,hC⟩ := ae_constant_of_measure_limit hμ f (fun n=>c n-d n) v hM hc'
  refine ⟨C,?_⟩
  have E (n : ℕ) : (∫ x in Icc a b,|f n x-v x|)=∫x in Icc a b,|f n x-C| := by
    apply integral_congr_ae
    filter_upwards [hC] with x hx
    rw [hx]
  simp_rw [E] at hL
  exact hL

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
