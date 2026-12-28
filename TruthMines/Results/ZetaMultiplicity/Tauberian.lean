module

public import TruthMines.Results.ZetaMultiplicity.Moments
import Mathlib.Tactic.Linarith

/-!
# Counting from a logarithmic asymptotic

Convergence on the logarithms `log (1 + b / t²)` against a positive
family implies convergence on the indicator of the unit interval.
The functions used to approximate this discontinuous cutoff are
continuous in the coordinate `1 / (1 + t²)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

def step (a : ℝ) : ℝ → ℝ := (Iic a).indicator (fun _ => 1)

theorem step_apply (a t : ℝ) : step a t = if t ≤ a then 1 else 0 := by
  simp [step, indicator]

private lemma step_integrable (a : ℝ) : IntegrableOn (step a) (Ioi 0) := by
  rw [step, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    inter_comm, Ioi_inter_Iic]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma step_integral {a : ℝ} (ha : 0 ≤ a) : ∫ t in Ioi 0, step a t = a := by
  rw [step, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    volume_real_Ioc_of_le ha, smul_eq_mul, mul_one, sub_zero]

private def ramp (a b u : ℝ) : ℝ :=
  min 1 (max 0 ((u - kernel 1 b) / (kernel 1 a - kernel 1 b))) / max (kernel 1 b) u

private lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  have h := kernel_pos zero_lt_one b
  unfold ramp
  fun_prop (disch := exact fun _ => (lt_of_lt_of_le h (le_max_left _ _)).ne')

private theorem kernel_anti {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    kernel 1 b < kernel 1 a := by
  unfold kernel
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

private theorem ramp_sandwich {a b : ℝ} (ha : 0 < a) (hb : a < b) (t : ℝ) (ht : 0 < t) :
    step a t ≤ kernel 1 t * ramp a b (kernel 1 t) ∧
    kernel 1 t * ramp a b (kernel 1 t) ≤ step b t := by
  have hd := kernel_anti ha hb
  have hp := kernel_pos zero_lt_one t
  have hp' := kernel_pos zero_lt_one b
  rw [step_apply, step_apply, ramp]
  rcases le_or_gt t b with h | h
  · have hbt : kernel 1 b ≤ kernel 1 t := by
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (kernel_anti ht h).le
    rw [ite_eq_left h, max_eq_right hbt, mul_div_cancel₀ _ hp.ne']
    refine ⟨?_, min_le_left _ _⟩
    split
    · next hta =>
      have hat : kernel 1 a ≤ kernel 1 t := by
        rcases hta.eq_or_lt with rfl | hta
        · exact le_rfl
        · exact (kernel_anti ht hta).le
      refine le_min le_rfl (le_max_of_le_right ?_)
      rw [le_div_iff₀ (sub_pos.mpr hd)]
      linarith
    · exact le_min zero_le_one (le_max_left _ _)
  · have hs := kernel_anti (ha.trans hb) h
    have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_nonneg.mpr hd.le)
    simp [h.not_ge, (hb.trans h).not_ge, max_eq_left hn]

/-- A Tauberian theorem for the family of logarithmic potentials. -/
theorem LogLaw.count {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}
    (h : LogLaw l A d) : Tendsto (fun i => A i (step 1)) l (𝓝 (d / π)) := by
  have hc : Tendsto (fun a : ℝ => d / π * a) (𝓝 1) (𝓝 (d / π)) := by
    simpa using (continuousAt_id.const_mul (d / π) (x := (1 : ℝ))).tendsto
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨a, ha, hay⟩ := ((show ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hy))).exists
    have hm := h.continuous (continuous_ramp a 1)
    have hl := mean_le h.nonneg (step_integrable a) hm.integrable
      (fun t ht => (ramp_sandwich ha.1 ha.2 t ht).1)
    rw [step_integral ha.1.le] at hl
    filter_upwards [h.mono, hm.limit.eventually (lt_mem_nhds (hay.trans_le hl))] with i hi hlt
    exact hlt.trans_le (hi _ _ (fun t ht => (ramp_sandwich ha.1 ha.2 t ht).2))
  · intro y hy
    obtain ⟨b, hb, hby⟩ := (eventually_mem_nhdsWithin.and
      ((hc.mono_left (nhdsWithin_le_nhds (s := Ioi 1))).eventually (gt_mem_nhds hy))).exists
    have hb' : 1 < b := hb
    have hm := h.continuous (continuous_ramp 1 b)
    have hu := mean_le h.nonneg hm.integrable (step_integrable b)
      (fun t ht => (ramp_sandwich zero_lt_one hb' t ht).2)
    rw [step_integral (zero_le_one.trans hb'.le)] at hu
    filter_upwards [h.mono, hm.limit.eventually (gt_mem_nhds (hu.trans_lt hby))] with i hi hlt
    exact (hi _ _ (fun t ht => (ramp_sandwich zero_lt_one hb' t ht).1)).trans_lt hlt

end TruthMines.ZetaMultiplicity.Tauberian
