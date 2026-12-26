module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseBalance

/-!
# A quadratic cancellation in the moment parameter
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma moment_continuous (h : Regular κ z (n+1) F) :
    ContinuousAt (fun r => moment κ r F z) 0 := by
  let U := fun q : ℝ × ℝ => trace κ q.1 F z q.2
  have hs : ∀ t ∈ spanT, ContDiffAt ℝ 1 U (0,t) := by
    intro t ht
    have hm := (trace_smooth 0 h ht).of_le (m := 1) (by simp)
    have hh := hm.comp (f := fun q : ℝ × ℝ => (z,q.2)) ((0:ℝ),t)
      (contDiffAt_const.prodMk contDiffAt_snd)
    simp only [trace,neg_zero,zero_mul,Real.exp_zero,one_mul,Function.comp_def] at hh
    exact (show ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.exp (-q.1*q.2)) (0,t)
      by fun_prop).mul hh
  exact (Parametric.integral_derivative hs).1.continuousAt

lemma moment_add_mul (h : Regular κ z n F) (k : Regular κ z m G) {L : Family} {c : ℝ}
    (he : ∀ t ∈ spanT, variation L (boost κ t z) =
      variation F (boost κ t z) + c * variation G (boost κ t z)) (d : ℝ) :
    moment κ d L z = moment κ d F z + c * moment κ d G z := by
  rw [moment,moment,moment,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (trace_integrable _ h) ((trace_integrable _ k).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [trace,he t ht]
  ring

/-- Vary the control direction by r² while shifting the resonance by r.
This avoids differentiating any angular coefficient in the spectral parameter. -/
theorem double_cancel (h₀ : z 0 = 0) (hf : Regular κ z 3 F) (hg : Regular κ z 3 G)
    (hl : variation F (boost κ (-(1/4)) z) = 0)
    (ha : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ L : Family, Regular κ z 3 L ∧ moment κ r (pd 1 L) z = 0 ∧
      ∀ t ∈ spanT, variation L (boost κ t z) =
        variation F (boost κ t z) + r^2 * variation G (boost κ t z)) :
    variation F (boost κ (1/4) z) = 0 ∧ moment κ 0 F z = 0 := by
  have lp : (-(1/4):ℝ) ∈ spanT := left_mem_uIcc
  have rp : (1/4:ℝ) ∈ spanT := right_mem_uIcc
  have eq : ∀ᶠ r in 𝓝 (0:ℝ),
      0 - r * (moment κ r F z + r^2 * moment κ r G z) =
        Real.exp (-r * (1/4)) * (variation F (boost κ (1/4) z) +
          r^2 * variation G (boost κ (1/4) z)) -
        Real.exp (-r * (-(1/4))) * (r^2 * variation G (boost κ (-(1/4)) z)) := by
    filter_upwards [ha] with r hr
    obtain ⟨L,hL,hp,he⟩ := hr
    have hb := balance r (n := 2) hL h₀
    rwa [hp,moment_add_mul hf hg he,trace,trace,he _ lp,he _ rp,hl,zero_add] at hb
  have hT : variation F (boost κ (1/4) z) = 0 := by
    simpa using eq.self_of_nhds.symm
  refine ⟨hT,?_⟩
  let p := fun r : ℝ => moment κ r F z + r^2 * moment κ r G z +
    Real.exp (-r * (1/4)) * r * variation G (boost κ (1/4) z) -
    Real.exp (-r * (-(1/4))) * r * variation G (boost κ (-(1/4)) z)
  have hp : ContinuousAt p 0 := by
    have h₁ := moment_continuous (n := 2) hf
    have h₂ := moment_continuous (n := 2) hg
    unfold p
    fun_prop
  have hz : p =ᶠ[𝓝[≠] (0:ℝ)] fun _ => 0 := by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hn
    apply mul_left_cancel₀ (show r ≠ 0 from hn)
    rw [hT] at hr
    unfold p
    linear_combination -hr
  have he : p 0 = 0 := tendsto_nhds_unique
    (hp.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hz.symm)
  simpa [p] using he


end TruthMines.SubextremalKerrHorizonGluing.Pulse
