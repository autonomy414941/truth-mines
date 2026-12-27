module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseEquations
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedStages

/-!
# Time derivatives of stationary coefficients and their responses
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

lemma Pair.base_diff (h : Pair κ μ o n d F f u) :
    ∀ᶠ z in 𝓝 o, DifferentiableAt ℝ f z := by
  filter_upwards [h.base_smooth.eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

lemma Pair.signal_diff (h : Pair κ μ o (n+1) d F f u) :
    ∀ᶠ z in 𝓝 o, DifferentiableAt ℝ u z := by
  filter_upwards [h.reg.near,eventually_eventually_nhds.mpr h.signal] with z hz hu
  have hh : ∀ t ∈ spanT, ContDiffAt ℝ 1 (fun p : Vec4 × ℝ => trace κ (d+μ) F p.1 p.2) (z,t) :=
    fun _ ht => (trace_smooth (d+μ) hz ht).of_le (by simp)
  have hd : DifferentiableAt ℝ (moment κ (d+μ) F) z :=
    (Parametric.integral_derivative hh).1.differentiableAt
  exact hd.congr_of_eventuallyEq (EventuallyEq.symm hu)

lemma Projected.base (hp : Projected κ o F) :
    ∀ᶠ z in 𝓝 o, F 0 z = F 0 (projH4 z) := by
  filter_upwards [hp] with z hz
  simpa only [boost_zero] using (hz 0 (by norm_num [spanT,uIcc])).self_of_nhds

lemma Pair.time (h : Pair κ μ o n d F f u) (hp : Projected κ o F) :
    pderiv4 1 f =ᶠ[𝓝 o] fun z => d * f z := by
  have h0 : spanT ∈ 𝓝 (0:ℝ) := by
    rw [spanT,uIcc_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4)]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [h.base,hp,h.base_diff,eventually_eventually_nhds.mpr hp.base,
    eventually_eventually_nhds.mpr h.base.at_zero] with z hs hpz hd he hb
  have hl : Tendsto (fun t : ℝ => z + t • basisVec4 1) (𝓝 0) (𝓝 z) :=
    by simpa using (hasDerivAt_shift_basisVec4 z 1 0).continuousAt.tendsto
  have hh : (fun t : ℝ => f (z+t • basisVec4 1)) =ᶠ[𝓝 0] fun t => Real.exp (d*t) * f z := by
    filter_upwards [h0,hl.eventually he,hl.eventually hb] with t ht he' hb'
    have heq : projH4 (z + t • basisVec4 1) = projH4 (boost κ t z) := by
      ext i
      fin_cases i <;> simp [boost_apply,projH4_eq_mkVec4,basisVec4_apply]
    rw [← hb',he',heq,← (hpz t ht).self_of_nhds,hs t ht]
  have hh' : HasDerivAt (fun t : ℝ => Real.exp (d*t) * f z) (d*f z) 0 :=
    (((hasDerivAt_id' (0:ℝ)).const_mul d).exp.mul_const (f z)).congr_deriv (by simp)
  exact pderiv4_eq_of_hasDerivAt hd (hh'.congr_of_eventuallyEq hh)

lemma Pair.time_zero (h : Pair κ μ o (n+1) 0 F f u) (hp : Projected κ o F) :
    Pair κ μ o n 0 (pd 1 F) (fun _ => 0) (pderiv4 1 u) :=
  ((h.deriv 1).reindex (by simp [rate])).congr (by simpa using h.time hp) .rfl

lemma Pair.log_rate (h : Pair κ μ o (n+1) d F f u)
    (hp : Projected κ o F) (hf : f o ≠ 0) :
    Pair κ μ o n 0 (fun x z => 2 * pd 1 F x z / F x z) (fun _ => 2*d)
      (pderiv4 1 (fun z => 2 * u z / f z)) := by
  have hd := (h.deriv 1).reindex (e := d) (by simp [rate])
  have he := ((hd.scale 2).div (h.lower (Nat.le_succ n)) hf).reindex (sub_self _)
  refine he.congr ?_ ?_
  · filter_upwards [h.time hp,h.base_smooth.continuousAt.eventually_ne hf] with z hz hn
    rw [hz]
    field_simp
  · filter_upwards [h.signal_diff,h.base_diff,h.base_smooth.continuousAt.eventually_ne hf]
      with z hd' hb hn
    rw [pderiv4_div_of_ne (hd'.const_mul 2) hb hn,pderiv4_const_mul hd']
    ring


end TruthMines.SubextremalKerrHorizonGluing.Pulse
