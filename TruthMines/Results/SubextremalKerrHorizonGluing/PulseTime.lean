module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseBalance
public import TruthMines.Results.SubextremalKerrHorizonGluing.KillingOrbit
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedStages

/-!
# Time derivatives in the variation equations
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

/-! ## Reciprocal fields and division in weighted moments -/

namespace Pair

lemma base_smooth (h : Pair κ μ o n d F f u) : ContDiffAt ℝ ((n : ℕ∞ω)+1) f o := by
  have hd := h.reg 0 (by norm_num [spanT,uIcc])
  rw [boost_zero] at hd
  have hs : ContDiffAt ℝ ((n : ℕ∞ω)+1) (F 0) o :=
    hd.comp o (contDiffAt_const.prodMk contDiffAt_id)
  exact hs.congr_of_eventuallyEq h.base.at_zero.symm

lemma nonzero (h : Pair κ μ o n d F f u) (hf : f o ≠ 0) :
    ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, F 0 (boost κ t z) ≠ 0 := by
  filter_upwards [h.base,h.base_smooth.continuousAt.eventually_ne hf] with z hb hz
  intro t ht
  rw [hb t ht]
  exact mul_ne_zero (Real.exp_pos _).ne' hz

lemma inv (h : Pair κ μ o n d F f u) (hf : f o ≠ 0) :
    Pair κ μ o n (-d) (fun x z => (F x z)⁻¹) (fun z => (f z)⁻¹)
      (fun z => -(u z) / (f z)^2) := by
  let G : Family := fun x z => (F x z)⁻¹
  let v := moment κ (-d+μ) G
  have k : Pair κ μ o n (-d) G (fun z => (f z)⁻¹) v := by
    refine ⟨fun t ht => (h.reg t ht).inv ((h.nonzero hf).self_of_nhds t ht),?_,.rfl⟩
    filter_upwards [h.base] with z hb
    intro t ht
    simp only [G,hb t ht,mul_inv,neg_mul,Real.exp_neg]
  have hv := (h.mul k).constant_along (by
    filter_upwards [h.reg.near,h.nonzero hf] with z hz hn
    intro t ht
    have hc : ContinuousAt (fun x => F x (boost κ t z)) 0 :=
      (variation_spec (hz.diff ht)).continuousAt
    filter_upwards [hc.eventually_ne (hn t ht)] with x hx
    simp only [G,mul_inv_cancel₀ (hn t ht),mul_inv_cancel₀ hx])
  refine k.congr .rfl ?_
  filter_upwards [hv,h.base_smooth.continuousAt.eventually_ne hf] with z hz hn
  change u z * (f z)⁻¹ + f z * v z = 0 at hz
  field_simp [hn] at hz ⊢
  linarith

lemma div (h : Pair κ μ o n d F f u) (k : Pair κ μ o n e G g v) (hg : g o ≠ 0) :
    Pair κ μ o n (d-e) (fun x z => F x z / G x z) (fun z => f z / g z)
      (fun z => (u z * g z - f z * v z) / (g z)^2) := by
  have hh := (h.mul (k.inv hg)).reindex (sub_eq_add_neg d e).symm
  simp only [← div_eq_mul_inv] at hh
  refine hh.congr .rfl ?_
  filter_upwards [k.base_smooth.continuousAt.eventually_ne hg] with z hz
  field_simp
  ring

end Pair

/-! ## Variation identities on the characteristic face -/

def Along (κ : ℝ) (o : Vec4) (F G : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, z 0 = 0 → ∀ t ∈ spanT, ∀ᶠ x in 𝓝 (0 : ℝ),
    F x (boost κ t z) = G x (boost κ t z)

def Closed (κ : ℝ) (o : Vec4) (F : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, z 0 = 0 → variation F (boost κ (-(1/4)) z) = 0 ∧
    variation F (boost κ (1/4) z) = 0

def Projected (κ : ℝ) (o : Vec4) (F : Family) : Prop :=
  ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, ∀ᶠ x in 𝓝 (0 : ℝ),
    F x (boost κ t z) = F x (projH4 (boost κ t z))

lemma Along.of_strip (h : Center o)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), ∀ w ∈ cylH4 (1/2) (3/2), w 0 = 0 → F x w = G x w) :
    Along κ o F G := by
  filter_upwards [h.near] with z hz h₀ t ht
  exact he.mono fun _ hx => hx _ (orbit_mem κ hz.1 ht) (by simp [boost_apply,h₀])

lemma Regular.same (h : Regular κ o n F) (k : Regular κ o m G) (he : Along κ o F G)
    (a : ℝ) : ∀ᶠ z in 𝓝 o, z 0 = 0 → moment κ a F z = moment κ a G z := by
  filter_upwards [h.near,k.near,he] with z hf hg hfg h₀
  unfold moment
  apply intervalIntegral.integral_congr
  intro t ht
  unfold trace
  have hd := (variation_spec (hg.diff ht)).congr_of_eventuallyEq
    (show (fun x => F x (boost κ t z)) =ᶠ[𝓝 (0:ℝ)] fun x => G x (boost κ t z) from hfg h₀ t ht)
  rw [(variation_spec (hf.diff ht)).unique hd]

lemma Pair.identify (h : Pair κ μ o n d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o F G) : ∀ᶠ z in 𝓝 o, z 0 = 0 → u z = v z := by
  filter_upwards [h.signal,k.signal,h.reg.same k.reg he (d+μ)] with z hu hv hz h₀
  exact hu.symm.trans ((hz h₀).trans hv)

lemma Pair.extend (h : Pair κ μ o n d F f u) (h₀ : o 0 = 0) (hp : Projected κ o F)
    (hv : ∀ᶠ z in 𝓝 o, z 0 = 0 → u z = v z) :
    Pair κ μ o n d F f (fun z => v (projH4 z)) := by
  have hc : Tendsto projH4 (𝓝 o) (𝓝 o) := by
    have ht : Tendsto projH4 (𝓝 o) (𝓝 (projH4 o)) := projH4CLM.continuous.continuousAt
    rwa [projH4_eq_self h₀] at ht
  refine ⟨h.reg,h.base,?_⟩
  filter_upwards [hp,h.reg.near,hc.eventually h.reg.near,hc.eventually hv,hc.eventually h.signal]
    with z he hf hg hz hs
  rw [← hz (projH4_zero z),← hs,moment,moment]
  apply intervalIntegral.integral_congr
  intro t ht
  have he' : (fun x => F x (boost κ t z)) =ᶠ[𝓝 (0:ℝ)] fun x => F x (boost κ t (projH4 z)) := by
    rw [← boost_proj]
    exact he t ht
  unfold trace
  rw [(variation_spec (hf.diff ht)).unique ((variation_spec (hg.diff ht)).congr_of_eventuallyEq he')]

lemma Pair.transport (h : Pair κ μ o (n+1) d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o (pd 1 F) G) (hc : Closed κ o F) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 → (d+μ) * u z = v z := by
  have hp := (h.deriv 1).reindex (e := d) (by simp [rate])
  filter_upwards [h.reg.near,h.signal,hc,hp.reg.same k.reg he (d+μ),k.signal]
    with z hr hu hz hq hv h₀
  rw [← hu,← hv,← hq h₀,bulk (d+μ) hr h₀ (hz h₀).1 (hz h₀).2]

lemma Pair.extract (h : Pair κ μ o (n+1) d F f u) (k : Pair κ μ o m d G g v)
    (he : Along κ o (pd 1 F) G) (hr : d+μ = 0) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 → variation F (boost κ (1/4) z) =
      variation F (boost κ (-(1/4)) z) + v z := by
  have hp := (h.deriv 1).reindex (e := d) (by simp [rate])
  filter_upwards [h.reg.near,hp.reg.same k.reg he 0,k.signal] with z hz hq hv h₀
  rw [hr] at hv
  rw [terminal hz h₀,hq h₀,hv]

/-! ## Time derivatives of stationary coefficients and their responses -/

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
