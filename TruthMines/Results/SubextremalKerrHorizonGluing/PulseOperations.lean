module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseVariation

/-!
# Differential algebra of pulse moments
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Exponential moments of the first variation along stationary orbits -/

section PulseMoment

open MeasureTheory

abbrev spanT := uIcc (-(1/4) : ℝ) (1/4)

def trace (κ d : ℝ) (F : Family) (z : Vec4) (t : ℝ) : ℝ :=
  Real.exp (-d*t) * variation F (boost κ t z)

def moment (κ d : ℝ) (F : Family) (z : Vec4) : ℝ :=
  ∫ t in (-(1/4) : ℝ)..1/4, trace κ d F z t

/-- A germ around the whole orbit segment, including the endpoints. -/
def Regular (κ : ℝ) (o : Vec4) (n : ℕ) (F : Family) : Prop :=
  ∀ t ∈ spanT, ContDiffAt ℝ ((n : ℕ∞ω)+1) (Function.uncurry F) (0,boost κ t o)

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma Regular.near (h : Regular κ o n F) : ∀ᶠ z in 𝓝 o, Regular κ z n F := by
  apply Parametric.tube (p := fun q => ContDiffAt ℝ ((n : ℕ∞ω)+1)
    (Function.uncurry F) (0,boost κ q.2 q.1)) isCompact_uIcc
  intro t ht
  have he : ContinuousAt (fun q : Vec4 × ℝ => ((0 : ℝ),boost κ q.2 q.1)) (o,t) :=
    continuousAt_const.prodMk_nhds (boost_smooth κ).continuous.continuousAt
  exact he.tendsto.eventually ((h t ht).eventually (by simp))

lemma Regular.diff (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    DifferentiableAt ℝ (Function.uncurry F) (0,boost κ t o) :=
  (h t ht).differentiableAt (by simp)

lemma trace_smooth (d : ℝ) (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    ContDiffAt ℝ n (fun p : Vec4 × ℝ => trace κ d F p.1 p.2) (o,t) := by
  exact (show ContDiffAt ℝ n (fun p : Vec4 × ℝ => Real.exp (-d*p.2)) (o,t)
    by fun_prop).mul ((variation_smooth (h t ht)).comp (o,t)
      ((boost_smooth κ).of_le (by simp)).contDiffAt)

lemma trace_continuous (d : ℝ) (h : Regular κ o n F) {t : ℝ} (ht : t ∈ spanT) :
    ContinuousAt (trace κ d F o) t :=
  ContinuousAt.comp (g := fun p : Vec4 × ℝ => trace κ d F p.1 p.2)
    (f := fun s : ℝ => (o,s)) (trace_smooth d h ht).continuousAt
      (continuousAt_const.prodMk_nhds continuousAt_id)

lemma trace_integrable (d : ℝ) (h : Regular κ o n F) :
    IntervalIntegrable (trace κ d F o) volume (-(1/4)) (1/4) :=
  ContinuousOn.intervalIntegrable (fun _ ht => (trace_continuous d h ht).continuousWithinAt)

lemma moment_pd (d : ℝ) (i : Fin 4) (h : Regular κ o (n+1) F) :
    pderiv4 i (moment κ d F) o = moment κ (d + rate κ i) (pd i F) o := by
  let H := fun p : Vec4 × ℝ => trace κ d F p.1 p.2
  have hc (t : ℝ) (ht : t ∈ spanT) : ContDiffAt ℝ 1 (variation F) (boost κ t o) :=
    (variation_smooth (h t ht)).of_le (by simp)
  have hh : ∀ t ∈ spanT, ContDiffAt ℝ 1 H (o,t) := by
    intro t ht
    exact (trace_smooth d h ht).of_le (by simp)
  unfold moment pderiv4
  rw [Parametric.integral_partial (F := H) hh]
  apply intervalIntegral.integral_congr
  intro t ht
  have hd := (hc t ht).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fun z => variation F (boost κ t z)) o :=
    hd.comp o (boost_deriv κ t o).differentiableAt
  change pderiv4 i (fun z => Real.exp (-d*t) * variation F (boost κ t z)) o =
    Real.exp (-(d + rate κ i)*t) * variation (pd i F) (boost κ t o)
  rw [pderiv4_const_mul hd',partial_boost _ _ _ _ hd,variation_pd i
    ((h t ht).of_le (by norm_cast; omega)),← mul_assoc,← Real.exp_add]
  congr 2
  ring

end PulseMoment

/-! ## Germs of fields with stationary background and prescribed response -/

section PulsePair

/-- Killing weight of the background, on a neighborhood of the orbit. -/
def Stationary (κ : ℝ) (o : Vec4) (d : ℝ) (F : Family) (f : Vec4 → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, F 0 (boost κ t z) = Real.exp (d*t) * f z

/-- The frequency shift μ is shared by the entire linearized system.
The weight d is additive under tensor products. -/
structure Pair (κ μ : ℝ) (o : Vec4) (n : ℕ) (d : ℝ) (F : Family)
    (f u : Vec4 → ℝ) : Prop where
  reg : Regular κ o n F
  base : Stationary κ o d F f
  signal : moment κ (d+μ) F =ᶠ[𝓝 o] u

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma Regular.lower (h : Regular κ o n F) (hm : m ≤ n) : Regular κ o m F :=
  fun t ht => (h t ht).of_le (by norm_cast; omega)

lemma Stationary.at_zero (h : Stationary κ o d F f) : F 0 =ᶠ[𝓝 o] f := by
  filter_upwards [h] with z hz
  simpa using hz 0 (by norm_num [spanT,uIcc])

namespace Pair

lemma reindex (h : Pair κ μ o n d F f u) (he : d = e) : Pair κ μ o n e F f u :=
  he ▸ h

lemma lower (h : Pair κ μ o n d F f u) (hm : m ≤ n) : Pair κ μ o m d F f u :=
  ⟨h.reg.lower hm,h.base,h.signal⟩

lemma congr (h : Pair κ μ o n d F f u) (hf : f =ᶠ[𝓝 o] g) (hu : u =ᶠ[𝓝 o] v) :
    Pair κ μ o n d F g v := by
  refine ⟨h.reg,?_,h.signal.trans hu⟩
  filter_upwards [h.base,hf] with z hz he
  exact fun t ht => by rw [hz t ht,he]

lemma response (h : Pair κ μ o n d F f u) (hu : ∀ z, u z = v z) :
    Pair κ μ o n d F f v :=
  h.congr .rfl (Eventually.of_forall hu)

lemma deriv (h : Pair κ μ o (n+1) d F f u) (i : Fin 4) :
    Pair κ μ o n (d + rate κ i) (pd i F) (pderiv4 i f) (pderiv4 i u) := by
  refine ⟨fun t ht => pd_smooth i (by simpa using h.reg t ht),?_,?_⟩
  · filter_upwards [h.reg.near,eventually_eventually_nhds.mpr h.base] with z hr hb
    intro t ht
    have he : (fun w => F 0 (boost κ t w)) =ᶠ[𝓝 z] fun w => Real.exp (d*t) * f w :=
      hb.mono fun _ hw => hw t ht
    have hd : DifferentiableAt ℝ (F 0) (boost κ t z) :=
      (hr.diff ht).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
    have h0 : DifferentiableAt ℝ (F 0) z := by
      have h0 : (0 : ℝ) ∈ spanT := by norm_num [spanT,uIcc]
      simpa only [boost_zero] using (show DifferentiableAt ℝ (F 0) (boost κ 0 z)
        from (hr.diff h0).comp _ ((differentiableAt_const _).prodMk differentiableAt_id))
    have hdf := h0.congr_of_eventuallyEq (Stationary.at_zero hb).symm
    have he' := congrArg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 i)) he.fderiv_eq
    change pderiv4 i (fun w => F 0 (boost κ t w)) z =
      pderiv4 i (fun w => Real.exp (d*t) * f w) z at he'
    rw [partial_boost _ _ _ _ hd,pderiv4_const_mul hdf] at he'
    apply mul_left_cancel₀ (Real.exp_pos (-rate κ i*t)).ne'
    change Real.exp _ * pderiv4 i (F 0) (boost κ t z) = _
    rw [he',← mul_assoc,← Real.exp_add,show -rate κ i*t + (d+rate κ i)*t = d*t by ring]
  · filter_upwards [h.reg.near,eventually_eventually_nhds.mpr h.signal] with z hr hs
    change moment κ (d+μ) F =ᶠ[𝓝 z] u at hs
    rw [show d+rate κ i+μ = d+μ+rate κ i by ring,← moment_pd _ _ hr]
    exact congrArg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 i)) hs.fderiv_eq

end Pair

end PulsePair

/-! ## Algebra of stationary backgrounds and frequency shifts -/

section PulseAlgebra

open MeasureTheory
variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

namespace Pair

lemma zero : Pair κ μ o n d (fun _ _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => contDiffAt_const,Eventually.of_forall fun z t _ => by simp,?_⟩
  exact Eventually.of_forall fun z => by
    simp [moment,trace,variation,Function.uncurry_def]

lemma const (c : ℝ) : Pair κ μ o n 0 (fun _ _ => c) (fun _ => c) (fun _ => 0) := by
  refine ⟨fun _ _ => contDiffAt_const,Eventually.of_forall fun z t _ => by simp,?_⟩
  exact Eventually.of_forall fun z => by
    simp [moment,trace,variation,Function.uncurry_def]

lemma add (h : Pair κ μ o n d F f u) (k : Pair κ μ o n d G g v) :
    Pair κ μ o n d (fun x z => F x z + G x z) (fun z => f z + g z) (fun z => u z + v z) := by
  have hr : Regular κ o n (fun x z => F x z + G x z) :=
    fun t ht => (h.reg t ht).add (k.reg t ht)
  refine ⟨hr,?_,?_⟩
  · filter_upwards [h.base,k.base] with z hf hg
    intro t ht
    rw [hf t ht,hg t ht,mul_add]
  · filter_upwards [h.reg.near,k.reg.near,hr.near,h.signal,k.signal] with z hf hg hr' hu hv
    rw [← hu,← hv,moment,moment,moment,← intervalIntegral.integral_add
      (trace_integrable _ hf) (trace_integrable _ hg)]
    apply intervalIntegral.integral_congr
    intro t ht
    have he := (variation_spec (hr'.diff ht)).unique
      ((variation_spec (hf.diff ht)).add (variation_spec (hg.diff ht)))
    simp only [trace,he,mul_add]

lemma sub (h : Pair κ μ o n d F f u) (k : Pair κ μ o n d G g v) :
    Pair κ μ o n d (fun x z => F x z - G x z) (fun z => f z - g z) (fun z => u z - v z) := by
  have hr : Regular κ o n (fun x z => F x z - G x z) :=
    fun t ht => (h.reg t ht).sub (k.reg t ht)
  refine ⟨hr,?_,?_⟩
  · filter_upwards [h.base,k.base] with z hf hg
    intro t ht
    rw [hf t ht,hg t ht,mul_sub]
  · filter_upwards [h.reg.near,k.reg.near,hr.near,h.signal,k.signal] with z hf hg hr' hu hv
    rw [← hu,← hv,moment,moment,moment,← intervalIntegral.integral_sub
      (trace_integrable _ hf) (trace_integrable _ hg)]
    apply intervalIntegral.integral_congr
    intro t ht
    have he := (variation_spec (hr'.diff ht)).unique
      ((variation_spec (hf.diff ht)).sub (variation_spec (hg.diff ht)))
    simp only [trace,he,mul_sub]

lemma neg (h : Pair κ μ o n d F f u) :
    Pair κ μ o n d (fun x z => -(F x z)) (fun z => -(f z)) (fun z => -(u z)) := by
  simpa only [zero_sub] using zero.sub h

lemma mul (h : Pair κ μ o n d F f u) (k : Pair κ μ o n e G g v) :
    Pair κ μ o n (d+e) (fun x z => F x z * G x z) (fun z => f z * g z)
      (fun z => u z * g z + f z * v z) := by
  have hr : Regular κ o n (fun x z => F x z * G x z) :=
    fun t ht => (h.reg t ht).mul (k.reg t ht)
  refine ⟨hr,?_,?_⟩
  · filter_upwards [h.base,k.base] with z hf hg
    intro t ht
    rw [hf t ht,hg t ht,add_mul,Real.exp_add]
    ring
  · filter_upwards [h.reg.near,k.reg.near,hr.near,h.signal,k.signal,h.base,k.base]
      with z hf hg hr' hu hv hbf hbg
    rw [← hu,← hv,moment,moment,moment,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
        ((trace_integrable _ hf).mul_const _) ((trace_integrable _ hg).const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    have he := (variation_spec (hr'.diff ht)).unique
      ((variation_spec (hf.diff ht)).mul (variation_spec (hg.diff ht)))
    simp only [trace,he,hbf t ht,hbg t ht]
    have hd : Real.exp (-(d+e+μ)*t) * Real.exp (e*t) = Real.exp (-(d+μ)*t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hg' : Real.exp (-(d+e+μ)*t) * Real.exp (d*t) = Real.exp (-(e+μ)*t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hd,← hg']
    ring

end Pair

end PulseAlgebra

/-! ## Elementary operations and identities for stationary germs -/

open MeasureTheory
variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

namespace Pair

lemma scale (h : Pair κ μ o n d F f u) (a : ℝ) :
    Pair κ μ o n d (fun x z => a * F x z) (fun z => a * f z) (fun z => a * u z) := by
  simpa only [zero_add,zero_mul] using (const a).mul h

lemma pow (h : Pair κ μ o n d F f u) (p : ℕ) :
    Pair κ μ o n (p*d) (fun x z => F x z ^ p) (fun z => f z ^ p)
      (fun z => p * f z ^ (p-1) * u z) := by
  induction p with
  | zero => simpa using (const (κ := κ) (μ := μ) (o := o) (n := n) 1)
  | succ p ih =>
    simp only [pow_succ _ p]
    apply ((ih.mul h).reindex (by push_cast; ring)).response
    intro z
    cases p with
    | zero => simp
    | succ p =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

lemma exp (h : Pair κ μ o n 0 F f u) :
    Pair κ μ o n 0 (fun x z => Real.exp (F x z)) (fun z => Real.exp (f z))
      (fun z => Real.exp (f z) * u z) := by
  have hr : Regular κ o n (fun x z => Real.exp (F x z)) :=
    fun t ht => (h.reg t ht).exp
  refine ⟨hr,?_,?_⟩
  · filter_upwards [h.base] with z hf
    intro t ht
    simp [hf t ht]
  · filter_upwards [h.reg.near,hr.near,h.signal,h.base] with z hf hr' hu hbf
    rw [← hu,moment,moment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have he := (variation_spec (hr'.diff ht)).unique (variation_spec (hf.diff ht)).exp
    simp only [trace,he,hbf t ht,zero_mul,Real.exp_zero,one_mul]
    ring

lemma constant_along (h : Pair κ μ o n d F f u)
    (hc : ∀ᶠ z in 𝓝 o, ∀ t ∈ spanT, ∀ᶠ x in 𝓝 (0 : ℝ),
      F x (boost κ t z) = F 0 (boost κ t z)) : u =ᶠ[𝓝 o] fun _ => 0 := by
  filter_upwards [h.reg.near,h.signal,hc] with z hr hs he
  rw [← hs,moment]
  have hh (t : ℝ) (ht : t ∈ spanT) : trace κ (d+μ) F z t = 0 := by
    have hd : HasDerivAt (fun x => F x (boost κ t z)) 0 0 :=
      (hasDerivAt_const _ _).congr_of_eventuallyEq (he t ht)
    rw [trace,(variation_spec (hr.diff ht)).unique hd,mul_zero]
  rw [intervalIntegral.integral_congr hh]
  simp

lemma sum {ι : Type} [Fintype ι] {A : ι → Family} {B C : ι → Vec4 → ℝ}
    (h : ∀ i, Pair κ μ o n d (A i) (B i) (C i)) :
    Pair κ μ o n d (fun x z => ∑ i, A i x z) (fun z => ∑ i, B i z)
      (fun z => ∑ i, C i z) := by
  classical
  suffices ∀ s : Finset ι, Pair κ μ o n d (fun x z => ∑ i ∈ s, A i x z)
      (fun z => ∑ i ∈ s, B i z) (fun z => ∑ i ∈ s, C i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (zero (κ := κ) (μ := μ) (o := o) (n := n) (d := d))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma normal : Pair κ μ o n (-κ) (fun _ z => z 0) (fun z => z 0) (fun _ => 0) := by
  have hr : Regular κ o n (fun _ z => z 0) :=
    fun _ _ => (coordCLM4 0).contDiff.contDiffAt.comp _ contDiffAt_snd
  refine ⟨hr,Eventually.of_forall fun z t _ => by simp [boost_apply],?_⟩
  exact (show Pair κ μ o n (-κ) (fun _ z => z 0) (fun z => z 0) (moment κ (-κ+μ) (fun _ z => z 0))
    from ⟨hr,Eventually.of_forall fun z t _ => by simp [boost_apply],.rfl⟩).constant_along
    (Eventually.of_forall fun _ _ _ => Eventually.of_forall fun _ => rfl)

lemma proj (h : Pair κ μ (projH4 o) n d F f u) :
    Pair κ μ o n d (fun x z => F x (projH4 z)) (fun z => f (projH4 z))
      (fun z => u (projH4 z)) := by
  have hp : ContinuousAt projH4 o := projH4CLM.continuous.continuousAt
  have hr : Regular κ o n (fun x z => F x (projH4 z)) := by
    intro t ht
    have he := h.reg t ht
    rw [← boost_proj] at he
    exact he.comp (f := fun q : ℝ × Vec4 => (q.1,projH4 q.2)) (0,boost κ t o) (contDiffAt_fst.prodMk
      (projH4CLM.contDiff.contDiffAt.comp _ contDiffAt_snd))
  refine ⟨hr,?_,?_⟩
  · filter_upwards [hp.tendsto.eventually h.base] with z hz
    intro t ht
    rw [boost_proj,hz t ht]
  · filter_upwards [hr.near,hp.tendsto.eventually h.signal,hp.tendsto.eventually h.reg.near]
      with z hz hs hreg
    rw [← hs,moment,moment]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold trace
    apply congrArg (Real.exp (-(d+μ)*t) * ·)
    have hd := variation_spec (hz.diff ht)
    simp only [boost_proj] at hd
    exact hd.unique (variation_spec (hreg.diff ht))

end Pair

end TruthMines.SubextremalKerrHorizonGluing.Pulse
