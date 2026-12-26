module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseAlgebra

/-!
# Elementary operations and identities for stationary germs
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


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
