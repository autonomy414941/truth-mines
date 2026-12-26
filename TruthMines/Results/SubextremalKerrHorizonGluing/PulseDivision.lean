module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseBalance

/-!
# Reciprocal fields and division in weighted moments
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


end TruthMines.SubextremalKerrHorizonGluing.Pulse
