module

public import TruthMines.Results.RingSpinMoments.DiagonalChart
import Mathlib.Tactic.LinearCombination

/-! The coordinate profiles used on both rotation planes. The signed
variable s is half the difference of the inverted squared radii. -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


structure Profile (g P : ℝ → ℝ) (c : ℝ) where
  u : ℝ → ℝ
  d : ℝ → ℝ
  b : ℝ → ℝ
  u_smooth : ContDiff ℝ ∞ u
  d_smooth : ContDiff ℝ ∞ d
  b_smooth : ContDiff ℝ ∞ b
  root : u 0 = 0
  start : d 0 = c * g 0
  center : ∀ s, u s = s*d s - s^2*b s
  diagonal : ∀ᶠ s in 𝓝 0, s*d s^2 = c * quartic g (u s)
  slope : ∀ᶠ s in 𝓝 0, d s^3 = 4*c*P (u s)*deriv u s

lemma make_profile {g P : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ P) (hg0 : 0 < g 0)
    (hr : 4*P 0 = c*g 0^2) : Nonempty (Profile g P c) := by
  obtain ⟨D,hd,he⟩ := scale hg hp hg0
  have h0 := he.self_of_nhds
  have hD : D 0 = c*g 0 := by
    have dg := (hg.differentiable (by simp) 0).hasDerivAt
    unfold quartic at h0
    erw [((hasDerivAt_id' (0:ℝ)).mul dg).deriv] at h0
    apply mul_left_cancel₀ hg0.ne'
    linear_combination -h0 + hr
  have hn := mul_ne_zero hc hg0.ne'
  obtain ⟨u,hu,hu0,h⟩ := radius_inverse hc hg hd (by rw [hD]; exact hn) hg0.ne' he
  let d := D ∘ u
  have hs := hd.comp hu
  have hz : d 0 = c * g 0 := by simp only [d,Function.comp_apply,hu0,hD]
  have huStart : deriv u 0 = d 0 := by
    have h' := h.self_of_nhds.2
    rw [hu0,hD,mul_comm 4 c,mul_assoc c 4 _,hr] at h'
    rw [hz]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -h'
  obtain ⟨a,ha,ha0,hu'⟩ := smooth_remainder hu
  obtain ⟨b,hb,_,h'⟩ := smooth_remainder (hs.sub ha)
  refine ⟨⟨u,d,b,hu,hs,hb,hu0,hz,?_,h.mono (fun _ hx => hx.1),h.mono (fun _ hx => hx.2)⟩⟩
  intro s
  have hb' := h' s
  change d s - a s = d 0 - a 0 + s * b s at hb'
  rw [ha0,huStart] at hb'
  linear_combination hu' s + hu0 - s*hb'

end Chart

end TruthMines.Results.RingSpinMoments
