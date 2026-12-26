module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TwoPulses

/-!
# Moment of a compact incident field on the interior of the pulse window
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


structure Central (o : Vec4) : Prop extends Center o where
  close : |o 1 - 1| < 1/8

variable {o z : Vec4} {κ μ d : ℝ} {G : Family} {g : Vec4 → ℝ}
    {f : Waveform} {p : Pt2 → ℝ}

lemma Central.near_time (h : Central o) : ∀ᶠ z in 𝓝 o, |z 1 - 1| < 1/8 :=
  (((coordCLM4 1).continuous.sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds h.close))

lemma Central.around (h : Central o) : ∀ᶠ z in 𝓝 o, z 0 = 0 → Central z := by
  filter_upwards [h.near_time,h.near_face] with z hz hc h₀
  exact ⟨hc h₀,hz⟩

def Incident (d : ℝ) (f : Waveform) (p : Pt2 → ℝ) (G : Family) : Prop :=
  ∀ w ∈ strip, w 0 = 0 → variation G w =
    Real.exp (d*(w 1-1)) * f (w 1-1) * p (w 2,w 3)

lemma Incident.measure (h : Incident d f p G) (hz : Central z) (κ μ : ℝ) :
    moment κ (d+μ) G z =
      Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3) := by
  let s := z 1-1
  calc
    _ = Real.exp (d*s) * (∫ t in (-(1/4):ℝ)..1/4,
        Real.exp (-μ*t)*f (t+s)) * p (z 2,z 3) := by
      rw [moment,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [trace,h _ (orbit_mem κ hz.near.self_of_nhds.1 ht)
        (by simp [boost_apply,hz.face])]
      simp only [boost_apply,mkVec4_one,mkVec4_two,mkVec4_three,
        show z 1 + t - 1 = t+s by dsimp [s]; ring]
      have he : Real.exp (-(d+μ)*t) * Real.exp (d*(t+s)) =
          Real.exp (d*s) * Real.exp (-μ*t) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      simp only [← mul_assoc,he]
    _ = _ := by
      rw [f.L_translate μ s hz.close,← mul_assoc,← Real.exp_add,add_mul]

lemma Reading.incident (a : Reading κ o d G g) (ho : Central o) (h : Incident d f p G)
    (μ : ℝ) :
    Pair κ μ o 3 d G g (fun z => Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3)) := by
  have hs := (a.pair μ).extend ho.face a.proj (v :=
    fun z => Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3))
    (ho.around.mono fun _ hz hz' => h.measure (hz hz') κ μ)
  exact hs.response fun z => by simp

lemma Reading.unforced (a : Reading κ o d G g) (ho : Central o) (h : Incident d f p G)
    (hz : f.L μ = 0) :
    Pair κ μ o 3 d G g (fun _ => 0) := by
  simpa only [hz,mul_zero,zero_mul] using a.incident ho h μ

lemma Reading.silent (a : Reading κ o d G g) (ho : Central o)
    (hz : ∀ w ∈ strip, w 0 = 0 → variation G w = 0) (μ : ℝ) :
    Pair κ μ o 3 d G g (fun _ => 0) := by
  have he : Incident d Waveform.seed (fun _ => 0) G := by
    intro w hw h₀
    rw [hz w hw h₀,mul_zero]
  simpa only [mul_zero] using a.incident ho he μ


end TruthMines.SubextremalKerrHorizonGluing.Pulse
