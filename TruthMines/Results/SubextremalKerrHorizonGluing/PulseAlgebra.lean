module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulsePair

/-!
# Algebra of stationary backgrounds and frequency shifts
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


end TruthMines.SubextremalKerrHorizonGluing.Pulse
