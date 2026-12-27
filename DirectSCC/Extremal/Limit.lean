module

public import DirectSCC.Extremal.Radial
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Asymptotic gain for every choice of normal launch direction -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Extremal

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {ι : Type*} {l : Filter ι} {r R e B U v : ι → ℝ} {u C : ℝ}

lemma squeeze_bounded {x y : ι → ℝ} (hx : Tendsto x l (𝓝 0))
    (hy : ∀ᶠ t in l, |y t| ≤ C) : Tendsto (fun t => x t * y t) l (𝓝 0) := by
  have hb : ∀ᶠ t in l, |x t*y t| ≤ |x t| * C := by
    filter_upwards [hy] with t h
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hz : Tendsto (fun t => |x t| * C) l (𝓝 0) := by simpa using hx.abs.mul_const C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => -(|x t| * C))
    (by simpa using hz.neg) hz
  · exact hb.mono fun _ h => (abs_le.mp h).1
  · exact hb.mono fun _ h => (abs_le.mp h).2

/-- Extremal advanced time as a function of retarded time and radius. -/
def advanced (r w : ℝ) := w + 2 * (r + 2 * Real.log (1-r) + 2 / (1-r))

theorem radius_limit (hr : Tendsto r l (𝓝 1)) (hi : ∀ᶠ t in l, r t < 1)
    (hR : ∀ᶠ t in l, |R t - advanced (r t) 0| ≤ C) :
    Tendsto (fun t => (1-r t)*R t) l (𝓝 4) := by
  have hd : Tendsto (fun t => 1-r t) l (𝓝 0) := by simpa using hr.const_sub 1
  have hlog : Tendsto (fun t => (1-r t) * Real.log (1-r t)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hd
  have hb := squeeze_bounded hd (y := fun t => R t - advanced (r t) 0) hR
  have ht := ((hb.add ((hd.mul hr).mul_const 2)).add (hlog.mul_const 4)).add_const 4
  simp only [zero_mul, zero_add] at ht
  apply ht.congr'
  filter_upwards [hi] with t ht
  have hn : 1-r t ≠ 0 := (sub_pos.mpr ht).ne'
  unfold advanced
  field_simp
  ring

/-- The bounded part of the received energy at unit stationary energy is v.
    The coefficient of the singular term is the radial component of the receiver. -/
def normalized (r R B U e v : ℝ) :=
  (v + U * (2*(r^2+1)/(1-r)^2 - inward r B)) / (e*R^2)

theorem frequency_limit (hr : Tendsto r l (𝓝 1)) (hi : ∀ᶠ t in l, r t < 1)
    (hb : ∀ᶠ t in l, B t ∈ Icc (0:ℝ) 1)
    (hR : ∀ᶠ t in l, |R t - advanced (r t) 0| ≤ C)
    (hU : Tendsto U l (𝓝 u)) (he : Tendsto e l (𝓝 1))
    {K : ℝ} (hv : ∀ᶠ t in l, |v t| ≤ K) :
    Tendsto (fun t => normalized (r t) (R t) (B t) (U t) (e t) (v t)) l (𝓝 (u/4)) := by
  have hd : Tendsto (fun t => (1-r t)^2) l (𝓝 0) := by
    simpa using (hr.const_sub 1).pow 2
  have hP : ∀ᶠ t in l, |inward (r t) (B t)| ≤ 1 := by
    filter_upwards [hb, hr.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht h
    obtain ⟨h1,h2⟩ := bound_inward h ht.1 ht.2
    rw [abs_of_nonneg h1]
    nlinarith [mul_nonneg (sq_nonneg (r t)) h1]
  have hp := squeeze_bounded hd (y := fun t => inward (r t) (B t)) hP
  have hnum := (squeeze_bounded hd hv).add (hU.mul ((((hr.pow 2).add_const 1).const_mul 2).sub hp))
  have hden := he.mul ((radius_limit hr hi hR).pow 2)
  have hq := hnum.div hden (by norm_num)
  rw [show ((0:ℝ) + u * (2*(1^2+1)-0))/(1*4^2) = u/4 by ring] at hq
  apply hq.congr'
  filter_upwards [hi] with t ht
  have hn := pow_ne_zero 2 (sub_pos.mpr ht).ne'
  unfold normalized
  simp only [Pi.div_apply]
  rw [mul_pow, mul_left_comm (e t)]
  rw [show
        (1-r t)^2 * v t + U t * (2*(r t^2+1)-(1-r t)^2 * inward (r t) (B t)) =
        (1-r t)^2 * (v t + U t * (2*(r t^2+1)/(1-r t)^2 - inward (r t) (B t))) by
          field_simp]
  rw [mul_div_mul_left _ _ hn]

end TruthMines.Results.StrongCosmicCensorship.Direct.Extremal
