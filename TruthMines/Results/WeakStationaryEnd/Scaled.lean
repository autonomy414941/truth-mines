module

public import TruthMines.Results.WeakStationaryEnd.Statement
public import TruthMines.Results.StationaryPrehorizonClosure.Differentiated
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # First jets in the moving radial scale

A degree-zero field approaches a constant with vanishing scaled first
derivatives. For a connection coefficient we use degree one, extracting
one factor of the radius before taking the limit.
-/

abbrev Scalar := Vec4 → ℝ

structure Scale {ι : Type*} (l : Filter ι) where
  p : ι → Vec4
  r : ι → ℝ

variable {ι : Type*} {l : Filter ι} {s : Scale l}

structure Jet (s : Scale l) (n : ℕ) (w : Scalar) (u : ℝ) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ ∞ w (s.p i)
  val : Tendsto (fun i => s.r i ^ n * w (s.p i)) l (𝓝 u)
  slope : ∀ j, Tendsto (fun i => s.r i ^ (n+1) * part j w (s.p i)) l (𝓝 0)

namespace Jet

variable {a b : ℝ} {f g : Scalar} {n m : ℕ} (hf : Jet s n f a)

theorem val0 (h : Jet s 0 f a) : Tendsto (fun i => f (s.p i)) l (𝓝 a) := by
  simpa using h.val

theorem val1 (h : Jet s 1 f a) : Tendsto (fun i => s.r i * f (s.p i)) l (𝓝 a) := by
  simpa using h.val

theorem slope0 (h : Jet s 0 f a) (j : Jx) :
    Tendsto (fun i => s.r i * part j f (s.p i)) l (𝓝 0) := by
  simpa using h.slope j

include hf

theorem diff : ∀ᶠ i in l, DifferentiableAt ℝ f (s.p i) :=
  hf.smooth.mono fun _ h => h.differentiableAt (by simp)

theorem congr (he : ∀ᶠ i in l, g =ᶠ[𝓝 (s.p i)] f) : Jet s n g a := by
  refine ⟨?_, hf.val.congr' ?_, fun j => (hf.slope j).congr' ?_⟩
  · filter_upwards [hf.smooth, he] with i hi he using hi.congr_of_eventuallyEq he
  · filter_upwards [he] with i hi using congrArg (s.r i ^ n * ·) hi.eq_of_nhds.symm
  · filter_upwards [he] with i hi using congrArg (s.r i ^ (n+1) * ·) (part_eq hi j).symm

theorem neg : Jet s n (fun p => -f p) (-a) := by
  refine ⟨hf.smooth.mono fun _ h => h.neg, ?_, fun j => ?_⟩
  · simpa using hf.val.neg
  · simpa [part, pderiv4, fderiv_fun_neg] using (hf.slope j).neg

theorem add (hg : Jet s n g b) : Jet s n (fun p => f p + g p) (a + b) := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2, ?_, fun j => ?_⟩
  · simpa [mul_add] using hf.val.add hg.val
  · have ht := (hf.slope j).add (hg.slope j)
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [hf.diff, hg.diff] with i h k
    rw [part_add h k, mul_add]

theorem sub (hg : Jet s n g b) : Jet s n (fun p => f p - g p) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hg : Jet s m g b) : Jet s (n+m) (fun p => f p * g p) (a*b) := by
  refine ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.mul h.2, ?_, fun j => ?_⟩
  · apply (hf.val.mul hg.val).congr
    intro i
    rw [pow_add]
    ring
  · have ht := ((hf.slope j).mul hg.val).add (hf.val.mul (hg.slope j))
    rw [zero_mul, mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [hf.diff, hg.diff] with i h k
    rw [part_mul h k]
    simp only [pow_add, pow_one]
    ring

theorem div (hg : Jet s 0 g b) (hb : b ≠ 0) :
    Jet s n (fun p => f p / g p) (a / b) := by
  have hu : ∀ᶠ i in l, g (s.p i) ≠ 0 :=
    hg.val0.eventually (eventually_ne_nhds hb)
  refine ⟨?_, ?_, fun j => ?_⟩
  · filter_upwards [hf.smooth, hg.smooth, hu] with i h k u using h.div k u
  · apply (hf.val.div hg.val0 hb).congr
    intro i
    rw [Pi.div_apply, mul_div_assoc]
  · have ht := (((hf.slope j).mul hg.val0).sub (hf.val.mul (hg.slope0 j))).div
      (hg.val0.pow 2) (pow_ne_zero _ hb)
    rw [zero_mul, mul_zero, sub_zero, zero_div] at ht
    apply ht.congr'
    filter_upwards [hf.smooth, hg.smooth, hg.diff, hu] with i h k' k u
    have hq : DifferentiableAt ℝ (fun y => f y / g y) (s.p i) := (h.div k' u).differentiableAt (by simp)
    have hm := part_mul hq k j
    have hh : (fun y => f y / g y * g y) =ᶠ[𝓝 (s.p i)] f := by
      filter_upwards [k.continuousAt.eventually (eventually_ne_nhds u)] with x hx
      exact div_mul_cancel₀ _ hx
    rw [part_eq hh j] at hm
    simp only [Pi.div_apply, pow_succ]
    field_simp at hm ⊢
    linear_combination s.r i ^ n * s.r i * hm

omit hf in
theorem sqrt (h : Jet s 0 f a) (ha : 0 < a) : Jet s 0 (fun p => √(f p)) (√a) := by
  have hu : ∀ᶠ i in l, 0 < f (s.p i) := h.val0.eventually (lt_mem_nhds ha)
  refine ⟨?_, ?_, fun j => ?_⟩
  · filter_upwards [h.smooth, hu] with i hi hp using hi.sqrt hp.ne'
  · simpa using h.val0.sqrt
  · have hp := Real.sqrt_pos.mpr ha
    have ht := (h.slope0 j).div (tendsto_const_nhds.mul h.val0.sqrt)
      (show (2:ℝ) * √a ≠ 0 by positivity)
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [h.diff, hu] with i hi hi'
    have hd := hi.hasFDerivAt.sqrt hi'.ne'
    simp only [part, pderiv4, hd.fderiv, Pi.div_apply, smul_apply,
      smul_eq_mul, zero_add, pow_one]
    have := Real.sqrt_pos.mpr hi'
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
    ring

end Jet
end TruthMines.Results.WeakStationaryEnd
