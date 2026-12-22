module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval averages for the three marginal tests

An interval of length zero is allowed and represents an atom.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Mix

open MeasureTheory Set intervalIntegral

def mean (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in (0:ℝ)..1, f (a + (b-a)*t)

theorem mean_continuous {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (mean f a) := by
  apply continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun b t => f (a+(b-a)*t)) _ 0 1
  unfold Function.uncurry
  fun_prop

theorem mean_width (f : ℝ → ℝ) (a b : ℝ) :
    (b-a)*mean f a b = ∫ t in a..b, f t := by
  simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,add_sub_cancel,add_sub_cancel_left,mean]
    using smul_integral_comp_add_mul (a:=0) (b:=1) f (b-a) a

theorem mean_swap (f : ℝ → ℝ) (a b : ℝ) : mean f a b = mean f b a := by
  by_cases he : a = b
  · rw [he]
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  rw [mean_width f b a,integral_symm]
  linarith only [mean_width f a b]

theorem mean_split {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (b-a)*mean f a b + (c-b)*mean f b c = (c-a)*mean f a c := by
  simp only [mean_width]
  exact integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem mean_shift (f : ℝ → ℝ) (u A : ℝ) :
    mean (fun t => f (u+t)) 0 A = mean f u (u+A) := by
  simp [mean]

/-- A test on an axis, with its own upper bound. -/
structure Axis where
  bound : ℝ
  f : ℝ → ℝ
  cont : Continuous f

def Axis.pre (F : Axis) := mean F.f 0

theorem Axis.cont_pre (F : Axis) : Continuous F.pre := mean_continuous F.cont 0

def Inside (F : Axis) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ F.bound

def OnPlane (F G H : Axis) (m x y z : ℝ) : Prop :=
  Inside F x ∧ Inside G y ∧ Inside H z ∧ x+y+z=m

def Bound (F G H : Axis) (m t : ℝ) : Prop :=
  ∀ x y z, OnPlane F G H m x y z → F.f x + G.f y + H.f z ≤ t

variable {F G H : Axis} {m t x y z a b c : ℝ}

theorem Bound.cycle (h : Bound F G H m t) : Bound G H F m t := by
  rintro y z x ⟨hy,hz,hx,he⟩
  linarith only [h x y z ⟨hx,hy,hz,by linarith⟩]

private theorem between {u : ℝ} (hx : Inside F x) (ha : Inside F a)
    (hu : u ∈ Icc (0:ℝ) 1) : Inside F (x+(a-x)*u) := by
  have hn := sub_nonneg.mpr hu.2
  exact ⟨by linarith only [mul_nonneg hx.1 hn,mul_nonneg ha.1 hu.1],
    by linarith only [mul_le_mul_of_nonneg_right hx.2 hn,mul_le_mul_of_nonneg_right ha.2 hu.1]⟩

theorem Bound.line (h : Bound F G H m t)
    (p : OnPlane F G H m x y z) (q : OnPlane F G H m a b c) :
    mean F.f x a + mean G.f y b + mean H.f z c ≤ t := by
  have hi (D : Axis) (l r : ℝ) :
      IntervalIntegrable (fun u => D.f (l+(r-l)*u)) volume 0 1 :=
    (D.cont.comp (show Continuous (fun u : ℝ => l+(r-l)*u) by fun_prop)).intervalIntegrable _ _
  unfold mean
  rw [← integral_add (hi F x a) (hi G y b),
    ← integral_add ((hi F x a).add (hi G y b)) (hi H z c)]
  have he : (∫ _ in (0:ℝ)..1, t) = t := by simp
  refine le_trans (integral_mono_on zero_le_one (((hi F x a).add (hi G y b)).add (hi H z c))
    intervalIntegrable_const ?_) he.le
  intro u hu
  obtain ⟨hx,hy,hz,ep⟩ := p
  obtain ⟨ha,hb,hc,eq⟩ := q
  exact h _ _ _ ⟨between hx ha hu,between hy hb hu,between hz hc hu,
    by linarith only [ep,congrArg (fun r : ℝ => r*u) ep,congrArg (fun r : ℝ => r*u) eq]⟩

end TruthMines.MetricVoting.ThreeTypes.Mix

end
