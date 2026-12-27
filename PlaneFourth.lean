module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Combining three correlated orientations in a fourth moment

There is no independence hypothesis. The diagonal and mixed bounds
apply to the law on two replicas. The second statement collects the
four slab bounds using ordered pairs.
-/

@[expose] public section
namespace PlaneFourth
open Real MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem moment {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Integrable (fun x => X x ^ 2) μ)
    (hy : Integrable (fun x => Y x ^ 2) μ)
    (hz : Integrable (fun x => (X x + Y x) ^ 2) μ)
    (h : (∫ x, X x ^ 2 ∂μ) ≤ a^2) (k : (∫ x, Y x ^ 2 ∂μ) ≤ b^2) :
    (∫ x, (X x + Y x)^2 ∂μ) ≤ (a+b)^2 := by
  have go (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (u : a ≤ s) (v : b ≤ t) :
      (∫ x, (X x + Y x)^2 ∂μ) ≤ (s+t)^2 := by
    have h1 := h.trans (pow_le_pow_left₀ ha u 2)
    have h2 := k.trans (pow_le_pow_left₀ hb v 2)
    apply le_of_mul_le_mul_left _ (mul_pos hs ht)
    calc
      _ = ∫ x, s*t*(X x+Y x)^2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, t*(s+t)*X x^2+s*(s+t)*Y x^2 ∂μ := by
        refine integral_mono (hz.const_mul _) ((hx.const_mul _).add (hy.const_mul _)) ?_
        exact fun x => by nlinarith only [sq_nonneg (t*X x-s*Y x)]
      _ ≤ t*(s+t)*s^2+s*(s+t)*t^2 := by
        rw [integral_add (hx.const_mul _) (hy.const_mul _), integral_const_mul,
          integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => ∫ x, (X x+Y x)^2 ∂μ)
    (g := fun e => (a+e+(b+e))^2) (b := nhdsWithin 0 (Set.Ioi 0))
    tendsto_const_nhds
  · have h0 : Filter.Tendsto (fun e : ℝ => (a+e+(b+e))^2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a+0+(b+0))^2)) :=
      (by fun_prop : Continuous (fun e : ℝ => (a+e+(b+e))^2)).continuousWithinAt
    simpa using h0
  · filter_upwards [self_mem_nhdsWithin] with e he
    have : (0:ℝ) < e := he
    exact go (a+e) (b+e) (by positivity) (by positivity) (by linarith) (by linarith)

def diag (x y z : ℝ) := x^4+y^4+z^4
def pairs (x y z : ℝ) := x^2*y^2+y^2*z^2+z^2*x^2

theorem cross (x y z : ℝ) :
    (2*(x*y+y*z+z*x))^2 ≤ 12*pairs x y z := by
  unfold pairs
  linarith only [sq_nonneg (x*y-y*z),sq_nonneg (x*y-z*x),sq_nonneg (y*z-z*x)]

theorem orientations {f g h : Ω → ℝ} {F C : ℝ} (hf : 0 ≤ F) (hc : 0 ≤ C)
    (hd : Integrable (fun x => diag (f x) (g x) (h x)) μ)
    (hp : Integrable (fun x => pairs (f x) (g x) (h x)) μ)
    (mf : Measurable f) (mg : Measurable g) (mh : Measurable h)
    (ht : Integrable (fun x => (f x+g x+h x)^4) μ)
    (h1 : (∫ x, diag (f x) (g x) (h x) ∂μ) ≤ 3*F)
    (h2 : (∫ x, pairs (f x) (g x) (h x) ∂μ) ≤ 3*C) :
    (∫ x, (f x+g x+h x)^4 ∂μ) ≤ (√(3*F+6*C)+6*√C)^2 := by
  let X := fun x => f x^2+g x^2+h x^2
  let Y := fun x => 2*(f x*g x+g x*h x+h x*f x)
  have e : (fun x => (f x+g x+h x)^4) = fun x => (X x + Y x)^2 := by
    funext x
    dsimp [X,Y]
    ring
  have u : (fun x => X x^2) =
      fun x => diag (f x) (g x) (h x)+2*pairs (f x) (g x) (h x) := by
    funext x
    dsimp [X,diag,pairs]
    ring
  rw [e] at ht ⊢
  have ix : Integrable (fun x => X x^2) μ := by
    rw [u]
    exact hd.add (hp.const_mul _)
  have iy : Integrable (fun x => Y x^2) μ := by
    have meas : AEStronglyMeasurable (fun x => Y x^2) μ := by
      apply Measurable.aestronglyMeasurable
      dsimp [Y]
      fun_prop
    apply (hp.const_mul 12).mono' meas
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact cross _ _ _
  apply moment (by positivity) (by positivity) ix iy ht
  · rw [u,integral_add hd (hp.const_mul _),integral_const_mul,sq_sqrt (by positivity)]
    linarith
  · calc
      _ ≤ ∫ x, 12*pairs (f x) (g x) (h x) ∂μ :=
        integral_mono iy (hp.const_mul _) (fun x => cross _ _ _)
      _ ≤ _ := by
        rw [integral_const_mul,mul_pow,sq_sqrt hc]
        linarith

end PlaneFourth
