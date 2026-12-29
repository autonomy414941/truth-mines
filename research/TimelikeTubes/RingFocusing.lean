import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A triple-zero obstruction for the exact cleared angular potential in Rings.md.
The fourth degree polynomial incorporates an arbitrary constant separation level.
The geodesic and index arguments reducing the problem to this polynomial are on paper.
-/

open Filter Topology

namespace RingFocusing
noncomputable section

structure Quartic where
  c₄ : ℝ
  c₃ : ℝ
  c₂ : ℝ
  c₁ : ℝ
  c₀ : ℝ

namespace Quartic

def eval (q : Quartic) (z : ℝ) : ℝ :=
  q.c₄*z^4 + q.c₃*z^3 + q.c₂*z^2 + q.c₁*z + q.c₀

def hom (q : Quartic) (w t : ℝ) : ℝ :=
  q.c₄*w^4 + q.c₃*w^3*t + q.c₂*w^2*t^2 + q.c₁*w*t^3 + q.c₀*t^4

def slope (q : Quartic) (x : ℝ) : ℝ :=
  4*q.c₄*x^3 + 3*q.c₃*x^2 + 2*q.c₂*x + q.c₁

def curvature (q : Quartic) (x : ℝ) : ℝ :=
  12*q.c₄*x^2 + 6*q.c₃*x + 2*q.c₂

theorem first (q : Quartic) (x : ℝ) : deriv q.eval x = q.slope x := by
  have h := hasDerivAt_id' x
  have r₄ := (h.fun_pow 4).const_mul q.c₄
  have r₃ := (h.fun_pow 3).const_mul q.c₃
  have r₂ := (h.fun_pow 2).const_mul q.c₂
  have r₁ := h.const_mul q.c₁
  have r := ((((r₄.fun_add r₃).fun_add r₂).fun_add r₁).fun_add (hasDerivAt_const x q.c₀)).deriv
  change deriv q.eval x = _ at r
  rw [r]
  unfold slope
  norm_num
  ring

theorem second (q : Quartic) (x : ℝ) : deriv (deriv q.eval) x = q.curvature x := by
  rw [show deriv q.eval = q.slope from funext (first q)]
  have h := hasDerivAt_id' x
  have r₃ := (h.fun_pow 3).const_mul (4*q.c₄)
  have r₂ := (h.fun_pow 2).const_mul (3*q.c₃)
  have r₁ := h.const_mul (2*q.c₂)
  have r := (((r₃.fun_add r₂).fun_add r₁).fun_add (hasDerivAt_const x q.c₁)).deriv
  change deriv q.slope x = _ at r
  rw [r]
  unfold curvature
  norm_num
  ring

theorem split (q : Quartic) (x : ℝ)
    (h₀ : q.eval x = 0) (h₁ : deriv q.eval x = 0) (h₂ : deriv (deriv q.eval) x = 0) :
    ∃ m r : ℝ, ∀ w t : ℝ, q.hom w t = (w - x*t)^3 * (m*w + r*t) := by
  rw [first] at h₁
  rw [second] at h₂
  refine ⟨q.c₄, q.c₃ + 3*x*q.c₄, ?_⟩
  intro w t
  calc
    q.hom w t = q.eval x*t^4 + q.slope x*(w-x*t)*t^3 +
        q.curvature x/2*(w-x*t)^2*t^2 + (w-x*t)^3*(q.c₄*w + (q.c₃+3*x*q.c₄)*t) := by
      unfold hom eval slope curvature
      ring
    _ = _ := by rw [h₀, h₁, h₂]; ring

end Quartic

/-- Cleared polynomial ν G (𝓧 − c), including the extremal case b = a. -/
def cleared (a b u v c : ℝ) : Quartic :=
  let l := a+b
  let n := a*b
  let d := 1-n
  let p := (d^2-l^2)*(1+n)
  let h := l*(1+2*n-3*n^2-l^2)
  let r₀ := 4*n*l^2*u*v - p*v^2 - n*c
  let r₁ := 2*n*l*(l^2+n^2-1)*u*v - h*v^2 - n*c*l
  let r₂ := -n^2*c
  ⟨-n^2*d*(l^2+n^2-1)*u^2 - r₂,
    n*l*(1-3*n^2+2*n^3-l^2)*u^2 - r₁,
    n*p*u^2 + r₂ - r₀,
    n*l*(d^2+l^2)*u^2 + r₁,
    2*n*l^2*u^2 + r₀⟩

theorem leftValue (a b u v c : ℝ) :
    (cleared a b u v c).hom (-1) 1 = a*b*(1-a)^2*(1-b)^2*(1-a*b)^2*u^2 := by
  unfold cleared Quartic.hom
  dsimp
  ring

theorem rightValue (a b u v c : ℝ) :
    (cleared a b u v c).hom 1 1 = a*b*(1+a)^2*(1+b)^2*(1-a*b)^2*u^2 := by
  unfold cleared Quartic.hom
  dsimp
  ring

theorem poleValue (a b u v c : ℝ) :
    (cleared a b u v c).hom (-1) a =
      -(a*b*(1-a^2)*(1-b^2)*(a*(a+b)*u+(1+a^2)*v)^2) := by
  unfold cleared Quartic.hom
  dsimp
  ring

theorem noTriple {a b u v x : ℝ} (c : ℝ)
    (ha : 0 < a) (hA : a < 1) (hb : 0 < b) (hB : b < 1)
    (hx : -1 < x) (hX : x < 1) (huv : u ≠ 0 ∨ v ≠ 0) :
    ¬ ((cleared a b u v c).eval x = 0 ∧
      deriv (cleared a b u v c).eval x = 0 ∧
      deriv (deriv (cleared a b u v c).eval) x = 0) := by
  rintro ⟨h₀, h₁, h₂⟩
  obtain ⟨m, r, he⟩ := Quartic.split _ _ h₀ h₁ h₂
  have hm := he (-1) 1
  have hp := he 1 1
  have ht := he (-1) a
  rw [leftValue] at hm
  rw [rightValue] at hp
  rw [poleValue] at ht
  have hma : 0 < 1 - a := sub_pos.mpr hA
  have hmb : 0 < 1 - b := sub_pos.mpr hB
  have hmn : 0 < 1 - a*b := by nlinarith only [ha, hma, hmb]
  have hsa : 0 < 1 - a^2 := by nlinarith only [ha, hA]
  have hsb : 0 < 1 - b^2 := by nlinarith only [hb, hB]
  have nm : (-1 - x*1)^3 < 0 := by
    have p : 0 < (1+x)^3 := pow_pos (by linarith only [hx]) _
    linarith only [p]
  have np : 0 < (1 - x*1)^3 := pow_pos (by linarith only [hX]) _
  have nt : (-1 - x*a)^3 < 0 := by
    have p : 0 < (1+x*a)^3 := pow_pos (by nlinarith only [ha,hA,hx]) _
    linarith only [p]
  have lp : 0 ≤ m+r := by
    by_contra! h
    have h' := mul_neg_of_pos_of_neg np (show m*1+r*1 < 0 by linarith only [h])
    rw [← hp] at h'
    exact h'.not_ge (by positivity)
  have lt : 0 ≤ -m+r*a := by
    by_contra! h
    have h' := mul_pos_of_neg_of_neg nt (show m*(-1)+r*a < 0 by linarith only [h])
    rw [← ht] at h'
    exact h'.not_ge (neg_nonpos.mpr (by positivity))
  have lm : m*(-1)+r*1 ≤ 0 := by
    by_contra! h
    have h' := mul_neg_of_neg_of_pos nm h
    rw [← hm] at h'
    exact h'.not_ge (by positivity)
  have w₁ := mul_nonneg hma.le lp
  have w₂ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+a by positivity) lm
  have heq : m*(-1)+r*a = 0 := by linarith only [lt, w₁, w₂]
  have hem : m*(-1)+r*1 = 0 := by
    by_contra h
    have hs := mul_neg_of_pos_of_neg (show 0 < 1+a by positivity) (lt_of_le_of_ne lm h)
    linarith only [hs, lt, w₁]
  rcases eq_or_ne u 0 with h | h
  · have hv := huv.resolve_left (not_not.mpr h)
    rw [h, heq, mul_zero] at ht
    have hpos : 0 < a*b*(1-a^2)*(1-b^2)*(a*(a+b)*0+(1+a^2)*v)^2 := by
      simp only [mul_zero, zero_add]
      positivity
    linarith only [ht, hpos]
  · rw [hem, mul_zero] at hm
    exact (show 0 < a*b*(1-a)^2*(1-b)^2*(1-a*b)^2*u^2 by positivity).ne' hm

def divisor (a b : ℝ) : Quartic :=
  ⟨-(a*b)^2, -(a+b)*(a*b), a*b*(a*b-1), a*b*(a+b), a*b⟩

def angular (a b u v : ℝ) (x : ℝ) : ℝ :=
  (cleared a b u v 0).eval x / (divisor a b).eval x

theorem polynomial_identity (a b u v c x : ℝ) :
    (cleared a b u v c).eval x =
    (cleared a b u v 0).eval x - c*(divisor a b).eval x := by
  unfold Quartic.eval cleared divisor
  dsimp
  ring

theorem divisor_eval (a b x : ℝ) :
    (divisor a b).eval x = a*b*(1-x^2)*(1+a*x)*(1+b*x) := by
  unfold Quartic.eval divisor
  dsimp
  ring

theorem differentiable (q : Quartic) (x : ℝ) : DifferentiableAt ℝ q.eval x := by
  unfold Quartic.eval
  fun_prop

theorem differentiable_deriv (q : Quartic) (x : ℝ) :
    DifferentiableAt ℝ (deriv q.eval) x := by
  rw [show deriv q.eval = q.slope from funext (Quartic.first q)]
  unfold Quartic.slope
  fun_prop

private theorem product_jet (p q : Quartic) (f : ℝ → ℝ) (x : ℝ)
    (h : ∀ᶠ t in nhds x, p.eval t = q.eval t * (f t - f x))
    (hd : ∀ᶠ t in nhds x, DifferentiableAt ℝ f t)
    (hf : DifferentiableAt ℝ (deriv f) x)
    (h₁ : deriv f x = 0) (h₂ : deriv (deriv f) x = 0) :
    p.eval x = 0 ∧ deriv p.eval x = 0 ∧ deriv (deriv p.eval) x = 0 := by
  have heq : p.eval =ᶠ[nhds x] (fun t => q.eval t * (f t - f x)) := h
  have hdeq : deriv p.eval =ᶠ[nhds x]
      (fun t => deriv q.eval t * (f t - f x) + q.eval t * deriv f t) := by
    filter_upwards [heq.deriv, hd] with t hdt hft
    rw [hdt]
    exact ((differentiable q t).hasDerivAt.fun_mul (hft.hasDerivAt.sub_const (f x))).deriv
  have hp := heq.eq_of_nhds
  have hp' := hdeq.eq_of_nhds
  simp only [sub_self, mul_zero, h₁, add_zero] at hp hp'
  refine ⟨hp, hp', ?_⟩
  rw [hdeq.deriv_eq]
  have hu := (differentiable_deriv q x).hasDerivAt.fun_mul
    (hd.self_of_nhds.hasDerivAt.sub_const (f x))
  have hv := (differentiable q x).hasDerivAt.fun_mul hf.hasDerivAt
  simpa only [sub_self, mul_zero, h₁, h₂, add_zero] using (hu.fun_add hv).deriv

private theorem ratio_deriv_diff (p q : Quartic) (x : ℝ) (hne : q.eval x ≠ 0) :
    DifferentiableAt ℝ (deriv (fun t => p.eval t / q.eval t)) x := by
  have heq : deriv (fun t => p.eval t / q.eval t) =ᶠ[nhds x]
      (fun t => (deriv p.eval t * q.eval t - p.eval t * deriv q.eval t) / q.eval t ^ 2) := by
    filter_upwards [(differentiable q x).continuousAt.eventually_ne hne] with t ht
    exact ((differentiable p t).hasDerivAt.div (differentiable q t).hasDerivAt ht).deriv
  have h := (((differentiable_deriv p x).mul (differentiable q x)).sub
    ((differentiable p x).mul (differentiable_deriv q x))).div
    ((differentiable q x).pow 2) (pow_ne_zero _ hne)
  exact h.congr_of_eventuallyEq heq

/-- No critical point of the separated angular rational function is degenerate. -/
theorem angular_nondegenerate {a b u v x : ℝ}
    (ha : 0 < a) (hA : a < 1) (hb : 0 < b) (hB : b < 1)
    (hx : -1 < x) (hX : x < 1) (huv : u ≠ 0 ∨ v ≠ 0)
    (h₁ : deriv (angular a b u v) x = 0) :
    deriv (deriv (angular a b u v)) x ≠ 0 := by
  intro h₂
  have hp : (divisor a b).eval x ≠ 0 := by
    rw [divisor_eval]
    have h₃ : 0 < 1-x^2 := by nlinarith only [hx, hX]
    have h₄ : 0 < 1+a*x := by nlinarith only [ha, hA, hx]
    have h₅ : 0 < 1+b*x := by nlinarith only [hb, hB, hx]
    positivity
  have he := (differentiable _ x).continuousAt.eventually_ne hp
  apply noTriple (angular a b u v x) ha hA hb hB hx hX huv
  apply product_jet _ (divisor a b) (angular a b u v) x _ _
    (ratio_deriv_diff (cleared a b u v 0) (divisor a b) x hp) h₁ h₂
  · filter_upwards [he] with t ht
    rw [polynomial_identity, mul_sub, mul_comm _ (angular a b u v x)]
    unfold angular
    rw [mul_div_cancel₀ _ ht]
  · filter_upwards [he] with t ht
    exact (differentiable _ t).div (differentiable _ t) ht

end
end RingFocusing
