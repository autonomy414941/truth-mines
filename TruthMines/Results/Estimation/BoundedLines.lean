module

public import TruthMines.Results.Estimation.Smooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded functions with a vanishing higher derivative

Along a line, finite differences lower the order of the first
constant derivative. If a function is bounded and some derivative
is constant, its first derivative vanishes. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule


theorem line_formula {f : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt f a t) (t : ℝ) :
    f t = f 0 + t * a := by
  let g (s : ℝ) := f s - s * a
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hh := (h s).sub ((hasDerivAt_id' s).mul_const a)
    simpa [g, Pi.sub_def] using hh
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  unfold g at hh
  linarith

theorem bounded_derivatives (f : ℕ → ℝ → ℝ) (hf : ∀ n t, HasDerivAt (f n) (f (n + 1) t) t)
    {C : ℝ} (hb : ∀ t, |f 0 t| ≤ C) (k : ℕ) (hk : ∀ t, f k t = f k 0) :
    ∀ t, f 1 t = 0 := by
  induction k generalizing f C with
  | zero =>
    intro t
    have hh : HasDerivAt (f 0) 0 t := by
      rw [show f 0 = fun _ => f 0 0 from funext hk]
      exact hasDerivAt_const _ _
    exact (hf 0 t).unique hh
  | succ k ih =>
    have hc (s : ℝ) : f 1 s = f 1 0 := by
      let g (n : ℕ) (t : ℝ) := f n (t + s) - f n t
      have hd (n : ℕ) (t : ℝ) : HasDerivAt (g n) (g (n + 1) t) t := by
        have ha := (hf n (t + s)).comp t ((hasDerivAt_id' t).add_const s)
        rw [mul_one] at ha
        exact ha.sub (hf n t)
      have hh (t : ℝ) : |g 0 t| ≤ C + C :=
        (abs_sub _ _).trans (add_le_add (hb _) (hb _))
      have hz (t : ℝ) : HasDerivAt (g k) 0 t := by
        have he : g (k + 1) t = 0 := sub_eq_zero.mpr ((hk _).trans (hk _).symm)
        exact he ▸ hd k t
      have hm (t : ℝ) : g k t = g k 0 :=
        is_const_of_deriv_eq_zero (fun a => (hz a).differentiableAt) (fun a => (hz a).deriv) t 0
      simpa [g, sub_eq_zero] using ih g hd hh hm 0
    intro t
    rw [hc]
    by_contra hn
    have hl (s : ℝ) : HasDerivAt (f 0) (f 1 0) s := (hc s) ▸ hf 0 s
    let s := (C - f 0 0 + 1) / f 1 0
    have hs : s * f 1 0 = C - f 0 0 + 1 := div_mul_cancel₀ _ hn
    linarith [line_formula hl s, (le_abs_self _).trans (hb s)]

end TruthMines.Results.Estimation
