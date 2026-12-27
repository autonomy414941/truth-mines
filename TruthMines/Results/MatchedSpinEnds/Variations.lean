module

public import TruthMines.Results.MatchedSpinEnds.Characters
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! First and second variations along rays in the tensor arguments. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}

def quad (f : E → ℂ) (v : E) : ℂ := fderiv ℝ (fderiv ℝ f) 0 v v

lemma quad_ray (hf : ContDiff ℝ 2 f) (v : E) :
    deriv (deriv (fun t : ℝ => f (t • v))) 0 = quad f v := by
  have hh := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hd : deriv (fun t : ℝ => f (t • v)) =
      fun t => fderiv ℝ f (t • v) v := by
    funext t
    have hs := (((hf.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const v)).deriv
    simpa [Function.comp_def] using hs
  have hp := (((hh _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).smul_const v)).clm_apply (hasDerivAt_const (0:ℝ) v)).deriv
  rw [hd]
  simpa [Function.comp_def, quad] using hp

lemma first_zero {v x : E} (hf : Differentiable ℝ f)
    (h : ∀ t : ℝ, f (x + t • v) = 0) : fderiv ℝ f x v = 0 := by
  have eq := scalar_along hf x v
  rw [show (fun t : ℝ => f (x + t • v)) = fun _ => 0 from funext h] at eq
  exact eq.unique (hasDerivAt_const _ _)

lemma even_zero {v x : E} (hf : Differentiable ℝ f)
    (h : ∀ t : ℝ, f (x + t • v) = f (x + t • (-v))) :
    fderiv ℝ f x v = 0 := by
  have hd := scalar_along hf x v
  rw [show (fun t : ℝ => f (x + t • v)) = _ from funext h] at hd
  have hx := hd.unique (scalar_along hf x (-v))
  rw [map_neg] at hx
  have he := (two_mul _).trans (eq_neg_iff_add_eq_zero.mp hx)
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

lemma quad_zero (hf : ContDiff ℝ 2 f) {v w : E}
    (hv : ∀ t : ℝ, f (t • v) = 0) (hw : ∀ t : ℝ, f (t • w) = 0)
    (hs : ∀ t : ℝ, f (t • (v+w)) = f (t • (v-w))) :
    quad f (v+w) = 0 := by
  have zero (x : E) (hx : ∀ t : ℝ, f (t • x) = 0) : quad f x = 0 := by
    rw [← quad_ray hf, show (fun t : ℝ => f (t • x)) = fun _ => 0 from funext hx]
    simp
  have h := congrArg (fun g : ℝ → ℂ => deriv (deriv g) 0) (funext hs)
  change deriv (deriv _) 0 = deriv (deriv _) 0 at h
  rw [quad_ray hf, quad_ray hf] at h
  have he : quad f (v+w) + quad f (v-w) = 2*(quad f v + quad f w) := by
    simp only [quad, map_add, map_sub, _root_.add_apply, _root_.sub_apply, two_mul]
    abel
  rw [← h, zero v hv, zero w hw, add_zero, mul_zero, ← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

end TruthMines.Results.MatchedSpinEnds
