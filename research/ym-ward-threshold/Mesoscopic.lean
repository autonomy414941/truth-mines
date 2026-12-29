import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Curvature comparison on growing boxes

These algebraic lemmas complement the proofs in mesoscopic.tex.
The coupling, operator evolution and convergence arguments are
analytic and are not formalized here.
-/

set_option autoImplicit false
noncomputable section
namespace Mesoscopic

/-- Repeated sum over the slots selected in a multilinear path. -/
theorem path_sum {D b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1),
        (2*D^2)^k * (1/b)^k * (Nat.choose n k : ℝ) =
       (1+2*D^2/b)^n := by
  rw [add_comm (1:ℝ), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_pow, one_pow, mul_one]
  have h : 2*D^2 * (1/b) = 2*D^2/b := by field_simp
  rw [h]

/-- The trace loss from replacing the open projection by the
compression of the translation-invariant one. -/
theorem trace_loss (r : ℝ) :
    (4*(r-1)*r^3-r^4+1)-3*(r-1)^2*r^2 = 2*r^3-3*r^2+1 := by ring

/-- A nonnegative array of local costs can be averaged over a
uniform origin. Only injectivity into the full array is needed. -/
theorem translate_cost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ) (hv : Function.Injective v)
    (E : κ → ℝ) (hn : ∀ i, 0 ≤ E i) :
    ∑ i, E (v i) ≤ ∑ j, E j := by
  classical
  rw [← Finset.sum_image (f := E) (Function.Injective.injOn hv)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hn j

/-- A chord contribution is compared to its linearization. -/
theorem quadratic_error {V : Type*} [NormedAddCommGroup V]
    (x y : V) :
    |‖x‖^2 - ‖y‖^2| ≤ 2*‖x‖*‖x-y‖ + ‖x-y‖^2 := by
  have ht : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    have e := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at e
    exact e
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
  calc
    _ ≤ ‖x-y‖ * (‖x‖+(‖x‖+‖x-y‖)) :=
      mul_le_mul (abs_norm_sub_norm_le x y) (add_le_add_right ht _) (by positivity)
        (norm_nonneg _)
    _ = _ := by ring

/-- Integrated two-sided perturbation estimate. The quantities A
and B bound the time integrals of the two gradient norms by energy. -/
theorem dissipation {δ R u A B diff : ℝ} (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : A ≤ R*u) (hB : B ≤ R)
    (h : diff ≤ δ*(A+B*u)) : diff ≤ 2*δ*R*u := by
  have hb := mul_le_mul_of_nonneg_right hB hu
  have hs := mul_le_mul_of_nonneg_left (add_le_add hA hb) hd
  linarith

/-- Checking the powers used after the clover rescaling.
Here k is log b and the denominator B is sqrt b. -/
theorem scale {r k B R : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hB : 0 < B)
    (hs : r^2 ≤ B) :
    R^8*k/B ≤ (R^4*(k/r))^2 := by
  have hp : 0 ≤ k := by linarith
  have h1 : r^2 ≤ B * k := hs.trans (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R^8*k by positivity)
  field_simp
  nlinarith

end Mesoscopic
