/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Filter
open scoped Topology ContDiff

/-- A positive simple largest root of a real depressed cubic has a smooth local
branch in the two coefficient variables. The maximal-root property follows
from monotonicity above that root, not from a choice of eigenvectors. -/
theorem exists_local_smooth_simple_cubic_largest {A B t : ℝ}
    (ht : 0 < t) (hroot : t ^ 3 - A * t - B = 0)
    (hder : 0 < 3 * t ^ 2 - A) :
    ∃ r : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ r (A, B) ∧ r (A, B) = t ∧
      ∀ᶠ p in 𝓝 (A, B), 0 < r p ∧ r p ^ 3 - p.1 * r p - p.2 = 0 ∧
        ∀ x : ℝ, r p < x → 0 < x ^ 3 - p.1 * x - p.2 := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 ^ 3 - p.1.1 * p.2 - p.1.2
  have hc : ContDiffAt ℝ ∞ f ((A, B), t) := by
    dsimp [f]
    fun_prop
  have hd : HasDerivAt (fun s => f ((A, B), s)) (3 * t ^ 2 - A) t := by
    simpa [f] using (((hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul A)).sub_const B)
  have hi : (fderiv ℝ f ((A, B), t) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [((hc.differentiableAt (by simp)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_right (A, B) t)).unique hd.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hder.ne'), rfl⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let r := hc.implicitFunction hn hi
  have hr := hc.contDiffAt_implicitFunction hn hi
  have he : r (A, B) = t := hc.implicitFunction_apply_self hn hi
  have hval : ∀ᶠ p in 𝓝 (A, B), f (p, r p) = 0 :=
    (hc.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans hroot
  have hp : ∀ᶠ p in 𝓝 (A, B), 0 < r p := by
    have hcont : ContinuousAt r (A, B) := hr.continuousAt
    exact hcont.eventually (IsOpen.mem_nhds isOpen_Ioi (by simpa [he] using ht))
  have hpos : ∀ᶠ p in 𝓝 (A, B), 0 < 3 * r p ^ 2 - p.1 := by
    have hcont : ContinuousAt (fun p : ℝ × ℝ => 3 * r p ^ 2 - p.1) (A, B) :=
      (continuousAt_const.mul (hr.continuousAt.pow 2)).sub continuousAt_fst
    exact hcont.eventually (IsOpen.mem_nhds isOpen_Ioi (by simpa [he] using hder))
  refine ⟨r, hr, he, ?_⟩
  filter_upwards [hp, hval, hpos] with p hp hv hh
  refine ⟨hp, hv, fun x hx => ?_⟩
  have hxx : r p * r p ≤ x * x :=
    mul_self_le_mul_self (le_of_lt hp) (le_of_lt hx)
  have hxr : r p * r p ≤ x * r p :=
    mul_le_mul_of_nonneg_right (le_of_lt hx) (le_of_lt hp)
  have hfactor : 0 < x ^ 2 + x * r p + r p ^ 2 - p.1 := by
    nlinarith
  have hmul := mul_pos (sub_pos.mpr hx) hfactor
  change r p ^ 3 - p.1 * r p - p.2 = 0 at hv
  nlinarith only [hmul, hv]

/-- The elementary trace-free characteristic polynomial identity. -/
theorem tracefree_cubic_factor {a b c t : ℝ} (h : a + b + c = 0) :
    t ^ 3 - ((a ^ 2 + b ^ 2 + c ^ 2) / 2) * t - a * b * c =
      (t - a) * (t - b) * (t - c) := by
  have he : c = -a - b := by linarith
  rw [he]
  ring

/-- Strict separation of the largest eigenvalue gives the positive
derivative needed by the coefficient-space implicit function theorem. -/
theorem tracefree_cubic_largest_simple {a b c : ℝ}
    (h : a + b + c = 0) (hab : b < a) (hbc : c ≤ b) :
    0 < a ∧ 0 < 3 * a ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) / 2 := by
  have hac := lt_of_le_of_lt hbc hab
  refine ⟨by linarith, ?_⟩
  have he : c = -a - b := by linarith
  have hmul := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)
  rw [he] at hmul ⊢
  nlinarith

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
