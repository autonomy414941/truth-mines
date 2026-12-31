/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Scalar frequency monotonicity and quantitative finite order

This is the one-variable part of the Garofalo–Lin frequency argument.
The hypotheses are differential identities and Cauchy–Schwarz estimates
subsequently proved for the actual sphere/ball integrals of conductivity
solutions. They are not hypotheses of the strong unique continuation
theorem itself.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Real
open scoped Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Frequency

/-- If h is the unit-sphere height and b the radial Green flux, then
r b/h is the usual Almgren frequency. -/
def frequency (h b : ℝ → ℝ) (r : ℝ) : ℝ := r * b r / h r

/-- The exponentially corrected frequency is monotone under the actual
Green and Rellich differential identities and coefficient-error bounds. -/
theorem frequency_corrected_monotone
    {R C : ℝ} (hC : 0 ≤ C) {h b c η ξ : ℝ → ℝ}
    (hh : ∀ r ∈ Ioo (0:ℝ) R, 0 < h r)
    (hb : ∀ r ∈ Ioo (0:ℝ) R, 0 ≤ b r)
    (hh' : ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt h (2*b r + η r) r)
    (hb' : ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt b (2*c r - b r/r + ξ r) r)
    (hCS : ∀ r ∈ Ioo (0:ℝ) R, (b r)^2 ≤ h r*c r)
    (heta : ∀ r ∈ Ioo (0:ℝ) R, η r ≤ C*h r)
    (hxi : ∀ r ∈ Ioo (0:ℝ) R, -(C*b r) ≤ ξ r) :
    MonotoneOn (fun r => Real.exp (2*C*r) * frequency h b r) (Ioo 0 R) := by
  let G (r : ℝ) := Real.exp (2*C*r) * frequency h b r
  have hD (r : ℝ) (hr : r ∈ Ioo (0:ℝ) R) :
      HasDerivAt G (Real.exp (2*C*r) *
        ((2*r*(h r*c r-(b r)^2) + r*(h r*ξ r-b r*η r+2*C*b r*h r))/(h r)^2)) r := by
    have hN := ((hasDerivAt_id r).mul (hb' r hr)).div (hh' r hr) (hh r hr).ne'
    have he := (((hasDerivAt_id r).const_mul (2*C)).exp)
    have hd := he.mul hN
    convert hd using 1
    · rfl
    · simp only [id_eq,Pi.mul_apply,Pi.div_apply,one_mul,mul_one]
      field_simp [(hh r hr).ne',hr.1.ne']
      ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · intro r hr
    exact (hD r hr).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro r hr
    exact (hD r hr).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro r hr
    rw [(hD r hr).deriv]
    have hη := mul_le_mul_of_nonneg_left (heta r hr) (hb r hr)
    have hξ := mul_le_mul_of_nonneg_left (hxi r hr) (hh r hr).le
    have hcross : 0 ≤ h r*ξ r-b r*η r+2*C*b r*h r := by linarith
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.1.le) (sub_nonneg.mpr (hCS r hr)))
        (mul_nonneg hr.1.le hcross)) (sq_nonneg _))

/-- The corrected monotonicity and height derivative yield a power lower
bound as r → 0, with a finite exponent and a strictly positive coefficient.
In particular a nonzero height cannot be flat at the center. -/
theorem height_power_lower {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {h b η : ℝ → ℝ}
    (hh : ∀ r ∈ Ioo (0:ℝ) R, 0 < h r)
    (hb : ∀ r ∈ Ioo (0:ℝ) R, 0 ≤ b r)
    (hh' : ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt h (2*b r + η r) r)
    (heta : ∀ r ∈ Ioo (0:ℝ) R, η r ≤ C*h r)
    (hmono : MonotoneOn (fun r => Real.exp (2*C*r) * frequency h b r) (Ioo 0 R)) :
    ∃ r₀ ∈ Ioo (0:ℝ) R, ∃ k : ℕ, ∃ d > 0, ∀ r ∈ Ioc 0 r₀, d*r^k ≤ h r := by
  let r₀ := R/2
  have hr₀ : r₀ ∈ Ioo (0:ℝ) R := ⟨by dsimp [r₀]; positivity,by dsimp [r₀]; linarith⟩
  let M := Real.exp (2*C*r₀) * frequency h b r₀
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg hr₀.1.le (hb r₀ hr₀)) (hh r₀ hr₀).le)
  obtain ⟨k,hk⟩ := exists_nat_ge (2*M)
  have hN (r : ℝ) (hr : r ∈ Ioc 0 r₀) : frequency h b r ≤ M := by
    have hr' : r ∈ Ioo (0:ℝ) R := ⟨hr.1,hr.2.trans_lt hr₀.2⟩
    have hN0 : 0 ≤ frequency h b r := div_nonneg (mul_nonneg hr.1.le (hb r hr')) (hh r hr').le
    have hE : 1 ≤ Real.exp (2*C*r) := Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hC) hr.1.le)
    exact (le_mul_of_one_le_left hN0 hE).trans (hmono hr' hr₀ hr.2)
  let g (r : ℝ) := h r * Real.exp (-C*r) / r^(k+1)
  have hgD (r : ℝ) (hr : r ∈ Ioo (0:ℝ) R) :
      HasDerivAt g (Real.exp (-C*r)/r^(k+1) *
        ((2*b r+η r)-C*h r-(k+1:ℕ)*h r/r)) r := by
    have hd := ((hh' r hr).mul (((hasDerivAt_id r).const_mul (-C)).exp)).div
      ((hasDerivAt_id r).pow (k+1)) (pow_ne_zero _ hr.1.ne')
    convert hd using 1
    · rfl
    · simp only [id_eq,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,mul_one,one_mul,
        Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      field_simp [pow_ne_zero k hr.1.ne',hr.1.ne']
      ring
  have hanti : AntitoneOn g (Ioc (0:ℝ) r₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · intro r hr
      exact (hgD r ⟨hr.1,hr.2.trans_lt hr₀.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro r hr
      exact (hgD r ⟨hr.1,hr.2.trans hr₀.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro r hr
      have hr' : r ∈ Ioo (0:ℝ) R := ⟨hr.1,hr.2.trans hr₀.2⟩
      rw [(hgD r hr').deriv]
      have hn := hN r ⟨hr.1,hr.2.le⟩
      unfold frequency at hn
      have hhpos := hh r hr'
      have hnb : r*b r ≤ M*h r := (div_le_iff₀ hhpos).mp hn
      have hm : 2*b r ≤ (k+1:ℕ)*h r/r := by
        apply (le_div_iff₀ hr.1).mpr
        push_cast
        have hk' : 2*M ≤ (k:ℝ)+1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hk' hhpos.le]
      have hη := heta r hr'
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (pow_nonneg hr.1.le _)) (by linarith)
  let d := g r₀
  have hd : 0 < d := div_pos (mul_pos (hh r₀ hr₀) (Real.exp_pos _)) (pow_pos hr₀.1 _)
  refine ⟨r₀,hr₀,k+1,d,hd,fun r hr => ?_⟩
  have hg := hanti hr ⟨hr₀.1,le_rfl⟩ hr.2
  have hpow : 0 < r^(k+1) := pow_pos hr.1 _
  have hmul : d*r^(k+1) ≤ h r*Real.exp (-C*r) := (le_div_iff₀ hpow).mp hg
  have hexp : Real.exp (-C*r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hC hr.1.le])
  exact hmul.trans (mul_le_of_le_one_right (hh r ⟨hr.1,hr.2.trans_lt hr₀.2⟩).le hexp)

/-- A fixed positive power lower bound contradicts arbitrarily high power
upper bounds at zero. -/
theorem not_flat_of_height_power_lower {h : ℝ → ℝ} {r₀ d : ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (hd : 0 < d) (hl : ∀ r ∈ Ioc 0 r₀, d*r^k ≤ h r)
    (hflat : ∀ m : ℕ, ∃ δ > 0, ∃ A ≥ 0, ∀ r ∈ Ioc 0 δ, h r ≤ A*r^m) : False := by
  obtain ⟨δ,hδ,A,hA,hu⟩ := hflat (k+1)
  let r := min (min δ r₀) (d/(2*(A+1)))
  have hr : 0 < r := by unfold r; positivity
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr : r ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hrsmall : r ≤ d/(2*(A+1)) := min_le_right _ _
  have h := (hl r ⟨hr,hrr⟩).trans (hu r ⟨hr,hrδ⟩)
  rw [pow_succ] at h
  have h' : d ≤ A*r := by
    apply (le_of_mul_le_mul_right ?_ (pow_pos hr k))
    nlinarith
  have hAr := (le_div_iff₀ (by positivity : 0 < 2*(A+1))).mp hrsmall
  nlinarith

end TruthMines.Core.Analysis.EllipticRegularity.Frequency
end
