module

public import Scratch15.Exponent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Boundary asymptotics on the real radius, without assuming a germ. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Topology

namespace Projection.Abel

variable {b : ℕ → ℂ} {r : ℕ} {δ C u : ℝ} {A : ℂ → ℂ}

def err (b : ℕ → ℂ) (r : ℕ) (u : ℝ) := laplace (polygon b) u - r/(u:ℂ)

def reg (A : ℂ → ℂ) (r : ℕ) (u : ℝ) := A u - (r:ℂ)*↑(Real.log u)

def value (b : ℕ → ℂ) (r : ℕ) (A : ℂ → ℂ) :=
  reg A r 1 - ∫ t in (0:ℝ)..1, err b r t

theorem HasPower.int (h : HasPower (polygon b) r δ C) (hu : 0 < u) :
    IntervalIntegrable (err b r) volume 0 u := by
  have hp := h.1
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=u)
    (show -1 < δ-1 by linarith)).const_mul (C*Real.Gamma (3-δ))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le] at hi ⊢
  have hc : ContinuousOn (err b r) (Ioc 0 u) := by
    intro x hx
    have hx' := hx.1
    have hp' : 0 < (x:ℂ).re := hx'
    exact ((h.analytic hp').continuousAt.comp (Complex.continuous_ofReal.continuousAt)).sub
      (continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr hx'.ne')) |>.continuousWithinAt
  refine Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h.real_bound ht.1

theorem reg_deriv (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z)
    (hu : 0 < u) (r : ℕ) : HasDerivAt (reg A r) (err b r u) u := by
  have hi := (hA u hu).comp_ofReal.sub
    ((Real.hasDerivAt_log hu.ne').ofReal_comp.const_mul (r:ℂ))
  unfold err reg
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact hi

theorem HasPower.reg_eq (h : HasPower (polygon b) r δ C)
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z)
    (hu : 0 < u) :
    reg A r u - value b r A = ∫ t in (0:ℝ)..u, err b r t := by
  have hi := h.int zero_lt_one
  have hi' := hi.symm.trans (h.int hu)
  have he : ∫ t in (1:ℝ)..u, err b r t = reg A r u - reg A r 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => reg_deriv hA ?_ r) hi'
    exact lt_of_lt_of_le (lt_min zero_lt_one hu) hx.1
  rw [value, ← intervalIntegral.integral_add_adjacent_intervals hi hi', he]
  abel

theorem HasPower.reg_bound (h : HasPower (polygon b) r δ C)
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z)
    (hu : 0 < u) :
    ‖reg A r u - value b r A‖ ≤ C*Real.Gamma (3-δ)/δ*u^δ := by
  have hp := h.1
  have hd : -1 < δ - 1 := by linarith
  rw [h.reg_eq hA hu]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=u) hd).const_mul
    (C*Real.Gamma (3-δ))
  refine (intervalIntegral.norm_integral_le_of_norm_le hu.le ?_ hi).trans_eq ?_
  · filter_upwards with t ht
    exact h.real_bound ht.1
  rw [intervalIntegral.integral_const_mul,integral_rpow (.inl hd),
    sub_add_cancel,Real.zero_rpow hp.ne']
  ring

theorem to_zero (hp : 0 < δ) (K : ℝ) :
    Tendsto (fun u : ℝ => K*u^δ) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.continuous_rpow_const hp.le).const_mul K).continuousWithinAt
    (x:=0) (s:=Ioi 0)
  simpa [Real.zero_rpow hp.ne'] using h.tendsto

theorem HasPower.reg_limit (h : HasPower (polygon b) r δ C)
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z) :
    Tendsto (reg A r) (𝓝[>] 0) (𝓝 (value b r A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (to_zero h.1 (C*Real.Gamma (3-δ)/δ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.reg_bound hA ht

theorem HasPower.leading (h : HasPower (polygon b) r δ C)
    (hA : ∀ z : ℂ, 0 < z.re → HasDerivAt A (laplace (polygon b) z) z) :
    Tendsto (fun u : ℝ => branch A (1+u) / (u:ℂ)^r)
      (𝓝[>] 0) (𝓝 (Complex.exp (value b r A))) := by
  refine (h.reg_limit hA).cexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  rw [reg, Complex.exp_sub, Complex.exp_nat_mul, ← Complex.ofReal_exp,
    Real.exp_log hp, branch,add_sub_cancel_left]

end Projection.Abel
