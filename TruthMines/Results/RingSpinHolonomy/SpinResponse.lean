module

public import TruthMines.Results.RingSpinHolonomy.WeylVariation
public import TruthMines.Results.RingSpinHolonomy.ScaleCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Response to pure Ricci, Weyl and shift directions. -/
@[expose] public noncomputable section
open Matrix Complex
open scoped Matrix.Norms.Operator
namespace TruthMines.Results.RingSpinHolonomy

variable {n : ℕ} {A : Law n}

def coefficient (A : Law n) (k : Ix) (p : Test n) : ℂ := entry (curvature A p) k

lemma coefficient_eq (A : Law n) (k : Ix) (p : Test n) :
    coefficient A k p =
      ((p.1.2.2.1 + chirality k * p.1.2.2.2 : ℝ) : ℂ) / 4 + response A k p :=
  entry_spin _ _ _

theorem Natural.coef_smooth (h : Natural A) (k : Ix) :
    ContDiff ℝ 2 (coefficient A k) := by
  have ha : ContDiff ℝ 2 (fun p : Test n => p.1.2.2.1 + chirality k * p.1.2.2.2) := by
    fun_prop
  simp_rw [show coefficient A k = _ from funext (coefficient_eq A k)]
  exact ((ofRealCLM.contDiff.comp ha).div_const 4).add (h.response_smooth k)

def ricInput (n : ℕ) (a : ℝ) : Test n := bare n (0,a,0)
def firstRate (n : ℕ) (u : ℝ) : Test n := bare n ((u,0),0,0)
def lastRate (n : ℕ) (u : ℝ) : Test n := bare n ((0,u),0,0)

theorem Natural.ric_zero (h : Natural A) (k : Ix) (a : ℝ) :
    fderiv ℝ (response A k) 0 (ricInput n a) = 0 := by
  have hd := (h.response_smooth k).differentiable (by decide)
  have he : (fun t : ℝ => response A k (t • ricInput n a)) =
      (fun t : ℝ => response A k (t • (-ricInput n a))) := by
    funext t
    simpa [ricInput, bare] using h.exchange_weight k (0, t*a, 0)
  have hz := line_deriv hd (ricInput n a)
  rw [he] at hz
  have hs := hz.unique (line_deriv hd _)
  rw [map_neg] at hs
  apply (mul_eq_zero.mp (show (2 : ℂ) * fderiv ℝ (response A k) 0 (ricInput n a) = 0 from
    (two_mul _).trans (eq_neg_iff_add_eq_zero.mp hs))).resolve_left
  exact two_ne_zero

/-- At first order in the spatial curvature the whole contribution comes
from the unmodified spin curvature, regardless of the lapse Hessian. -/
theorem Natural.bare_deriv (h : Natural A) (k : Ix) (a : ℝ) (w : Pair) :
    fderiv ℝ (coefficient A k) 0 (bare n (0,a,w)) =
      ((w.1 + chirality k * w.2 : ℝ) : ℂ) / 4 := by
  have hr := line_deriv ((h.response_smooth k).differentiable (by decide)) (bare n (0,a,w))
  have e : bare n (0,a,w) = ricInput n a + conformal n w := by
    simp [ricInput, conformal, bare]
  rw [e, map_add, h.ric_zero, h.weyl_zero, add_zero, ← e] at hr
  let z : ℂ := ((w.1 + chirality k * w.2 : ℝ) : ℂ) / 4
  have eh := (((hasDerivAt_id' (0 : ℝ)).smul_const z).fun_add hr)
  rw [one_smul, add_zero] at eh
  apply (line_deriv ((h.coef_smooth k).differentiable (by decide)) _).unique
  apply eh.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  simp [coefficient_eq, bare, z, Complex.real_smul]
  ring

/-- Equality of the two pure shift quadratic coefficients. -/
theorem Natural.hess_rate (h : Natural A) (k : Ix) (u : ℝ) :
    hess (coefficient A k) (firstRate n u) =
    hess (coefficient A k) (lastRate n u) := by
  have he : (fun t : ℝ => coefficient A k (t • firstRate n u)) =
      fun t : ℝ => coefficient A k (t • (chirality k • lastRate n u)) := by
    funext t
    rw [coefficient_eq, coefficient_eq]
    simpa [firstRate, lastRate, bare, mul_comm, mul_left_comm, mul_assoc] using
      h.exchange_weight k ((t*u,0),0,0)
  have hc := congrArg (fun f : ℝ → ℂ => deriv (deriv f) 0) he
  change deriv (deriv _) 0 = deriv (deriv _) 0 at hc
  rw [hess_line (h.coef_smooth _), hess_line (h.coef_smooth _)] at hc
  rw [hc]
  fin_cases k <;> simp [hess, chirality, map_neg]

end TruthMines.Results.RingSpinHolonomy
