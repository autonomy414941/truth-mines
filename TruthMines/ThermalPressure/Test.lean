module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.Complex.Basic

/-!
# Centered readouts and normalized likelihood tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped ComplexConjugate
open TruthMines.Core.InformationTheory

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A positive likelihood test normalized under two independent readouts. -/
structure Test (q : Law X) where
  M : X → X → ℝ
  pos : ∀ x z, 0 < M x z
  total : ∑ x, ∑ z, q.w x * q.w z * M x z ≤ 1

namespace Test

variable {q : Law X} (M : Test q)

/-- Expected log-likelihood under two dependent readouts. -/
def score (J : Law (X × X)) : ℝ := J.mean (fun x => Real.log (M.M x.1 x.2))

/-- The new readout is centered conditionally on the preceding ones. -/
structure Innovation (q : Law X) (v : Law (X × Y)) where
  h : X × Y → ℂ
  bound : ∀ a, ‖h a‖ ≤ 4
  marginal : ∀ x, ∑ y, v.w (x,y) = q.w x
  center : ∀ x, ∑ y, (v.w (x,y) : ℂ) * h (x,y) = 0

namespace Innovation

variable {v : Law (X × Y)} (d : Innovation q v)

def product (a b : X × Y) : ℝ := (d.h a * conj (d.h b)).re

theorem bound_product (a b : X × Y) : |d.product a b| ≤ 16 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_le_mul (d.bound a) (d.bound b) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem cancel (a : X × Y) (z : X) :
    ∑ w, v.w (z,w) * d.product a (z,w) = 0 := by
  have h : ∑ w, (v.w (z,w) : ℂ) * (d.h a * conj (d.h (z,w))) = 0 := by
    have e := congrArg (fun c => d.h a * conj c) (d.center z)
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, map_zero, mul_zero] at e
    exact (Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _).trans e
  simpa [Complex.re_sum, product] using congrArg Complex.re h

variable (J : Law ((X × Y) × (X × Y)))

/-- The coefficient used to tune the test is the cross moment in the
actual joint distribution. -/
def coeff : ℝ := J.mean (fun pair => d.product pair.1 pair.2)

theorem gain_bound (a b : X × Y) :
    |d.coeff J * d.product a b| ≤ 256 := by
  have hc : |d.coeff J| ≤ 16 :=
    abs_le.mpr ⟨J.le_mean fun s _ => (abs_le.mp (d.bound_product s.1 s.2)).1,
      J.mean_le fun s _ => (abs_le.mp (d.bound_product s.1 s.2)).2⟩
  rw [abs_mul]
  exact (mul_le_mul hc (d.bound_product a b) (abs_nonneg _) (by norm_num)).trans (by norm_num)

def gain (a b : X × Y) : ℝ := 1 + (d.coeff J / 1024) * d.product a b

theorem gain_pos (a b : X × Y) : 0 < d.gain J a b := by
  unfold gain
  linarith [(abs_le.mp (d.gain_bound J a b)).1]

private theorem log_estimate {x : ℝ} (hx : -(1/2) ≤ x) :
    x - 2 * x^2 ≤ Real.log (1+x) := by
  have h : 0 < 1+x := by linarith
  have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ha
  have hb : (1+x)⁻¹ ≤ 1 - (x - 2 * x^2) := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

private theorem log_gain (a b : X × Y) :
    (d.coeff J / 1024) * d.product a b - d.coeff J^2 / 2048 ≤ Real.log (d.gain J a b) := by
  have he : d.product a b ^ 2 ≤ 16^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (show (0:ℝ) < 16 by norm_num)]
    exact d.bound_product a b)
  refine le_trans ?_ (log_estimate (x := (d.coeff J / 1024) * d.product a b)
    (by linarith [(abs_le.mp (d.gain_bound J a b)).1]))
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (d.coeff J))]

theorem gain_score :
    d.coeff J ^ 2 / 2048 ≤ J.mean (fun ab => Real.log (d.gain J ab.1 ab.2)) := by
  have he := J.mono (f := fun ab => (d.coeff J / 1024) * d.product ab.1 ab.2 -
    d.coeff J^2 / 2048) (g := fun ab => Real.log (d.gain J ab.1 ab.2))
    (fun ab _ => d.log_gain J ab.1 ab.2)
  rw [J.sub, J.mul, J.const] at he
  unfold coeff at *
  linarith

theorem gain_total (a : X × Y) (z : X) :
    ∑ w, v.w (z,w) * d.gain J a (z,w) = q.w z := by
  simp only [gain, mul_add, mul_one, mul_left_comm (v.w (z,_)) (d.coeff J / 1024),
    Finset.sum_add_distrib, ← Finset.mul_sum, d.cancel, d.marginal, mul_zero, add_zero]

theorem extend_total :
    ∑ a, ∑ b, v.w a * v.w b * (M.M a.1 b.1 * d.gain J a b) ≤ 1 := by
  have hin (a : X × Y) (z : X) :
      ∑ w, v.w a * v.w (z,w) * (M.M a.1 z * d.gain J a (z,w)) =
        v.w a * q.w z * M.M a.1 z := by
    conv_rhs => rw [← d.gain_total J a z, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hout (x : X) : ∑ y, ∑ z, v.w (x,y) * q.w z * M.M x z =
      ∑ z, q.w x * q.w z * M.M x z := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, d.marginal]
  apply le_trans _ M.total
  simp only [Fintype.sum_prod_type, hin, hout, le_refl]

/-- Multiply the previous test by the new, conditionally normalized factor. -/
def extend : Test v where
  M a b := M.M a.1 b.1 * d.gain J a b
  pos a b := mul_pos (M.pos a.1 b.1) (d.gain_pos J a b)
  total := d.extend_total M J

theorem extend_score (K : Law (X × X))
    (hk : ∀ x z, ∑ y, ∑ w, J.w ((x,y),(z,w)) = K.w (x,z)) :
    M.score K + d.coeff J ^ 2 / 2048 ≤ (d.extend M J).score J := by
  have he : J.mean (fun ab => Real.log (M.M ab.1.1 ab.2.1)) = M.score K := by
    simp only [score, Law.mean, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hk, Finset.sum_mul]
    simp only [Finset.sum_mul]
  change _ ≤ J.mean (fun ab => Real.log (M.M ab.1.1 ab.2.1 * d.gain J ab.1 ab.2))
  simp only [Real.log_mul (M.pos _ _).ne' (d.gain_pos J _ _).ne', J.add, he]
  exact add_le_add_right (d.gain_score J) _

end Innovation

end Test

end TruthMines.ThermalPressure
