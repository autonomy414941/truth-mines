module

public import TruthMines.Results.ThermalPressure.Measurement
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.Complex.Basic

/-!
# Fluctuations left after predicting a commuting measurement
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Schwarz bounds for predictions by earlier measurements
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Measurement

variable (E : Measurement H X)

private theorem coherent_term (x : X) (v w : H) (z : ℂ) :
    2 * (z * ⟪w, E.op x v⟫_ℂ).re ≤
      (⟪w, E.op x w⟫_ℂ).re + ‖z‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have hp := (E.positive x).re_inner_nonneg_right (w - z • v)
  change 0 ≤ (⟪w - z • v, E.op x (w - z • v)⟫_ℂ).re at hp
  have hf : ⟪v, E.op x w⟫_ℂ = conj ⟪w, E.op x v⟫_ℂ := by
    rw [inner_conj_symm, (E.positive x).inner_left_eq_inner_right]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, hf,
    ← map_mul, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow] at hp
  simp only [Complex.sub_re, Complex.conj_re] at hp
  have hj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) * ⟪v, E.op x v⟫_ℂ).re =
      ‖z‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hj] at hp
  linarith

private theorem inner_sq (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((↑‖v‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem readout_le (v w : H) (g : X → ℂ) :
    2 * (⟪w, E.readout g v⟫_ℂ).re ≤ ‖w‖ ^ 2 + ∑ x, ‖g x‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => E.coherent_term x v w (g x))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
    ← inner_sum, E.sum_on, inner_sq] at hs
  rw [E.readout_apply, inner_sum]
  simp only [inner_smul_right]
  exact hs

theorem readout_sq (v : H) (g : X → ℂ) :
    ‖E.readout g v‖ ^ 2 ≤ ∑ x, ‖g x‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have h := E.readout_le v (E.readout g v) g
  rw [inner_sq] at h
  linarith

end Measurement

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

theorem predicted_moment (g : X → ℂ) :
    ∑ i, R.u i ^ 2 * (∑ x, ‖g x‖ ^ 2 * (⟪R.e i, E.op x (R.e i)⟫_ℂ).re) =
      ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  simp only [marginal, average, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mass_readout_le (g : X → ℂ) :
    R.mass (E.readout g) ≤ ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  rw [← R.predicted_moment E]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (E.readout_sq (R.e i) g) (sq_nonneg _)

theorem dual_mass [CompleteSpace H] (A : H →L[ℂ] H) (g : X → ℂ) :
    2 * (R.average (A * E.readout g)).re ≤ R.mass (star A) +
      ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  rw [← R.predicted_moment E, average, mass, ← Finset.sum_add_distrib,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (E.readout_le _ _ g) (sq_nonneg _)

end Ensemble

end

/-!
## Prediction of a complex readout in commuting cells
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable [CompleteSpace H] (R : Ensemble H I) (E : Measurement H X)
  (F : Measurement H Y) (hc : ∀ x y, Commute (E.op x) (F.op y))

/-- Best prediction of a readout from the earlier cells, set to zero on null events. -/
def predict (g : Y → ℂ) (x : X) : ℂ :=
  (∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y) / (R.marginal E).w x

private theorem numerator_le (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ‖∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y‖ ≤
      (R.marginal E).w x * 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← R.marginal_joint E F hc x, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((R.marginal _).nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg y) ((R.marginal _).nonneg _)

theorem predict_norm (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ‖R.predict E F hc g x‖ ≤ 2 := by
  rcases ((R.marginal E).nonneg x).eq_or_lt with hx|hx
  · simp [predict, ← hx]
  rw [predict, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx,
    mul_comm]
  exact R.numerator_le E F hc g hg x

private theorem predict_eq (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) * g y =
      ((R.marginal E).w x : ℂ) * R.predict E F hc g x := by
  rcases ((R.marginal E).nonneg x).eq_or_lt with hx|hx
  · have h := R.numerator_le E F hc g hg x
    rw [← hx, zero_mul, norm_le_zero_iff] at h
    rw [← hx, Complex.ofReal_zero, zero_mul, h]
  rw [predict, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem predict_center (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) (x : X) :
    ∑ y, ((R.marginal (E.joint F hc)).w (x,y) : ℂ) *
      (g y - R.predict E F hc g x) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    R.marginal_joint E F hc, R.predict_eq E F hc g hg, sub_self]

private theorem predict_product (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2)
    (d : X → ℂ) :
    R.average (F.readout g * E.readout d) =
      ∑ x, ((R.marginal E).w x : ℂ) * R.predict E F hc g x * d x := by
  simp only [Measurement.readout, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
    mul_smul_comm, R.average_sum, R.average_smul, ← R.predict_eq E F hc g hg,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [R.marginal_cast, (hc x y).symm.eq]
  change d x * (g y * R.average (E.op x * F.op y)) = R.average (E.op x * F.op y) * g y * d x
  ring

/-- Predicting on the first copy costs at most the thermal mass of the
*adjoint*. This is essential for a one-way transition. -/
theorem predict_mass (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 2) :
    R.mass (E.readout (R.predict E F hc g)) ≤ R.mass (star (F.readout g)) := by
  refine (R.mass_readout_le E _).trans ?_
  have h := R.dual_mass E (F.readout g) (fun x => conj (R.predict E F hc g x))
  rw [R.predict_product E F hc g hg] at h
  simp only [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re, RCLike.norm_conj] at h
  linarith

end Ensemble

end

/-!
## Local readout of an arbitrary contraction
-/

section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Measurement

private theorem parts {B : H →L[ℂ] H} (hb : IsSelfAdjoint B) (hn : ‖B‖ ≤ 1) :
    0 ≤ 1 + B ∧ 0 ≤ 1 - B := by
  have h : algebraMap ℝ (H →L[ℂ] H) ‖B‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using (smul_le_smul_of_nonneg_right hn (zero_le_one : (0 : H →L[ℂ] H) ≤ 1))
  exact ⟨by rw [add_comm, ← neg_le_iff_add_nonneg]; exact (neg_le_neg h).trans hb.neg_algebraMap_norm_le_self,
    sub_nonneg.mpr (hb.le_algebraMap_norm_self.trans h)⟩

/-- Measurement of either Hermitian part, with an independent fair choice
between the two parts. -/
def single (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) : Measurement H (Fin 4) where
  op i := (1/4 : ℝ) • ![1 + (realPart A : H →L[ℂ] H), 1 - (realPart A : H →L[ℂ] H),
    1 + (imaginaryPart A : H →L[ℂ] H), 1 - (imaginaryPart A : H →L[ℂ] H)] i
  pos := by
    have hr := parts (selfAdjoint.isSelfAdjoint (x := realPart A))
      ((realPart.norm_le A).trans ha)
    have hi := parts (selfAdjoint.isSelfAdjoint (x := imaginaryPart A))
      ((imaginaryPart.norm_le A).trans ha)
    intro i
    refine smul_nonneg (by norm_num) ?_
    fin_cases i
    · exact hr.1
    · exact hr.2
    · exact hi.1
    · exact hi.2
  total := by
    rw [Fin.sum_univ_four]
    change (1/4 : ℝ) • (1 + (realPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 - (realPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 + (imaginaryPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 - (imaginaryPart A : H →L[ℂ] H)) = 1
    module

/-- The outcome on a cell has modulus two. -/
def code : Fin 4 → ℂ := ![2, -2, 2 * Complex.I, -(2 * Complex.I)]

theorem norm_code (i : Fin 4) : ‖code i‖ = 2 := by
  fin_cases i <;> norm_num [code, norm_mul]

theorem single_readout (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) :
    (single A ha).readout code = A := by
  refine Eq.trans ?_ (realPart_add_I_smul_imaginaryPart A)
  rw [readout, Fin.sum_univ_four]
  change (2:ℂ) • ((1/4 : ℝ) • (1 + (realPart A : H →L[ℂ] H))) +
    (-2:ℂ) • ((1/4 : ℝ) • (1 - (realPart A : H →L[ℂ] H))) +
    (2 * Complex.I) • ((1/4 : ℝ) • (1 + (imaginaryPart A : H →L[ℂ] H))) +
    (-(2 * Complex.I)) • ((1/4 : ℝ) • (1 - (imaginaryPart A : H →L[ℂ] H))) = _
  simp only [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem commute_single {A B : H →L[ℂ] H} (ha : ‖A‖ ≤ 1)
    (hc : Commute B A) (hs : Commute B (star A)) (i : Fin 4) :
    Commute B ((single A ha).op i) := by
  have hr : Commute B (realPart A : H →L[ℂ] H) := by
    rw [realPart_apply_coe]
    exact (hc.add_right hs).smul_right _
  have hi : Commute B (imaginaryPart A : H →L[ℂ] H) := by
    rw [imaginaryPart_apply_coe]
    repeat' first
      | exact hc
      | exact hs
      | apply Commute.smul_right
      | apply Commute.sub_right
  unfold single
  refine Commute.smul_right ?_ (1/4 : ℝ)
  fin_cases i
  · exact (Commute.one_right _).add_right hr
  · exact (Commute.one_right _).sub_right hr
  · exact (Commute.one_right _).add_right hi
  · exact (Commute.one_right _).sub_right hi

end Measurement

end

/-!
## Centered readouts and normalized likelihood tests
-/

section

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

end

end TruthMines.ThermalPressure
