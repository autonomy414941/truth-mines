/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact zero-box arithmetic for the blocked fluctuation Hessian

The polynomial and Bernstein coefficients are those in the actual
Woodbury–Schur scalar reduction of the stabilized blocking Hessian,
Claim 8. The denominator stays strictly positive on the full indicated
interval. The final quadratic block estimate isolates the exact
longitudinal floor, transverse floor and coupling norm needed to pass
from the scalar reduction to a matrix Hessian.

These statements do not assert coercivity for the unstabilized bare
Wilson Hessian, nor that an arbitrary matrix satisfies the three
geometric Fourier estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def woodburyDen (s : ℝ) : ℝ :=
  68*(17-32*s)+68*32*s^2+9*s^4*(17-32*s)

def woodburyNumerator (s : ℝ) : ℝ :=
  68*(17-32*s)*(1-s)*(2-3*s)*(2-s)

def woodburyPolynomial (s : ℝ) : ℝ :=
  (4*s-15/8)*woodburyDen s+woodburyNumerator s

/-- All eleven coefficients, in exact rational arithmetic, of the
degree-ten Bernstein expansion under s=(15/32)t. -/
def woodburyBernsteinCoefficient : Fin 11 → ℚ :=
  ![4913/2,7225/4,328491/256,57095197/65536,65266544551/117440512,
    38015968563/117440512,9606525905/58720256,274729939/4194304,
    176062581/8388608,193002149/8388608,269059/4096]

theorem woodburyBernsteinCoefficient_least (i : Fin 11) :
    (176062581/8388608:ℚ) ≤ woodburyBernsteinCoefficient i := by
  fin_cases i <;> norm_num [woodburyBernsteinCoefficient]

theorem woodburyBernsteinCoefficient_min :
    woodburyBernsteinCoefficient 8 = (176062581/8388608:ℚ) := by
  norm_num [woodburyBernsteinCoefficient]

theorem woodburyBernsteinCoefficient_pos (i : Fin 11) :
    0 < woodburyBernsteinCoefficient i :=
  lt_of_lt_of_le (by norm_num) (woodburyBernsteinCoefficient_least i)

theorem woodburyBernstein_exact (t : ℝ) :
    woodburyPolynomial (15/32*t) =
      ∑ i : Fin 11, (woodburyBernsteinCoefficient i : ℝ) *
        (Nat.choose 10 i.val : ℝ) * t^i.val * (1-t)^(10-i.val) := by
  have hc (i : Fin 11) : Nat.choose 10 i.val = (![1,10,45,120,210,252,210,120,45,10,1] : Fin 11→ℕ) i := by
    revert i
    decide
  simp [woodburyPolynomial,woodburyDen,woodburyNumerator,woodburyBernsteinCoefficient,hc,Fin.sum_univ_succ]
  norm_num
  ring

theorem woodburyPolynomial_pos {s : ℝ} (hs : 0≤s) (hs' : s≤15/32) :
    0<woodburyPolynomial s := by
  let t := (32/15)*s
  have ht : 0≤t := by dsimp [t]; positivity
  have ht' : t≤1 := by dsimp [t]; linarith
  have he : s=15/32*t := by dsimp [t];ring
  rw [he,woodburyBernstein_exact]
  have hnon (i : Fin 11) :
      0≤(woodburyBernsteinCoefficient i : ℝ)*(Nat.choose 10 i.val : ℝ)*
        t^i.val*(1-t)^(10-i.val) := by
    have hc : 0≤(woodburyBernsteinCoefficient i : ℝ) :=
      (by exact_mod_cast (woodburyBernsteinCoefficient_pos i).le)
    positivity
  by_cases h : t=1
  · apply Finset.sum_pos' (fun i _ => hnon i)
    use (10:Fin 11),Finset.mem_univ _
    rw [h]
    norm_num [woodburyBernsteinCoefficient]
  · apply Finset.sum_pos' (fun i _ => hnon i)
    use (0:Fin 11),Finset.mem_univ _
    have hlt : t<1 := lt_of_le_of_ne ht' h
    norm_num [woodburyBernsteinCoefficient]
    positivity

theorem woodburyDen_pos {s : ℝ} (_hs : 0≤s) (hs' : s≤15/32) : 0<woodburyDen s := by
  have h : 0<17-32*s := by linarith
  unfold woodburyDen
  positivity

/-- The precise scalar Schur complement lower bound certified by the
eleven Bernstein coefficients. -/
theorem woodburyScalar_floor {s : ℝ} (hs : 0≤s) (hs' : s≤15/32) :
    15/8 < 4*s+woodburyNumerator s/woodburyDen s := by
  have hp := woodburyPolynomial_pos hs hs'
  have hd := woodburyDen_pos hs hs'
  unfold woodburyPolynomial at hp
  have h := (lt_div_iff₀ hd).2 (show (15/8-4*s)*woodburyDen s < woodburyNumerator s by linarith)
  linarith

/-- The exact five-fiber scalar lower bound. Here sigma and the sum of
squares are the actual four incoming half-angle sine squares. -/
theorem longitudinalFiveFiber_floor (s : Fin 4→ℝ)
    (h₀ : ∀ i, 0≤s i) (h₁ : ∀ i, s i≤1/2)
    (hpos : 0<∑ i,s i) :
    4 ≤ 4*((∑ i,s i)-(∑ i,(s i)^2))*(1/(∑ i,s i)+4/(1+∑ i,s i)) := by
  let σ := ∑ i,s i
  let Q := ∑ i,(s i)^2
  have hσ : 0<σ := hpos
  have hσ2 : σ≤2 := by
    exact (Finset.sum_le_sum (fun i _ => h₁ i)).trans (by norm_num)
  have hhalf : Q≤σ/2 := by
    unfold Q σ
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (h₀ i) (sub_nonneg.mpr (h₁ i))])
  have hsq : Q≤σ^2 := by
    unfold Q σ
    have hh (i : Fin 4) : s i≤∑ j,s j := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i)
    calc
      ∑ i,s i^2 ≤ ∑ i,s i*(∑ j,s j) := Finset.sum_le_sum fun i _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hh i) (h₀ i)
      _ = _ := by rw [← Finset.sum_mul,pow_two]
  change 4≤4*(σ-Q)*(1/σ+4/(1+σ))
  have hfac : 0≤1/σ+4/(1+σ) := by positivity
  by_cases hσh : σ≤1/2
  · calc
      4 ≤ 4*(σ-σ^2)*(1/σ+4/(1+σ)) := by
        have hpos' : 0<1+σ := by positivity
        field_simp
        nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσh)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfac
  · calc
      4 ≤ 4*(σ-σ/2)*(1/σ+4/(1+σ)) := by
        have hpos' : 0<1+σ := by positivity
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfac

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Quantitative norm form of the elementary weighted two-term square
estimate. -/
theorem weighted_norm_add_lower {θ : ℝ} (hθ : 0<θ) (hθ1 : θ<1) (a b : ℂ) :
    (1-θ)*‖b‖^2-(1/θ-1)*‖a‖^2≤‖a+b‖^2 := by
  have ht : ‖b‖≤‖a+b‖+‖a‖ := by
    calc
      ‖b‖=‖a+b-a‖ := by congr 1; ring
      _≤_ := norm_sub_le _ _
  have hsq : ‖b‖^2≤(‖a+b‖+‖a‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hw := mul_le_mul_of_nonneg_left hsq (show 0≤θ*(1-θ) by positivity)
  apply (mul_le_mul_iff_right₀ hθ).mp
  have he : θ*(1/θ-1)=1-θ := by field_simp
  rw [mul_sub,← mul_assoc,← mul_assoc,he]
  nlinarith [sq_nonneg (θ*‖a+b‖-(1-θ)*‖a‖)]

/-- The two-block estimate, with the actual norm of the longitudinal
scalar and the Hilbert-space transverse coupling. -/
theorem blockedHessian_quadratic_lower (BT : E→ℝ) (w : E) (α : ℝ)
    {b d A θ : ℝ} (hb : ∀ x, b*‖x‖^2≤BT x) (hd : ‖w‖^2≤d)
    (hA : A≤α^2) (hθ : 0<θ) (hθ1 : θ<1) (x : E) (z : ℂ) :
    (b-(1/θ-1)*d)*‖x‖^2+(1-θ)*A*‖z‖^2 ≤
      BT x+‖inner ℂ w x+(α:ℂ)*z‖^2 := by
  have h := weighted_norm_add_lower hθ hθ1 (inner ℂ w x) ((α:ℂ)*z)
  have hi : ‖inner ℂ w x‖^2≤d*‖x‖^2 := by
    calc
      _≤(‖w‖*‖x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w x) 2
      _=‖w‖^2*‖x‖^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hθc : 0≤1/θ-1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hθ).2 (by linarith)
  have hh : (1/θ-1)*‖inner ℂ w x‖^2≤(1/θ-1)*(d*‖x‖^2) :=
    mul_le_mul_of_nonneg_left hi hθc
  have hAl : (1-θ)*A*‖z‖^2≤(1-θ)*α^2*‖z‖^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by linarith)) (sq_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h
  nlinarith [hb x]

/-- The exact stiffness-eight lower floor under the three Fourier block
estimates of the stabilized fluctuation Hessian. -/
theorem blockedHessian_stiff8_lower (BT : E→ℝ) (w : E) (α : ℝ)
    (hb : ∀ x, (15/8:ℝ)*‖x‖^2≤BT x) (hd : ‖w‖^2≤21/8) (hA : 4≤α^2)
    (x : E) (z : ℂ) :
    ‖x‖^2+‖z‖^2≤BT x+‖inner ℂ w x+(α:ℂ)*z‖^2 := by
  have h := blockedHessian_quadratic_lower BT w α hb hd hA
    (θ:=3/4) (by norm_num) (by norm_num) x z
  norm_num at h
  linarith

/-- The stiffness-sixteen floor used in the actual balanced-tree
projection argument. -/
theorem blockedHessian_stiff16_lower (BT : E→ℝ) (w : E) (α : ℝ)
    (hb : ∀ x, (15/8:ℝ)*‖x‖^2≤BT x) (hd : ‖w‖^2≤21/4) (hA : 8≤α^2)
    (x : E) (z : ℂ) :
    (16/15:ℝ)*(‖x‖^2+‖z‖^2)≤BT x+‖inner ℂ w x+(α:ℂ)*z‖^2 := by
  have h := blockedHessian_quadratic_lower BT w α hb hd hA
    (θ:=13/15) (by norm_num) (by norm_num) x z
  norm_num at h
  nlinarith [sq_nonneg ‖x‖]

end Hilbert
end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
