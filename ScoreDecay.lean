module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Locality of coefficients obtained from a real score

Let a bound on the agreement defect have polynomial growth b^q but
a spatial saving 1/A. An independent asymptotic expansion has a power
gain in b but no spatial saving. The scalar lemmas below localize the
first coefficient, allow iteration on the subtracted score, and save
a spatial power on an integrable b^-3 remainder. The parameter u can
be any real exponential in the separation with the indicated rate.
-/
@[expose] public section
namespace ScoreDecay

def Spatial (F : ℝ → ℝ) (q : ℕ) (K A : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → |F b| * A ≤ K * b^q

def Uniform (F : ℝ → ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ b : ℝ, 1 ≤ b → |F b| * b^n ≤ K

variable {F : ℝ → ℝ} {q : ℕ} {K A u c : ℝ}

theorem extract (h : Spatial F q K A)
    (d : Uniform (fun b => F b - c) 1 K)
    (hu : 1 ≤ u) (hA : u^(q+1) ≤ A) : |c| * u ≤ 2*K := by
  have p : 0 < u := by linarith
  have e := mul_le_mul_of_nonneg_left hA (abs_nonneg (F u))
  have v : |F u| *u ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < u^q by positivity)
    rw [pow_succ] at e
    linarith only [e,h u hu]
  have w := d u hu
  rw [pow_one] at w
  have t : |c| ≤ |F u| + |F u - c| := by
    have a := abs_sub (F u) (F u - c)
    rwa [sub_sub_cancel] at a
  linarith only [mul_le_mul_of_nonneg_right t p.le,v,w]

theorem advance (h : Spatial F q K A) (hu : 0 ≤ u) (hA : u ≤ A)
    (hc : |c| *u ≤ 2*K) :
    Spatial (fun b => b*(F b-c)) (q+1) (3*K) u := by
  intro b hb
  have b0 : 0 ≤ b := by linarith
  have k0 : 0 ≤ K := by nlinarith only [hc,mul_nonneg (abs_nonneg c) hu]
  have j : |F b-c| *u ≤ 3*K*b^q := by
    linarith only [mul_le_mul_of_nonneg_right (abs_sub (F b) c) hu,
      mul_le_mul_of_nonneg_left hA (abs_nonneg (F b)),h b hb,hc,
      mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n := q)) k0]
  rw [abs_mul,abs_of_nonneg b0,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left j b0]

theorem remainder (h : Spatial F q K A) (d : Uniform F 4 K)
    (hu : 1 ≤ u) (hA : u^(q+4) ≤ A) (hK : 0 ≤ K) :
    Uniform (fun b => u*F b) 3 K := by
  intro b hb
  have v : 0 ≤ u := by linarith
  have w : 0 ≤ b := by linarith
  rw [abs_mul,abs_of_nonneg v]
  rcases le_total u b with p|p
  · calc
      _ ≤ b * |F b| * b^3 := by gcongr
      _ = |F b| * b^4 := by ring
      _ ≤ K := d b hb
  · have j := (mul_le_mul_of_nonneg_left hA (abs_nonneg (F b))).trans
      ((h b hb).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w p q) hK))
    have y : |F b| * u^4 ≤ K := by
      rw [pow_add] at j
      apply le_of_mul_le_mul_right _ (show 0 < u^q by exact pow_pos (by linarith) _)
      linarith only [j]
    calc
      _ ≤ u * |F b| * u^3 := by gcongr
      _ = |F b| * u^4 := by ring
      _ ≤ K := y

theorem spatialPower (q n : ℕ) {r s : ℝ} (h : r*(q+n) ≤ s) :
    Real.exp r ^ (q+n) ≤ Real.exp s := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add]
  linarith

end ScoreDecay

