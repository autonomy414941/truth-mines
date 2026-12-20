module

public import TruthMines.MontgomeryPairs.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A fixed pair of tapers for Xu's moment formulas

We stay strictly inside the two ranges of exponents. The formulas for
the mixed covariance split at θ, where the mollifier taper cuts off.
All of the integrals here are unnormalized.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory

namespace TruthMines.MontgomeryPairs.Xu

def θ : ℝ := 49999/100000
def ψ : ℝ := 99999/100000

def P (x : ℝ) : ℝ := 1.07*x - 0.56*x^2

/-- Used on [0,θ] only. -/
def taper (u : ℝ) : ℝ := P (1-u/θ)

def g (v : ℝ) : ℝ := 21/20 - 3/5*v^2

/-- The nonnegative test function at a difference of ordinates times
log(X/(2π)). The factor 2π in Xu's Fourier convention cancels. -/
def test (x : ℝ) : ℝ := (∫ v in -(1/2)..1/2, g v * cos (ψ*x*v))^2

/-- Dilated autocorrelation on [0,ψ]. -/
def k (u : ℝ) : ℝ :=
  (∫ v in u/ψ-1/2..1/2, g v * g (v-u/ψ)) / ψ

def offset : ℝ := 1 - k 0 / 2

def A : ℝ := P 1 / 2 + ∫ u in 0..θ, taper u

def V : ℝ := ((P 1)^2 + (∫ u in (0:ℝ)..1, (deriv P u)^2) / θ) / 12

def μ : ℝ := -(∫ u in 0..ψ, u*k u)

def meanQ : ℝ := μ + offset

def secondD : ℝ := A^2 + V

def secondQ : ℝ := meanQ^2 + (∫ u in 0..ψ, u*(k u)^2) - μ^2

def mixed : ℝ :=
  A * meanQ +
    (∫ u in 0..θ, k u * ((P 1 - taper u)/2 + (∫ v in 0..u, taper v) - P 1*(u+u^2)/2)) +
    (∫ u in θ..ψ, k u * (A - P 1*(u+u^2)/2))

theorem test_continuous : Continuous test := by
  refine Continuous.pow ?_ 2
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x v => g v * cos (ψ*x*v)) (s := fun _ => 1/2)
  · unfold Function.uncurry g
    fun_prop
  · exact continuous_const

/- Check the polynomial integral evaluations by coefficient comparison. -/

private def series (x : ℝ) (n : ℕ) : List ℝ → ℝ
  | [] => 0
  | a :: as => a * x^n + series x (n+1) as

private def total (a b : ℝ) (n : ℕ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c * ((b^(n+1)-a^(n+1))/(n+1 : ℝ)) + total a b (n+1) cs

private theorem series_continuous (n : ℕ) (cs : List ℝ) : Continuous (fun x => series x n cs) := by
  induction cs generalizing n with
  | nil => exact continuous_const
  | cons c cs ih => exact (continuous_const.mul (continuous_id.pow n)).add (ih _)

private theorem series_integral (a b : ℝ) (n : ℕ) (cs : List ℝ) :
    (∫ x in a..b, series x n cs) = total a b n cs := by
  induction cs generalizing n with
  | nil => simp [series,total]
  | cons c cs ih =>
    simp only [series,total]
    rw [intervalIntegral.integral_add (f := fun x => c*x^n) (g := fun x => series x (n+1) cs)
      ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      ((series_continuous _ _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, ih]

private theorem evaluate {f : ℝ → ℝ} (a b : ℝ) (cs : List ℝ)
    (h : ∀ x, f x = series x 0 cs) : (∫ x in a..b, f x) = total a b 0 cs := by
  rw [funext h, series_integral]

theorem test_zero : test 0 = 1 := by
  simp only [test,mul_zero,zero_mul,cos_zero,mul_one]
  rw [evaluate _ _ [21/20,0,-3/5] (f := g) (by intro x; simp only [g,series]; ring)]
  norm_num [total]

private theorem convolution (u : ℝ) :
    (∫ v in u-1/2..1/2, g v * g (v-u)) =
      501/500 - 81/100*u - 3/5*u^2 + 21/50*u^3 - 3/250*u^5 := by
  rw [evaluate _ _ [441/400-63/100*u^2,63/50*u,-63/50+9/25*u^2,-18/25*u,9/25]
    (f := fun v => g v * g (v-u)) (by intro v; simp only [g,series]; ring)]
  norm_num [total]
  ring

private theorem kernel (u : ℝ) :
    k u = (501/500 - 81/100*(u/ψ) - 3/5*(u/ψ)^2 + 21/50*(u/ψ)^3 - 3/250*(u/ψ)^5)/ψ := by
  rw [k, convolution]

private theorem primitive (u : ℝ) :
    (∫ v in 0..u, taper v) = 51/100*u + u^2/(40*θ) - 14/75*u^3/θ^2 := by
  rw [evaluate _ _ [51/100,1/20/θ,-14/25/θ^2] (f := taper)
    (by intro v; simp only [taper,P,series]; ring)]
  norm_num [total]
  ring

private theorem A_value : A = 25749791/60000000 := by
  rw [A, primitive]
  norm_num [P,θ]

private theorem V_value : V = (0.51^2 + (10939/30000) / θ) / 12 := by
  have hd : ∀ u, deriv P u = 1.07-1.12*u := by
    intro u
    have h := ((hasDerivAt_id' u).const_mul (1.07:ℝ)).sub
      (((hasDerivAt_id' u).pow 2).const_mul (0.56:ℝ))
    unfold P
    exact h.deriv.trans (by ring)
  simp only [V,hd]
  rw [evaluate _ _ [11449/10000,-1498/625,784/625] (f := fun u => (1.07-1.12*u)^2)
    (by intro v; simp only [series]; ring)]
  norm_num [total,P]

private theorem mean_J : μ = -114298857/700000000 := by
  rw [μ,evaluate _ _ [0,501/500/ψ,-81/100/ψ^2,-3/5/ψ^3,21/50/ψ^4,0,-3/250/ψ^6]
    (f := fun u => u*k u) (by intro u; simp only [series,kernel]; ring)]
  norm_num [total,ψ]

private theorem second_J : (∫ u in 0..ψ, u*(k u)^2) = 583321/7000000 := by
  rw [evaluate _ _ [0,251001/250000/ψ^2,-40581/25000/ψ^3,-5463/10000/ψ^4,
    22671/12500/ψ^5,-801/2500/ψ^6,-33003/62500/ψ^7,612/3125/ψ^8,
    9/625/ψ^9,-63/6250/ψ^10,0,9/62500/ψ^12]
    (f := fun u => u*(k u)^2) (by intro u; simp only [series,kernel]; ring)]
  norm_num [total,ψ]

private def againstK (a b c d e f : ℝ) : ℝ :=
  let q := 501/500/ψ
  let r := -81/100/ψ^2
  let s := -3/5/ψ^3
  let t := 21/50/ψ^4
  let w := -3/250/ψ^6
  total a b 0 [c*q,c*r+d*q,c*s+d*r+e*q,c*t+d*s+e*r+f*q,d*t+e*s+f*r,
    c*w+e*t+f*s,d*w+f*t,e*w,f*w]

private theorem cubic (a b c d e f : ℝ) {h : ℝ → ℝ}
    (hh : ∀ u, h u = c + d*u + e*u^2 + f*u^3) :
    (∫ u in a..b, k u * h u) = againstK a b c d e f := by
  unfold againstK
  apply evaluate
  intro u
  simp only [hh,series,kernel]
  ring

private theorem mixed_value :
    mixed = A * meanQ +
      againstK 0 θ 0 (51/200-1/40/θ) (7/25/θ^2+1/40/θ-51/200) (-14/75/θ^2) +
      againstK θ ψ A (-51/200) (-51/200) 0 := by
  unfold mixed
  congr 1
  · congr 1
    apply cubic
    intro u
    rw [primitive, taper, P, P]
    ring
  · apply cubic
    intro u
    unfold P
    ring

/-- Strict slack for all five limits. -/
theorem margins :
    0.429163 < A ∧ 0.335710 < meanQ ∧ secondD < 0.266630 ∧
    mixed < 0.195800 ∧ secondQ < 0.169372 := by
  rw [mixed_value,secondD,secondQ,A_value,V_value,second_J,meanQ,mean_J,offset,kernel]
  norm_num [againstK,total,θ,ψ]

end TruthMines.MontgomeryPairs.Xu
