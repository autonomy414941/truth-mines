module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # A reflected Schwarzschild–de Sitter comparison on the same marked rectangle

At ℓ=1/7 and M=3/7 the black-hole and cosmological horizons are 1 and 2.
The signed radius speed is smooth through both ends, unlike the unsigned
square root. Reflection interchanges the horizon markings, not the axis rods. -/
@[expose] public noncomputable section
open Set Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS
open Background
abbrev Speed := angleSpeed (1/7) 0 1 2
abbrev RadClock := Clock Speed (sqrt ((1/7:ℝ)*(1-0)*(1+0+1+2))) (sqrt ((1/7:ℝ)*(2-0)*(2+0+1+2)))
theorem hasClock : Nonempty RadClock := (clocks (a:=0) (by norm_num : (0:ℝ)<1/7)
  (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)).1
def R (C : RadClock) (x : ℝ) := angleR 1 2 (C.time.symm x)
def D (C : RadClock) (x : ℝ) := sin (C.time.symm x)*Speed (C.time.symm x)/2
def U (C : RadClock) (x : ℝ) := D C x/R C x
def B (r : ℝ) := r-2*r^3/7-3/7
def P (r : ℝ) := 3/(7*r)-r^2/7

theorem radius_bounds (C : RadClock) (x : ℝ) : 1≤R C x ∧ R C x≤2 := range_angle (by norm_num) _
private theorem arpos (t : ℝ) : 0<(1/7:ℝ)*(angleR 1 2 t-0)*(angleR 1 2 t+0+1+2) := by
  have h:=(range_angle (by norm_num : (1:ℝ)<2) t).1
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
private theorem speed_smooth (n : ℕ) : ContDiff ℝ n Speed := by
  unfold Speed angleSpeed
  apply ContDiff.sqrt _ (fun t => (arpos t).ne')
  unfold angleR;fun_prop
private theorem smoothInv (C : RadClock) (n : ℕ) : ContDiff ℝ n C.time.symm := by
  induction n with
  | zero => exact contDiff_zero.mpr C.time.symm.continuous
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (C.inverseDerivative x).differentiableAt,by simp,?_⟩
    rw [show deriv (C.time.symm : ℝ→ℝ) = Speed ∘ C.time.symm from funext fun x => (C.inverseDerivative x).deriv]
    exact (speed_smooth n).comp ih

theorem smoothR (C : RadClock) (n : ℕ) : ContDiff ℝ n (R C) := by
  have inv:=smoothInv C n
  unfold R angleR;fun_prop
theorem smoothD (C : RadClock) (n : ℕ) : ContDiff ℝ n (D C) := by
  exact (((smoothInv C n).sin).mul ((speed_smooth n).comp (smoothInv C n))).div_const 2
theorem smoothU (C : RadClock) (n : ℕ) : ContDiff ℝ n (U C) :=
  (smoothD C n).div (smoothR C n) (fun x => by linarith [(radius_bounds C x).1])
theorem radDeriv (C : RadClock) (x : ℝ) : HasDerivAt (R C) (D C x) x := by
  let t:=C.time.symm x
  have h:HasDerivAt (angleR 1 2) ((2-1)*sin t/2) t := by
    unfold angleR
    simpa only [mul_neg,neg_neg] using (((hasDerivAt_cos t).const_mul (2-1)).const_sub (1+2)).div_const 2
  apply (h.comp x (C.inverseDerivative x)).congr_deriv
  unfold D;dsimp only [t];ring
theorem speedSq (C : RadClock) (x : ℝ) :
    D C x ^2=(R C x)^2-(R C x)^4/7-6*(R C x)/7 := by
  let t:=C.time.symm x
  have h : Speed t ^2= (1/7:ℝ)*(angleR 1 2 t-0)*(angleR 1 2 t+0+1+2) :=
    sq_sqrt (arpos t).le
  change (sin t*Speed t/2)^2=_
  rw [div_pow,mul_pow,h]
  change _=(angleR 1 2 t)^2-(angleR 1 2 t)^4/7-6*(angleR 1 2 t)/7
  unfold angleR
  rw [show sin t^2=1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  ring

theorem Dpos (C : RadClock) {x : ℝ} (hx : x∈Ioo (C.time 0) (C.time π)) : 0<D C x := by
  have l : 0<C.time.symm x := by simpa using C.time.symm.strictMono hx.1
  have r : C.time.symm x<π := by simpa using C.time.symm.strictMono hx.2
  exact div_pos (mul_pos (sin_pos_of_pos_of_lt_pi l r) (sqrt_pos.mpr (arpos _))) (by norm_num)
theorem dDeriv (C : RadClock) {x : ℝ} (hx : x∈Ioo (C.time 0) (C.time π)) :
    HasDerivAt (D C) (B (R C x)) x := by
  have h:=((smoothD C 1).differentiable (by norm_num) x).hasDerivAt
  have r:=radDeriv C x
  have e:=(((r.pow 2).sub ((r.pow 4).div_const 7)).sub ((r.const_mul 6).div_const 7))
  have eq : (fun z=>D C z^2)=(fun z=>R C z^2-R C z^4/7-6*R C z/7):=funext (speedSq C)
  have e' := e
  change HasDerivAt (fun z=>R C z^2-R C z^4/7-6*R C z/7) _ x at e'
  rw [←eq] at e'
  have v:=(h.pow 2).unique e'
  apply h.congr_deriv
  apply mul_left_cancel₀ (Dpos C hx).ne'
  unfold B
  norm_num at v
  linarith only [v]
theorem uDeriv (C : RadClock) {x : ℝ} (hx : x∈Ioo (C.time 0) (C.time π)) :
    HasDerivAt (U C) (P (R C x)) x := by
  have r0 : R C x≠0 := by linarith [(radius_bounds C x).1]
  apply ((dDeriv C hx).div (radDeriv C x) r0).congr_deriv
  unfold P B
  field_simp [r0]
  nlinarith only [speedSq C x]
theorem pDeriv (C : RadClock) (x : ℝ) : HasDerivAt (fun z => P (R C z))
    (-(D C x)*(3/(7*(R C x)^2)+2*(R C x)/7)) x := by
  have r:=radDeriv C x
  have r0 : R C x≠0 := by linarith [(radius_bounds C x).1]
  have h:=((r.const_mul 7).inv (mul_ne_zero (by norm_num) r0)).const_mul 3
  apply (h.sub ((r.pow 2).div_const 7)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>by
    simp only [P,div_eq_mul_inv,Pi.sub_apply,Pi.inv_apply,Pi.pow_apply]) |>.congr_deriv
  field_simp [r0];ring
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.SdS
