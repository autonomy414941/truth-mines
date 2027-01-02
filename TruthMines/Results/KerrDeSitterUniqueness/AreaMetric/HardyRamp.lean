module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Smooth approximations of the exact logarithmic Hardy ramps

Normalize the integral of an actual smooth plateau cutoff. The
derivative is supported in the ramp interval. Its squared energy
is at most the reciprocal of the plateau length, and the decreasing
ramp has a sharp pointwise upper envelope. Passing the plateau
margin to zero recovers the linear ramp constants without requiring
piecewise-smooth variation or assuming a smoothing theorem. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Interval ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def hardyWindow (a b ε x:ℝ):ℝ :=
  Real.smoothTransition ((x-a)/ε)*Real.smoothTransition ((b-x)/ε)

def hardyWindowMass (a b ε:ℝ):ℝ:=∫x in a..b,hardyWindow a b ε x

def hardyRamp (a b ε x:ℝ):ℝ :=
  (∫t in a..x,hardyWindow a b ε t)/hardyWindowMass a b ε

theorem hardy_window_bounds (a b ε x:ℝ):
    0≤hardyWindow a b ε x ∧ hardyWindow a b ε x≤1:=by
  unfold hardyWindow
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem hardy_window_smooth (a b ε:ℝ):ContDiff ℝ ∞ (hardyWindow a b ε):=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

theorem hardy_window_zero_left {a b ε x:ℝ}(e0:0<ε)(hx:x≤a):
    hardyWindow a b ε x=0:=by
  unfold hardyWindow
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) e0.le),zero_mul]

theorem hardy_window_zero_right {a b ε x:ℝ}(e0:0<ε)(hx:b≤x):
    hardyWindow a b ε x=0:=by
  unfold hardyWindow
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) e0.le),mul_zero]

theorem hardy_window_plateau {a b ε x:ℝ}(e0:0<ε)(hx:x∈Icc (a+ε) (b-ε)):
    hardyWindow a b ε x=1:=by
  unfold hardyWindow
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ e0).mpr (by linarith only [hx.1])),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ e0).mpr (by linarith only [hx.2])),one_mul]

theorem hardy_window_mass_bounds {a b ε:ℝ}(e0:0<ε)(room:2*ε<b-a):
    b-a-2*ε≤hardyWindowMass a b ε ∧ hardyWindowMass a b ε≤b-a :=by
  have ab:a≤b:=by linarith only [room,e0]
  have A:a≤a+ε:=by linarith only [e0]
  have B:a+ε≤b-ε:=by linarith only [room]
  have C:b-ε≤b:=by linarith only [e0]
  have c:= (hardy_window_smooth a b ε).continuous
  have I(s t:ℝ):IntervalIntegrable (hardyWindow a b ε) volume s t:=c.intervalIntegrable _ _
  have Z1:0≤∫x in a..a+ε,hardyWindow a b ε x:=
    intervalIntegral.integral_nonneg A (fun x _=>(hardy_window_bounds a b ε x).1)
  have Z2:0≤∫x in b-ε..b,hardyWindow a b ε x:=
    intervalIntegral.integral_nonneg C (fun x _=>(hardy_window_bounds a b ε x).1)
  have X:(∫x in a+ε..b-ε,hardyWindow a b ε x)=b-a-2*ε:=by
    have h:∀x∈uIcc (a+ε) (b-ε),hardyWindow a b ε x=1:=fun x hx=>hardy_window_plateau e0 (uIcc_of_le B ▸ hx)
    rw [intervalIntegral.integral_congr h,intervalIntegral.integral_const]
    simp <;> ring
  constructor
  · unfold hardyWindowMass
    rw [←intervalIntegral.integral_add_adjacent_intervals (I a (b-ε)) (I (b-ε) b),
      ←intervalIntegral.integral_add_adjacent_intervals (I a (a+ε)) (I (a+ε) (b-ε)),X]
    linarith only [Z1,Z2]
  · unfold hardyWindowMass
    calc _ ≤ (∫x in a..b,(1:ℝ)):=
            intervalIntegral.integral_mono_on ab (I a b) intervalIntegrable_const
              (fun x _=>(hardy_window_bounds a b ε x).2)
         _ = _ := by simp

theorem hardy_ramp_deriv {a b ε:ℝ}(mass:hardyWindowMass a b ε≠0)(x:ℝ):
    HasDerivAt (hardyRamp a b ε) (hardyWindow a b ε x/hardyWindowMass a b ε) x:=by
  have c:Continuous (hardyWindow a b ε):=(hardy_window_smooth a b ε).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).div_const _

theorem hardy_ramp_smooth {a b ε:ℝ}(mass:hardyWindowMass a b ε≠0):
    ContDiff ℝ ∞ (hardyRamp a b ε) :=by
  have d:Differentiable ℝ (hardyRamp a b ε):=fun x=>(hardy_ramp_deriv mass x).differentiableAt
  have E:deriv (hardyRamp a b ε)=fun x=>hardyWindow a b ε x/hardyWindowMass a b ε:=
    funext fun x=>(hardy_ramp_deriv mass x).deriv
  have h:ContDiff ℝ ∞ (deriv (hardyRamp a b ε)):=by
    rw [E]
    exact (hardy_window_smooth a b ε).div_const _
  exact contDiff_infty_iff_deriv.2 ⟨d,h⟩

theorem hardy_ramp_left {a b ε x:ℝ}(e0:0<ε)(hx:x≤a):
    hardyRamp a b ε x=0:=by
  unfold hardyRamp
  have h:∀t∈uIcc a x,hardyWindow a b ε t=0:=by
    intro t ht
    rw [uIcc_of_ge hx] at ht
    exact hardy_window_zero_left e0 ht.2
  rw [intervalIntegral.integral_congr h]
  simp

theorem hardy_ramp_right {a b ε x:ℝ}(e0:0<ε)(mass:hardyWindowMass a b ε≠0)(hx:b≤x):
    hardyRamp a b ε x=1:=by
  have I(s t:ℝ):IntervalIntegrable (hardyWindow a b ε) volume s t:=
    (hardy_window_smooth a b ε).continuous.intervalIntegrable _ _
  have h:∀t∈uIcc b x,hardyWindow a b ε t=0:=by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact hardy_window_zero_right e0 ht.1
  unfold hardyRamp
  rw [←intervalIntegral.integral_add_adjacent_intervals (I a b) (I b x),intervalIntegral.integral_congr h]
  change (hardyWindowMass a b ε+(∫t in b..x,(0:ℝ)))/hardyWindowMass a b ε=1
  simp [mass]

theorem hardy_ramp_bounds {a b ε x:ℝ}(e0:0<ε)(room:2*ε<b-a)(hx:x∈Icc a b):
    0≤hardyRamp a b ε x ∧ hardyRamp a b ε x≤1 ∧
      0≤deriv (hardyRamp a b ε) x ∧
      1-hardyRamp a b ε x≤(b-x)/hardyWindowMass a b ε :=by
  let A:=hardyWindowMass a b ε
  have A0:0<A:=(show 0<b-a-2*ε by linarith only [room]).trans_le (hardy_window_mass_bounds e0 room).1
  have I(s t:ℝ):IntervalIntegrable (hardyWindow a b ε) volume s t:=
    (hardy_window_smooth a b ε).continuous.intervalIntegrable _ _
  have Z(s t:ℝ)(st:s≤t):0≤∫y in s..t,hardyWindow a b ε y:=
    intervalIntegral.integral_nonneg st (fun y _=>(hardy_window_bounds a b ε y).1)
  have sum:(∫y in a..x,hardyWindow a b ε y)+(∫y in x..b,hardyWindow a b ε y)=A:=
    intervalIntegral.integral_add_adjacent_intervals (I a x) (I x b)
  have u:(∫y in x..b,hardyWindow a b ε y)≤b-x:=by
    calc _≤(∫y in x..b,(1:ℝ)):=by
           exact intervalIntegral.integral_mono_on hx.2 (I x b) intervalIntegrable_const
             (fun y _=>(hardy_window_bounds a b ε y).2)
         _=_:=by simp
  constructor
  · exact div_nonneg (Z a x hx.1) A0.le
  constructor
  · apply (div_le_iff₀ A0).2
    linarith only [sum,Z x b hx.2]
  constructor
  · rw [(hardy_ramp_deriv A0.ne' x).deriv]
    exact div_nonneg (hardy_window_bounds a b ε x).1 A0.le
  · change 1-(∫y in a..x,hardyWindow a b ε y)/A≤(b-x)/A
    apply (le_div_iff₀ A0).2
    rw [sub_mul,one_mul,div_mul_cancel₀ _ A0.ne']
    linarith only [sum,u]

theorem hardy_ramp_energy {a b ε:ℝ}(e0:0<ε)(room:2*ε<b-a):
    (∫x in a..b,(deriv (hardyRamp a b ε) x)^2)≤1/hardyWindowMass a b ε :=by
  let A:=hardyWindowMass a b ε
  have A0:0<A:=(show 0<b-a-2*ε by linarith only [room]).trans_le (hardy_window_mass_bounds e0 room).1
  have ab:a≤b:=by linarith only [e0,room]
  have C:Continuous (hardyWindow a b ε):=(hardy_window_smooth a b ε).continuous
  have E:∀x∈uIcc a b,(deriv (hardyRamp a b ε) x)^2=(hardyWindow a b ε x/A)^2:=by
    intro x _
    rw [(hardy_ramp_deriv A0.ne' x).deriv]
  rw [intervalIntegral.integral_congr E]
  calc _ ≤ (∫x in a..b,hardyWindow a b ε x/A^2) := by
         apply intervalIntegral.integral_mono_on ab (((C.div_const A).pow 2).intervalIntegrable _ _) ((C.div_const (A^2)).intervalIntegrable _ _)
         intro x _
         obtain ⟨z0,z1⟩:=hardy_window_bounds a b ε x
         simp only [Pi.pow_apply,div_pow]
         exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg z0 (sub_nonneg.mpr z1)]) (sq_nonneg A)
       _ = _ := by
         rw [intervalIntegral.integral_div]
         change A/A^2=1/A
         field_simp [A0.ne']

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
