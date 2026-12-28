/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationClock
public import TruthMines.Results.KerrDeSitterUniqueness.Statement.FlagshipDefinitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-! # Genuine global cosine coordinates for the two families.

The signed radial and angular speeds are smooth on the whole reflected
coordinate line. The ordinary interior Jacobian is nonzero, with
explicit inverse by the principal arccosine on the open interval. -/

@[expose] public noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge

abbrev PolarClock (l a : ℝ) :=
  Clock (polarSpeed l a) 1 (sqrt (1+l*a^2))

theorem polarSpeed_pos {l a : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    0 < polarSpeed l a x := sqrt_pos.mpr (by positivity : 0 < 1+l*a^2*(cos x)^2)

theorem polarSpeed_smooth {l a : ℝ} (hl : 0 ≤ l) :
    ContDiff ℝ ∞ (polarSpeed l a) := by
  unfold polarSpeed
  exact (show ContDiff ℝ ∞ (fun x : ℝ => 1+l*a^2*(cos x)^2) from by fun_prop).sqrt
    (fun x => by positivity)

theorem polarSpeed_even_zero (l a x : ℝ) : polarSpeed l a (-x)=polarSpeed l a x := by simp [polarSpeed]
theorem polarSpeed_even_pi (l a x : ℝ) : polarSpeed l a (2*π-x)=polarSpeed l a x := by simp [polarSpeed, cos_two_pi_sub]

theorem polarClock_exists {l a : ℝ} (hl : 0 ≤ l) : Nonempty (PolarClock l a) := by
  apply clock_exists (polarSpeed_smooth hl).continuous (by norm_num)
  intro t
  have h : (cos t)^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)]
  unfold polarSpeed
  constructor
  · exact le_sqrt_of_sq_le (by nlinarith [mul_nonneg (mul_nonneg hl (sq_nonneg a)) (sq_nonneg (cos t))])
  · apply sqrt_le_sqrt
    nlinarith [mul_nonneg (mul_nonneg hl (sq_nonneg a)) (sub_nonneg.mpr h)]

namespace Polar

variable {l a : ℝ} (C : PolarClock l a)

def u (y : ℝ) := cos (clockAngle C y)
def signedSin (y : ℝ) := sin (clockAngle C y)
def quotient (y : ℝ) := clockSineQuot C y
def δ (y : ℝ) := 1+l*a^2*(u C y)^2
def inverse (u : ℝ) := clockAngleInv C (arccos u)

theorem u_bounds (y : ℝ) : -1 ≤ u C y ∧ u C y ≤ 1 := ⟨neg_one_le_cos _,cos_le_one _⟩
theorem u_zero : u C 0 = 1 := by simp [u,clockAngle_zero]
theorem u_pi : u C π = -1 := by simp [u,clockAngle_pi]
theorem u_smooth (hl : 0≤l) : ContDiff ℝ ∞ (u C) :=
  Real.contDiff_cos.comp (clockAngle_smooth C (polarSpeed_smooth hl))
theorem signedSin_smooth (hl : 0≤l) : ContDiff ℝ ∞ (signedSin C) :=
  Real.contDiff_sin.comp (clockAngle_smooth C (polarSpeed_smooth hl))
theorem quotient_smooth (hl : 0≤l) : ContDiff ℝ ∞ (quotient C) :=
  clockSineQuot_smooth C (polarSpeed_smooth hl) (polarSpeed_even_zero l a) (polarSpeed_even_pi l a)
theorem quotient_pos (hl : 0≤l) {y : ℝ} (hy : y∈Icc 0 π) : 0<quotient C y :=
  clockSineQuot_pos C (polarSpeed_pos hl) hy

theorem quotient_zero : quotient C 0 = clockScale C * sqrt (1+l*a^2) := by
  rw [quotient,clockSineQuot_zero]
  simp [polarSpeed]
theorem quotient_pi : quotient C π = clockScale C * sqrt (1+l*a^2) := by
  rw [quotient,clockSineQuot_pi]
  simp [polarSpeed]
theorem sine_factor (y : ℝ) : signedSin C y = sin y * quotient C y :=
  clockSineQuot_factor C (polarSpeed_even_zero l a) (polarSpeed_even_pi l a) y
theorem sine_sq (y : ℝ) : signedSin C y ^ 2 = 1 - (u C y)^2 := by
  unfold signedSin u
  linarith [sin_sq_add_cos_sq (clockAngle C y)]
theorem δ_pos (hl : 0≤l) (y : ℝ) : 0<δ C y := by unfold δ; positivity
theorem u_reflect_zero (y : ℝ) : u C (-y)=u C y := by
  rw [u,u,clockAngle_reflect_zero C (polarSpeed_even_zero l a),cos_neg]
theorem u_reflect_pi (y : ℝ) : u C (2*π-y)=u C y := by
  rw [u,u,clockAngle_reflect_pi C (polarSpeed_even_pi l a),cos_two_pi_sub]
theorem quotient_reflect_zero (y : ℝ) : quotient C (-y)=quotient C y :=
  clockSineQuot_even_zero C (polarSpeed_even_zero l a) y
theorem quotient_reflect_pi (y : ℝ) : quotient C (2*π-y)=quotient C y :=
  clockSineQuot_even_pi C (polarSpeed_even_pi l a) y

theorem u_rate (y : ℝ) :
    HasDerivAt (u C) (-(clockScale C * signedSin C y * sqrt (δ C y))) y := by
  convert (clockAngle_rate C y).cos using 1
  · rfl
  · change -(clockScale C * sin (clockAngle C y) * polarSpeed l a (clockAngle C y)) = _
    ring

theorem u_rate_sq (hl : 0≤l) (y : ℝ) :
    deriv (u C) y ^ 2 = clockScale C^2*(1-(u C y)^2)*δ C y := by
  rw [(u_rate C y).deriv,neg_sq,mul_pow,mul_pow,
    sq_sqrt (δ_pos C hl y).le,sine_sq]


theorem interior (y : ℝ) (hy : y∈Ioo 0 π) : |u C y|<1 := by
  have ht := (clockAngle_mem C y).2 hy
  apply abs_lt.mpr
  constructor
  · simpa [u] using Real.strictAntiOn_cos
      ⟨ht.1.le,ht.2.le⟩ (show π∈Icc 0 π from ⟨pi_pos.le,le_rfl⟩) ht.2
  · simpa [u] using Real.strictAntiOn_cos
      (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩) ⟨ht.1.le,ht.2.le⟩ ht.1

theorem inverse_left (y : ℝ) (hy : y∈Ioo 0 π) : inverse C (u C y)=y := by
  have ht := (clockAngle_mem C y).2 hy
  unfold inverse u
  rw [arccos_cos ht.1.le ht.2.le,clockAngleInv_left]

theorem inverse_maps {z : ℝ} (hz : |z|<1) : inverse C z∈Ioo 0 π := by
  apply (clockAngle_mem C _).mp
  rw [inverse,clockAngleInv_right]
  exact ⟨arccos_pos.mpr (abs_lt.mp hz).2,arccos_lt_pi.mpr (abs_lt.mp hz).1⟩

theorem inverse_right {z : ℝ} (hz : |z|<1) : u C (inverse C z)=z := by
  unfold inverse u
  rw [clockAngleInv_right,cos_arccos (abs_lt.mp hz).1.le (abs_lt.mp hz).2.le]

theorem inverse_smoothAt (hl : 0≤l) {z : ℝ} (hz : |z|<1) :
    ContDiffAt ℝ ∞ (inverse C) z := by
  exact (clockAngleInv_smooth C (polarSpeed_smooth hl) (polarSpeed_pos hl)).contDiffAt.comp z
    (contDiffAt_arccos (ne_of_gt (abs_lt.mp hz).1) (ne_of_lt (abs_lt.mp hz).2))

end Polar

abbrev RadialClock (P : SubextremalKerrDeSitterParams) :=
  Clock (angleSpeed (P.Λ/3) P.r_m P.r_b P.r_c)
    (sqrt ((P.Λ/3)*(P.r_b-P.r_m)*(P.r_b+P.r_m+P.r_b+P.r_c)))
    (sqrt ((P.Λ/3)*(P.r_c-P.r_m)*(P.r_c+P.r_m+P.r_b+P.r_c)))

theorem radialClock_exists (P : SubextremalKerrDeSitterParams) : Nonempty (RadialClock P) :=
  (clocks (a:=P.a) (div_pos P.Λ_pos (by norm_num)) P.r_m_nonneg P.r_m_lt_r_b P.r_b_lt_r_c).1

namespace Radial

variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P)

abbrev speed := angleSpeed (P.Λ/3) P.r_m P.r_b P.r_c

theorem rb_pos : 0 < P.r_b := P.r_m_nonneg.trans_lt P.r_m_lt_r_b
theorem rc_pos : 0 < P.r_c := (rb_pos P).trans P.r_b_lt_r_c

theorem speed_radicand_pos (t : ℝ) :
    0 < (P.Λ/3)*(angleR P.r_b P.r_c t-P.r_m)*
       (angleR P.r_b P.r_c t+P.r_m+P.r_b+P.r_c) := by
  have h := (range_angle P.r_b_lt_r_c t).1
  exact mul_pos (mul_pos (div_pos P.Λ_pos (by norm_num))
    (sub_pos.mpr (P.r_m_lt_r_b.trans_le h))) (by linarith [rb_pos P,rc_pos P,P.r_m_nonneg])

theorem speed_pos (t : ℝ) : 0 < speed P t := sqrt_pos.mpr (speed_radicand_pos P t)

theorem speed_smooth : ContDiff ℝ ∞ (speed P) := by
  unfold speed angleSpeed
  apply ContDiff.sqrt _ (fun x => (speed_radicand_pos P x).ne')
  unfold angleR
  fun_prop

theorem speed_even_zero (t : ℝ) : speed P (-t)=speed P t := by simp [speed,angleSpeed,angleR]
theorem speed_even_pi (t : ℝ) : speed P (2*π-t)=speed P t := by simp [speed,angleSpeed,angleR,cos_two_pi_sub]

def r (x : ℝ) := angleR P.r_b P.r_c (clockAngle C x)
def signedRoot (x : ℝ) := (P.r_c-P.r_b)/2*sin (clockAngle C x)*speed P (clockAngle C x)
def rootQuot (x : ℝ) := (P.r_c-P.r_b)/2*clockSineQuot C x*speed P (clockAngle C x)
def inverse (z : ℝ) := clockAngleInv C (arccos ((P.r_b+P.r_c-2*z)/(P.r_c-P.r_b)))

theorem r_bounds (x : ℝ) : P.r_b≤r P C x ∧ r P C x≤P.r_c :=
  range_angle P.r_b_lt_r_c _
theorem r_pos (x : ℝ) : 0<r P C x := (rb_pos P).trans_le (r_bounds P C x).1
theorem r_zero : r P C 0=P.r_b := by rw [r,clockAngle_zero]; simp [angleR]; ring
theorem r_pi : r P C π=P.r_c := by rw [r,clockAngle_pi]; simp [angleR]

theorem r_smooth : ContDiff ℝ ∞ (r P C) := by
  have H := clockAngle_smooth C (speed_smooth P)
  unfold r angleR
  fun_prop

theorem rootQuot_smooth : ContDiff ℝ ∞ (rootQuot P C) :=
  (contDiff_const.mul (clockSineQuot_smooth C (speed_smooth P) (speed_even_zero P) (speed_even_pi P))).mul
    ((speed_smooth P).comp (clockAngle_smooth C (speed_smooth P)))

theorem rootQuot_pos {x : ℝ} (hx : x∈Icc 0 π) : 0<rootQuot P C x :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr P.r_b_lt_r_c) (by norm_num))
    (clockSineQuot_pos C (speed_pos P) hx)) (speed_pos P _)

theorem root_factor (x : ℝ) : signedRoot P C x=sin x * rootQuot P C x := by
  unfold signedRoot rootQuot
  rw [clockSineQuot_factor C (speed_even_zero P) (speed_even_pi P)]
  ring

theorem delta_factor (z : ℝ) :
    kdsDeltaRScalar P.Λ P.M P.a z =
      (P.Λ/3)*(z-P.r_m)*(z-P.r_b)*(P.r_c-z)*(z+P.r_m+P.r_b+P.r_c) := by
  exact rootFactor P.r_m_lt_r_b P.r_b_lt_r_c
    (show TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial.delta (P.Λ/3) P.M P.a P.r_m=0 from P.root_m)
    (show TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial.delta (P.Λ/3) P.M P.a P.r_b=0 from P.root_b)
    (show TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial.delta (P.Λ/3) P.M P.a P.r_c=0 from P.root_c) z

theorem root_sq (x : ℝ) : signedRoot P C x^2 = kdsDeltaRScalar P.Λ P.M P.a (r P C x) := by
  let t := clockAngle C x
  change ((P.r_c-P.r_b)/2*sin t*speed P t)^2 =
    kdsDeltaRScalar P.Λ P.M P.a (angleR P.r_b P.r_c t)
  rw [delta_factor P,mul_pow]
  have hs : (speed P t)^2 = (P.Λ/3)*(angleR P.r_b P.r_c t-P.r_m)*
      (angleR P.r_b P.r_c t+P.r_m+P.r_b+P.r_c) := sq_sqrt (speed_radicand_pos P t).le
  have hsin : ((P.r_c-P.r_b)/2*sin t)^2 =
      (angleR P.r_b P.r_c t-P.r_b)*(P.r_c-angleR P.r_b P.r_c t) := by
    unfold angleR
    rw [mul_pow,show sin t^2=1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
    ring
  rw [hs,hsin]
  ring

theorem r_rate (x : ℝ) : HasDerivAt (r P C) (clockScale C * signedRoot P C x) x := by
  have h := (clockAngle_rate C x).cos
  convert ((h.const_mul (P.r_c-P.r_b)).const_sub (P.r_b+P.r_c)).div_const 2 using 1
  · rfl
  · unfold signedRoot speed; ring

theorem r_rate_sq (x : ℝ) :
    deriv (r P C) x^2=clockScale C^2*kdsDeltaRScalar P.Λ P.M P.a (r P C x) := by
  rw [(r_rate P C x).deriv,mul_pow,root_sq]

theorem r_reflect_zero (x : ℝ) : r P C (-x)=r P C x := by
  unfold r angleR
  rw [clockAngle_reflect_zero C (speed_even_zero P),cos_neg]
theorem r_reflect_pi (x : ℝ) : r P C (2*π-x)=r P C x := by
  unfold r angleR
  rw [clockAngle_reflect_pi C (speed_even_pi P),cos_two_pi_sub]
theorem rootQuot_reflect_zero (x : ℝ) : rootQuot P C (-x)=rootQuot P C x := by
  unfold rootQuot
  rw [clockSineQuot_even_zero C (speed_even_zero P),clockAngle_reflect_zero C (speed_even_zero P),speed_even_zero]
theorem rootQuot_reflect_pi (x : ℝ) : rootQuot P C (2*π-x)=rootQuot P C x := by
  unfold rootQuot
  rw [clockSineQuot_even_pi C (speed_even_pi P),clockAngle_reflect_pi C (speed_even_pi P),speed_even_pi]

theorem r_interior {x : ℝ} (hx : x∈Ioo 0 π) : P.r_b < r P C x ∧ r P C x < P.r_c := by
  have ht := (clockAngle_mem C x).2 hx
  have h : -1 < cos (clockAngle C x) := by
    simpa using Real.strictAntiOn_cos ⟨ht.1.le,ht.2.le⟩
      (show π∈Icc 0 π from ⟨pi_pos.le,le_rfl⟩) ht.2
  have hh : cos (clockAngle C x) < 1 := by
    simpa using Real.strictAntiOn_cos (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ⟨ht.1.le,ht.2.le⟩ ht.1
  unfold r angleR
  constructor <;> nlinarith [mul_pos (sub_pos.mpr P.r_b_lt_r_c) (sub_pos.mpr hh),
    mul_pos (sub_pos.mpr P.r_b_lt_r_c) (show 0<1+cos (clockAngle C x) by linarith)]
theorem root_pos {x : ℝ} (hx : x∈Ioo 0 π) : 0<signedRoot P C x := by
  rw [root_factor]
  exact mul_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) (rootQuot_pos P C (Ioo_subset_Icc_self hx))

theorem inverse_argument {z : ℝ} (hz : P.r_b<z ∧ z<P.r_c) :
    -1 < (P.r_b+P.r_c-2*z)/(P.r_c-P.r_b) ∧ (P.r_b+P.r_c-2*z)/(P.r_c-P.r_b)<1 := by
  constructor
  · apply (lt_div_iff₀ (sub_pos.mpr P.r_b_lt_r_c)).mpr
    linarith [hz.2]
  · apply (div_lt_iff₀ (sub_pos.mpr P.r_b_lt_r_c)).mpr
    linarith [hz.1]

theorem inverse_left {x : ℝ} (hx : x∈Ioo 0 π) : inverse P C (r P C x)=x := by
  have ht := (clockAngle_mem C x).2 hx
  unfold inverse r angleR
  rw [show (P.r_b+P.r_c-2*((P.r_b+P.r_c-(P.r_c-P.r_b)*cos (clockAngle C x))/2))/(P.r_c-P.r_b)
        = cos (clockAngle C x) by field_simp [sub_ne_zero.mpr P.r_b_lt_r_c.ne']; ring,
    arccos_cos ht.1.le ht.2.le,clockAngleInv_left]

theorem inverse_maps {z : ℝ} (hz : P.r_b<z ∧ z<P.r_c) : inverse P C z∈Ioo 0 π := by
  have h := inverse_argument P hz
  apply (clockAngle_mem C _).mp
  rw [inverse,clockAngleInv_right]
  exact ⟨arccos_pos.mpr h.2,arccos_lt_pi.mpr h.1⟩

theorem inverse_right {z : ℝ} (hz : P.r_b<z ∧ z<P.r_c) : r P C (inverse P C z)=z := by
  have h := inverse_argument P hz
  unfold inverse r angleR
  rw [clockAngleInv_right,cos_arccos h.1.le h.2.le]
  field_simp [sub_ne_zero.mpr P.r_b_lt_r_c.ne']; ring

theorem inverse_smoothAt {z : ℝ} (hz : P.r_b<z ∧ z<P.r_c) :
    ContDiffAt ℝ ∞ (inverse P C) z := by
  have h := inverse_argument P hz
  let F : ℝ → ℝ := fun x => (P.r_b+P.r_c-2*x)/(P.r_c-P.r_b)
  have hF : ContDiffAt ℝ ∞ F z := by unfold F; fun_prop
  have ha : ContDiffAt ℝ ∞ arccos (F z) := contDiffAt_arccos (ne_of_gt h.1) (ne_of_lt h.2)
  exact (clockAngleInv_smooth C (speed_smooth P) (speed_pos P)).contDiffAt.comp z (ha.comp z hF)

end Radial

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
