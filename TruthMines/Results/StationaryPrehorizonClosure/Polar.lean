module

public import TruthMines.Results.StationaryPrehorizonClosure.PlaneSystem
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Polar coordinates adapted to the frozen first-order operator

The radius is an ordinary signed real variable in the smooth formulas.
Only later do we put r = exp t. The angular origin is chosen so that
the usual complex argument gives a representative in [0,2π].
-/

namespace Disk
open Real

def cyc (θ : ℝ) := Real.cos (θ - π)
def sn (θ : ℝ) := Real.sin (θ - π)

theorem cyc_sq (θ : ℝ) : cyc θ ^ 2 + sn θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem cyc_period : cyc (2*π) = cyc 0 := by
  simp [cyc, two_mul]

theorem sn_period : sn (2*π) = sn 0 := by
  simp [sn, two_mul]

theorem cyc_deriv (θ : ℝ) : HasDerivAt cyc (-sn θ) θ := by
  unfold cyc sn
  simpa only [mul_one] using ((hasDerivAt_id' θ).sub_const π).cos

theorem sn_deriv (θ : ℝ) : HasDerivAt sn (cyc θ) θ := by
  unfold cyc sn
  simpa only [mul_one] using ((hasDerivAt_id' θ).sub_const π).sin

variable (D : Disk)

/-- A unit circle in the coordinates determined by the symbol at the center. -/
def direction (x : Base) (θ : ℝ) : Plane :=
  (cyc θ, D.s (x,0) * cyc θ + D.d (x,0) * sn θ)

def turn (x : Base) (θ : ℝ) : Plane :=
  (-sn θ, D.s (x,0) * (-sn θ) + D.d (x,0) * cyc θ)

def polar (x : Base) (r θ : ℝ) : Domain := (x, r • D.direction x θ)

def m (x : Base) (r θ : ℝ) :=
  (cyc θ * D.d (x,0) + sn θ * (D.s (D.polar x r θ) - D.s (x,0))) /
    D.d (D.polar x r θ)

def n (x : Base) (r θ : ℝ) :=
  (D.m x r θ * (D.s (D.polar x r θ) - D.s (x,0)) +
    sn θ * D.d (D.polar x r θ)) / D.d (x,0)

def a (x : Base) (r θ : ℝ) := D.m x r θ * cyc θ + D.n x r θ * sn θ

def b (x : Base) (r θ : ℝ) := D.n x r θ * cyc θ - D.m x r θ * sn θ

theorem polar_zero (x : Base) (θ : ℝ) : D.polar x 0 θ = (x,0) := by
  simp [polar]

theorem polar_period (x : Base) (r : ℝ) : D.polar x r (2*π) = D.polar x r 0 := by
  rw [polar, polar, direction, direction, sn_period, cyc_period]

theorem b_period (x : Base) (r : ℝ) : D.b x r (2*π) = D.b x r 0 := by
  unfold b n m
  rw [sn_period, cyc_period, polar_period]

theorem turn_deriv (x : Base) (θ : ℝ) : HasDerivAt (D.direction x) (D.turn x θ) θ :=
  (cyc_deriv θ).prodMk (((cyc_deriv θ).const_mul (D.s (x,0))).add
    ((sn_deriv θ).const_mul (D.d (x,0))))

variable {D}
structure Smooth (D : Disk) : Prop where
  u : ContDiff ℝ ∞ D.u
  z : ContDiff ℝ ∞ D.z
  s : ContDiff ℝ ∞ D.s
  d : ContDiff ℝ ∞ D.d
  pos : ∀ y, 0 < D.d y

theorem smooth_iff : D.Smooth ↔ ∀ y, D.SmoothAt y := by
  constructor
  · intro h y
    exact ⟨h.u.contDiffAt, h.z.contDiffAt, h.s.contDiffAt, h.d.contDiffAt, h.pos _⟩
  · intro h
    exact ⟨contDiff_iff_contDiffAt.mpr fun y => (h y).u,
      contDiff_iff_contDiffAt.mpr fun y => (h y).z,
      contDiff_iff_contDiffAt.mpr fun y => (h y).s,
      contDiff_iff_contDiffAt.mpr fun y => (h y).d, fun y => (h y).pos⟩

namespace Smooth
variable (h : D.Smooth)
include h

theorem initial (x : Base) (θ : ℝ) : D.a x 0 θ = 1 ∧ D.b x 0 θ = 0 := by
  have hm : D.m x 0 θ = cyc θ := by
    simp [m, polar_zero, (h.pos (x,0)).ne']
  have hn : D.n x 0 θ = sn θ := by
    simp [n, polar_zero, (h.pos (x,0)).ne']
  unfold a b
  rw [hm, hn]
  constructor
  · simpa [pow_two] using cyc_sq θ
  · ring

theorem smooth_direction :
    ContDiff ℝ ∞ (fun y : Base × ℝ => D.direction y.1 y.2) := by
  have hs := h.s
  have hd := h.d
  unfold direction cyc sn
  fun_prop

theorem smooth_polar :
    ContDiff ℝ ∞ (fun y : Domain => D.polar y.1 y.2.1 y.2.2) := by
  have hd := h.smooth_direction.comp
    (f := fun y : Domain => (y.1,y.2.2)) (by fun_prop)
  exact contDiff_fst.prodMk (contDiff_snd.fst.smul hd)

theorem smooth_m :
    ContDiff ℝ ∞ (fun y : Domain => D.m y.1 y.2.1 y.2.2) := by
  have hs := h.s
  have hd := h.d
  have hp := h.smooth_polar
  unfold m cyc sn
  apply ContDiff.div
  · fun_prop
  · exact hd.comp hp
  · exact fun y => (h.pos _).ne'

theorem smooth_n :
    ContDiff ℝ ∞ (fun y : Domain => D.n y.1 y.2.1 y.2.2) := by
  have hs := h.s
  have hd := h.d
  have hp := h.smooth_polar
  have hm := h.smooth_m
  unfold n sn
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · exact fun _ => (h.pos _).ne'

theorem smooth_a :
    ContDiff ℝ ∞ (fun y : Domain => D.a y.1 y.2.1 y.2.2) := by
  have hm := h.smooth_m
  have hn := h.smooth_n
  unfold a cyc sn
  exact (hm.mul (by fun_prop)).add (hn.mul (by fun_prop))

theorem smooth_b :
    ContDiff ℝ ∞ (fun y : Domain => D.b y.1 y.2.1 y.2.2) := by
  have hm := h.smooth_m
  have hn := h.smooth_n
  unfold b cyc sn
  exact (hn.mul (by fun_prop)).sub (hm.mul (by fun_prop))

end Smooth

/-- Inverse coordinates on the disk, including its center. -/
def inverse (D : Disk) (y : Domain) :=
  complexify y.2.1 ((y.2.2 - D.s (y.1,0) * y.2.1) / D.d (y.1,0))

theorem inverse_zero (D : Disk) (x : Base) : D.inverse (x,0) = 0 := by
  simp [inverse, complexify, Complex.ext_iff]

namespace Smooth
variable (h : D.Smooth)
include h

theorem continuous_inverse : Continuous D.inverse := by
  have hs := h.s.continuous
  have hd := h.d.continuous
  have he (x y : ℝ) : complexify x y = Complex.ofRealCLM x + Complex.ofRealCLM y * Complex.I :=
    (Complex.re_add_im (complexify x y)).symm
  unfold inverse
  simp_rw [he]
  have hh : Continuous (fun y : Domain =>
      (y.2.2 - D.s (y.1,0) * y.2.1) / D.d (y.1,0)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun y => (h.pos _).ne')
  exact (Complex.ofRealCLM.continuous.comp continuous_snd.fst).add
    ((Complex.ofRealCLM.continuous.comp hh).mul continuous_const)

theorem inverse_eq_zero {y : Domain} (hy : D.inverse y = 0) : y.2 = 0 := by
  have hx : y.2.1 = 0 := congrArg Complex.re hy
  have hz : (y.2.2 - D.s (y.1,0) * y.2.1) / D.d (y.1,0) = 0 := congrArg Complex.im hy
  rw [hx, mul_zero, sub_zero, div_eq_zero_iff] at hz
  exact Prod.ext hx (hz.resolve_right (h.pos _).ne')

theorem polar_surj {y : Domain} (hy : y.2 ≠ 0) :
    ∃ θ ∈ Icc 0 (2 * π), D.polar y.1 ‖D.inverse y‖ θ = y := by
  let z := D.inverse y
  have hz : z ≠ 0 := fun he => hy (h.inverse_eq_zero he)
  have hv := (norm_pos_iff.mpr hz).ne'
  refine ⟨z.arg + π, ⟨by linarith [Complex.neg_pi_lt_arg z],
    by linarith [Complex.arg_le_pi z]⟩, ?_⟩
  have hc : ‖z‖ * cyc (z.arg + π) = y.2.1 := by
    rw [cyc, add_sub_cancel_right, Complex.cos_arg hz, mul_div_cancel₀ _ hv]
    rfl
  have hs : ‖z‖ * sn (z.arg + π) = (y.2.2 - D.s (y.1,0) * y.2.1) / D.d (y.1,0) := by
    rw [sn, add_sub_cancel_right, Complex.sin_arg, mul_div_cancel₀ _ hv]
    rfl
  refine Prod.ext rfl (Prod.ext hc ?_)
  change ‖z‖ * (D.s (y.1,0) * cyc _ + D.d (y.1,0) * sn _) = y.2.2
  rw [mul_add, mul_left_comm _ (D.s _), mul_left_comm ‖z‖ (D.d _), hc, hs,
    mul_div_cancel₀ _ (h.pos _).ne']
  ring

end Smooth
end Disk
end TruthMines.Results.StationaryPrehorizonClosure
