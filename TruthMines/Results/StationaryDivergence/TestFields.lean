module

public import TruthMines.Results.StationaryDivergence.ThreeTests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Regularity of the varying tests in the invariant plane. -/
@[expose] public noncomputable section
open Set
namespace TruthMines.Results.StationaryDivergence

namespace Plane

def grad (S : Scalar) (z : Pt) : Sample.Grad :=
  ⟨fderiv ℝ S z (1, 0), fderiv ℝ S z (0, 1)⟩

/-- The unknown coefficients are S, D and A. The prescribed weight supplies
the other data. We retain the three components of their derivative test. -/
structure Fields where
  L : Scalar
  M : Scalar
  P : Scalar
  U : Scalar
  S : Scalar
  D : Scalar
  A : Scalar

namespace Fields
variable (f : Fields) (a b z : Pt)

def W := f.D - f.P * f.S
def H := f.S + f.W

/-- Bounds on the quadratic remainders are uniform on each test box. There is
no lower bound on the rate at which either block coefficient goes to zero. -/
structure Tests (C : ℝ) : Prop where
  rL : Regular a b f.L
  rM : Regular a b f.M
  rP : Regular a b f.P
  rU : Regular a b f.U
  rS : Regular a b f.S
  rD : Regular a b f.D
  diff : ∀ z ∈ Icc a b, f.L z ≠ f.M z
  s0 : ∀ z ∈ Icc a b, 0 ≤ f.S z
  w0 : ∀ z ∈ Icc a b, 0 ≤ f.W z
  transverse : ∀ z ∈ Icc a b, ∀ x y e,
    0 ≤ Sample.cross (grad f.A z) (grad f.S z) (grad f.D z) x y e +
      C * f.H z * (x ^ 2 + y ^ 2 + e ^ 2)
  longitudinal : ∀ z ∈ Icc a b, ∀ x y,
    0 ≤ f.L z * x * (grad f.S z).on x y + f.M z * y * (grad f.D z).on x y -
      f.U z * y * (grad f.A z).on x y + C * f.H z * (x ^ 2 + y ^ 2)

/-- The two columns of the flux will multiply S and D. -/
def sample : Sample := ⟨b.2 - z.2, b.1 - z.1, f.L z, f.M z, f.P z, f.U z⟩

def xx : Scalar := fun z => (f.sample b z).xx
def yx : Scalar := fun z => (f.sample b z).yx
def xy : Scalar := fun z => (f.sample b z).xy
def yy : Scalar := fun z => (f.sample b z).yy
def cost : Scalar := fun z => (f.sample b z).cost

def F : Scalar := f.xx b * f.S + f.xy b * f.D
def G : Scalar := f.yx b * f.S + f.yy b * f.D

variable {f a b z} {C : ℝ}

theorem Tests.regular (h : f.Tests a b C) (hz : z ∈ Icc a b) :
    ContDiffAt ℝ 1 (f.xx b) z ∧ ContDiffAt ℝ 1 (f.yx b) z ∧
    ContDiffAt ℝ 1 (f.xy b) z ∧ ContDiffAt ℝ 1 (f.yy b) z ∧
    ContDiffAt ℝ 1 (f.cost b) z := by
  have hr : ContDiffAt ℝ 1 (fun z : Pt => b.2 - z.2) z := by fun_prop
  have hs : ContDiffAt ℝ 1 (fun z : Pt => b.1 - z.1) z := by fun_prop
  have hl := h.rL z hz
  have hm := h.rM z hz
  have hp := h.rP z hz
  have hu := h.rU z hz
  have hb : ContDiffAt ℝ 1 (fun w => (f.sample b w).b) z :=
    ((((hr.mul (hp.sub contDiffAt_const)).sub hs).sub contDiffAt_const).sub hm).div
      (hl.sub hm) (sub_ne_zero.mpr (h.diff z hz))
  have hvx : ContDiffAt ℝ 1 (fun w => (f.sample b w).vx) z := hs.mul hb
  have hvy : ContDiffAt ℝ 1 (fun w => (f.sample b w).vy) z :=
    hr.mul (contDiffAt_const.sub hb)
  have hk : ContDiffAt ℝ 1 (fun w => (f.sample b w).k) z :=
    (hr.mul (hp.sub contDiffAt_const)).sub ((contDiffAt_const.add hl).mul hb)
  have hux : ContDiffAt ℝ 1 (fun w => (f.sample b w).ux) z := hvx.add (hs.mul hk)
  have huy : ContDiffAt ℝ 1 (fun w => (f.sample b w).uy) z := hvy.sub (hr.mul hk)
  exact ⟨((hux.pow 2).add (hs.pow 2)).add (hl.mul (hvx.pow 2)),
    ((huy.mul hux).sub (hr.mul hs)).add ((hl.mul hvy).mul hvx),
    ((hux.mul huy).sub (hs.mul hr)).add ((hm.mul hvx).mul hvy),
    ((huy.pow 2).add (hr.pow 2)).add (hm.mul (hvy.pow 2)),
    ((((hux.pow 2).add (huy.pow 2)).add ((hu.mul hvy).pow 2)).add
      (((hs.pow 2).add (hr.pow 2)).add ((hk.mul (hu.mul hvy)).pow 2))).add
      ((hvx.pow 2).add (hvy.pow 2))⟩

theorem Tests.smooth_flux (h : f.Tests a b C) : Regular a b (f.F b) ∧ Regular a b (f.G b) := by
  constructor <;> intro w hw <;> obtain ⟨hxx, hyx, hxy, hyy, _⟩ := h.regular hw
  · exact (hxx.mul (h.rS w hw)).add (hxy.mul (h.rD w hw))
  · exact (hyx.mul (h.rS w hw)).add (hyy.mul (h.rD w hw))

end Fields

end Plane

end TruthMines.Results.StationaryDivergence
