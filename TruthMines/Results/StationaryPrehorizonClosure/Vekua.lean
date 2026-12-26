module

public import TruthMines.Results.StationaryPrehorizonClosure.TwistContraction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # First-order Ernst equation across a singular stationary limit

We use the nonsingular screen in arbitrary adapted coordinates. The
real coefficient shift and the positive coefficient scale below describe
the two real horizontal directions in the complex equation.
-/

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}

def shift (g : Sym2Field4) (p : Vec4) := -G g 1 2 p / G g 2 2 p
def scale (g : Sym2Field4) (p : Vec4) := area g p / G g 2 2 p

def ratio (g : Sym2Field4) (p : Vec4) :=
  -spatialDet g p / (density g p + c g p * area g p)

def br (g : Sym2Field4) (p : Vec4) :=
  (ratio g p * (u g 1 p + shift g p * u g 2 p) +
    area g p * (Q g 1 p + shift g p * Q g 2 p) -
    scale g p * mixed g 2 p * twistScreen g p) / density g p

def bi (g : Sym2Field4) (p : Vec4) :=
  (ratio g p * scale g p * u g 2 p +
    area g p * scale g p * Q g 2 p +
    (mixed g 1 p + shift g p * mixed g 2 p) * twistScreen g p) / density g p

namespace Regular

theorem area_pos (hr : Regular g U p) : 0 < area g p := Real.sqrt_pos.mpr hr.det

theorem scale_pos (hr : Regular g U p) : 0 < scale g p := div_pos hr.area_pos hr.pos

theorem shift_mul (hr : Regular g U p) : shift g p * G g 2 2 p = -G g 1 2 p :=
  div_mul_cancel₀ _ hr.pos.ne'

theorem scale_mul (hr : Regular g U p) : scale g p * G g 2 2 p = area g p :=
  div_mul_cancel₀ _ hr.pos.ne'

theorem scale_off (_hr : Regular g U p) :
    scale g p * G g 1 2 p = -area g p * shift g p := by
  unfold shift scale
  ring

theorem shift_off (hr : Regular g U p) :
    G g 1 1 p + shift g p * G g 1 2 p = area g p * scale g p := by
  have he : area g p ^ 2 = discr g p := Real.sq_sqrt hr.det.le
  unfold discr at he
  have hh := hr.pos
  unfold shift scale
  field_simp
  linarith

end Regular

namespace Stationary

variable (h : Stationary g U)
include h

theorem denom (hr : Regular g U p) :
    0 < density g p + c g p * area g p :=
  add_pos (h.density_pos hr.mem) (mul_pos hr.trans hr.area_pos)

theorem ratio_eq (hr : Regular g U p) :
    ratio g p * X g p = density g p - c g p * area g p := by
  unfold ratio
  rw [div_mul_eq_mul_div, div_eq_iff (h.denom hr).ne']
  linear_combination -(h.density_sq hr)

theorem vekua_re (hr : Regular g U p) :
    u g 1 p + shift g p * u g 2 p - scale g p * horiz g 2 (tw g) p =
      br g p * X g p := by
  have he := h.tw_screen hr 2
  rw [h.G_sym hr.mem 2 1] at he
  unfold br
  rw [div_mul_eq_mul_div, eq_div_iff (h.density_pos hr.mem).ne']
  linear_combination -scale g p * he -
    (u g 1 p + shift g p * u g 2 p) * h.ratio_eq hr -
    (X g p * Q g 2 p - c g p * u g 2 p) * hr.scale_off -
    (c g p * u g 1 p - X g p * Q g 1 p) * hr.scale_mul

theorem vekua_im (hr : Regular g U p) :
    horiz g 1 (tw g) p + shift g p * horiz g 2 (tw g) p + scale g p * u g 2 p =
      bi g p * X g p := by
  have he := h.tw_screen hr 2
  rw [h.G_sym hr.mem 2 1] at he
  unfold bi
  rw [div_mul_eq_mul_div, eq_div_iff (h.density_pos hr.mem).ne']
  linear_combination h.tw_screen hr 1 + shift g p * he -
    (scale g p * u g 2 p) * h.ratio_eq hr +
    (X g p * Q g 2 p - c g p * u g 2 p) * hr.shift_off +
    (c g p * u g 1 p - X g p * Q g 1 p) * hr.shift_mul

theorem smoothArea (hr : Regular g U p) : ContDiffAt ℝ ∞ (area g) p :=
  (h.smoothDiscr hr).sqrt hr.det.ne'

theorem smoothShift (hr : Regular g U p) : ContDiffAt ℝ ∞ (shift g) p :=
  (h.smoothG hr 1 2).neg.div (h.smoothG hr 2 2) hr.pos.ne'

theorem smoothScale (hr : Regular g U p) : ContDiffAt ℝ ∞ (scale g) p :=
  (h.smoothArea hr).div (h.smoothG hr 2 2) hr.pos.ne'

theorem smoothRatio (hr : Regular g U p) : ContDiffAt ℝ ∞ (ratio g) p :=
  (h.smoothSpatial hr.mem).neg.div ((h.smoothDensity hr.mem).add
    ((h.smoothα hr.mem 3).mul (h.smoothArea hr))) (h.denom hr).ne'

theorem smoothBr (hr : Regular g U p) : ContDiffAt ℝ ∞ (br g) p := by
  have hs := h.smoothShift hr
  have hm := h.smoothMixed hr
  have hd := h.smoothScale hr
  have ha := h.smoothArea hr
  have hu := h.smoothU hr
  have hp := h.smoothScreen hr
  have ht := h.smoothRatio hr
  have hq : ∀ i, ContDiffAt ℝ ∞ (Q g i) p := fun i => h.smoothCurl hr.mem i 3
  unfold br
  exact ContDiffAt.div (by fun_prop) (h.smoothDensity hr.mem) (h.density_pos hr.mem).ne'

theorem smoothBi (hr : Regular g U p) : ContDiffAt ℝ ∞ (bi g) p := by
  have hs := h.smoothShift hr
  have hm := h.smoothMixed hr
  have hd := h.smoothScale hr
  have ha := h.smoothArea hr
  have hu := h.smoothU hr
  have hp := h.smoothScreen hr
  have ht := h.smoothRatio hr
  have hq : ∀ i, ContDiffAt ℝ ∞ (Q g i) p := fun i => h.smoothCurl hr.mem i 3
  unfold bi
  exact ContDiffAt.div (by fun_prop) (h.smoothDensity hr.mem) (h.density_pos hr.mem).ne'

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure
