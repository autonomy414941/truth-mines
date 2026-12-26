module

public import TruthMines.Results.StationaryPrehorizonClosure.Differentiated
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # The terms proportional to surface gravity

Every expression produced here is smooth times the norm X,
a horizontal derivative of X, a twist component or the horizontal
curl. This keeps the estimates uniform even at zero surface gravity.
-/

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4}

abbrev Er (g : Sym2Field4) := discrepancy g (reL g) (br g)
abbrev Ei (g : Sym2Field4) := discrepancy g (imL g) (bi g)

def curvature (g : Sym2Field4) (p : Vec4) :=
  part 0 (A g 2) p + A g 1 p * part 2 (A g 2) p -
  (part 1 (A g 1) p + A g 2 p * part 2 (A g 1) p)

namespace Regular

theorem er₁ (hr : Regular g U p) :
    Er g 0 p = -shift g p * twistScreen g p - A g 1 p * Er g 2 p := by
  have hm : A g 1 p * α g 3 p = -α g 1 p := Stationary.A_mul hr.trans 1
  simp [Er, discrepancy, insertion, Stationary.dot_reL, twistScreen, Q, curl]
  linear_combination -(br g p) * hm

theorem er₂ (hr : Regular g U p) :
    Er g 1 p = twistScreen g p - A g 2 p * Er g 2 p := by
  have hm : A g 2 p * α g 3 p = -α g 2 p := Stationary.A_mul hr.trans 2
  simp [Er, discrepancy, insertion, Stationary.dot_reL, twistScreen, Q, curl]
  linear_combination -(br g p) * hm

theorem ei₁ (hr : Regular g U p) :
    Ei g 0 p = -scale g p * twistScreen g p - A g 1 p * Ei g 2 p := by
  have hm : A g 1 p * α g 3 p = -α g 1 p := Stationary.A_mul hr.trans 1
  simp [Ei, discrepancy, insertion, Stationary.dot_imL, twistScreen, Q, curl]
  linear_combination -(bi g p) * hm

theorem ei₂ (hr : Regular g U p) :
    Ei g 1 p = -(A g 2 p * Ei g 2 p) := by
  have hm : A g 2 p * α g 3 p = -α g 2 p := Stationary.A_mul hr.trans 2
  simp [Ei, discrepancy, insertion, Stationary.dot_imL, curl]
  linear_combination -(bi g p) * hm

end Regular

namespace Stationary

variable (h : Stationary g U)
include h

theorem er₃ (hr : Regular g U p) :
    Er g 2 p = ((ratio g p * (Q g 1 p + shift g p * Q g 2 p)) * X g p -
       (c g p * ratio g p) * (u g 1 p + shift g p * u g 2 p) +
       (c g p * scale g p * mixed g 2 p) * twistScreen g p) / density g p := by
  have he : Er g 2 p = Q g 1 p + shift g p * Q g 2 p - br g p * c g p := by
    simp [Er, discrepancy, insertion, dot_reL, Q, curl, c]
  rw [he, eq_div_iff (h.density_pos hr.mem).ne']
  have hb : br g p * density g p = _ :=
    div_mul_cancel₀ _ (h.density_pos hr.mem).ne'
  linear_combination -(Q g 1 p + shift g p * Q g 2 p) * h.ratio_eq hr - c g p * hb

theorem ei₃ (hr : Regular g U p) :
    Ei g 2 p = ((ratio g p * scale g p * Q g 2 p) * X g p -
       (c g p * ratio g p * scale g p) * u g 2 p -
       (c g p * (mixed g 1 p + shift g p * mixed g 2 p)) * twistScreen g p) /
         density g p := by
  have he : Ei g 2 p = scale g p * Q g 2 p - bi g p * c g p := by
    simp [Ei, discrepancy, insertion, dot_imL, Q, curl, c]
  rw [he, eq_div_iff (h.density_pos hr.mem).ne']
  have hb : bi g p * density g p = _ :=
    div_mul_cancel₀ _ (h.density_pos hr.mem).ne'
  linear_combination -(scale g p * Q g 2 p) * h.ratio_eq hr - c g p * hb

theorem twistScreen_eq (hr : Regular g U p) :
    twistScreen g p =
    ((mixed g 1 p * Q g 2 p - mixed g 2 p * Q g 1 p) * X g p -
      (mixed g 1 p * c g p) * u g 2 p + (mixed g 2 p * c g p) * u g 1 p -
      density g p * W g 2 p) / (c g p ^ 2 - X g p * g p 3 3) := by
  rw [eq_div_iff hr.coeff.ne']
  have he : W g 2 p = tw g 3 p := rfl
  rw [he]
  linear_combination h.tw_vertical hr

theorem derivative_A (hr : Regular g U p) (i : Ix) (j : Jx) :
    part j (A g i) p * c g p + A g i p * part j (c g) p = -part j (α g i) p := by
  have ha := (h.smoothA hr i).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (c g) p := (h.smoothα hr.mem 3).differentiableAt (by simp)
  have he := part_eq (f := fun x => A g i x * c g x) (f' := fun x => -α g i x)
    ((h.regular_nhds hr).mono fun _ hz => A_mul hz.trans i) j
  rw [part_mul ha hc] at he
  rw [he]
  unfold part pderiv4
  rw [fderiv_fun_neg]
  rfl

theorem curvature_eq (hr : Regular g U p) :
    curvature g p = -(twistScreen g p / c g p) := by
  rw [← neg_div, eq_div_iff hr.trans.ne']
  unfold curvature twistScreen Q
  have he (i j : Jx) : curl g i.succ j.succ p =
      part i (α g j.succ) p - part j (α g i.succ) p := rfl
  change _ = -(curl g (Fin.succ (0 : Jx)) (Fin.succ (1 : Jx)) p +
      A g 2 p * curl g (Fin.succ (0 : Jx)) (Fin.succ (2 : Jx)) p -
      A g 1 p * curl g (Fin.succ (1 : Jx)) (Fin.succ (2 : Jx)) p)
  simp_rw [he]
  change _ = -(part 0 (α g 2) p - part 1 (α g 1) p +
    A g 2 p * (part 0 (c g) p - part 2 (α g 1) p) -
    A g 1 p * (part 1 (c g) p - part 2 (α g 2) p))
  linear_combination h.derivative_A hr 2 0 + A g 1 p * h.derivative_A hr 2 2 -
    h.derivative_A hr 1 1 - A g 2 p * h.derivative_A hr 1 2

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure
