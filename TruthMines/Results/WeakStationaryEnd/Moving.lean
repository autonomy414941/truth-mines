module

public import TruthMines.Results.WeakStationaryEnd.Chain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Derivatives of the moving matrix -/

namespace Ray
open Disk

def az (g : Sym2Field4) (Z : Field) (y : Plane) := ma g y.2 (atP Z y)
def bz (g : Sym2Field4) (Z : Field) (y : Plane) := mb g y.2 (atP Z y)
def cz (g : Sym2Field4) (Z : Field) (y : Plane) := mc g y.2 (atP Z y)

variable {Z : Field} {g : Sym2Field4} {a R q : ℝ}
variable (h : End g R a) (H : Graph g R q Z)
include h H

lemma admA : Admissible Z (aa g) :=
  fun w => (h.stat.smoothShift (H.reg w)).neg.div (h.stat.smoothScale (H.reg w))
    (H.reg w).scale_pos.ne'

lemma admB : Admissible Z (bb g) :=
  fun w => ((h.stat.smoothShift (H.reg w)).mul (admA h H w)).sub (h.stat.smoothScale (H.reg w))

lemma admC : Admissible Z (cc g) :=
  fun w => contDiffAt_const.div (h.stat.smoothScale (H.reg w)) (H.reg w).scale_pos.ne'

lemma smooth_az : ContDiff ℝ ∞ (az g Z) := by
  have hx := smooth_pull H (admA h H)
  have hy := smooth_pull H (admB h H)
  have hz := smooth_pull H (admC h H)
  exact (((contDiff_snd.cos.pow 2).sub (contDiff_snd.sin.pow 2)).mul hx).add
    ((contDiff_snd.cos.mul contDiff_snd.sin).mul (hy.add hz))

lemma smooth_bz : ContDiff ℝ ∞ (bz g Z) := by
  have hx := smooth_pull H (admA h H)
  have hy := smooth_pull H (admB h H)
  have hz := smooth_pull H (admC h H)
  exact (((contDiff_snd.cos.pow 2).mul hy).sub ((contDiff_snd.sin.pow 2).mul hz)).sub
    (((contDiff_const.mul contDiff_snd.cos).mul contDiff_snd.sin).mul hx)

lemma smooth_cz : ContDiff ℝ ∞ (cz g Z) := by
  have hx := smooth_pull H (admA h H)
  have hy := smooth_pull H (admB h H)
  have hz := smooth_pull H (admC h H)
  exact (((contDiff_snd.cos.pow 2).mul hz).sub ((contDiff_snd.sin.pow 2).mul hy)).sub
    (((contDiff_const.mul contDiff_snd.cos).mul contDiff_snd.sin).mul hx)

lemma dAt (r θ : ℝ) : r * along ex (az g Z) (r,θ) = mAt g r θ (atP Z (r,θ)) := by
  have hx := has_x (smooth_pull H (admA h H)) r θ
  have hy := has_x (smooth_pull H (admB h H)) r θ
  have hz := has_x (smooth_pull H (admC h H)) r θ
  rw [(has_x (smooth_az h H) r θ).unique ((hx.const_mul (cos θ ^ 2 - sin θ ^ 2)).add
    ((hy.add hz).const_mul (cos θ * sin θ)))]
  unfold mAt applyM turnA
  rw [← dpr H (admA h H),← dpr H (admB h H),← dpr H (admC h H)]
  ring

lemma dCt (r θ : ℝ) : r * along ex (cz g Z) (r,θ) = mCt g r θ (atP Z (r,θ)) := by
  have hx := has_x (smooth_pull H (admA h H)) r θ
  have hy := has_x (smooth_pull H (admB h H)) r θ
  have hz := has_x (smooth_pull H (admC h H)) r θ
  rw [(has_x (smooth_cz h H) r θ).unique (((hz.const_mul (cos θ ^ 2)).sub
    (hy.const_mul (sin θ ^ 2))).sub (hx.const_mul (2 * cos θ * sin θ)))]
  unfold mCt applyM turnC
  rw [← dpr H (admA h H),← dpr H (admB h H),← dpr H (admC h H)]
  ring

lemma dAy (r θ : ℝ) : along ey (az g Z) (r,θ) =
    mAy g r θ (atP Z (r,θ)) + err g Z (r,θ) * mAz g r θ (atP Z (r,θ)) := by
  have hx := has_y (smooth_pull H (admA h H)) r θ
  have hy := has_y (smooth_pull H (admB h H)) r θ
  have hz := has_y (smooth_pull H (admC h H)) r θ
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hd := ((((hc.pow 2).sub (hs.pow 2)).mul hx).add ((hc.mul hs).mul (hy.add hz)))
  rw [(has_y (smooth_az h H) r θ).unique hd,
    dpa H (admA h H),dpa H (admB h H),dpa H (admC h H)]
  simp only [mAy,mAz,applyM,mb,mc,polarM,turnA,turnB,turnC,pull,Function.comp_apply,
    Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  ring

lemma dBy (r θ : ℝ) : along ey (bz g Z) (r,θ) =
    mBy g r θ (atP Z (r,θ)) + err g Z (r,θ) * mBz g r θ (atP Z (r,θ)) := by
  have hx := has_y (smooth_pull H (admA h H)) r θ
  have hy := has_y (smooth_pull H (admB h H)) r θ
  have hz := has_y (smooth_pull H (admC h H)) r θ
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hd := ((((hc.pow 2).mul hy).sub ((hs.pow 2).mul hz)).sub (((hc.const_mul 2).mul hs).mul hx))
  rw [(has_y (smooth_bz h H) r θ).unique hd,
    dpa H (admA h H),dpa H (admB h H),dpa H (admC h H)]
  simp only [mBy,mBz,applyM,ma,polarM,turnA,turnB,pull,Function.comp_apply,
    Pi.mul_apply,Pi.pow_apply]
  ring

end Ray
end TruthMines.Results.WeakStationaryEnd
