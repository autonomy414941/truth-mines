module

public import TruthMines.Results.MatchedSpinEnds.FrameAction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Regularity and the character of the projected curvature row. -/
@[expose] public noncomputable section
open Complex
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n}

lemma Natural.smooth (h : Natural A g) (k : Ix) : ContDiff ℝ 2 (correction A k) := by
  have hv : ContDiff ℝ 2 (value (m := m) (n := n)) := by
    unfold value
    fun_prop
  have hd (v i j) (a : Ix) : ContDiff ℝ 2 (fun p : Point m n =>
      fderiv ℝ (A v i j) (value p) (velocity p a)) :=
    (((h.regular v i j).fderiv_right (m := 2) (by decide)).comp hv).clm_apply
      (by unfold velocity; fun_prop)
  have hs (v i j) : ContDiff ℝ 2 (fun p : Point m n => A v i j (value p)) :=
    ((h.regular v i j).of_le (by decide)).comp hv
  unfold correction du dv
  apply ContDiff.add
  · exact ((hd true 3 k 0).add (contDiff_const.mul (hd true 3 k 1))).sub
      ((hd false 3 k 2).add (contDiff_const.mul (hd false 3 k 3)))
  · exact ContDiff.sum fun j _ => ((hs false 3 j).mul (hs true j k)).sub
      ((hs true 3 j).mul (hs false j k))

def character (r : Rotation m n) (k : Ix) : ℂ :=
  r.phase false * r.phase true * r.spin 3 / r.spin k

lemma Covariant.lift {r : Rotation m n} (hr : Covariant A r) (hin : ∀ i, r.spin i ≠ 0)
    (p : Point m n) (k : Ix)
    (hu : du (A true 3 k) (r.point p) = character r k * du (A true 3 k) p)
    (hv : dv (A false 3 k) (r.point p) = character r k * dv (A false 3 k) p) :
    correction A k (r.point p) = character r k * correction A k p := by
  rw [correction, correction, hu, hv, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold Covariant at hr
  simp only [r.acts, hr, character]
  have hj := hin j
  have hk := hin k
  field_simp

end TruthMines.Results.MatchedSpinEnds
