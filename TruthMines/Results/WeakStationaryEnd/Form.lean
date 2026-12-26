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

/-! # The twist contribution integrates to zero -/

namespace Ray
open Disk

def pc₁ : Field := fun y => (planar y).1
def pc₂ : Field := fun y => (planar y).2

lemma smooth_pc₁ : ContDiff ℝ ∞ pc₁ := smooth_planar.fst
lemma smooth_pc₂ : ContDiff ℝ ∞ pc₂ := smooth_planar.snd

lemma pc₁_eq (v y : Plane) : along v pc₁ y = (along v planar y).1 := by
  change fderiv ℝ (Prod.fst ∘ planar) y v = _
  rw [((hasFDerivAt_fst (𝕜 := ℝ)).comp y
    (smooth_planar.differentiable (by simp) y).hasFDerivAt).fderiv]
  rfl

lemma pc₂_eq (v y : Plane) : along v pc₂ y = (along v planar y).2 := by
  change fderiv ℝ (Prod.snd ∘ planar) y v = _
  rw [((hasFDerivAt_snd (𝕜 := ℝ)).comp y
    (smooth_planar.differentiable (by simp) y).hasFDerivAt).fderiv]
  rfl

def form (g : Sym2Field4) (Z : Field) (v : Plane) (y : Plane) :=
  -(along v pc₁ y * pull Z (tw g 1) y + along v pc₂ y * pull Z (tw g 2) y +
    along v (vert Z) y * pull Z (tw g 3) y)

variable {Z : Field} {g : Sym2Field4} {a R q : ℝ}
variable (h : End g R a) (H : Graph g R q Z)
include H

lemma smooth_vert : ContDiff ℝ ∞ (vert Z) := H.smooth.comp smooth_planar

lemma form_r (r θ : ℝ) :
    form g Z ex (r,θ) =
      -rad θ (horiz g 1 (tw g) (atP Z (r,θ))) (horiz g 2 (tw g) (atP Z (r,θ))) := by
  rw [form,pc₁_eq,pc₂_eq,dpx,(vz H r θ).1]
  simp only [rad,pull,horiz,Function.comp_apply]
  ring

lemma form_a (r θ : ℝ) :
    form g Z ey (r,θ) = -(r * ang θ (horiz g 1 (tw g) (atP Z (r,θ)))
      (horiz g 2 (tw g) (atP Z (r,θ))) + err g Z (r,θ) * vy g r (atP Z (r,θ))) := by
  rw [form,pc₁_eq,pc₂_eq,dpy,(vz H r θ).2]
  simp only [ang,pull,horiz,vy,Function.comp_apply]
  ring

include h

lemma twist (i : Ix) : Admissible Z (tw g i) := fun w => h.stat.smoothTw (H.reg w).mem i

lemma form_smooth (v : Plane) : ContDiff ℝ ∞ (form g Z v) :=
  ((((smooth_along smooth_pc₁ v).mul (smooth_pull H (twist h H 1))).add
    ((smooth_along smooth_pc₂ v).mul (smooth_pull H (twist h H 2)))).add
    ((smooth_along (smooth_vert H) v).mul (smooth_pull H (twist h H 3)))).neg

lemma form_closed : along ex (form g Z ey) = along ey (form g Z ex) := by
  funext y
  have sp := smooth_vert H
  have sa := smooth_pc₁
  have sb := smooth_pc₂
  have sw (i : Ix) := smooth_pull H (twist h H i)
  have diff (v w : Plane) :
      along w (form g Z v) y =
        -(along w (along v pc₁) y * pull Z (tw g 1) y +
          along v pc₁ y * along w (pull Z (tw g 1)) y +
          (along w (along v pc₂) y * pull Z (tw g 2) y +
            along v pc₂ y * along w (pull Z (tw g 2)) y) +
          (along w (along v (vert Z)) y * pull Z (tw g 3) y +
            along v (vert Z) y * along w (pull Z (tw g 3)) y)) := by
    let A := (smooth_along sa v).mul (sw 1)
    let B := (smooth_along sb v).mul (sw 2)
    let C := (smooth_along sp v).mul (sw 3)
    unfold form
    rw [dneg ((A.add B).add C), dadd (A.add B) C,dadd A B,
      dmul (smooth_along sa v) (sw 1),dmul (smooth_along sb v) (sw 2),
      dmul (smooth_along sp v) (sw 3)]
  rw [diff, diff, along_comm sa.contDiffAt ex ey,along_comm sb.contDiffAt ex ey,
    along_comm sp.contDiffAt ex ey]
  simp only [pc₁_eq,pc₂_eq, dpull H (twist h H _)]
  have hc (i j : Jx) : part i (tw g j.succ) (atP Z y) =
      part j (tw g i.succ) (atP Z y) := h.stat.closed (reg H y).mem _ _
  have c12 : part 0 (tw g 2) (atP Z y) = part 1 (tw g 1) (atP Z y) := hc 0 1
  have c13 : part 0 (tw g 3) (atP Z y) = part 2 (tw g 1) (atP Z y) := hc 0 2
  have c23 : part 1 (tw g 3) (atP Z y) = part 2 (tw g 2) (atP Z y) := hc 1 2
  rw [c12,c13,c23]
  ring

lemma mean_twist (r : ℝ) : mean (2*π) (form g Z ey) r = 0 := by
  refine meanOfClosed (form_smooth h H ey) (form_smooth h H ex) ?_ ?_ (form_closed h H) r
  · intro t
    rw [form_r H,form_r H]
    simp [rad,atP,planar_seam]
  · intro θ
    rw [form_a H]
    simp [vy]

end Ray
end TruthMines.Results.WeakStationaryEnd
