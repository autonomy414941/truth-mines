module

public import TruthMines.Results.WeakStationaryEnd.Form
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

/-! # The radial and angular equations for the transverse pair -/

namespace Ray
open Disk

def weighted (Z : Field) (F : Scalar) (y : Plane) := y.1 * pull Z F y

abbrev uz (g : Sym2Field4) (Z : Field) := weighted Z (Xd g 3)
abbrev vz' (g : Sym2Field4) (Z : Field) := weighted Z (tw g 3)

variable {Z : Field} {g : Sym2Field4} {a R q : ℝ} {F : Scalar}
variable (h : End g R a) (H : Graph g R q Z)
include H

lemma weighted_smooth (hf : Admissible Z F) : ContDiff ℝ ∞ (weighted Z F) :=
  contDiff_fst.mul (smooth_pull H hf)

lemma dwt (hf : Admissible Z F) (r θ : ℝ) :
    r * along ex (weighted Z F) (r,θ) - weighted Z F (r,θ) =
      r * dr g r θ (atP Z (r,θ)) F := by
  rw [(has_x (weighted_smooth H hf) r θ).unique
    ((hasDerivAt_id' r).mul (has_x (smooth_pull H hf) r θ)), ← dpr H hf]
  unfold weighted
  ring

lemma dwy (hf : Admissible Z F) (r θ : ℝ) :
    along ey (weighted Z F) (r,θ) =
      r * (dy g r θ (atP Z (r,θ)) F + err g Z (r,θ) * dz r (atP Z (r,θ)) F) := by
  rw [(has_y (weighted_smooth H hf) r θ).unique
    ((has_y (smooth_pull H hf) r θ).const_mul r),dpa H hf]

include h

lemma admX : Admissible Z (X g) := fun w => h.stat.smoothα (H.reg w).mem _

lemma admU : Admissible Z (Xd g 3) := fun w => h.stat.smoothPart (H.reg w).mem _ _

lemma eq_pair (r θ : ℝ) :
    let y := (r,θ)
    let p := atP Z y
    let x := r * along ex (uz g Z) y - uz g Z y
    let k := along ey (uz g Z) y
    (r * along ex (vz' g Z) y - vz' g Z y =
      ma g θ p * x + mb g θ p * k + lo g r θ p (err g Z y)) ∧
    (along ey (vz' g Z) y =
      mc g θ p * x - ma g θ p * k + up g r θ p (err g Z y)) := by
  have he := rotateRows (transverse h.stat (reg H (r,θ))) θ
  dsimp only [uz,vz']
  rw [dwt H (admU h H),dwt H (twist h H 3),dwy H (admU h H),dwy H (twist h H 3)]
  unfold lo up dr dy dz
  rw [he.1,he.2]
  constructor <;> ring

lemma eq_norm (r θ : ℝ) :
    let y := (r,θ)
    let p := atP Z y
    form g Z ey y =
      -(mc g θ p * (r * along ex (pull Z (X g)) y) -
        ma g θ p * along ey (pull Z (X g)) y + coeff g r θ p * X g p +
        err g Z y * (vy g r p + ma g θ p * ux g r p)) := by
  have he := (rotateRows (zeroth h.stat (reg H (r,θ))) θ).2
  dsimp only
  rw [form_a H,dpr H (admX h H),dpa H (admX h H),he]
  have eq1 : horizontal g (X g) 0 = u g 1 := rfl
  have eq2 : horizontal g (X g) 1 = u g 2 := rfl
  have eq3 : part 2 (X g) = Xd g 3 := rfl
  unfold dr dy dz coeff ux
  rw [eq1,eq2,eq3]
  unfold ang
  ring

end Ray
end TruthMines.Results.WeakStationaryEnd
