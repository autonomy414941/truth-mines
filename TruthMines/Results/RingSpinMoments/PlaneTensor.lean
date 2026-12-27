module

public import TruthMines.Results.RingSpinMoments.Realization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Cartesian components adapted to the two rotation planes. The sign
of k accounts for z being the negative of the second squared radius. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma RealValue.mul {f g : FieldFn} (hf : RealValue f) (hg : RealValue g) :
    RealValue (f*g) := by
  intro p
  rw [map_mul]
  conv_lhs =>
    rw [← hf p,← hg p,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [Complex.ofReal_mul,hf p,hg p]


lemma RealValue.add {f g : FieldFn} (hf : RealValue f) (hg : RealValue g) :
    RealValue (f+g) := by
  intro p
  rw [map_add,Complex.add_re,Complex.ofReal_add,hf p,hg p]

lemma RealValue.sub {f g : FieldFn} (hf : RealValue f) (hg : RealValue g) :
    RealValue (f-g) := by
  intro p
  rw [map_sub,Complex.sub_re,Complex.ofReal_sub,hf p,hg p]

lemma coord_real (i : Axis) : RealValue (coord i) := fun _ => rfl

def block (l h j k m c : FieldFn) : MatFn :=
  let u := coord 0
  let v := coord 1
  let x := coord 2
  let y := coord 3
  !![l+j*u*u, j*u*v, m*u*x+c*v*y, m*u*y-c*v*x;
     j*u*v, l+j*v*v, m*v*x-c*u*y, m*v*y+c*u*x;
     m*u*x+c*v*y, m*v*x-c*u*y, h-k*x*x, -(k*x*y);
     m*u*y-c*v*x, m*v*y+c*u*x, -(k*x*y), h-k*y*y]

variable (l h j k m c : FieldFn)

lemma symmetric_block (i r : Axis) : block l h j k m c i r = block l h j k m c r i := by
  fin_cases i <;> fin_cases r <;> rfl

lemma RealValue.neg {f : FieldFn} (hf : RealValue f) : RealValue (-f) := by
  intro p
  rw [map_neg,Complex.neg_re,Complex.ofReal_neg,hf p]

lemma real_block (hl : RealValue l) (hh : RealValue h) (hj : RealValue j)
    (hk : RealValue k) (hm : RealValue m) (hc : RealValue c) (i r : Axis) :
    RealValue (block l h j k m c i r) := by
  fin_cases i <;> fin_cases r <;> simp [block] <;>
    repeat' first
    | assumption
    | apply coord_real
    | apply RealValue.add
    | apply RealValue.neg
    | apply RealValue.sub
    | apply RealValue.mul

def r₁ (v : Moving) := coord 0*v 0 + coord 1*v 1
def r₂ (v : Moving) := coord 2*v 2 + coord 3*v 3
def o₁ (v : Moving) := coord 0*v 1 - coord 1*v 0
def o₂ (v : Moving) := coord 2*v 3 - coord 3*v 2

lemma bilinear (v u : Moving) :
    evaluate (block l h j k m c) v u =
      l*(v 0*u 0+v 1*u 1)+h*(v 2*u 2+v 3*u 3) +
      j*r₁ v*r₁ u-k*r₂ v*r₂ u+
      m*(r₁ v*r₂ u+r₂ v*r₁ u)+c*(o₁ v*o₂ u+o₂ v*o₁ u) := by
  simp [evaluate,block,r₁,r₂,o₁,o₂,Fin.sum_univ_four]
  ring

end Chart

end TruthMines.Results.RingSpinMoments
