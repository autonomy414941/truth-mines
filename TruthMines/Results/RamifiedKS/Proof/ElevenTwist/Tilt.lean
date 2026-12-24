module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Mirror

/-!
# Orthogonal coordinates at the ordinary intersection with the fourth mirror

The signed variable is v. The original ternary section is v = c r.
On this section the fourth reflection meets the old period curve
in a single transverse point in a neighborhood of the origin.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

variable {K : Type} [Field K] [CharZero K] {u : K}

def c (u : K) : K := (11-2*u)/20

def frame (u x y r v : K) : Four K :=
  ![x-3*u*y+u*r/2,-u*x-(5+7*u)*y+(7+u)*r/5,(6+2*u)*y-(7+u)*r/10,v-c u*r]

theorem signed (hu : u^2 = u+1) (x y r v : K) :
    mirror u (frame u x y r v) = frame u x y r (-v) := by
  funext i
  fin_cases i <;> simp [mirror,frame,c]
  grind

omit [CharZero K] in
theorem ternary (u x y r v : K) :
    frame u x y r v 3 = 0 ↔ v = c u*r := by
  simp [frame,sub_eq_zero]

def along (u : K) : K := (29+12*u)/10*(1-c u)
def across (u : K) : K := 6+4*u

set_option maxHeartbeats 850000 in
theorem gram (hu : u^2 = u+1) (x y r v X Y R V : K) :
    pair u (frame u x y r v) (frame u X Y R V) =
    -(2+8*u)*x*X - (22+110*u)*y*Y + along u*r*R + across u*v*V := by
  simp [pair,matrix,frame,c,along,across,mulVec,dotProduct,Fin.sum_univ_succ]
  grind

theorem tilt_pos {u : ℝ} (hu : u^2 = u+1) (hp : 1 < u) :
    0 < c u ∧ c u < 1 ∧ 0 < along u ∧ 0 < across u := by
  have h₂ : u < 2 := by nlinarith
  have hc : c u < 1 := by unfold c; linarith
  exact ⟨by unfold c; linarith, hc, mul_pos (by positivity) (sub_pos.mpr hc),
    by unfold across; positivity⟩

end Tilt

end Bend

end

end TruthMines.ElevenTwist
