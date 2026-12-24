module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Place

/-!
# The tilted mirror and the triangle of half turns

The projection of the fourth axis lies on an open edge of
the developed triangle. It is neither a vertex nor the midpoint.
The two normal coefficients have opposite reflection characters
after the displayed linear change of coordinates.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


variable {K : Type} [Field K] [CharZero K] {u : K}

def half1 (u : K) (x : Four K) : Four K :=
  ![x 0 + u*x 1 + 2*u*x 2 + u*x 3,-x 1,-x 2,-x 3]
def half2 (u : K) (x : Four K) : Four K :=
  ![-x 0,(2+5*u)*x 0 + x 1 + (3+2*u)*x 2 + (3+2*u)*x 3,-x 2,-x 3]
def half3 (u : K) (x : Four K) : Four K :=
  ![-x 0,-x 1,2*u*x 0 + x 1 + x 2 + (1+u)*x 3,-x 3]
def mirror (u : K) (x : Four K) : Four K :=
  ![x 0,x 1,x 2,-u*x 0-x 1-(1+u)*x 2-x 3]

theorem axis1_place (hu : u^2 = u+1) (x : Four K) :
    scalar K axis1 *ᵥ place u x = -place u (half1 u x) := by
  funext j
  fin_cases j <;>
    simp [axis1,scalar_apply,Entries.read,place,half1,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

theorem axis2_place (hu : u^2 = u+1) (x : Four K) :
    scalar K axis2 *ᵥ place u x = -place u (half2 u x) := by
  funext j
  fin_cases j <;>
    simp [axis2,scalar_apply,Entries.read,place,half2,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

theorem axis3_place (hu : u^2 = u+1) (x : Four K) :
    scalar K axis3 *ᵥ place u x = -place u (half3 u x) := by
  funext j
  fin_cases j <;>
    simp [axis3,scalar_apply,Entries.read,place,half3,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

theorem axis4_place (hu : u^2 = u+1) (x : Four K) :
    scalar K axis4 *ᵥ place u x = place u (mirror u x) := by
  funext j
  fin_cases j <;>
    simp [axis4,scalar_apply,Entries.read,place,mirror,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

def p₀ (u : K) : Four K := ![u,-2*(1+u),1+u,0]
def p₁ (u : K) : Four K := ![u,2*(1+u),-1-u,0]
def p₂ (u : K) : Four K := ![-u,2*(1+u),1+u,0]

theorem triangle (hu : u^2 = u+1) :
    half1 u (p₀ u) = p₁ u ∧ half2 u (p₁ u) = p₂ u ∧ half3 u (p₂ u) = p₀ u := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [half1,half2,half3,p₀,p₁,p₂] <;> grind

omit [CharZero K] in
theorem vertices (hu : u^2 = u+1) :
    pair u (p₀ u) (p₀ u) = 2 ∧ pair u (p₁ u) (p₁ u) = 2 ∧ pair u (p₂ u) (p₂ u) = 2 := by
  simp [pair,matrix,p₀,p₁,p₂,mulVec,dotProduct,Fin.sum_univ_succ]
  grind

def foot (u : K) : Four K := ![u/2,(7+u)/5,-(7+u)/10,0]
def normalLine (u : K) : Four K := ![-u/2,-(7+u)/5,(7+u)/10,1]

theorem split_axis (u : K) : foot u + normalLine u = ![0,0,0,1] := by
  funext i
  fin_cases i <;> simp [foot,normalLine] <;> ring

theorem perp (hu : u^2 = u+1) (x : Four K) (hx : x 3 = 0) :
    pair u x (normalLine u) = 0 := by
  simp [pair,matrix,normalLine,mulVec,dotProduct,Fin.sum_univ_succ,hx]
  grind

theorem edge (hu : u^2 = u+1) :
    foot u = ((5-(7+u)*(2-u))/20) • p₀ u + ((5+(7+u)*(2-u))/20) • p₁ u := by
  funext i
  fin_cases i <;> simp [foot,p₀,p₁] <;> grind

theorem interior {v : ℝ} (hv : v^2 = v+1) (hb : 1 < v) :
    0 < (5-(7+v)*(2-v))/20 ∧ (5-(7+v)*(2-v))/20 < (5+(7+v)*(2-v))/20 ∧
      (5+(7+v)*(2-v))/20 < 1/2 := by
  have h₁ : 3/2 < v := by nlinarith
  have h₂ : v < 2 := by nlinarith
  refine ⟨?_,?_,?_⟩ <;> nlinarith

end Bend

end

end TruthMines.ElevenTwist
