module

public import TruthMines.SevenMonodromy.Cones

/-!
# The quadrilateral for the five half-turns

In the hyperboloid model the four sides are self-paired by their
midpoint half-turns. This calculation ties the vertices directly to
the integral operators. Convexity is recorded by signed projective
areas, with the sheet X₀ + X₂/2 positive.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Polygon

open Period

abbrev Point := Fin 3 → ℝ

def p₀ : Point := ![0,0,1]
def p₁ : Point := ![1,0,-1]
def p₂ : Point := ![6*α-2,7*α,1]
def p₃ : Point := ![0,α-1,2*α]

def Sheet (x : Point) := ternary α x x = 2 ∧ 0 < x 0 + x 2 / 2

theorem vertices : Sheet p₀ ∧ Sheet p₁ ∧ Sheet p₂ ∧ Sheet p₃ := by
  have hu := alpha_relation
  have hp := alpha_gt
  simp [Sheet, p₀, p₁, p₂, p₃, ternary]
  grind

def area (x y z : Point) : ℝ :=
  x 0*(y 1*z 2-y 2*z 1) + x 1*(y 2*z 0-y 0*z 2) + x 2*(y 0*z 1-y 1*z 0)

theorem convex :
    0 < area p₀ p₁ p₂ ∧ 0 < area p₁ p₂ p₃ ∧
    0 < area p₂ p₃ p₀ ∧ 0 < area p₃ p₀ p₁ := by
  have hr := alpha_relation
  have h : area p₀ p₁ p₂ = 7*α ∧ area p₁ p₂ p₃ = 47*α-9 ∧
      area p₂ p₃ p₀ = 22*α-4 ∧ area p₃ p₀ p₁ = α-1 := by
    simp [area, p₀, p₁, p₂, p₃]
    grind
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hp := alpha_gt
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Strip off the four central signs. -/
def move (g : Sq 6) (x : Point) := -(scalar ℝ g *ᵥ embed α x)

theorem side1 : move local1 p₀ = embed α p₁ := by
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [move, p₀, p₁, scalar_apply, local1, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed]

theorem side2 : move local2 p₁ = embed α p₂ := by
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [move, p₁, p₂, scalar_apply, local2, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

theorem side3 : move local3 p₂ = embed α p₃ := by
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [move, p₂, p₃, scalar_apply, local3, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

theorem side4 : move local4 p₃ = embed α p₀ := by
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [move, p₃, p₀, scalar_apply, local4, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

end Polygon

end

end TruthMines.SevenMonodromy
