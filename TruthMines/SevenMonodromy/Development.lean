module

public import TruthMines.SevenMonodromy.Quadrilateral

/-!
# Developing the four vertex sectors

Place all vertices at the zeroth vertex using the successive prefixes
of the side pairings. We keep the original six-coordinate action, so
the link directions here belong to the same monodromy as the markings.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Polygon

open Period

private def firstTwo : Rect 6 6 := Entries.read 6 6
  [[-3, -10, 2, 8, -2, -4],
   [10, 47, -8, -38, 4, 18],
   [2, 12, -3, -10, 2, 5],
   [-12, -58, 10, 47, -5, -23],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

private def firstThree : Rect 6 6 := Entries.read 6 6
  [[-1, 0, 0, 0, 0, 0],
   [0, -1, 0, 0, 0, 0],
   [-1, -3, 0, 2, -1, -1],
   [3, 14, -2, -10, 1, 4],
   [1, 4, 0, -3, -1, 1],
   [-4, -19, 3, 15, -1, -6]]

private theorem prefix₂ : local1 * local2 = firstTwo := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

private theorem prefix₃ : local1 * local2 * local3 = firstThree := by
  rw [prefix₂]
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

theorem vertex_cycle : local1 * local2 * local3 * local4 = local0 := by
  rw [prefix₃]
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

def b₀ : Point := p₁
def b₁ : Point := ![6*α-1,-7*α,-1]
def b₂ : Point := ![6*α-2,3-9*α,2*α]
def b₃ : Point := ![0,1-α,1+α]
def b₄ : Point := ![-1,0,α]

theorem translate1 :
    -(scalar ℝ (local1) *ᵥ embed α p₂) = embed α b₁ := by
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [p₂, b₁, scalar_apply, local1, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

theorem translate2 :
    scalar ℝ (local1 * local2) *ᵥ embed α p₃ = embed α b₂ := by
  rw [prefix₂]
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [p₃, b₂, scalar_apply, firstTwo, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

theorem translate3 :
    -(scalar ℝ (local1 * local2 * local3) *ᵥ embed α p₀) = embed α b₃ := by
  rw [prefix₃]
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [p₀, b₃, scalar_apply, firstThree, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed] <;> grind

theorem translate4 :
    scalar ℝ (local1 * local2 * local3 * local4) *ᵥ embed α p₁ = embed α b₄ := by
  rw [vertex_cycle]
  have hr := alpha_relation
  funext j
  fin_cases j <;>
    simp [p₁, b₄, scalar_apply, local0, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ, embed]
  grind

abbrev Ray := Fin 2 → ℝ

def direction (x : Point) : Ray := ![x 0,x 1]

def rays : Fin 5 → Ray := ![direction b₀,direction b₁,direction b₂,direction b₃,direction b₄]

def cross (x y : Ray) := x 0*y 1 - x 1*y 0

theorem ray_boundary : rays 0 = ![1,0] ∧ rays 4 = ![-1,0] := ⟨rfl,rfl⟩

theorem ray_lower (i : Fin 5) : rays i 1 ≤ 0 := by
  have hp := alpha_gt
  fin_cases i <;> simp [rays, direction, b₀, p₁, b₁, b₂, b₃, b₄] <;> linarith

theorem ray_order (i j : Fin 5) (hij : i < j) (hne : i ≠ 0 ∨ j ≠ 4) :
    cross (rays i) (rays j) < 0 := by
  have hp := alpha_gt
  have hr := alpha_relation
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at hne
  all_goals
    simp [cross, rays, direction, b₀, p₁, b₁, b₂, b₃, b₄]
    linarith

end Polygon

end

end TruthMines.SevenMonodromy
