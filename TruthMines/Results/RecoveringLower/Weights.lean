module

public import TruthMines.Results.RecoveringLower.Patterns

/-!
# One-column weights for the three sizes of collision
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

/-- The gap weights z and w tilt in opposite directions. -/
def z : ℝ := 3945/10000
def w : ℝ := 1303/1000
def v : ℝ := 1000/2303
def u : ℝ := 71667/100000

def bit (c : ℝ) (b x : Bool) : ℝ := if x = b then c else 1
def gap (c : ℝ) (x y : Bool) : ℝ := if x ≠ y then c else 1

def front₂ (a : Bits 2) : ℝ := if a 0 = a 1 then 1 else 0
def rear₂ (a : Bits 2) : ℝ := gap z (a 0) (a 1)

def front₃ (a : Bits 3) : ℝ := if a 1 = a 2 then 1 else 0
def rear₃ (b : Bool) (a : Bits 3) : ℝ :=
  if a 0 = b ∨ a 1 = a 2 then bit v b (a 0) * gap w (a 1) (a 2) else 0

def front₄ (a : Bits 4) : ℝ :=
  if ∀ c, same c (a 0) (a 1) (a 2) (a 3) then 1 else 0
def rear₄ (b : Bool) (a : Bits 4) : ℝ :=
  if same b (a 0) (a 1) (a 2) (a 3) then ∏ h, bit u b (a h) else 0

private theorem two {r : ℕ} (a : Bool) (x : Bits (r+2)) :
    (Fin.cons a x : Bits (r+3)) (2 : Fin (r+3)) = x 1 := rfl

private theorem three (a : Bool) (x : Bits 3) : (Fin.cons a x : Bits 4) (3 : Fin 4) = x 2 := rfl

theorem front₂_sum : ∑ a, front₂ a = 2 := by
  simp only [sum_succ,Fintype.sum_unique]
  norm_num [front₂]

theorem rear₂_sum : ∑ a, rear₂ a = 2*(1+z) := by
  simp only [sum_succ,Fintype.sum_unique]
  norm_num [rear₂,gap,z]

theorem front₃_sum : ∑ a, front₃ a = 4 := by
  simp only [sum_succ,Fintype.sum_unique]
  norm_num [front₃,two]

theorem rear₃_sum (b : Bool) : ∑ a, rear₃ b a = 4 := by
  simp only [sum_succ,Fintype.sum_unique]
  cases b <;> norm_num [rear₃,bit,gap,w,v,two]

theorem front₄_sum : ∑ a, front₄ a = 6 := by
  simp only [sum_succ,Fintype.sum_unique]
  norm_num [front₄,same,Bool.forall_bool,two,three]

theorem rear₄_sum (b : Bool) : ∑ a, rear₄ b a = 1+(2*u+u^2)^2 := by
  simp only [sum_succ,Fintype.sum_unique]
  cases b <;> simp [rear₄,same,Fin.prod_univ_succ,bit,two,three] <;> ring

end TruthMines.RecoveringLower
