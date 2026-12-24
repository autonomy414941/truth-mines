module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
public import Mathlib.Tactic.FinCases

/-!
# Evaluating real degree-four periods on two ordered pairs
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


abbrev Cov (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V [⋀^Fin 4]→L[ℝ] ℂ

def val4 (w : Cov V) (x y z t : V) : ℝ := (w ![x, y, z, t]).re

variable (w : Cov V) (x y z t : V)

theorem val4_add₁ (x' : V) :
    val4 w (x+x') y z t = val4 w x y z t + val4 w x' y z t := by
  have h : w ![x+x',y,z,t] = w ![x,y,z,t] + w ![x',y,z,t] :=
    w.toAlternatingMap.map_vecCons_add ![y,z,t] x x'
  exact (congrArg Complex.re h).trans (Complex.add_re _ _)

theorem val4_smul₁ (c : ℝ) : val4 w (c • x) y z t = c * val4 w x y z t := by
  have h : w ![c • x,y,z,t] = c • w ![x,y,z,t] :=
    w.toAlternatingMap.map_vecCons_smul ![y,z,t] c x
  unfold val4
  rw [h,Complex.smul_re, smul_eq_mul]

theorem val4_swap (i j : Fin 4) (h : i ≠ j) :
    (w (![x,y,z,t] ∘ Equiv.swap i j)).re = -val4 w x y z t := by
  have e : w (![x,y,z,t] ∘ Equiv.swap i j) = -w ![x,y,z,t] :=
    w.toAlternatingMap.map_swap _ h
  exact (congrArg Complex.re e).trans (Complex.neg_re _)

theorem val4_flip : val4 w y x z t = -val4 w x y z t := by
  have eq : ![x,y,z,t] ∘ Equiv.swap 0 1 = ![y,x,z,t] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [eq,val4] using val4_swap w x y z t 0 1 (by decide)

theorem val4_cross : val4 w x z y t = -val4 w x y z t := by
  have eq : ![x,y,z,t] ∘ Equiv.swap 1 2 = ![x,z,y,t] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [eq,val4] using val4_swap w x y z t 1 2 (by decide)

theorem val4_last : val4 w x y t z = -val4 w x y z t := by
  have eq : ![x,y,z,t] ∘ Equiv.swap 2 3 = ![x,y,t,z] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [eq,val4] using val4_swap w x y z t 2 3 (by decide)

theorem val4_pairs : val4 w z t x y = val4 w x y z t := by
  rw [val4_cross w z x t y, val4_flip w x z t y, val4_last w x z y t,
    val4_cross w x y z t,neg_neg,neg_neg]

theorem val4_add₂ (y' : V) :
    val4 w x (y+y') z t = val4 w x y z t + val4 w x y' z t := by
  rw [val4_flip w (y+y') x, val4_add₁, val4_flip w x y, val4_flip w x y', neg_add,
    neg_neg, neg_neg]

theorem val4_smul₂ (c : ℝ) : val4 w x (c • y) z t = c * val4 w x y z t := by
  rw [val4_flip w _ x, val4_smul₁, val4_flip w x y, mul_neg, neg_neg]

def slots (z t : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => val4 w x y z t
    map_add' := fun _ _ => val4_add₂ _ _ _ _ _ _
    map_smul' := fun _ _ => val4_smul₂ _ _ _ _ _ _ }
  map_add' := by intro x x'; ext; exact val4_add₁ _ _ _ _ _ _
  map_smul' := by intro r x; ext; exact val4_smul₁ _ _ _ _ _ _

theorem slots_apply : slots w z t x y = val4 w x y z t := rfl

end

end TruthMines.QuinticMass
