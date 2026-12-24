module

public import TruthMines.QuinticMass.Slots

/-!
# Elementary column operations on the real period
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


variable (w : Cov V) (x y z t : V)

theorem val4_add₃ (z' : V) :
    val4 w x y (z+z') t = val4 w x y z t + val4 w x y z' t := by
  rw [val4_pairs w _ _ x y, val4_add₁, val4_pairs w x y z, val4_pairs w x y z']

theorem val4_add₄ (t' : V) :
    val4 w x y z (t+t') = val4 w x y z t + val4 w x y z t' := by
  rw [val4_pairs w _ _ x y, val4_add₂, val4_pairs w x y z t, val4_pairs w x y z t']

theorem val4_smul₃ (c : ℝ) : val4 w x y (c • z) t = c * val4 w x y z t := by
  rw [val4_pairs w _ _ x y, val4_smul₁, val4_pairs w x y z t]

theorem val4_smul₄ (c : ℝ) : val4 w x y z (c • t) = c * val4 w x y z t := by
  rw [val4_pairs w _ _ x y, val4_smul₂, val4_pairs w x y z t]

theorem rep12 : val4 w x x z t = 0 := by
  have e := w.map_eq_zero_of_eq ![x,x,z,t] (i := (0 : Fin 4)) (j := 1) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

theorem rep13 : val4 w x y x t = 0 := by
  have e := w.map_eq_zero_of_eq ![x,y,x,t] (i := (0 : Fin 4)) (j := 2) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

theorem rep14 : val4 w x y z x = 0 := by
  have e := w.map_eq_zero_of_eq ![x,y,z,x] (i := (0 : Fin 4)) (j := 3) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

theorem rep23 : val4 w x y y t = 0 := by
  have e := w.map_eq_zero_of_eq ![x,y,y,t] (i := (1 : Fin 4)) (j := 2) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

theorem rep24 : val4 w x y z y = 0 := by
  have e := w.map_eq_zero_of_eq ![x,y,z,y] (i := (1 : Fin 4)) (j := 3) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

theorem rep34 : val4 w x y z z = 0 := by
  have e := w.map_eq_zero_of_eq ![x,y,z,z] (i := (2 : Fin 4)) (j := 3) rfl (by decide)
  exact (congrArg Complex.re e).trans Complex.zero_re

end

end TruthMines.QuinticMass
