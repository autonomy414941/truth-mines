module

public import TruthMines.OddTrace.Descend
public import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange

/-!
# Pullback of the rational two-form along field embeddings

Use the functorial map on Kähler differentials and its extension to
the exterior algebra. This detects nonvanishing before passing to
the ambient algebraic closure.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open KaehlerDifferential

variable (F L : Type*) [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L]

def pull : Forms F →ₐ[F] Forms L :=
  ExteriorAlgebra.lift F
    ⟨((ExteriorAlgebra.ι L).restrictScalars F).comp
      (KaehlerDifferential.map ℚ ℚ F L),fun _ => by simp⟩

theorem pull_d (x : F) :
    pull F L (ExteriorAlgebra.ι F (D ℚ F x)) =
    ExteriorAlgebra.ι L (D ℚ L (algebraMap F L x)) := by
  rw [pull,ExteriorAlgebra.lift_ι_apply]
  change ExteriorAlgebra.ι L (KaehlerDifferential.map ℚ ℚ F L (D ℚ F x)) = _
  rw [KaehlerDifferential.map_D]

theorem pull_wedge (x s : F) :
    pull F L (wedge x s) = wedge (algebraMap F L x) (algebraMap F L s) := by
  rw [wedge,map_mul,pull_d,pull_d,wedge]

theorem pull_form {g σ : F} (a : Surface g σ) (s : F) :
    pull F L (twoForm s a) =
      twoForm (algebraMap F L s) (mapped (algebraMap F L) a) := by
  rw [twoForm,map_smul,pull_wedge,← IsScalarTower.algebraMap_smul L,
    map_inv₀]
  rfl

end Transfer

end Twist

end

end TruthMines.OddTrace
