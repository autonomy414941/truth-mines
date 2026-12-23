module

public import TruthMines.OddRamifiedKugaSatake.Target

/-!
# Obstruction to similarity of the two rational polarizations

Scaling three hyperbolic planes and their extra line by a nonzero
constant only changes the parameter of the line, up to isometry.
Thus an embedding of the twisted form and nonembedding of the original
into every such seven-space exclude all rational similarities.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

/-- Multiply the value of the seven-space by m while only changing the line. -/
def rescale (m : ℚ) : Module.End ℚ (Fin 7 → ℚ) where
  toFun v := ![m * v 0, v 1, m * v 2, v 3, m * v 4, v 5, v 6]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' t x := by
    funext i
    fin_cases i <;> simp <;> ring

theorem rescale_value (m : ℚ) (x : Fin 7 → ℚ) :
    seven m (rescale m x) = m * kummer ℚ x := by
  rw [seven_apply, kummer_apply]
  simp [rescale]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {q r : QuadraticForm ℚ V}

theorem no_similarity (hn : ∀ m : ℚ, IsEmpty (q →qᵢ seven m))
    (ht : r →qᵢ kummer ℚ) (f : V ≃ₗ[ℚ] V) :
    ¬ ∃ a : ℚ, a ≠ 0 ∧ ∀ x, r (f x) = a * q x := by
  rintro ⟨a, ha, hv⟩
  apply (hn a⁻¹).false
  exact {
    __ := (rescale a⁻¹).comp (ht.toLinearMap.comp f.toLinearMap)
    map_app' := fun x => by
      change seven a⁻¹ (rescale a⁻¹ (ht (f x))) = q x
      rw [rescale_value, ht.map_app, hv, inv_mul_cancel_left₀ ha] }

end RM

end TruthMines.OddRamifiedKugaSatake
