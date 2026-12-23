module

public import TruthMines.KugaSatakeContractions.EvenCoefficients

/-!
# Shared coefficients of a pair of Clifford morphisms

Two real algebra morphisms have expressions with the same rational
coefficients and opposite signs on the radical. This is a simultaneous
identity of pairs, so the argument also works for a square norm.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q : QuadraticForm ℚ V}

/-- A pair of real elements having the same two rational coefficients
with opposite signs on the square root. -/
def Twin (a : ℝ) (q : QuadraticForm ℚ V) (u v : even (realForm q)) : Prop :=
  ∃ x y : even q, u = realize q x + a • realize q y ∧ v = realize q x - a • realize q y

namespace Twin

variable {s : ℝ} {u v w z : even (realForm q)}

theorem diagonal (c : even q) : Twin s q (realize q c) (realize q c) :=
  ⟨c, 0, by simp, by simp⟩

theorem add (h : Twin s q u v) (k : Twin s q w z) : Twin s q (u + w) (v + z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  refine ⟨a + c, b + d, ?_, ?_⟩ <;> simp only [map_add] <;> module

theorem mul {n : ℚ} (hn : s ^ 2 = n) (h : Twin s q u v) (k : Twin s q w z) :
    Twin s q (u * w) (v * z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  have hs (x : even (realForm q)) : s • (s • x) = n • x := by
    rw [smul_smul, ← sq, hn, Rat.cast_smul_eq_qsmul]
  refine ⟨a * c + n • (b * d), a * d + b * c, ?_, ?_⟩ <;>
    simp only [map_add, map_mul, map_smul (realize q), mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub] <;> rw [hs] <;> module

end Twin

end Descent

end KS

end TruthMines.KugaSatakeContractions
