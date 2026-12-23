module

public import TruthMines.OddRamifiedKugaSatake.Normalization

/-!
# Conjugate pairs in the even Clifford algebra

The real algebra maps on even products have coefficients of degree
at most two. Keeping both real embeddings determines each rational
coefficient without choosing a basis of a splitting field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {q : QuadraticForm ℚ V}

/-- A pair of real elements having the same two rational coefficients
with opposite signs on the square root. -/
def Expansion (q : QuadraticForm ℚ V) (u v : even (realForm q)) : Prop :=
  ∃ x y : even q, u = realize q x + s • realize q y ∧ v = realize q x - s • realize q y

namespace Expansion

variable {u v w z : even (realForm q)}

theorem diagonal (c : even q) : Expansion q (realize q c) (realize q c) :=
  ⟨c, 0, by simp, by simp⟩

theorem add (h : Expansion q u v) (k : Expansion q w z) : Expansion q (u + w) (v + z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  refine ⟨a + c, b + d, ?_, ?_⟩ <;> simp only [map_add] <;> module

theorem double_s (x : even (realForm q)) : s • (s • x) = x + x := by
  rw [smul_smul, ← sq, s_sq, two_smul]

theorem mul (h : Expansion q u v) (k : Expansion q w z) : Expansion q (u * w) (v * z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  refine ⟨a * c + (2 : ℚ) • (b * d), a * d + b * c, ?_, ?_⟩ <;>
    simp only [map_add, map_mul, two_smul ℚ, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub] <;> rw [double_s] <;> module

theorem first (h : Expansion q u v) : ∃ x : even q, (1 / 2 : ℝ) • (u + v) = realize q x := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨a, by module⟩

theorem second (h : Expansion q u v) :
    ∃ y : even q, (1 / (2 * s)) • (u - v) = realize q y := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨b, ?_⟩
  rw [show realize q a + s • realize q b - (realize q a - s • realize q b) =
    (2 * s) • realize q b by module, one_div, inv_smul_smul₀ (mul_ne_zero two_ne_zero s_ne)]

end Expansion

end KS

end TruthMines.OddRamifiedKugaSatake
