module

public import TruthMines.Results.SignedTensorDegree.Defect
public import TruthMines.Results.SignedTensorDegree.Affine

/-! Integral weights detect every missing sign pattern. -/

public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

variable [AddCommGroup H] [Module (ZMod 2) H]

theorem sharp_of_independent (A : H →ₗ[ZMod 2] (ι → ZMod 2)) (hi : Independent A)
    (c : ι → ℤ) : ∃ h, weight c (A h) = mass c := by
  let b : ι → ZMod 2 := fun i => if 0 ≤ c i then 0 else 1
  obtain ⟨⟨h, e⟩, he⟩ := surjective_of_independent A hi b
  refine ⟨h, (reaches c (A h)).mpr ⟨e, fun i => ?_⟩⟩
  have hi' : A h i + e = b i := congrFun he i
  rw [hi']
  by_cases h₀ : 0 ≤ c i
  · simp [b, h₀, signed]
  · simpa [b, h₀, signed] using le_of_not_ge h₀

theorem units_when_dependent (A : H →ₗ[ZMod 2] (ι → ZMod 2)) (h : ¬Independent A) :
    ∃ c : ι → ℤ, (∀ i, (c i).natAbs = 1) ∧
      ∀ u, weight c (A u) + 2 ≤ mass c := by
  have hn : ¬Function.Surjective (augmented A) := fun he => h (independent_of_surjective A he)
  unfold Function.Surjective at hn
  obtain ⟨b, hb⟩ := not_forall.mp hn
  let c : ι → ℤ := fun i => signed 1 (b i)
  refine ⟨c, fun i => ?_, fun u => ?_⟩
  · simp only [c, signed]
    split <;> decide
  · have hne : weight c (A u) ≠ mass c := by
      intro hsharp
      obtain ⟨e, he⟩ := (unit_test (A u) b).mp hsharp
      exact hb ⟨(u, e), funext he⟩
    have hd := defect_eq c (A u)
    omega

theorem mass_of_units (c : ι → ℤ) (h : ∀ i, (c i).natAbs = 1) :
    mass c = Fintype.card ι := by
  simp [mass, h]

end TruthMines.Results.SignedTensorDegree
