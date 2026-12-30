module

public import TruthMines.Results.PinchedKernel.Statement
import TruthMines.Results.PinchedKernel.Parameters
import Mathlib.Tactic.Ring

/-! Eliminate the two different Künneth degrees paired by the perturbation. -/

public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


variable {κ U : Type*} [Fintype κ] [AddCommGroup U] [Module ℚ U]

theorem cross_equation (R : W →ₗ[ℚ] U) (S : U →ₗ[ℚ] W)
    (a b c d : κ → ℚ) (t : ℚ) (z : W) (w : κ → U)
    (hw : Cross R S a b c d t z w) :
    z = ((∑ i, d i * b i) * t^2 + (∑ i, (d i * a i + c i * b i)) * t +
      (∑ i, c i * a i)) • (S.comp R) z := by
  refine hw.2.trans ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib, sum_smul]
  apply sum_congr rfl
  intro i _
  rw [hw.1 i, map_smul, smul_smul, LinearMap.comp_apply]
  congr 1
  ring

theorem cross_generic [FiniteDimensional ℚ W] (R : W →ₗ[ℚ] U) (S : U →ₗ[ℚ] W)
    (a b c d : κ → ℚ) (h : (∑ i, d i * b i) ≠ 0) :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ (z : W) (w : κ → U),
      Cross R S a b c d t z w ↔ z = 0 ∧ w = 0 := by
  obtain ⟨E, hf, he⟩ := avoid_quadratic (S.comp R) _
    (∑ i, (d i * a i + c i * b i)) (∑ i, c i * a i) h
  refine ⟨E, hf, ?_⟩
  intro t ht z w
  constructor
  · intro hw
    have hz := he t ht z (cross_equation R S a b c d t z w hw)
    refine ⟨hz, funext fun i => ?_⟩
    simp [hw.1 i, hz]
  · rintro ⟨rfl, rfl⟩
    simp [Cross]

end TruthMines.Results.PinchedKernel
