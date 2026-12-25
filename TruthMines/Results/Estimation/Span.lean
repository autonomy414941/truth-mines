module

public import TruthMines.Results.Estimation.Radical
public import TruthMines.Results.Estimation.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single generator outside the radical

Project the algebra to its quotient by the solvable radical.
If only the diffusion generator can survive, the image is
abelian and the whole algebra is solvable. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable {J : Type*} {L : Op V} {h : J → Smooth V}

theorem solvable_span [FiniteDimensional ℝ (generated L h)]
    (hm : ∀ (i : J) (x : generated L h), x.val = mult (h i) →
      x ∈ radical ℝ (generated L h)) : IsSolvable ↥(generated L h) := by
  let E := generated L h
  let R := radical ℝ E
  let π := project R
  let l : E := ⟨L, drift_mem L h⟩
  have hh (A : Op V) (ha : A ∈ E) : ∃ t : ℝ, π ⟨A, ha⟩ = t • π l := by
    refine LieSubalgebra.lieSpan_induction ℝ
      (p := fun B hb => ∃ t : ℝ, π ⟨B, hb⟩ = t • π l) ?_ ?_ ?_ ?_ ?_ ha
    · intro B hb
      rcases hb with rfl | ⟨i, rfl⟩
      · exact ⟨1, (one_smul ℝ (π l)).symm⟩
      · refine ⟨0, ?_⟩
        rw [zero_smul]
        exact (LieSubmodule.Quotient.mk_eq_zero R).mpr (hm i _ rfl)
    · exact ⟨0, (map_zero π).trans (zero_smul ℝ _).symm⟩
    · rintro B C hb hc ⟨s, hs⟩ ⟨t, ht⟩
      refine ⟨s + t, ?_⟩
      change π (⟨B, hb⟩ + ⟨C, hc⟩) = _
      rw [map_add, hs, ht, add_smul]
    · rintro r B hb ⟨s, hs⟩
      refine ⟨r * s, ?_⟩
      change π (r • (⟨B, hb⟩ : E)) = _
      rw [map_smul, hs, mul_smul]
    · rintro B C hb hc ⟨s, hs⟩ ⟨t, ht⟩
      refine ⟨0, ?_⟩
      change π ⁅(⟨B, hb⟩ : E), (⟨C, hc⟩ : E)⁆ = _
      rw [LieHom.map_lie, hs, ht, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_smul]
  have ht : (⊤ : LieIdeal ℝ E) ≤ R := by
    apply radical_brackets
    intro a _ b _
    obtain ⟨s, hs⟩ := hh a.val a.property
    obtain ⟨t, ht⟩ := hh b.val b.property
    apply (LieSubmodule.Quotient.mk_eq_zero R).mp
    change π ⁅a, b⁆ = 0
    change π a = _ at hs
    change π b = _ at ht
    rw [LieHom.map_lie, hs, ht, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have he := (LieIdeal.solvable_iff_le_radical ℝ E ⊤).mpr ht
  exact (solvable_iff_equiv_solvable (LieSubalgebra.topEquiv (R := ℝ) (L := E))).mp he

end TruthMines.Results.Estimation
