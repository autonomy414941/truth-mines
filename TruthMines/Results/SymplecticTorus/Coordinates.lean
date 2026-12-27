module

public import TruthMines.Results.SymplecticTorus.Entries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


/-- The unique twisted coordinate comes first, followed by the three
entries involving the first vector and the three remaining entries. -/
def coordinates (A : Action G V Λ) (g : G) (x : V) (b : Fin 4 → Λ) :
    A.orbSecond →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun w := ![w.val.2 g x, entry w (b 0) (b 1), entry w (b 0) (b 2), entry w (b 0) (b 3),
    entry w (b 1) (b 2), entry w (b 1) (b 3), entry w (b 2) (b 3)]
  map_add' := by intro u v; funext i; fin_cases i <;> rfl
  map_smul' := by intro c u; funext i; fin_cases i <;> rfl

def leading (A : Action G V Λ) (g : G) (x : V) (b : Fin 4 → Λ) :
    A.orbSecond →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun w := ![w.val.2 g x, entry w (b 0) (b 1), entry w (b 0) (b 2), entry w (b 0) (b 3)]
  map_add' := by intro u v; funext i; fin_cases i <;> rfl
  map_smul' := by intro c u; funext i; fin_cases i <;> rfl

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] {b : Fin 4 → Λ}

lemma Frame.injective (hb : A.Frame g b) (ht : A.orbThird) (hx : A.sector g x) :
    Function.Injective (A.coordinates g x b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w h
  have hv : w.val.2 g x = 0 := congrFun h 0
  have h₁ : entry w (b 0) (b 1) = 0 := congrFun h 1
  have h₂ : entry w (b 0) (b 2) = 0 := congrFun h 2
  have h₃ : entry w (b 0) (b 3) = 0 := congrFun h 3
  have h₄ : entry w (b 1) (b 2) = 0 := congrFun h 4
  have h₅ : entry w (b 1) (b 3) = 0 := congrFun h 5
  have h₆ : entry w (b 2) (b 3) = 0 := congrFun h 6
  apply second_zero _ (sector_values ht hx w hv)
  apply hb.entry_all (involutions ht ⟨x,hx⟩)
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | apply entry_same | assumption | rwa [entry_swap, neg_eq_zero]

lemma Frame.radical (hb : A.Frame g b) (ht : A.orbThird) (hx : A.sector g x) :
    LinearMap.ker (A.leading g x b) ≤ A.vanishing (b 0) := by
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hv : w.val.2 g x = 0 := congrFun hw 0
  have h₁ : entry w (b 0) (b 1) = 0 := congrFun hw 1
  have h₂ : entry w (b 0) (b 2) = 0 := congrFun hw 2
  have h₃ : entry w (b 0) (b 3) = 0 := congrFun hw 3
  refine ⟨sector_values ht hx w hv, hb.entry_row (involutions ht ⟨x,hx⟩) w (hb.mem 0) ?_⟩
  intro i
  fin_cases i <;> first | apply entry_same | assumption

lemma dimensions (ht : A.orbThird) (hx : A.sector g x) :
    FiniteDimensional ℚ A.orbSecond ∧ finrank ℚ A.orbSecond ≤ 7 ∧
    ∃ v : Λ, v ≠ 0 ∧ (v : V) ∈ A.normal g ∧
      finrank ℚ (A.orbSecond ⧸ A.vanishing v) ≤ 4 := by
  obtain ⟨b, hb⟩ := Mirror.frame (show A.Mirror g from ⟨x,hx⟩)
  have hi := hb.injective ht hx
  let := FiniteDimensional.of_injective _ hi
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_fin] at hr
  refine ⟨inferInstance, hr, b 0, hb.ne, hb.mem 0, ?_⟩
  have h₁ := Submodule.finrank_mono (hb.radical ht hx)
  have h₂ := (A.vanishing (b 0)).finrank_quotient_add_finrank
  have h₃ := (A.leading g x b).finrank_range_add_finrank_ker
  have h₄ := (A.leading g x b).range.finrank_le
  rw [finrank_pi,Fintype.card_fin] at h₄
  omega

end TruthMines.Results.SymplecticTorus.Action
