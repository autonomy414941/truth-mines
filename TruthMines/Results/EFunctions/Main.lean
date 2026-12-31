module

public import TruthMines.Results.EFunctions.Field
public import TruthMines.Results.EFunctions.OrdinaryBoxes
public import TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions

/-!
# The Archimedean Subspace Theorem for E-functions

We allow arbitrary rational functions in values of strict E-functions
with rational Taylor coefficients, including values at singular points
of the differential equations. No analytic continuation or regularity
of the original system at 1 is assumed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset
open Core.NumberTheory.Transcendence.CurvePeriods

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ}

theorem discrete_boxes (hM : LinearIndependent ℂ M.row) (hE : ∀ i j, M i j ∈ eField) :
    TruthMines.Core.NumberTheory.Transcendence.Shared.DiscreteBoxes M := by
  obtain ⟨X,hX,hx⟩ := TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions.inverse_over (K := eField) M hM hE
  obtain ⟨a,ha,he⟩ := TruthMines.Core.NumberTheory.Transcendence.Fields.RationalExpressions.clear_adjoin (S := eValues)
    (fun p : ι × ι => X p.1 p.2) (fun _ => hX _ _)
  obtain ⟨d,g,A,F,c,hg,hs,hf,hc⟩ := common_system _ he
  refine ordinary_boxes (c := fun l i => c (i,l)) (a := a) hg hs hf ?_
  intro x i
  refine (congrFun (hx x) i).symm.trans ?_
  apply sum_congr rfl
  intro l _
  rw [← hc]
  field_simp

/-- All integral points satisfying a power saving in the product of
independent forms over the E-value field lie in finitely many proper
rational subspaces. -/
theorem subspace_theorem (hd : 2 ≤ Fintype.card ι) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ eField) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Finset (Submodule ℚ (ι → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 → (∏ i, ‖(M *ᵥ fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
        ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w :=
  (discrete_boxes hM hE).subspace_theorem hd hε

theorem integerProduct : IntegerProduct ∅ eField (P := fun _ => ℚ) (fun _ => ⊥) := by
  intro d _ hd M _ hM _ hE _ ε hε
  simpa using subspace_theorem hd hM hE hε

end TruthMines.EFunctions
