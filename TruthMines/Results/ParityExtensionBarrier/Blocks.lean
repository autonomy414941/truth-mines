module
public import TruthMines.Results.ParityExtensionBarrier.Statement.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One extra bit turns every diagonal entry into a rejecting sector. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open TruthMines.Core.Complexity.Threshold
variable {n p l : ℕ}

public theorem sign_cases (s t : Label n) : sign s t = 1 ∨ sign s t = -1 := by
  rcases ipSign_eq s t with h|h <;> simp [sign,h]

public theorem sign_sq (s t : Label n) : sign s t ^ 2 = 1 := by
  rcases sign_cases s t with h|h <;> simp [h]

public theorem pattern_cases (s t : Label n) : pattern s t = 1 ∨ pattern s t = -1 := by
  rcases sign_cases s t with h|h <;> rcases sign_cases t t with g|g <;> simp [pattern,h,g]

public theorem pattern_diag (s : Label n) : pattern s s = 1 := by
  simpa [pattern,sq] using sign_sq s s

private abbrev Guard (p l : ℕ) := Fin p ⊕ Option (Fin l)

private def row (s : Label p) : Guard p l → Bool
  | .inl i => s i
  | .inr none => true
  | .inr (some _) => false

private def col (t : Label p) (z : Label l) : Guard p l → Bool
  | .inl i => t i
  | .inr none => if ipSign t t = 1 then true else false
  | .inr (some i) => z i

private theorem guarded (e : Fin n ≃ Guard p l) (s t : Label p) (z : Label l) :
    sign (row s ∘ e) (col t z ∘ e) = -pattern s t := by
  have h : ipSign (row s ∘ e) (col t z ∘ e) = ipSign s t * (-ipSign t t) := by
    let f : Guard p l → ℤ := fun i => if (row s i && col t z i) = true then -1 else 1
    change (∏ i, f (e i)) = _
    rw [e.prod_comp, Fintype.prod_sum_type, Fintype.prod_option]
    change ipSign s t * _ = _
    rcases ipSign_eq t t with g|g <;> simp [f,row,col,g]
  simp [sign, pattern, h]

private theorem guard_inj (e : Fin n ≃ Guard p l) (t : Label p) :
    Function.Injective (fun z : Label l => col t z ∘ e) := by
  intro z w h
  funext i
  have a := congrFun h (e.symm (.inr (some i)))
  simpa [col] using a

open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public theorem blocks (hn : n = p + (l+1)) {V : Label n → E} (hi : LinearIndependent ℝ V) :
    ∃ (m : Label p → Label n) (U : Label p → Submodule ℝ E),
      (∀ t, finrank ℝ (U t) = 2^l) ∧
      ∀ s t, U t ≤ sector V (m s) (-pattern s t) := by
  let e : Fin n ≃ Guard p l := Fintype.equivOfCardEq (by simp [Guard,hn])
  let B := fun t : Label p => fun z : Label l => V (col t z ∘ e)
  refine ⟨fun s => row s ∘ e, fun t => Submodule.span ℝ (Set.range (B t)),?_,?_⟩
  · intro t
    have hb : LinearIndependent ℝ (B t) := hi.comp _ (guard_inj e t)
    rw [finrank_span_eq_card hb]
    simp [Label]
  · intro s t
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.subset_span ⟨_, guarded e s t z, rfl⟩

end
end TruthMines.Results.ParityExtensionBarrier
