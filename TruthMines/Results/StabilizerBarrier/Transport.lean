module

public import TruthMines.Results.StabilizerBarrier.Frame

/-!
# A Pauli translation between two different sign outcomes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

theorem exchange (v : Vec Ω) (a b : Label l) :
    (∀ x, F.signed v a (F.W b x) = F.W b (F.signed v a x)) ∨
      (∀ x, F.signed v a (F.W b x) = - F.W b (F.signed v a x)) := by
  by_cases h : Commute (F.W a) (F.W b)
  · left
    have he (x : Vec Ω) : F.W a (F.W b x) = F.W b (F.W a x) :=
      congrArg (fun A : Op Ω => A x) h.eq
    intro x
    rcases F.signed_cases v a with h|h <;> simp [h,he]
  · right
    intro x
    rcases F.signed_cases v a with e|e <;> simp [e,F.anti h]

theorem transport {v x y : Vec Ω} {a b : Label l} (h : ⟪x,F.W b y⟫_ℂ ≠ 0)
    (hy : F.signed v a y = y) :
    (F.signed v a x = x → ∀ u, F.signed v a (F.W b u) = F.W b (F.signed v a u)) ∧
    (F.signed v a x = -x → ∀ u, F.signed v a (F.W b u) = - F.W b (F.signed v a u)) := by
  have he := F.signed_symm v a x (F.W b y)
  rcases F.exchange v a b with e|e
  · refine ⟨fun _ => e,?_⟩
    intro hx
    rw [hx,inner_neg_left,e y,hy] at he
    exact (h (neg_eq_self.mp he)).elim
  · refine ⟨?_,fun _ => e⟩
    intro hx
    rw [hx,e y,hy,inner_neg_right] at he
    exact (h (neg_eq_self.mp he.symm)).elim

theorem rank_le {U V : Submodule ℂ (Vec Ω)} {b : Label l}
    (h : ∀ x ∈ U, F.W b x ∈ V) : Module.finrank ℂ U ≤ Module.finrank ℂ V := by
  let A : U →ₗ[ℂ] V := ((F.W b).comp U.subtype).codRestrict V (fun x => h x x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  intro x y e
  have he : F.W b x = F.W b y := congrArg Subtype.val e
  apply Subtype.ext
  simpa only [F.twice] using congrArg (F.W b) he

end Frame

end TruthMines.Results.StabilizerBarrier
