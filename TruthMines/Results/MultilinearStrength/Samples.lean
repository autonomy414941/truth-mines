module

public import TruthMines.Results.MultilinearStrength.Generic

/-! Choose one list of vectors whose projections simultaneously span
as many dimensions as their number and each projection permit. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K A I : Type} [Field K] [AddCommGroup A] [Module K A] [Fintype I]

def generated {n : ℕ} (u : Fin n → Four K) := Submodule.span K (Set.range u)

theorem samples [Infinite K] (n : ℕ) (X : Submodule K A) (L : I → A →ₗ[K] Four K) :
    ∃ x : Fin n → A, (∀ j, x j ∈ X) ∧
      ∀ i, min n (finrank K (X.map (L i))) ≤ finrank K (generated (L i ∘ x)) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0,fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,hs⟩ := ih
    let U (i) := generated (L i ∘ x)
    let P (i) (v : A) := (U i).mkQ (L i v) ≠ 0
    have ho (i) : OpenLine K (P i) := nonzero_open.comp ((U i).mkQ.comp (L i))
    obtain ⟨v,hv,hg⟩ := choose_generic X P ho
    refine ⟨Fin.cons v x,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa
      | succ j => simpa using hx j
    intro i
    let Z := generated (L i ∘ (Fin.cons v x : Fin (n+1) → A))
    have hu : U i ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨j.succ,by simp⟩
    by_cases h : X.map (L i) ≤ U i
    · exact (min_le_right _ _).trans (Submodule.finrank_mono (h.trans hu))
    have hp : L i v ∉ U i := by
      have hh : ∃ a ∈ X, P i a := by
        by_contra! h₁
        apply h
        rintro _ ⟨a,ha,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mp (not_not.mp (h₁ a ha))
      exact fun he => hg i hh ((Submodule.Quotient.mk_eq_zero _).mpr he)
    have hne : ¬ Z ≤ U i := fun hz => hp (hz (Submodule.subset_span ⟨0,by simp⟩))
    have hd := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hu hne)
    have hi := hs i
    change min n _ ≤ finrank K (U i) at hi
    change _ ≤ finrank K Z
    omega

end
end TruthMines.Results.MultilinearStrength
