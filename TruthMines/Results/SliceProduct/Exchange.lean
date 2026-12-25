module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Core.Algebra.SliceRank

/-!
For two products on which a form vanishes, take the sum in one slot
and the intersection in all others. The resulting product also works.
When the two products differ on just two slots the two corresponding
exchanges preserve the sum of the costs.
-/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {K L S I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype S]
  [DecidableEq S]

abbrev Family (S I K L : Type) [Field K] [Field L] [Algebra K L] :=
  S → Submodule K (I → L)

def expense (U : Family S I K L) :=
  ∑ i, (finrank K (I → L) - finrank K (U i))

def Zero (D : L →ₗ[K] K) (B : (S → I) → L) (U : Family S I K L) : Prop :=
  ∀ x : S → I → L, (∀ i, x i ∈ U i) → D (form B x) = 0

def join (i : S) (U V : Family S I K L) : Family S I K L :=
  fun k => if k = i then U k ⊔ V k else U k ⊓ V k

omit [Fintype I] [Fintype S] in
theorem join_self (i : S) (U V : Family S I K L) : join i U V i = U i ⊔ V i := by
  simp [join]

omit [Fintype I] [Fintype S] in
theorem join_ne {i j : S} (h : j ≠ i) (U V : Family S I K L) :
    join i U V j = U j ⊓ V j := by simp [join,h]

theorem exchange (i : S) {D : L →ₗ[K] K} {B : (S → I) → L} {U V : Family S I K L}
    (hu : Zero D B U) (hv : Zero D B V) : Zero D B (join i U V) := by
  intro x hx
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp (show x i ∈ U i ⊔ V i by
    simpa [join] using hx i)
  let r : Rest i I L := fun k => x k
  have hr {k : S} (hk : k ≠ i) : x k ∈ U k ⊓ V k := by simpa [join,hk] using hx k
  have he : x = plug i r (y+z) := by
    funext k
    by_cases hk : k = i
    · simp [hk,h]
    exact (plug_other hk r (y+z)).symm
  rw [he,← functional_apply,map_add,map_add,functional_apply,functional_apply]
  have h₁ : ∀ k, plug i r y k ∈ U k := by
    intro k
    by_cases hk : k = i
    · simpa [hk] using hy
    rw [plug_other hk]
    exact (hr hk).1
  have h₂ : ∀ k, plug i r z k ∈ V k := by
    intro k
    by_cases hk : k = i
    · simpa [hk] using hz
    rw [plug_other hk]
    exact (hr hk).2
  rw [hu _ h₁,hv _ h₂,zero_add]

variable [FiniteDimensional K L]

omit [DecidableEq S] in
theorem expense_dim (U : Family S I K L) :
    expense U + ∑ i, finrank K (U i) = Fintype.card S * finrank K (I → L) := by
  rw [expense,← sum_add_distrib,← card_univ (α := S)]
  exact sum_const_nat fun i _ => Nat.sub_add_cancel (U i).finrank_le

theorem balance {i j : S} (h : i ≠ j) (U V : Family S I K L)
    (he : ∀ k, k ≠ i → k ≠ j → V k = U k) :
    expense (join i U V) + expense (join j U V) = expense U + expense V := by
  have hd : (∑ k, finrank K (join i U V k)) + ∑ k, finrank K (join j U V k) =
      (∑ k, finrank K (U k)) + ∑ k, finrank K (V k) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h₁ : k = i
    · subst k
      rw [join_self,join_ne h,Submodule.finrank_sup_add_finrank_inf_eq]
    by_cases h₂ : k = j
    · subst k
      rw [add_comm]
      rw [join_self,join_ne h.symm,Submodule.finrank_sup_add_finrank_inf_eq]
    rw [join_ne h₁,join_ne h₂,he k h₁ h₂,inf_idem]
  have e₁ := expense_dim U
  have e₂ := expense_dim V
  have e₃ := expense_dim (join i U V)
  have e₄ := expense_dim (join j U V)
  omega

end
end TruthMines.Results.SliceProduct
