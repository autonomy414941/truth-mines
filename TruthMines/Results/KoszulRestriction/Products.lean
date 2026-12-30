module

public import TruthMines.Results.KoszulRestriction.Statement

/-! Independent products modulo complementary sets of linear forms. -/

public section

namespace TruthMines.Results.KoszulRestriction

open Finset Module

universe u

variable {i t : ℕ} {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

namespace Test

variable (T : Test (i := i) (t := t) k V)

/-- Every other product is killed by the complementary cuts. -/
theorem off_diagonal {A B : Products i t} (hne : B ≠ A) :
    T.product B ∈ Removed T.W A := by
  have hns : ¬ B.val ⊆ A.val := by
    intro h
    apply hne
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le h
    rw [(mem_powersetCard.mp A.property).2, (mem_powersetCard.mp B.property).2]
  obtain ⟨j, hj, ha⟩ := Finset.not_subset.mp hns
  have hle : T.W j ≤ Removed T.W A :=
    le_iSup_of_le j (le_iSup_of_le ha le_rfl)
  exact hle (T.factor B j hj)

theorem independent (h : ∀ A, Removed T.W A ≠ ⊤) : LinearIndependent k T.product := by
  rw [linearIndependent_iff_notMem_span]
  intro A ha
  have sub : Submodule.span k (T.product '' (Set.univ \ {A})) ≤ Removed T.W A := by
    rw [Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    exact T.off_diagonal hB.2
  exact h A (T.general A (sub ha))

include T in
theorem section_bound [FiniteDimensional k V]
    (hlt : finrank k V < Nat.choose (i + t) i) :
    ∃ A, Removed T.W A = ⊤ := by
  by_contra! h
  have hle := (T.independent h).fintype_card_le_finrank
  unfold Products at hle
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at hle
  exact (not_lt_of_ge hle) hlt

end Test

end TruthMines.Results.KoszulRestriction
