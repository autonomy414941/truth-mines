module

public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Results.CyclicCover.Statement
public import TruthMines.Results.SharpSlice.Orthogonality

/-! A scalar projection of the output preserves the small zero probability
as an upper bound on the bias. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Finset CyclicCover TruthMines.Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {F I S O : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S] [Fintype O]

def project (B : O → (S → I) → F) (c : O → F) (j : S → I) : F := ∑ o, B o j * c o

def test (v : O → F) : (O → F) →ₗ[F] F := ∑ o, v o • LinearMap.proj o

theorem test_apply (v c : O → F) : test v c = ∑ o, v o * c o := by
  simp [test,LinearMap.sum_apply]

theorem evaluate (B : O → (S → I) → F) (c : O → F) (x : S → I → F) :
    form (project B c) x = test (contract B x) c := by
  simp only [form,project,contract,test_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

omit [Fintype I] [Fintype S] [DecidableEq S] in
theorem project_change (K : Type) [Field K] [Algebra F K] (B : O → (S → I) → F) (c : O → F) :
    change K (project B c) = project (extend K B) (fun o => algebraMap F K (c o)) := by
  funext j
  simp [change,project,extend]

variable [Fintype F]

theorem test_sum (v : O → F) :
    ∑ c, weight (test v c) =
      if ∀ o, v o = 0 then (Fintype.card (O → F) : ℤ) * weight (0 : F) else 0 := by
  by_cases h : ∀ o, v o = 0
  · rw [ite_eq_left h]
    simp [test_apply,h,mul_sub]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨o,ho⟩ := h
  apply orthogonal _ (v := fun j => if o = j then 1 else 0)
  simpa [test_apply,mul_ite] using ho

theorem average (B : O → (S → I) → F) :
    ∃ c : O → F, (∑ x, weight (form (project B c) x)) ≤
      (Fintype.card {x : S → I → F // ∀ o, contract B x o = 0} : ℤ) * weight (0 : F) := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := O → F)) (fun c _ => h c)
  rw [sum_comm (f := fun c x => weight (form (project B c) x))] at hh
  simp only [evaluate,test_sum,← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_subtype,
    card_univ] at hh
  exact hh.not_ge (by rw [mul_left_comm])

end
end TruthMines.Results.SharpSlice
