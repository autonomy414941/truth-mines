module

public import TruthMines.Results.UniformSquarefree.Change

/-! # A value contributes at most once per divisor -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma large_total (d : ℕ) {A δ : ℝ} (hA : 0 < A) (he : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {f N H}, Input f d N H → ∀ {k D : ℕ}, 0 < k →
    (#(many f k N D) : ℝ) ≤ A * window k N * H ^ δ →
    ∀ s : Finset ℕ, (∀ m ∈ s, 0 < m ∧ window k N < (residual m D : ℝ)) →
      ∑ m ∈ s, changeAt f k N m ≤ C * window k N * H^(δ+δ) := by
  obtain ⟨B,hB,hb⟩ := divisor_cost.height (by positivity : 0 < (d : ℝ) + 1) (d+1) he
  refine ⟨A * B,by positivity,?_⟩
  intro f N H hi k D hk hc s hs
  have hp := zero_lt_one.trans_le hi.one
  refine (sum_le_sum (s := s) (fun m _ => change_large f k N m)).trans ?_
  simp only [TruthMines.Core.NumberTheory.PowerFree.actual]
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ range (2*N), if incurs f k N D n then B * H^δ else 0 := by
      refine sum_le_sum fun n hn => ?_
      let t := s.filter (fun m => value f n ≠ 0 ∧ m^k ∣ value f n)
      have ht : ∑ m ∈ s, hit f k m n = (#t : ℝ) := by simp [t,hit]
      rw [ht]
      split
      · rename_i h
        have hsub : t ⊆ (value f n).divisors := by
          intro m hm
          exact Nat.mem_divisors.mpr ⟨(dvd_pow_self _ hk.ne').trans (mem_filter.mp hm).2.2,h.1⟩
        exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hb hi.one (Nat.pos_of_ne_zero h.1)
          (value_height hi (mem_range.mp hn)))
      · rename_i h
        have hz : t = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
          obtain ⟨hm',hv,hd⟩ := mem_filter.mp hm
          exact h ⟨hv,m,(hs m hm').1,(hs m hm').2,hd⟩
        simp [hz]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Real.rpow_add hp]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

end UniformSquarefree
