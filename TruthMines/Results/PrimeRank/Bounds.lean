module

public import TruthMines.Results.PrimeRank.SplitCount
public import TruthMines.Results.PrimeRank.Inert
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Explicit rank estimates from the two point-count polynomials. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open SharpBias
noncomputable section

private theorem estimates {q : ℝ} (h : 2 ≤ q) :
    (q^4 ≤ 3*q^4 - 2*q^2 ∧ 3*q^4 - 2*q^2 ≤ 4*q^4) ∧
    (q^5 ≤ 2*q^5 + 3*q^4 - 6*q^3 + 2*q^2 ∧ 2*q^5 + 3*q^4 - 6*q^3 + 2*q^2 ≤ 4*q^5) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

def target (q : ℕ) : ℝ := if q % 4 = 3 then 4 else 3

theorem bounds (F : Type) [Field F] [Fintype F] (h₂ : ringChar F ≠ 2) :
    target (Fintype.card F) - Real.log 4 / Real.log (Fintype.card F) ≤ analyticRank (tensor F) ∧
    analyticRank (tensor F) ≤ target (Fintype.card F) := by
  let q : ℝ := Fintype.card F
  let Z : ℝ := zeroCount (tensor F)
  let k := if Fintype.card F % 4 = 3 then 4 else 5
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have he : q^k ≤ Z ∧ Z ≤ 4*q^k := by
    by_cases h : Fintype.card F % 4 = 3
    · have h' : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; exact not_not.mpr h
      simpa only [k,h,↓reduceIte,Z,inert_count h',q] using (estimates hq).1
    · have h' : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr h
      simpa only [k,h,↓reduceIte,Z,split_count h' (Ring.two_ne_zero h₂),q] using (estimates hq).2
  have hp : (0 : ℝ) < q := by linarith
  have hl := Real.log_pos (show 1 < q by linarith)
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) he.1
  have h₁ := Real.log_le_log (by positivity) he.1
  have h₂' := Real.log_le_log hz he.2
  rw [Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h₂'
  have ht : target (Fintype.card F) = 8 - (k:ℝ) := by
    unfold target k
    split <;> norm_num
  have ha : analyticRank (tensor F) = -(Real.log Z - 8 * Real.log q) / Real.log q := by
    rw [analyticRank,bias,Fintype.card_fin,Real.log_div hz.ne' (by positivity),Real.log_pow]
    norm_num [q,Z]
  rw [ha,ht,sub_div' hl.ne']
  constructor
  · rw [div_le_div_iff_of_pos_right hl]
    linarith only [h₂']
  · rw [div_le_iff₀ hl]
    linarith only [h₁]

end
end TruthMines.Results.PrimeRank
