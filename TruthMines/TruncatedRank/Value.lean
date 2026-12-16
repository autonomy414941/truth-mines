import TruthMines.TruncatedRank.Upper

/-! The extremal integer slope and the value at unit costs. -/

open Finset Module

namespace TruthMines.TruncatedRank
noncomputable section


/-- The upper bound from Chang, Gesmundo and Zuiddam, Theorem 3.5,
where m is the order, q the quotient and r the remainder of 2D by m. -/
def value (m q r : ℕ) : ℝ :=
  (m : ℝ) * (q+1 : ℝ) * (q+2 : ℝ) / (m * (q+2 : ℝ) - r)

variable {m q r D : ℕ}

theorem value_properties (hm : 2 ≤ m) (he : 2*D = m*q+r) (hr : r < m) :
    (q+1 : ℝ) ≤ value m q r ∧ value m q r ≤ (q+2 : ℝ) ∧
    value m q r ≤ (D+1 : ℝ) ∧ 0 < (m : ℝ)*(q+1 : ℝ) - D ∧
    2 * value m q r * ((m : ℝ)*(q+1 : ℝ)-D) = m * (q+1 : ℝ) * (q+2 : ℝ) := by
  have he' : (2 : ℝ)*D = m*q+(r : ℝ) := by exact_mod_cast he
  have hr' : (r : ℝ) < m := by exact_mod_cast hr
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have heq : 2 * ((m : ℝ)*(q+1 : ℝ)-D) = m * (q+2 : ℝ) - r := by
    linarith only [he']
  have hd : 0 < (m : ℝ) * (q+2 : ℝ) - r := by
    linarith only [hr',hp,mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) q)]
  have hu : value m q r ≤ q+2 := by
    rw [value,div_le_iff₀ hd]
    linarith only [mul_nonneg (sub_nonneg.mpr hr'.le) (by positivity : 0 ≤ (q+2 : ℝ))]
  refine ⟨?_,hu,?_,by linarith only [hd,heq],?_⟩
  · rw [value,le_div_iff₀ hd]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (by positivity : 0 ≤ (q+1 : ℝ))]
  · have hh := Nat.mul_le_mul_right q hm
    by_cases h : q < D
    · exact hu.trans (by exact_mod_cast (show q+2 ≤ D+1 by omega))
    · have hq : q = D := by omega
      have hz : r = 0 := by omega
      subst D
      subst r
      rw [value,div_le_iff₀ hd,Nat.cast_zero]
      exact le_of_eq (by ring)
  · rw [mul_comm 2,mul_assoc,heq,value,div_mul_cancel₀ _ hd.ne']

private theorem best_integer {t : ℝ} (hl : (q+1 : ℝ) ≤ t) (hu : t ≤ (q+2 : ℝ)) (a : ℕ) :
    2*t*a - (a : ℝ)*(a+1 : ℝ) ≤ 2*t*(q+1 : ℝ) - (q+1 : ℝ)*(q+2 : ℝ) := by
  rcases lt_trichotomy a (q+1) with ha|ha|ha
  · have hh : (a : ℝ) ≤ q := by exact_mod_cast (show a ≤ q by omega)
    have h1 : 0 ≤ (q+1 : ℝ)-a := by linarith
    have h2 : 0 ≤ 2*t-(q+2 : ℝ)-a := by linarith
    linarith only [mul_nonneg h1 h2]
  · subst a
    push_cast
    exact le_of_eq (by ring)
  · have hh : (q+2 : ℝ) ≤ a := by exact_mod_cast (show q+2 ≤ a by omega)
    have h1 : 0 ≤ (a : ℝ)-(q+1 : ℝ) := by linarith
    have h2 : 0 ≤ (q+2 : ℝ)+a-2*t := by linarith
    linarith only [mul_nonneg h1 h2]

theorem unit_threshold (hm : 2 ≤ m) (he : 2*D = m*q+r) (hr : r < m) :
    Threshold D (fun _ : Fin m => 1) (value m q r) := by
  obtain ⟨hl,hu,hd,_,ht⟩ := value_properties hm he hr
  refine ⟨fun _ => by simpa only [one_mul] using hd,fun l _ => ?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ => best_integer hl hu (l i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,← mul_sum] at hh
  simp only [one_mul]
  linarith only [hh,ht]

end
end TruthMines.TruncatedRank
