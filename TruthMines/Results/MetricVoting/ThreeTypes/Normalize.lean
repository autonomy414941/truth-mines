module

public import TruthMines.Results.MetricVoting.ThreeTypes.Absorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Combining the three leader bounds with the nonleader average -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

theorem normalize {A B C L x y z t e₀ e₁ e₂ t₀ t₁ t₂ M n : ℝ}
    (hf : TwoLevel.Family 0 (1+2*L))
    (h : Box (x/n) (y/n) (z/n) A B C L)
    (hn : 0 < n) (nt : n = t+z+y+x)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (sum : e₀+e₁+e₂ ≤ 0.00032*n)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hc : M = L*(n-A*z-B*y-C*x+A*e₀+B*e₁+C*e₂))
    (h₀ : t₀ + M < B*y+C*x+(B+C)*t)
    (h₁ : t₁ + M < (A+C)*z+C*x+C*e₁+(A+C)*t)
    (h₂ : t₂ + M < (A+B)*(z+y+e₂)+(A+B)*t)
    (hav : t*M ≤ t^2/2 + t*(A*z+B*y+C*x)+z*t₀+y*t₁+x*t₂+
      (e₁+e₂)*t₀+(e₀+e₁+e₂)*(t₁+t₂)) : False := by
  have abc := h.total
  have xp : 0 < x := by
    have H := (le_div_iff₀ hn).mp h.xlo
    linarith
  have yp : 0 < y := by
    have H := (le_div_iff₀ hn).mp h.ylo
    linarith
  have zp : 0 < z := by
    have H := (le_div_iff₀ hn).mp h.zlo
    linarith
  have h₀' : t₀ + M < (1-A)*(n-z)-B*x-C*y := by
    rw [nt]
    linarith only [h₀,congrArg (fun u => u*(t+x+y)) abc]
  have h₁' : t₁ + M < (1-B)*(n-y)-A*x+C*e₁ := by
    rw [nt]
    linarith only [h₁,congrArg (fun u => u*(t+x+z)) abc]
  have h₂' : t₂ + M < (1-C)*(n-x)+(1-C)*e₂ := by
    rw [nt]
    linarith only [h₂,congrArg (fun u => u*(t+y+z+e₂)) abc]
  have hall : M*n < (n^2-x^2-y^2-z^2)/2 + ((1-C)*x+t₀)*e₂ +
      (C*y+t₀)*e₁ + 0.00032*n*(t₁+t₂) := by
    have hsum := mul_le_mul_of_nonneg_right sum (add_nonneg ht₁ ht₂)
    rw [nt] at hsum ⊢
    linarith only [hav,hsum,mul_lt_mul_of_pos_left h₀ zp,mul_lt_mul_of_pos_left h₁ yp,
      mul_lt_mul_of_pos_left h₂ xp,congrArg (fun u => u*(t*(x+y+z)+x*y+y*z+x*z+x*e₂)) abc]
  apply h.impossible (M:=M/n) (E:=(n^2-x^2-y^2-z^2)/(2*n^2)) (t₀:=t₀/n) hf
    (div_nonneg ht₁ hn.le) (div_nonneg ht₂ hn.le)
    (div_nonneg he₀ hn.le) (div_nonneg he₁ hn.le) (div_nonneg he₂ hn.le)
  · rw [hc]
    field_simp
  · field_simp
  · field_simp
    linarith only [h₀']
  · field_simp
    linarith only [h₁']
  · field_simp
    linarith only [h₂']
  · field_simp
    linarith only [hall]

end TruthMines.MetricVoting.ThreeTypes
