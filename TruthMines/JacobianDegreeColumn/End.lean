import TruthMines.JacobianDegreeColumn.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TruthMines.JacobianDegreeColumn

variable {j b : ℕ}

/-- A terminal pair of faces has an exponent-zero term in the second variable.
This makes one of the two multiples divisible by the degree determinant. -/
theorem no_end {r d e : ℤ} {m n : ℕ} (h : marked j b = true)
    (hm : 2 ≤ m) (hev : Even m) (hn : n + 1 = 3*m) (hr : 0 < r)
    (hterm : ((m : ℤ) + n)*d = e) (hd : d+r*j = e*b)
    (hc : r ∣ (m : ℤ)*d ∨ r ∣ (n : ℤ)*d) : False := by
  obtain ⟨hj,hj',hb,-⟩ := marked_bounds h
  let D := (4*m-1)*b-1
  have hD : (D : ℤ) = (4*(m : ℤ)-1)*b-1 := by
    unfold D
    rw [Nat.cast_sub (Nat.mul_pos (by omega) hb), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hm' : (n : ℤ) + 1 = 3*m := by omega
  have w : (D : ℤ)*d = r*j := by
    rw [hD]
    linear_combination -hd + (b : ℤ)*hterm - (b : ℤ)*d*hm'
  have conv (u : ℕ) (hu : r ∣ (u : ℤ)*d) : (D : ℤ) ∣ (u : ℤ)*j := by
    obtain ⟨v,hv⟩ := hu
    refine ⟨v,mul_left_cancel₀ hr.ne' ?_⟩
    linear_combination (D : ℤ)*hv - (u : ℤ)*w
  rcases le_or_gt m 16 with hs|hs
  · obtain ⟨a,c⟩ := mark_small h hm hev hs
    rw [show 3*m-1=n by omega] at c
    rcases hc with h|h
    · exact a (by exact_mod_cast conv m h)
    exact c (by exact_mod_cast conv n h)
  have big : ((b : ℤ)+1)*j < D := by
    rw [hD]
    have h₁ : (17 : ℤ) ≤ m := by omega
    have h₂ : (j : ℤ) ≤ 32 := by omega
    have h₃ : (1 : ℤ) ≤ b := by omega
    nlinarith
  have narrow (x : ℤ) (hx : (D : ℤ) ∣ x*j) (hl : -((b : ℤ)+1) ≤ x)
      (hu : x ≤ b+1) : x = 0 := by
    obtain ⟨v,hv⟩ := hx
    have h₁ : 0 < (j : ℤ) := by omega
    have h₂ : 0 < (D : ℤ) := by nlinarith
    have hz : v = 0 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with h|h
      · nlinarith [show v ≤ -1 by omega]
      nlinarith [show 1 ≤ v by omega]
    rw [hz, mul_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right h₁.ne'
  rcases hc with c|c
  · obtain ⟨v,hv⟩ := conv m c
    have h₀ : (D : ℤ) ∣ ((b : ℤ)+1)*j := by
      refine ⟨4*b*v-j, ?_⟩
      linear_combination 4*(b : ℤ)*hv + (j : ℤ)*hD
    have := narrow _ h₀ (by omega) (by omega)
    omega
  obtain ⟨v,hv⟩ := conv n c
  have h₀ : (D : ℤ) ∣ ((b : ℤ)-3)*j := by
    refine ⟨3*j-4*b*v, ?_⟩
    linear_combination -4*(b : ℤ)*hv - 3*(j : ℤ)*hD + 4*(b : ℤ)*j*hm'
  have h₃ := narrow _ h₀ (by omega) (by omega)
  have he : b = 3 := by omega
  subst b
  have hd' : (D : ℤ) = (n : ℤ)*4 := by rw [hD]; push_cast; omega
  rw [hd', mul_assoc] at hv
  have hz : (4 : ℤ) ∣ (j : ℤ) := ⟨v,mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) hv⟩
  exact mark_three h (by exact_mod_cast hz)

end TruthMines.JacobianDegreeColumn
