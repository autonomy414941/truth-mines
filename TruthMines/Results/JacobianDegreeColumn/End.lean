module

public import TruthMines.Results.JacobianDegreeColumn.Arithmetic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring


set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

variable {j b : ℕ}

/-- The equality case forces a divisibility in the two reduced degrees. -/
theorem terminal_dvd {r d e : ℤ} {m n : ℕ} (hm : 2 ≤ m) (hb : 0 < b) (hr : 0 < r)
    (hterm : ((m : ℤ) + n)*d = e) (hd : d+r*j = e*b)
    (hc : r ∣ (m : ℤ)*d ∨ r ∣ (n : ℤ)*d) :
    ((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j := by
  let D := (m+n)*b-1
  have hD : (D : ℤ) = (m+(n : ℤ))*b-1 := by
    unfold D
    rw [Nat.cast_sub (Nat.mul_pos (by omega) hb),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have w : (D : ℤ)*d = r*j := by
    rw [hD]
    linear_combination -hd + (b : ℤ)*hterm
  have conv (u : ℕ) (hu : r ∣ (u : ℤ)*d) : D ∣ u*j := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul]
    obtain ⟨v,hv⟩ := hu
    refine ⟨v,mul_left_cancel₀ hr.ne' ?_⟩
    linear_combination (D : ℤ)*hv - (u : ℤ)*w
  exact hc.imp (conv m) (conv n)

/-- The finite invariant excludes both terminal divisibilities in this column. -/
theorem no_end {m n : ℕ} (h : marked j b = true)
    (hm : 2 ≤ m) (hev : Even m) (hn : n + 1 = 3*m)
    (hc : ((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) : False := by
  obtain ⟨hj,hj',hb,-⟩ := marked_bounds h
  let D := (4*m-1)*b-1
  have hD : (D : ℤ) = (4*(m : ℤ)-1)*b-1 := by
    unfold D
    rw [Nat.cast_sub (Nat.mul_pos (by omega) hb), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hm' : (n : ℤ) + 1 = 3*m := by omega
  have hc' : D ∣ m*j ∨ D ∣ n*j := by
    rw [show m+n = 4*m-1 by omega] at hc
    exact hc
  rcases le_or_gt m 16 with hs|hs
  · obtain ⟨a,c⟩ := mark_small h hm hev hs
    rw [show 3*m-1=n by omega] at c
    exact hc'.elim (fun hu => a hu) (fun hu => c hu)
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
  have conv (u : ℕ) (hu : D ∣ u*j) : (D : ℤ) ∣ (u : ℤ)*j := by exact_mod_cast hu
  rcases hc' with c|c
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
