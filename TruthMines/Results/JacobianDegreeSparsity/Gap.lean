module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.GCD.Basic


/-!
# A gap near every fixed rational slope
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeSparsity

variable {g m n j b : ℕ}

private theorem multiple_too_small {D z U : ℤ} (hd : U < D) (hl : -U ≤ z)
    (hu : z ≤ U) (h : D ∣ z) : z = 0 := by
  obtain ⟨v,rfl⟩ := h
  rcases lt_trichotomy v 0 with h|h|h
  · nlinarith [show v ≤ -1 by omega, show 0 ≤ D by omega]
  · rw [h, mul_zero]
  nlinarith [show 1 ≤ v by omega, show 0 ≤ D by omega]

/-- Away from a divisor of q, an offset k from p/q cannot stay small. -/
theorem rational_gap {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < k) (he : q*n = p*m+k) (hnd : ¬ k ∣ q)
    (hb : 0 < b) (hbj : b < j) (hj : j+2 ≤ g)
    (hd : ((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) (hm : 2 ≤ m) :
    m+n < g*(k+max p q) := by
  by_contra! h
  let D := (m+n)*b-1
  have hD : (D : ℤ) = (m+n : ℤ)*b-1 := by
    dsimp [D]
    rw [Nat.cast_sub (Nat.mul_pos (by omega) hb), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  let L : ℤ := k+↑(max p q)
  have hLq : (k : ℤ)+q ≤ L := by unfold L; omega
  have hLp : (k : ℤ)+p ≤ L := by unfold L; omega
  have hb' : (1 : ℤ) ≤ b := by omega
  have hj' : (0 : ℤ) < j := by omega
  have hk' : (0 : ℤ) < k := by omega
  have he' : (q : ℤ)*n = (p : ℤ)*m+k := by exact_mod_cast he
  have h' : (g : ℤ)*L ≤ (m : ℤ)+n := by unfold L; exact_mod_cast h
  have hU : L*b*j < D := by
    have H : L*j+2 ≤ (m : ℤ)+n := by
      nlinarith [mul_le_mul_of_nonneg_right (show (j : ℤ)+2 ≤ g by omega)
        (show 0 ≤ L by omega)]
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_right H (by omega : 0 ≤ (b : ℤ))]
  have small {z : ℤ} (hz : - (L*b) ≤ z) (hz' : z ≤ L*b)
      (dv : (D : ℤ) ∣ z*j) : z = 0 := by
    have hlo := mul_le_mul_of_nonneg_right hz hj'.le
    rw [neg_mul] at hlo
    exact (mul_eq_zero.mp (multiple_too_small hU hlo
      (mul_le_mul_of_nonneg_right hz' hj'.le) dv)).resolve_right hj'.ne'
  rcases hd with h|h
  · have dv : (D : ℤ) ∣ (m : ℤ)*j := by exact_mod_cast h
    obtain ⟨u,hu⟩ := dv
    have hz : (k : ℤ)*b-q = 0 := by
      apply small
      · nlinarith [mul_le_mul_of_nonneg_right hLq (show (0 : ℤ) ≤ b by omega)]
      · nlinarith [mul_le_mul_of_nonneg_right hLq (show (0 : ℤ) ≤ b by omega)]
      refine ⟨(q : ℤ)*j-(p+q)*b*u, ?_⟩
      linear_combination -(b : ℤ)*j*he' - (q : ℤ)*j*hD - ((p : ℤ)+q)*b*hu
    exact hnd ⟨b,by exact_mod_cast (sub_eq_zero.mp hz).symm⟩
  have dv : (D : ℤ) ∣ (n : ℤ)*j := by exact_mod_cast h
  obtain ⟨u,hu⟩ := dv
  have hz : (k : ℤ)*b+p = 0 := by
    apply small
    · nlinarith [mul_le_mul_of_nonneg_right hLp (show (0 : ℤ) ≤ b by omega)]
    · nlinarith [mul_le_mul_of_nonneg_right hLp (show (0 : ℤ) ≤ b by omega)]
    refine ⟨((p : ℤ)+q)*b*u-p*j, ?_⟩
    linear_combination -(b : ℤ)*j*he' + (p : ℤ)*j*hD + ((p : ℤ)+q)*b*hu
  nlinarith

/-- If the reduced degrees differ by at least two, the actual degree
difference has square at least the sum. -/
theorem gap_large {k : ℕ}
    (hg : 0 < g) (hm : 0 < m) (he : n = m+k) (hk : 2 ≤ k)
    (ht : 2 ≤ m → ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
      (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j)) :
    g*m + g*n ≤ (g*k)^2 := by
  rw [← Nat.mul_add, mul_pow, sq g, mul_assoc]
  apply Nat.mul_le_mul_left
  by_cases h : 2 ≤ m
  · obtain ⟨j,b,hb,hbj,hj,hd⟩ := ht h
    have hl := rational_gap (p := 1) (q := 1) (k := k) (by decide) (by decide)
      (by omega) (by omega) (fun ht => by have := Nat.le_of_dvd (by decide) ht; omega)
      hb hbj hj hd h
    exact hl.le.trans (Nat.mul_le_mul_left _ (by rw [max_self]; nlinarith))
  have h₀ : m+n ≤ k^2 := by nlinarith
  exact h₀.trans (Nat.le_mul_of_pos_left _ hg)

theorem divides_of_gap {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (H : ∀ {g m n : ℕ}, 0 < g → 2 ≤ m → 2 ≤ n → m.Coprime n →
        a = g*m → a+t = g*n →
        ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
          (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j))
    (hgap : t^2 < a+(a+t)) : t ∣ a := by
  let g := a.gcd (a+t)
  let m := a / g
  let n := (a+t) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have ha' : a = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a (a+t))).symm
  have hb' : a+t = g*n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a (a+t))).symm
  have hm : 0 < m := Nat.pos_of_mul_pos_left (ha' ▸ ha : 0 < g*m)
  have hl : m < n := lt_of_mul_lt_mul_left (by omega : g*m < g*n) hg.le
  have hnt : m+(n-m) = n := by omega
  have hd : t = g*(n-m) := by rw [Nat.mul_sub]; omega
  have hk : n-m = 1 := by
    by_contra hz
    have hu := gap_large (k := n-m) hg hm hnt.symm (by omega)
      (fun hx => H hg hx (by omega) (Nat.coprime_div_gcd_div_gcd hg) ha' hb')
    rw [← ha', ← hb', ← hd] at hu
    exact hgap.not_ge hu
  rw [hk, mul_one] at hd
  exact ⟨m, by rw [hd]; exact ha'⟩

end TruthMines.JacobianDegreeSparsity
