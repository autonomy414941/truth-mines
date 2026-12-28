module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.GCD.Basic


/-!
# A finite set of possible vertices

The rows below are a proposed inductive invariant. Bit j in row b represents
the common vertex (b-j,b) in the current Laurent chart. The kernel verifies
all entries, including admission of the initial vertices, exclusion of every
terminal state and closure under both kinds of descent with one exception.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

def mask : ℕ → ℕ
  | 1 => 6
  | 2 => 142
  | 3 => 174
  | 4 => 2110
  | 5 => 478
  | 6 => 1662
  | 7 => 2430
  | 8 => 8446
  | 9 => 510
  | 10 => 1022
  | 11 => 2046
  | 12 => 4094
  | 13 => 8190
  | 14 => 16382
  | 15 => 32766
  | 16 => 65534
  | 17 => 131070
  | 18 => 262140
  | 19 => 524272
  | 20 => 1048512
  | 21 => 2096896
  | 22 => 4193280
  | 23 => 8384512
  | 24 => 16760832
  | 25 => 33488896
  | 26 => 66846720
  | 27 => 133169152
  | 28 => 264241152
  | 29 => 520093696
  | 30 => 1006632960
  | 31 => 1879048192
  | 32 => 3221225472
  | 33 => 4294967296
  | _ => 0

/-- Membership includes the bounds checked by the finite proof. -/
def marked (j b : ℕ) : Bool :=
  0 < j && j ≤ 32 && 0 < b && b ≤ 33 && ((mask b >>> j) % 2 == 1)

private def outside (j b : ℕ) : Bool := !marked j b || (j == 14 && b == 21)

private def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && allN f n

private theorem allN_at {f : ℕ → Bool} {n i : ℕ} (h : allN f n = true)
    (hi : 0 < i) (hl : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases he : i = n + 1
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

/-- For m ≥ 17 only the b = 3 case can occur. -/
private def avoidsEnd (j b : ℕ) : Bool :=
  !(b == 3 && j % 4 == 0) &&
  allN (fun a =>
    let D := (4*(2*a)-1)*b-1
    (2*a)*j % D != 0 && (3*(2*a)-1)*j % D != 0) 8

private def hit (b d r e k : ℕ) : Bool :=
  d < e*k && (
    (e ≤ d || b % r != 0) && (e*k-d) % r == 0 && outside ((e*k-d)/r) k ||
    (r*k ≤ b && e*(b%r) < d) && outside (e*k-d) k)

private def exits (j b : ℕ) : Bool :=
  allN (fun d => j % d != 0 ||
    allN (fun r => (d+r*j) % b != 0 ||
      let e := (d+r*j)/b
      e.gcd r != 1 || e % d == 0 ||
      allN (fun k => !hit b d r e k ||
        j == 14 && b == 21 && r == 7 && e == 5 && k == 3 && d == 7) (b-1)
    ) b
  ) j

private def rule (j b : ℕ) : Bool :=
  if marked j b then avoidsEnd j b && exits j b
  else !(j < b && 2*b ≤ 34+j)

private theorem checked : allN (fun j => allN (rule j) 33) 32 = true := by
  decide +kernel

variable {j b d r e k : ℕ}

private theorem rule_at (hj : 0 < j) (hj' : j ≤ 32) (hb : 0 < b) (hb' : b ≤ 33) :
    rule j b = true :=
  allN_at (f := rule j) (allN_at (f := fun x => allN (rule x) 33) checked hj hj') hb hb'

theorem marked_bounds (h : marked j b = true) : 0 < j ∧ j ≤ 32 ∧ 0 < b ∧ b ≤ 33 := by
  simp only [marked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩

private theorem checked_mark (h : marked j b = true) :
    avoidsEnd j b = true ∧ exits j b = true := by
  obtain ⟨a,c,f,g⟩ := marked_bounds h
  have H := rule_at a c f g
  rwa [rule, ite_eq_left h, Bool.and_eq_true] at H

theorem initial_mark (hj : 0 < j) (hb : j < b) (hu : 2*b ≤ 34+j) : marked j b = true := by
  have H := rule_at hj (by omega) (by omega : 0 < b) (by omega)
  by_contra hn
  simp [rule, hn, hb, hu] at H

theorem mark_three (h : marked j 3 = true) : ¬4 ∣ j := by
  have ha := (checked_mark h).1
  intro hj
  simp [avoidsEnd, Nat.mod_eq_zero_of_dvd hj] at ha

theorem mark_small {m : ℕ} (h : marked j b = true) (hm : 2 ≤ m) (he : Even m) (hu : m ≤ 16) :
    ¬ ((4*m-1)*b-1 ∣ m*j) ∧ ¬ ((4*m-1)*b-1 ∣ (3*m-1)*j) := by
  have ha := (checked_mark h).1
  rw [avoidsEnd, Bool.and_eq_true] at ha
  obtain ⟨x,hx⟩ := he
  have hi := allN_at ha.2 (by omega : 0 < x) (by omega)
  simpa [show 2*x = m by omega, Nat.dvd_iff_mod_eq_zero] using hi

/-- A proper transition either stays on the list away from the starting F11
vertex, or is the specific exceptional edge where the exclusion applies. -/
theorem mark_step (h : marked j b = true) (hd : 0 < d) (hdj : d ∣ j) (hne : ¬d ∣ e)
    (hr : 0 < r) (hrb : r ≤ b) (hdiv : d+r*j = e*b) (hg : Nat.gcd e r = 1)
    (hk : 0 < k) (hkb : k < b) (hh : d < e*k)
    {l : ℕ} (hs :
      ((e ≤ d ∨ b % r ≠ 0) ∧ r*l+d = e*k) ∨
      ((r*k ≤ b ∧ e*(b%r) < d) ∧ l+d = e*k)) :
    (marked l k = true ∧ ¬ (l = 14 ∧ k = 21)) ∨
    (j = 14 ∧ b = 21 ∧ r = 7 ∧ e = 5 ∧ k = 3 ∧ d = 7) := by
  obtain ⟨hj, -, hb, -⟩ := marked_bounds h
  have h₁ := (checked_mark h).2
  unfold exits at h₁
  have h₂ := allN_at h₁ hd (Nat.le_of_dvd hj hdj)
  simp only [Nat.mod_eq_zero_of_dvd hdj, bne_self_eq_false, Bool.false_or] at h₂
  have h₃ := allN_at h₂ hr hrb
  have hne' : (e % d == 0) = false := by simpa [Nat.dvd_iff_mod_eq_zero] using hne
  simp only [hdiv, Nat.mul_mod_left, Nat.mul_div_cancel _ hb, hg, bne_self_eq_false,
    hne', Bool.false_or] at h₃
  have h₄ := allN_at h₃ hk (by omega)
  by_cases ho : outside l k = true
  · have hy : hit b d r e k = true := by
      simp only [hit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq]
      refine ⟨hh, ?_⟩
      rcases hs with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · left
        rw [← h₁,Nat.add_sub_cancel,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hr]
        exact ⟨⟨h₀,rfl⟩,ho⟩
      right
      rw [← h₁,Nat.add_sub_cancel]
      exact ⟨h₀,ho⟩
    right
    simpa [hy, and_assoc] using h₄
  left
  simpa [outside] using ho

end TruthMines.JacobianDegreeColumn
