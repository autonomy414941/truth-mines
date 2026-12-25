module

public import TruthMines.Results.CyclicDifferenceSets.Quotient
public import Mathlib.Algebra.BigOperators.ModEq

/-!
# Gaps between attainable second moments

Suppose each fiber size is zero or one modulo `h`. For any multiple `r` of `h`,
a size `x` contributes `(x-r)(x-r-1) = h²d² ± hd` for some integer `d`.
Since `|d| ≤ d²`, the total lies in an interval
`[h(h-1) A, h(h+1) A]` for an **integer** `A ≥ 0`. Both ends matter, even when
the total exceeds the first positive lower endpoint.

The parity of `A` recovers the number of exceptional residues (sizes congruent
to one) modulo `2h`. Also no size lies strictly between `r+1` and `r+h`.

All inequalities below are over the naturals, with the linear term moved across.
-/

@[expose] public section

namespace TruthMines.Results.CyclicDifferenceSets
open Finset

private lemma parity {j t d h x : ℕ} (hj : x = h*j ∨ x = h*j+1)
    (hd : j = t+d ∨ t = j+d) : (x + h*t + h*d^2) % (h*2) ≤ 1 := by
  have he : d^2 % 2 = d % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h]
  have hp : j+t+d^2 ≡ 0 [MOD 2] := by
    change (j+t+d^2) % 2 = 0 % 2
    omega
  have hm := hp.mul_left' h
  rw [mul_zero, mul_add, mul_add] at hm
  rcases hj with rfl | rfl
  · exact (show (h*j + h*t + h*d^2) % (h*2) = 0 % (h*2) from hm).le.trans
      ((Nat.mod_le _ _).trans (by decide))
  · rw [show h*j + 1 + h*t + h*d^2 = h*j + h*t + h*d^2 + 1 by ring]
    exact (show (h*j + h*t + h*d^2 + 1) % (h*2) = (0+1) % (h*2) from hm.add_right 1).le.trans
      (Nat.mod_le _ _)

private lemma spacing {h x : ℕ} (hh : 1 ≤ h) (t : ℕ)
    (hx : ∃ j : ℕ, x = h*j ∨ x = h*j+1) :
    (2*(h*t)+1+h)*x ≤ x^2 + (h*t+1)*(h*t+h) := by
  obtain ⟨j,hj⟩ := hx
  rcases le_or_gt j t with hjt | hjt
  · have h₁ := Nat.mul_le_mul_left h hjt
    have hu : x ≤ h*t+1 := by omega
    nlinarith only [hu, show x ≤ h*t+h by omega]
  · have h₁ := Nat.mul_le_mul_left h (show t+1 ≤ j from hjt)
    rw [mul_add, mul_one] at h₁
    have hl : h*t+h ≤ x := by omega
    nlinarith only [hl, show h*t+1 ≤ x by omega]

private lemma one_fiber {h x : ℕ} (hh : 1 ≤ h) (t : ℕ)
    (hx : ∃ j : ℕ, x = h*j ∨ x = h*j+1) :
    ∃ a : ℕ, h*(h-1)*a + (2*(h*t)+1)*x ≤ x^2 + h*t*(h*t+1) ∧
      x^2 + h*t*(h*t+1) ≤ h*(h+1)*a + (2*(h*t)+1)*x ∧
      (x + h*t + h*a) % (h*2) ≤ 1 := by
  obtain ⟨j,hj⟩ := hx
  have bounds (d : ℕ) : h*(h-1)*d^2 + h*d ≤ h^2*d^2 ∧
      h^2*d^2 + h*d ≤ h*(h+1)*d^2 := by
    have hl := Nat.mul_le_mul_left h (show d ≤ d^2 by nlinarith)
    have he := congrArg (fun z : ℕ => h*z*d^2) (Nat.sub_add_cancel hh)
    constructor <;> nlinarith only [hl, he]
  rcases le_total t j with hle | hle
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨lo,hi⟩ := bounds d
    refine ⟨d^2, ?_, ?_, parity hj (.inl rfl)⟩
    all_goals rcases hj with rfl | rfl <;> nlinarith only [lo, hi, Nat.zero_le (h*d)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨lo,hi⟩ := bounds d
    refine ⟨d^2, ?_, ?_, parity hj (.inr rfl)⟩
    all_goals rcases hj with rfl | rfl <;> nlinarith only [lo, hi, Nat.zero_le (h*d)]

variable {s q k l n e h : ℕ}

/-- Necessary interval condition for a cyclic difference set. The integer `A` is the
sum of squares of the displacements of the fiber orbit counts from `t`. -/
theorem moment_interval [NeZero s] [Fact q.Prime] [Fact n.Prime]
    {D : Finset (ZMod (s*q))} (hd : IsDifferenceSet D k l)
    (hsq : s.Coprime q) (hk : k = n+l) (hl : l < n) (hks : k.Coprime s)
    (hs : (n : ZMod s)^e = 1) (ha : (n : ZMod q)^e ≠ 0)
    (ho : orderOf ((n : ZMod q)^e) = h) (hh : 1 < h) (t : ℕ) :
    ∃ A : ℕ, h*(h-1)*A + (2*(h*t)+1)*k ≤ n + q*l + s*(h*t*(h*t+1)) ∧
      n + q*l + s*(h*t*(h*t+1)) ≤ h*(h+1)*A + (2*(h*t)+1)*k ∧
      (k + s*(h*t) + h*A) % (h*2) ≤ s ∧
      (2*(h*t)+1+h)*k ≤ n + q*l + s*((h*t+1)*(h*t+h)) := by
  have hn : (n : ZMod q)^e ≠ 1 := fun he => by
    rw [he, orderOf_one] at ho
    omega
  have hp := hd.map (ZMod.chineseRemainder hsq).toAddEquiv
  have hf := hp.fiber_sizes hk hl hks hs ha hn
  rw [ho] at hf
  obtain ⟨m₁,m₂⟩ := hp.moments hk
  choose a lo hi hpmod using fun i => one_fiber hh.le t (hf i)
  refine ⟨∑ i, a i, ?_, ?_, ?_, ?_⟩
  · have hb := sum_le_sum (s := univ) (fun i _ => lo i)
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
      smul_eq_mul, ← mul_sum, ← mul_sum, m₁, m₂] at hb
    exact hb
  · have hb := sum_le_sum (s := univ) (fun i _ => hi i)
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
      smul_eq_mul, ← mul_sum, ← mul_sum, m₁, m₂] at hb
    exact hb
  · let f := fun i => (fiber (D.map (ZMod.chineseRemainder hsq).toAddEquiv.toEquiv.toEmbedding)
      i).card + h*t + h*a i
    have hm : (∑ i, f i) ≡ ∑ i, f i % (h*2) [MOD h*2] :=
      Nat.ModEq.sum fun i _ => (Nat.mod_mod (f i) (h*2)).symm
    have he : (∑ i, f i) = k + s*(h*t) + h*(∑ i, a i) := by
      simp only [f, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum, m₁]
    rw [← he, show (∑ i, f i) % (h*2) = (∑ i, f i % (h*2)) % (h*2) from hm]
    apply (Nat.mod_le _ _).trans
    have hb := sum_le_sum (s := univ) (fun i _ => hpmod i)
    simpa only [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one] using hb
  · have hb := sum_le_sum (s := univ) (fun i _ => spacing hh.le t (hf i))
    rw [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum, m₁, m₂] at hb
    exact hb

/-- Exclude a gap, a single candidate interval with incompatible parity, or a
negative sum of the products `(x-r-1)(x-r-h)`. -/
theorem no_difference_set_of_gap [NeZero s] [Fact q.Prime] [Fact n.Prime]
    (hsq : s.Coprime q) (hk : k = n+l) (hl : l < n) (hks : k.Coprime s)
    (hs : (n : ZMod s)^e = 1) (ha : (n : ZMod q)^e ≠ 0)
    (ho : orderOf ((n : ZMod q)^e) = h) (hh : 1 < h) (t b : ℕ)
    (gap :
      ((h*(h+1)*b + (2*(h*t)+1)*k < n + q*l + s*(h*t*(h*t+1)) ∨
        (h*(h+1)*(b-1) + (2*(h*t)+1)*k < n + q*l + s*(h*t*(h*t+1)) ∧
          s < (k + s*(h*t) + h*b) % (h*2))) ∧
        n + q*l + s*(h*t*(h*t+1)) < h*(h-1)*(b+1) + (2*(h*t)+1)*k) ∨
      n + q*l + s*((h*t+1)*(h*t+h)) < (2*(h*t)+1+h)*k) :
    ¬ ∃ D : Finset (ZMod (s*q)), IsDifferenceSet D k l := by
  rintro ⟨D,hd⟩
  obtain ⟨a,lo,hi,hp,hsp⟩ := moment_interval hd hsq hk hl hks hs ha ho hh t
  rcases gap with ⟨left,right⟩ | he
  · have hab : a ≤ b := by
      by_contra! h
      exact right.not_ge ((Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _).trans lo)
    rcases left with he | ⟨he,hb⟩
    · exact he.not_ge (hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _))
    · have h : a ≤ b-1 := by
        by_contra! hh
        obtain rfl : a = b := by omega
        exact hb.not_ge hp
      exact he.not_ge (hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))
  · exact he.not_ge hsp

end TruthMines.Results.CyclicDifferenceSets
