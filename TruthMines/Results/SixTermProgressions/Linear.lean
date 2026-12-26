module

public import TruthMines.Results.SixTermProgressions.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-thirds linear lift

Apply the distance weight of Lewis, *A two-thirds alphabet*, to each
five-position window. After centering and rescaling a prefix its range
is (-p,p) with period 3p. A nonzero second difference forces alternating
signs throughout the window. Otherwise the distance test detects crossing
the origin.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions.Linear
open SevenTermProgressions

def loc (q : ℤ) (d j : ℕ) (x : ℤ) := 3 * pref q d (j+1) x - q^d

def bit (a : ℤ) : ℤ := if 0 ≤ a then 1 else 0
def bits (q : ℤ) (d : ℕ) : Bits := fun k x =>
  if 0 < k ∧ k ≤ d then bit (loc q d (k-1) x) else 0

def coordLift (p a : ℤ) := 2*a - 3*p*bit a

def Good (p a : ℤ) := -p < a ∧ a < p ∧ p ≤ 100000 * |a|

variable {p a b c e f q : ℤ} {d j : ℕ}

private theorem five (hp : 0 < p) (ha : Good p a) (hb : Good p b)
    (hc : Good p c) (he : Good p e) (hf : Good p f)
    (l : Short (3*p) (a-2*b+c)) (m : Short (3*p) (b-2*c+e))
    (r : Short (3*p) (c-2*e+f)) :
    0 ≤ |a|+|f|-2*|c| ∧
    (p ≤ 100000*(|a|+|f|-2*|c|) ∨
      (coordLift p a-2*coordLift p b+coordLift p c = 0 ∧
       coordLift p b-2*coordLift p c+coordLift p e = 0 ∧
       coordLift p c-2*coordLift p e+coordLift p f = 0)) := by
  unfold Good at *
  have cases : (a-2*b+c = 0 ∧ b-2*c+e = 0 ∧ c-2*e+f = 0) ∨
      (a-2*b+c = 3*p ∧ b-2*c+e = -(3*p) ∧ c-2*e+f = 3*p) ∨
      (a-2*b+c = -(3*p) ∧ b-2*c+e = 3*p ∧ c-2*e+f = -(3*p)) := by
    unfold Short at *
    omega
  clear l m r
  have aux (z : ℤ) : (0 ≤ z ∧ |z| = z) ∨ (z < 0 ∧ |z| = -z) := by
    rcases le_or_gt 0 z with h|h
    · exact Or.inl ⟨h,abs_of_nonneg h⟩
    · exact Or.inr ⟨h,abs_of_neg h⟩
  have Ha := aux a
  have Hc := aux c
  have Hf := aux f
  rcases cases with H|H|H
  · have hh : a+f = 2*c := by omega
    by_cases h : a < 0 ∧ f < 0
    · have h₀ : a < 0 ∧ b < 0 ∧ c < 0 ∧ e < 0 ∧ f < 0 := by omega
      simp only [coordLift,bit,ite_eq_right (not_le.mpr h₀.1),
        ite_eq_right (not_le.mpr h₀.2.1), ite_eq_right (not_le.mpr h₀.2.2.1),
        ite_eq_right (not_le.mpr h₀.2.2.2.1), ite_eq_right (not_le.mpr h₀.2.2.2.2),mul_zero]
      omega
    by_cases k : 0 ≤ a ∧ 0 ≤ f
    · have h₀ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ f := by omega
      simp only [coordLift,bit,ite_eq_left h₀.1,ite_eq_left h₀.2.1,
        ite_eq_left h₀.2.2.1,ite_eq_left h₀.2.2.2.1,ite_eq_left h₀.2.2.2.2,mul_one]
      omega
    exact ⟨by omega, Or.inl (by omega)⟩
  · have h₀ : 0 ≤ a ∧ b < 0 ∧ 0 ≤ c ∧ e < 0 ∧ 0 ≤ f := by omega
    simp only [coordLift,bit,ite_eq_left h₀.1,ite_eq_right (not_le.mpr h₀.2.1),
      ite_eq_left h₀.2.2.1,ite_eq_right (not_le.mpr h₀.2.2.2.1),
      ite_eq_left h₀.2.2.2.2,mul_one,mul_zero]
    omega
  · have h₀ : a < 0 ∧ 0 ≤ b ∧ c < 0 ∧ 0 ≤ e ∧ f < 0 := by omega
    simp only [coordLift,bit,ite_eq_right (not_le.mpr h₀.1),ite_eq_left h₀.2.1,
      ite_eq_right (not_le.mpr h₀.2.2.1),ite_eq_left h₀.2.2.2.1,
      ite_eq_right (not_le.mpr h₀.2.2.2.2),mul_one,mul_zero]
    omega

def total (q : ℤ) (d : ℕ) (x : ℤ) := ∑ j ∈ range d, |loc q d j x|
def bin (q : ℤ) (d : ℕ) (x : ℤ) := 1000000 * total q d x / q^d

variable {n : ℕ}
variable {F : Seq}

private theorem test (hq : 0 < q) (hl : LinAt n F) (hj : j < d)
    (h : ∀ i < n+5, Good (q^d) (loc q d j (F i))) (i : ℕ) (hi : i < n+1) :
    let T := fun i => loc q d j (F i)
    let w := fun i => coordLift (q^d) (T i)
    let J := |T i| + |T (i+4)| - 2*|T (i+2)|
    0 ≤ J ∧ (q^d ≤ 100000*J ∨ (d2 w i = 0 ∧ d2 w (i+1) = 0 ∧ d2 w (i+2) = 0)) := by
  let T := fun i => loc q d j (F i)
  have cut (k : ℕ) (hk : k < n+3) : Short (3*q^d) (d2 T k) := by
    have H : 3*q^d ∣ d2 T k := by
      refine ⟨-d2 (fun n => F n / q^(j+1)) k,?_⟩
      have hh := hl k hk
      simp only [d2,T,loc,pref_eq q hj] at hh ⊢
      linear_combination 3*q^(d-(j+1))*hh
    have bound (l : ℕ) (hl : l < n+5) : -q^d < T l ∧ T l < q^d :=
      ⟨(h l hl).1,(h l hl).2.1⟩
    have a := bound k (by omega)
    have b := bound (k+1) (by omega)
    have c := bound (k+2) (by omega)
    apply short_of_dvd (by positivity) H <;> unfold d2 <;> omega
  have a := cut i (by omega)
  have b := cut (i+1) (by omega)
  have c := cut (i+2) (by omega)
  unfold d2 at a b c
  exact five (by positivity) (h i (by omega)) (h (i+1) (by omega)) (h (i+2) (by omega))
    (h (i+3) (by omega)) (h (i+4) (by omega)) a b c

private theorem linear_lift (hq : 0 < q) (hl : LinAt n F) (hv : ∀ i < n+5, F i ∈ Ico 0 (q^d))
    (h : ∀ i < n+5, ∀ j < d, Good (q^d) (loc q d j (F i)))
    (v : ℤ) (hbin : ∀ i < n+5, bin q d (F i) = v) :
    ∀ k ≤ d+1, LinAt n fun i => rep q 2 (bits q d) k (F i) := by
  have hp : 0 < q^d := by positivity
  have bound (i : ℕ) (hi : i < n+5) :
      0 ≤ 1000000 * total q d (F i) - q^d*v ∧ 1000000 * total q d (F i) - q^d*v < q^d := by
    let x := 1000000 * total q d (F i)
    have e : x / q^d = v := hbin i hi
    have H := Int.emod_add_mul_ediv x (q^d)
    rw [e] at H
    have lo := Int.emod_nonneg x hp.ne'
    have up := Int.emod_lt_of_pos x hp
    change 0 ≤ x - q^d*v ∧ x - q^d*v < q^d
    omega
  intro k hk
  by_cases ht : k = d+1
  · subst k
    have e (i : ℕ) (hi : i < n+5) : rep q 2 (bits q d) (d+1) (F i) = 2*F i := by
      have h₀ := mem_Ico.mp (hv i hi)
      have hi' : F i < q^(d+1) := by
        rw [pow_succ]
        exact h₀.2.trans_le (le_mul_of_one_le_right hp.le (by omega))
      simp [rep, bits, Int.emod_eq_of_lt h₀.1 hi']
    intro i hi
    have a := hl i hi
    simp only [d2,e i (by omega),e (i+1) (by omega),e (i+2) (by omega)] at a ⊢
    linear_combination 2*a
  cases k with
  | zero => simp [LinAt,d2,rep,bits]
  | succ j =>
    have hj : j < d := by omega
    let w : Seq := fun i => coordLift (q^d) (loc q d j (F i))
    have win (i : ℕ) (hi : i < n+1) :
        d2 w i = 0 ∧ d2 w (i+1) = 0 ∧ d2 w (i+2) = 0 := by
      let J (r : ℕ) := |loc q d r (F i)| + |loc q d r (F (i+4))| - 2*|loc q d r (F (i+2))|
      have H (r : ℕ) (hr : r < d) := test hq hl hr (fun a ha => h a ha r hr) i hi
      apply (H j hj).2.resolve_left
      intro bad
      have hit : J j ≤ ∑ r ∈ range d, J r :=
        single_le_sum (f := J) (fun r hr => (H r (mem_range.mp hr)).1) (mem_range.mpr hj)
      simp only [J,sum_sub_distrib,sum_add_distrib,←mul_sum] at hit
      change J j ≤ total q d (F i) + total q d (F (i+4)) - 2*total q d (F (i+2)) at hit
      change q^d ≤ 100000 * J j at bad
      have a := bound i (by omega)
      have b := bound (i+2) (by omega)
      have c := bound (i+4) (by omega)
      omega
    have hw : LinAt n w := by
      intro i hi
      by_cases h : i ≤ n
      · exact (win i (by omega)).1
      obtain rfl|rfl : i = n+1 ∨ i = n+2 := by omega
      · exact (win n (by omega)).2.1
      · exact (win n (by omega)).2.2
    have e (i : ℕ) : w i = 3*q^(d-(j+1))*rep q 2 (bits q d) (j+1) (F i) - 2*q^d := by
      have hb : bits q d (j+1) (F i) = bit (loc q d j (F i)) := by
        unfold bits
        rw [ite_eq_left (by omega),Nat.add_sub_cancel]
      simp only [w,coordLift,rep,hb,loc,pref]
      linear_combination 3 * bit (3 * (q^(d-(j+1))*(F i % q^(j+1))) - q^d) * (scale q (show j+1 ≤ d from hj))
    intro i hi
    apply mul_left_cancel₀ (show 3*q^(d-(j+1)) ≠ 0 by positivity)
    have H := hw i hi
    simp only [d2,e] at H ⊢
    linear_combination H

def alphabet (B : ℤ) := Ico B (99999*B) ∪ Ico (100001*B) (200000*B)

variable {B x : ℤ}

private theorem digit_range : alphabet B ⊆ Ico 0 (300000*B) := by
  intro x hx
  simp only [alphabet,mem_union,mem_Ico] at hx ⊢
  omega

private theorem digit_count (h : 0 < B) : (#(alphabet B) : ℤ) = 199997*B := by
  have H : Disjoint (Ico B (99999*B)) (Ico (100001*B) (200000*B)) := by
    apply disjoint_left.mpr
    simp only [mem_Ico]
    intros
    omega
  rw [alphabet,card_union_of_disjoint H,Nat.cast_add,
      Int.card_Ico_of_le _ _ (by omega),Int.card_Ico_of_le _ _ (by omega)]
  ring

private theorem good (h : 0 < B) (hx : x ∈ words (300000*B) (alphabet B) d)
    (hj : j < d) : Good ((300000*B)^d) (loc (300000*B) d j x) := by
  have hq : 0 < 300000*B := by positivity
  have hd := words_digit hq digit_range hx hj
  have e := pref_split hq hj x
  have a := pref_bound hq hj.le x
  have hp := pow_pos hq d
  simp only [alphabet,mem_union,mem_Ico] at hd
  have l : B ≤ digit (300000*B) j x := by omega
  have r : digit (300000*B) j x + 1 ≤ 200000*B := by omega
  unfold Good loc
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [e,a.1,mul_le_mul_of_nonneg_left l hp.le,mul_pos hp h]
  · apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [e,a.2,mul_le_mul_of_nonneg_left r hp.le]
  rcases hd with hd|hd
  · apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide))
    apply le_of_mul_le_mul_left _ hq
    have H : digit (300000*B) j x + 1 ≤ 99999*B := by omega
    linarith only [e,a.2,mul_le_mul_of_nonneg_left H hp.le]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide))
    apply le_of_mul_le_mul_left _ hq
    linarith only [e,a.1,mul_le_mul_of_nonneg_left hd.1 hp.le]

theorem linear_pool (h : 0 < B) (d : ℕ) :
    ∃ S : Finset ℤ, S ⊆ Ico 0 ((300000*B)^d) ∧
      LiftedAt n (LinAt n) (300000*B) 2 (bits (300000*B) d) d S ∧
      (199997*B)^d ≤ (1000000*(d:ℤ)+1)*#S := by
  let q := 300000*B
  have hq : 0 < q := by unfold q; positivity
  let A := words q (alphabet B) d
  have hA : A ⊆ Ico 0 (q^d) := words_bound hq digit_range
  let V := 1000000*(d:ℤ)+1
  have hc : 0 < V := by unfold V; positivity
  have ok (x : ℤ) (hx : x ∈ A) : bin q d x ∈ Ico 0 V := by
    have H : total q d x ≤ d*q^d := by
      calc
        _ ≤ ∑ _j ∈ range d, q^d := by
          apply sum_le_sum
          intro j hj
          have a := good h hx (mem_range.mp hj)
          exact (abs_lt.mpr ⟨a.1,a.2.1⟩).le
        _ = _ := by simp
    have hp : 0 < q^d := by positivity
    rw [mem_Ico,bin]
    constructor
    · exact Int.ediv_nonneg (mul_nonneg (by decide) (sum_nonneg fun _ _ => abs_nonneg _)) hp.le
    · apply (Int.ediv_lt_iff_lt_mul hp).mpr
      unfold V
      linarith only [hp,H]
  obtain ⟨v,_,hv⟩ := large_fiber (bin q d) ⟨0,mem_Ico.mpr ⟨le_rfl,hc⟩⟩ ok
  let C := {x ∈ A | bin q d x = v}
  have sub : C ⊆ A := filter_subset _ _
  refine ⟨C,sub.trans hA,?_,?_⟩
  · intro f hf hp
    exact linear_lift hq hp (fun i hi => hA (sub (hf i hi)))
      (fun i hi _ hj => good h (sub (hf i hi)) hj) v
      (fun i hi => (mem_filter.mp (hf i hi)).2)
  · have H : (#A : ℤ) ≤ (#(Ico 0 V) : ℤ) * #C := by exact_mod_cast hv
    unfold A at H
    rwa [Int.card_Ico_of_le _ _ hc.le, sub_zero, words_card hq digit_range,
      Nat.cast_pow, digit_count h] at H

end TruthMines.Results.SixTermProgressions.Linear
