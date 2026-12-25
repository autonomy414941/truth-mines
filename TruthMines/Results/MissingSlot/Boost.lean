module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TruthMines.Results.MissingSlot.Statement

/-!
# Strict majority from weak predictors on all integral weightings
-/

@[expose] public section


set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

variable {X : Type} [Fintype X]

noncomputable def goodWeight (w : X → ℕ) (label p : X → Bool) : ℕ :=
  ∑ x, if p x = label x then w x else 0

/-! ## An integral boosting argument -/

variable {I : Type}

def Advantage (label : X → Bool) (P : I → X → Bool) (K : ℕ) : Prop :=
  ∀ w : X → ℕ, 0 < ∑ x, w x →
    ∃ i, (K+1) * (∑ x, w x) < 2 * K * goodWeight w label (P i)

def mass (label : X → Bool) (P : I → X → Bool) (K : ℕ)
    (l : List I) (x : X) : ℕ :=
  (K-1)^(votes label P l x) * (K+1)^(l.length - votes label P l x)

variable {label : X → Bool} {P : I → X → Bool} {K : ℕ}

omit [Fintype X] in
theorem mass_step (hK : 2 ≤ K) (i : I) (l : List I) (x : X) :
    mass label P K (i :: l) x + 2 * (if P i x = label x then mass label P K l x else 0) =
      (K+1) * mass label P K l x := by
  have hb : votes label P l x ≤ l.length := List.length_filter_le _ _
  by_cases h : P i x = label x
  · have hv : votes label P (i :: l) x = votes label P l x + 1 := by simp [votes, h]
    rw [ite_eq_left h]
    unfold mass
    rw [hv, List.length_cons, Nat.add_sub_add_right, pow_succ]
    calc
      _ = (K - 1 + 2) * ((K-1)^votes label P l x * (K+1)^(l.length - votes label P l x)) := by ring
      _ = _ := by rw [show K - 1 + 2 = K+1 by omega]
  · have hv : votes label P (i :: l) x = votes label P l x := by simp [votes, h]
    rw [ite_eq_right h]
    unfold mass
    rw [hv, List.length_cons, show l.length + 1 - votes label P l x =
        (l.length - votes label P l x) + 1 by omega, pow_succ]
    ring

theorem mass_drop [Nonempty X] (hK : 2 ≤ K) (weak : Advantage label P K) (l : List I) :
    ∃ i, K * (∑ x, mass label P K (i :: l) x) ≤
      (K^2-1) * (∑ x, mass label P K l x) := by
  have hp : 0 < ∑ x, mass label P K l x := by
    apply Finset.sum_pos
    · intro x _
      unfold mass
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    · exact Finset.univ_nonempty
  obtain ⟨i, hi⟩ := weak _ hp
  have he : (∑ x, mass label P K (i :: l) x) +
      2 * goodWeight (mass label P K l) label (P i) = (K+1) * (∑ x, mass label P K l x) := by
    unfold goodWeight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mass_step hK i l x)
  refine ⟨i, ?_⟩
  have hq : K^2-1+1 = K^2 := by
    have : 1 ≤ K^2 := Nat.pow_pos (by omega)
    omega
  have eq := congrArg (fun z => K*z) he
  have ha := congrArg (fun v => v*(∑ x, mass label P K l x)) hq
  nlinarith only [hi, eq, ha]

theorem train [Nonempty X] (hK : 2 ≤ K) (weak : Advantage label P K) (n : ℕ) :
    ∃ l : List I, l.length = n ∧
      K^n * (∑ x, mass label P K l x) ≤ (K^2-1)^n * Fintype.card X := by
  induction n with
  | zero => exact ⟨[], rfl, by simp [mass, votes]⟩
  | succ n ih =>
    obtain ⟨l, hl, h⟩ := ih
    obtain ⟨i, hi⟩ := mass_drop hK weak l
    refine ⟨i :: l, by simp [hl], ?_⟩
    rw [pow_succ, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (K^n) hi).trans (by
      calc
        _ = (K^2-1) * (K^n * (∑ x, mass label P K l x)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ h).trans (by apply le_of_eq; ring))


theorem integral_bernoulli (a n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have he := Nat.mul_le_mul_right (a+1) ih
    nlinarith only [he, Nat.zero_le (n*a^n)]

theorem double_power (a : ℕ) (ha : 0 < a) : 2 * a^a ≤ (a+1)^a := by
  apply Nat.le_of_mul_le_mul_left _ ha
  nlinarith only [integral_bernoulli a a]

theorem sq_ge_four (hK : 2 ≤ K) : 4 ≤ K^2 := Nat.pow_le_pow_left hK 2

theorem amplification_gap {M n : ℕ} (hm : M ≤ 2^n) (hK : 2 ≤ K) :
    (K^2-1)^((K^2-1)*(n+1)) * M < (K^2)^((K^2-1)*(n+1)) := by
  have ha : 0 < K^2-1 := by have := sq_ge_four hK; omega
  have hq := double_power _ ha
  rw [show K^2-1+1 = K^2 by omega] at hq
  have hlt : M < 2^(n+1) := by
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  rw [pow_mul, pow_mul]
  exact (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (Nat.pow_pos ha))).trans_le (by
    rw [Nat.mul_comm, ← mul_pow]
    exact Nat.pow_le_pow_left hq _)

omit [Fintype X] in
theorem mass_large (hK : 2 ≤ K) {u : ℕ} {l : List I} (hl : l.length = 2*u)
    (x : X) (hb : 2 * votes label P l x ≤ l.length) :
    (K^2-1)^u ≤ mass label P K l x := by
  let c := votes label P l x
  have hc : c ≤ u := by unfold c; omega
  have hq : K^2-1 = (K-1)*(K+1) := by
    have hk : K-1+1 = K := by omega
    have hh : K^2-1+1 = K^2 := by have := sq_ge_four hK; omega
    nlinarith only [hh, hk, congrArg (fun z => z*K) hk]
  have hbnd : K^2-1 ≤ (K+1)^2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) _)
  change (K^2-1)^u ≤ (K-1)^c * (K+1)^(l.length-c)
  calc
    (K^2-1)^u = (K^2-1)^c * (K^2-1)^(u-c) := by rw [← pow_add]; congr 1; omega
    _ ≤ (K^2-1)^c * ((K+1)^2)^(u-c) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbnd _)
    _ = _ := by
      rw [hq, mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add]
      have he : c + 2 * (u-c) = l.length - c := by omega
      rw [he]

/-- Deterministic boosting with integral weights. Strict majority is
guaranteed on every point, using exactly 2 (K²-1)(n+1) hypotheses. -/
theorem strict_majority [Nonempty X] (hK : 2 ≤ K) (weak : Advantage label P K)
    {n : ℕ} (hn : Fintype.card X ≤ 2^n) :
    ∃ l : List I, l.length = 2 * ((K^2-1)*(n+1)) ∧
      ∀ x, l.length < 2 * votes label P l x := by
  let u := (K^2-1)*(n+1)
  obtain ⟨l, hl, ht⟩ := train hK weak (2*u)
  refine ⟨l, hl, ?_⟩
  intro x
  by_contra h
  have hs : (K^2-1)^u ≤ ∑ y : X, mass label P K l y :=
    (mass_large hK hl x (by omega)).trans
      (Finset.single_le_sum (fun y _ => Nat.zero_le (mass label P K l y)) (Finset.mem_univ x))
  have hp : 0 < (K^2-1)^u := Nat.pow_pos (by have := sq_ge_four hK; omega)
  have he : (K^2-1)^u * Fintype.card X < (K^2)^u := amplification_gap hn hK
  have hc := (Nat.mul_le_mul_left (K^(2*u)) hs).trans ht
  apply (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right he hp))
  rw [← pow_mul]
  exact hc.trans (by rw [pow_mul, pow_two]; apply le_of_eq; ring)

end TruthMines.Results.MissingSlot
