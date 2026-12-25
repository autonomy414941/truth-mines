module

public import TruthMines.Results.PairedTrees.Queries
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential amplification of bounded exposures, without independence between trials. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.PairedTrees

variable {Ω Q I : Type} [Fintype Ω] {eval : Ω → Q → I} {p : ℝ}

variable [Fintype I]

def countIn (eval : Ω → Q → I) (B : Finset Ω) (h : History Q I) : ℝ :=
  ((pool eval h ∩ B).card : ℝ)

theorem split_count (eval : Ω → Q → I) (B : Finset Ω) (h : History Q I) (q : Q) :
    ∑ i, countIn eval B ((q, i) :: h) = countIn eval B h := by
  have he (i : I) : pool eval ((q, i) :: h) ∩ B =
      (pool eval h ∩ B).filter fun ω => eval ω q = i := by
    ext
    simp [pool_cons, and_left_comm, and_comm]
  simp only [countIn, he, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun ω => eval ω q)]
  simp

omit [Fintype I] in
theorem ok_count (eval : Ω → Q → I) (h : History Q I) (q : Q) (ok : Finset I) :
    ∑ i ∈ ok, ((pool eval ((q, i) :: h)).card : ℝ) =
      (((pool eval h).filter (fun ω => eval ω q ∈ ok)).card : ℝ) := by
  simp only [pool_cons, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun ω => eval ω q)]

theorem Trial.bound {g : History Q I → Prop} {n : ℕ} {h : History Q I}
    {B : Finset Ω} {c : ℝ} (ht : Trial eval p g h n)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hc : 0 ≤ c)
    (stop : ∀ l, g l → countIn eval B l = 0)
    (prior : ∀ l, l.length ≤ h.length + n → countIn eval B l ≤ c * (pool eval l).card) :
    countIn eval B h ≤ (1 - p ^ n) * c * (pool eval h).card := by
  induction ht with
  | @done h n hh =>
    rw [stop _ hh]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hp h1)) hc) (Nat.cast_nonneg _)
  | @ask h n q ok mass _ ih =>
    let W := fun i => ((pool eval ((q, i) :: h)).card : ℝ)
    let E := fun i => countIn eval B ((q, i) :: h)
    have hW : ∑ i, W i = (pool eval h).card := by
      simpa only [countIn, Finset.inter_univ] using split_count eval univ h q
    have hE : ∑ i, E i = countIn eval B h := split_count eval B h q
    have hb (i : I) : E i ≤ c * W i := prior _ (by simp)
    have he (i : I) (hi : i ∈ ok) : p ^ n * c * W i ≤ c * W i - E i := by
      have hh := ih i hi (fun l hl => prior l (by simp only [List.length_cons] at hl; omega))
      change E i ≤ (1 - p ^ n) * c * W i at hh
      linarith
    have hd : p ^ n * c * (p * (pool eval h).card) ≤ c * (pool eval h).card - countIn eval B h := by
      rw [← ok_count] at mass
      calc
        _ ≤ p ^ n * c * ∑ i ∈ ok, W i := mul_le_mul_of_nonneg_left mass (by positivity)
        _ ≤ ∑ i ∈ ok, (c * W i - E i) := by rw [Finset.mul_sum]; exact sum_le_sum he
        _ ≤ ∑ i, (c * W i - E i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sub_nonneg.mpr (hb i)
        _ = _ := by rw [sum_sub_distrib, ← Finset.mul_sum, hW, hE]
    rw [pow_succ]
    linarith

/-- From every short history the same property can be forced by an
adaptive sequence of queries. Each trial increases the joint exclusion
probability, even conditionally on all previous answers. -/
theorem repeat_bound {L n : ℕ} (B : Finset Ω) (g : History Q I → Prop)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (stop : ∀ l, g l → countIn eval B l = 0)
    (safe : ∀ h : History Q I, h.length + n ≤ L → Trial eval p g h n)
    (m : ℕ) (h : History Q I) (hl : h.length + m * n ≤ L) :
    countIn eval B h ≤ (1 - p ^ n) ^ m * (pool eval h).card := by
  induction m generalizing h with
  | zero =>
    rw [pow_zero, one_mul]
    exact Nat.cast_le.mpr (card_le_card inter_subset_left)
  | succ m ih =>
    rw [Nat.succ_mul] at hl
    rw [pow_succ', mul_assoc]
    have hc : 0 ≤ (1 - p ^ n) ^ m := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp h1)) m
    rw [← mul_assoc]
    exact (safe h (by omega)).bound hp h1 hc stop fun l hlen => ih l (by omega)

theorem failure_bound {L n m : ℕ} (B : Finset Ω) (g : History Q I → Prop)
    (hp : 0 ≤ p) (h1 : p ≤ 1) (stop : ∀ l, g l → ∀ ω ∈ pool eval l, ω ∉ B)
    (safe : ∀ h : History Q I, h.length + n ≤ L → Trial eval p g h n)
    (hl : m * n ≤ L) : (B.card : ℝ) ≤ (1 - p ^ n) ^ m * Fintype.card Ω := by
  have hs : ∀ l, g l → countIn eval B l = 0 := by
    intro l hg
    have he : pool eval l ∩ B = ∅ := by
      exact disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr (stop l hg))
    simp [countIn, he]
  simpa [countIn, pool] using repeat_bound B g hp h1 hs safe m [] (by simpa using hl)

end TruthMines.Results.PairedTrees
