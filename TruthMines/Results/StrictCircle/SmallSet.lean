module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Law
public import TruthMines.Results.StrictCircle.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small-set bound with no dimensional losses. Revealing one
random endpoint of a close pair contracts entropy by a fixed factor.
Test the two marginal laws against the sizes of the slices. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

variable {n : ℕ}

private theorem log_first {h : Site → Site → ℝ} {a : Site → ℝ}
    (hh : ∀ i j, 0 ≤ h i j) (ha : ∀ i, 0 ≤ a i) (hp : ∀ i j, h i j ≤ a i)
    (pa : 0 < Finset.expect univ a) :
    walk (fun i j => h i j * log (a i)) ≤ ent (outMean h) + walk h * log (Finset.expect univ a) := by
  have t := test (f := outMean h) (fun _ => Finset.expect_nonneg (s := univ) fun _ _ => hh _ _) ha
    (fun i hi => hi.trans_le (Finset.expect_le Finset.univ_nonempty fun _ _ => hp _ _)) pa
  unfold walk outMean at *
  simp_rw [← Finset.expect_mul]
  exact t

private theorem one_letter {h : Site → Site → ℝ} {a b : Site → ℝ}
    (hh : ∀ i j, 0 ≤ h i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i j, h i j ≤ a i) (hq : ∀ i j, h i j ≤ b j)
    (pa : 0 < Finset.expect univ a) (pb : 0 < Finset.expect univ b) (p : 0 < walk h)
    (ih : ∀ i j, 199999 * (h i j * log (h i j)) ≤
      100000 * (h i j * log (a i) + h i j * log (b j))) :
    199999 * (walk h * log (walk h)) ≤
      100000 * (walk h * log (Finset.expect univ a) + walk h * log (Finset.expect univ b)) := by
  have x := log_first hh ha hp pa
  have y := log_first (h := fun i j => h j i) (fun _ _ => hh _ _) hb (fun _ _ => hq _ _) pb
  rw [← walk_swap h, ← walk_swap (fun i j => h i j * log (b j))] at y
  have z := walk_le (fun i j _ => ih i j)
  rw [mul_walk,mul_walk,walk_add] at z
  have q := gap_control hh p
  have e := gap_identity h
  unfold information at q e
  linarith only [x,y,z,q,e,gap_nonneg hh]

theorem joint_log (s t : Finset (Vec n)) : 199999 * (joint s t * log (joint s t)) ≤
    100000 * (joint s t * log (mass s) + joint s t * log (mass t)) := by
  induction n with
  | zero =>
    rw [joint,law_zero,mass_av,mass_av,av_zero_word,av_zero_word]
    unfold bit
    split_ifs <;> simp
  | succ n ih =>
    rcases (joint_nonneg s t).eq_or_lt with he|p
    · simp [← he]
    have pa := p.trans_le (joint_left s t)
    have pb := p.trans_le (joint_right s t)
    rw [joint_ins s t 0] at p ⊢
    rw [← mass_slice s 0] at pa ⊢
    rw [← mass_slice t 0] at pb ⊢
    exact one_letter (fun _ _ => joint_nonneg _ _) (fun _ => mass_nonneg _)
      (fun _ => mass_nonneg _) (fun _ _ => joint_left _ _) (fun _ _ => joint_right _ _)
      pa pb p (fun _ _ => ih _ _)

theorem pool_log {s t : Finset (Vec n)} (p : 0 < joint s t) :
    199999 * log (joint s t) ≤ 200000 * log (pool s t) := by
  have a := p.trans_le (joint_left s t)
  have b := p.trans_le (joint_right s t)
  have u := p.trans_le (joint_pool s t)
  have e : mass s * mass t ≤ pool s t ^ 2 := by
    unfold pool
    nlinarith [sq_nonneg (mass s - mass t)]
  have l := log_le_log (mul_pos a b) e
  rw [log_mul a.ne' b.ne',log_pow] at l
  push_cast at l
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [joint_log s t,mul_le_mul_of_nonneg_left l p.le]

end TruthMines.Results.StrictCircle
