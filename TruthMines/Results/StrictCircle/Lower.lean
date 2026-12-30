module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bound on the ordinary close-pair count of a single set.
Mix over products of binary edges. On each edge take the two
endpoints with probability 2/3 and a repeated endpoint otherwise. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

variable {n : ℕ}

private def mid (x y : ℝ) := (x+y)/2

private def binary (h : Site → Site → ℝ) (a : Site) :=
  (h a a + 2*h a (a+1) + 2*h (a+1) a + h (a+1) (a+1))/6

private theorem mid_av (h : Site → ℝ) : Finset.expect univ (fun a => mid (h a) (h (a+1))) = Finset.expect univ h := by
  norm_num [Fintype.expect_eq_sum_div_card,mid,Fin.sum_univ_succ,Fin.reduceFinMk]
  ring

private theorem binary_av (h : Site → Site → ℝ) : Finset.expect univ (binary h) = walk h := by
  rw [walk_sum]
  norm_num [Fintype.expect_eq_sum_div_card,binary,Fin.sum_univ_succ,Close,near_iff_add,Fin.reduceFinMk]
  ring

private theorem reverse_bits (x y u v : ℝ) :
    mid x y ^ 2 * mid u v ^ 2 ≤
      (x^2*u^2 + 2*(x^2*v^2) + 2*(y^2*u^2) + y^2*v^2)/6 := by
  have p := sq_nonneg ((x-y)*(u+v) - (x+y)*(u-v))
  have q := sq_nonneg ((x-y)*(u+v))
  have r := sq_nonneg ((x+y)*(u-v))
  have w := sq_nonneg ((x-y)*(u-v))
  unfold mid
  linarith only [p,q,r,w]

private def inside : {n : ℕ} → Vec n → Finset (Vec n) → ℝ
  | 0, _, s => mass s
  | _+1, r, s => mid (inside (fun j => r ((0 : Fin (_+1)).succAbove j)) (slice s 0 (r 0)))
      (inside (fun j => r ((0 : Fin (_+1)).succAbove j)) (slice s 0 (r 0+1)))

private theorem inside_ins (r : Vec n) (s : Finset (Vec (n+1))) (a : Site) :
    inside (ins 0 a r) s =
      mid (inside r (slice s 0 a)) (inside r (slice s 0 (a+1))) := by
  simp only [inside,ins_at,ins_off]

private theorem mean_inside (s : Finset (Vec n)) : Finset.expect univ (fun r => inside r s) = mass s := by
  induction n with
  | zero =>
    simp [inside]
  | succ n ih =>
    rw [av_ins' 0]
    simp_rw [inside_ins]
    unfold mid
    simp_rw [← Finset.expect_div,Finset.expect_add_distrib,ih]
    rw [← Finset.expect_add_distrib,Finset.expect_div]
    exact (mid_av (mass ∘ slice s 0)).trans (mass_slice s 0)

private theorem compare_inside (s t : Finset (Vec n)) :
    Finset.expect univ (fun r => inside r s ^ 2 * inside r t ^ 2) ≤ joint s t := by
  induction n with
  | zero =>
    rw [av_zero_word,joint,law_zero,inside,inside,mass_av,mass_av,av_zero_word,av_zero_word]
    unfold bit
    split_ifs <;> norm_num
  | succ n ih =>
    rw [av_ins' 0, joint_ins _ _ 0,← binary_av]
    apply Finset.expect_le_expect
    intro a _
    simp_rw [inside_ins]
    refine (Finset.expect_le_expect (s := univ) (fun (r : Vec n) _ => reverse_bits (inside r (slice s 0 a))
      (inside r (slice s 0 (a+1))) (inside r (slice t 0 a)) (inside r (slice t 0 (a+1))))).trans ?_
    unfold binary
    simp only [← Finset.expect_div,Finset.expect_add_distrib,← Finset.mul_expect]
    gcongr <;> apply ih

theorem joint_lower (s : Finset (Vec n)) : mass s ^ 4 ≤ joint s s := by
  have p := av_sq (fun r => inside r s)
  rw [mean_inside] at p
  have q := av_sq (fun r => inside r s ^ 2)
  have w := (pow_le_pow_left₀ (sq_nonneg _) p 2).trans q
  rw [← pow_mul] at w
  refine w.trans ((le_of_eq ?_).trans (compare_inside s s))
  exact Finset.expect_congr rfl fun _ _ => sq _

end TruthMines.Results.StrictCircle
