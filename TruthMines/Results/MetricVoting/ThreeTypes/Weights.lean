module

public import TruthMines.Results.MetricVoting.ThreeTypes.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bookkeeping for a nonnegative separating combination of tests -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset Prefix
open scoped Classical

variable {C : Type} [Fintype C] {B : Ballots C}

structure Weights (B : Ballots C) where
  w : B.Row → ℝ
  nn : ∀ i, 0 ≤ w i
  off : ∀ i, ¬B.active i → w i = 0

namespace Weights

variable (W : Weights B)

def x (i : I) := W.w (.inl i)
def h (d : I) := W.w (.inr (.inl d))
def r (j : B.Tail) := W.w (.inr (.inr (.inl j)))
def z (d : I) (j : B.Tail) := W.w (.inr (.inr (.inr (d,j))))
def u (j : B.Tail) := W.r j + ∑ d, W.z d j
def b (d : I) := mass (W.z d)

omit [Fintype C] in
theorem xn (i : I) : 0 ≤ W.x i := W.nn _
omit [Fintype C] in
theorem hn (d : I) : 0 ≤ W.h d := W.nn _
omit [Fintype C] in
theorem rn (j : B.Tail) : 0 ≤ W.r j := W.nn _
omit [Fintype C] in
theorem zn (d : I) (j : B.Tail) : 0 ≤ W.z d j := W.nn _

omit [Fintype C] in
theorem un (j : B.Tail) : 0 ≤ W.u j :=
  add_nonneg (W.rn j) (sum_nonneg fun d _ => W.zn d j)

omit [Fintype C] in
theorem subweight (d : I) (j : B.Tail) : W.z d j ≤ W.u j :=
  (single_le_sum (f:=fun d => W.z d j) (fun i _ => W.zn i j) (mem_univ d)).trans
    (le_add_of_nonneg_left (W.rn j))

theorem bn (d : I) : 0 ≤ W.b d := mass_nn (W.zn d)

theorem combined : (∑ i, W.b i) ≤ ThreeTypes.total (group B.σ W.u) := by
  rw [total_group]
  unfold b mass u
  rw [sum_comm]
  exact sum_le_sum fun i _ => le_add_of_nonneg_left (W.rn i)

theorem support (d : I) : W.b d ≤ weight (group B.σ W.u) (fun s => ¬outPair s d) := by
  rw [weight_group]
  refine sum_le_sum fun j _ => ?_
  by_cases h : outPair (B.σ j) d
  · have hz : W.z d j = 0 := W.off _ (not_not.mpr h)
    simp [mark,h,hz]
  simpa [mark,h] using W.subweight d j

def raw (a : Vec) (j : C) : ℝ :=
  (∑ i, W.x i * B.single a (B.X i) j) + (∑ d, W.h d * B.pair a d j) +
    (∑ i : B.Tail, W.u i * B.single a i j) +
    ∑ d, ∑ i : B.Tail, W.z d i * B.second a d i j

private theorem first_terms (S : B.Tail → ℝ) :
    (∑ i, W.u i * S i) =
    (∑ i, W.r i * S i) + ∑ d, ∑ i, W.z d i * S i := by
  simp only [u,add_mul,sum_mul,sum_add_distrib]
  rw [sum_comm (s:=(univ : Finset I))]

private theorem expanded (a : Vec) (L : ℝ) (j : C) :
    ∑ i, W.w i * B.test a L i j = W.raw a j - target L a W.x W.h W.b (mass W.u) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ i, W.x i * (B.single a (B.X i) j - L*(1-a i))) +
    ((∑ d, W.h d * (B.pair a d j - L*a d)) +
    ((∑ i, W.r i * (B.single a i j - L)) +
      ∑ d, ∑ i, W.z d i * (B.single a i j + B.second a d i j - L*(1+a d)))) = _
  have ht : mass W.u = (∑ i, W.r i) + ∑ d, W.b d := by
    unfold mass u b
    rw [sum_add_distrib,sum_comm (s:=(univ : Finset B.Tail)) (t:=(univ : Finset I))]
    rfl
  unfold raw target
  rw [ht,W.first_terms (fun i => B.single a i j)]
  have he (d : I) :
      ∑ i, W.z d i * (B.single a i j + B.second a d i j - L*(1+a d)) =
      (∑ i, W.z d i * B.single a i j) + (∑ i, W.z d i * B.second a d i j) -
        W.b d * (L*(1+a d)) := by
    simp only [b,mass,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,← sum_mul]
  simp only [he,mul_sub (W.x _) (B.single _ _ _),mul_sub (W.h _),mul_sub (W.r _),
    sum_sub_distrib,sum_add_distrib,← sum_mul]
  rw [show (∑ d, W.b d * (L*(1+a d))) =
      (∑ d, W.b d)*L + L*(∑ d, a d * W.b d) by
        rw [sum_mul,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring,
      show (∑ i, W.x i * (L*(1-a i))) = L*(∑ i, (1-a i)*W.x i) by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring,
      show (∑ d, W.h d * (L*a d)) = L*(∑ d, a d*W.h d) by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring]
  simp only [mul_add (a _),sum_add_distrib]
  ring

theorem raw_gt {a : Vec} {L : ℝ} (j : C) (col : 0 < ∑ i, W.w i * B.test a L i j) :
    target L a W.x W.h W.b (mass W.u) < W.raw a j := by
  rwa [W.expanded,sub_pos] at col

end Weights

end TruthMines.MetricVoting.ThreeTypes

end
