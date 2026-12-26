module

public import TruthMines.Results.IntegerAdder.Marks
public import TruthMines.Results.IntegerAdder.Bias

/-!
# The comparison on each fixed pattern of marks

An unmarked symbol uses a bias chosen for the whole rectangle.
A marked symbol has known sum, so it only pays for the orientation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

variable {m : ℕ}

def score (d : ℝ) (l : Mark) (c : Output m) : ℝ :=
  match l with
  | none => localScore d c
  | some _ => -r

def budget (m : ℕ) (l : Mark) : ℝ :=
  match l with
  | none => volume m
  | some _ => bump * (√2 / 2)

def weight (d : ℝ) (l : Mark) (c : Output m) : ℝ :=
  match l with
  | none => exp (localScore d c)
  | some _ => bump * (√2 / 2) * center c

theorem weight_nonneg (d : ℝ) (l : Mark) (c : Output m) : 0 ≤ weight d l c := by
  cases l
  · exact (exp_pos _).le
  · exact mul_nonneg (mul_nonneg bump_pos.le (by positivity)) (center_nonneg _)

theorem weight_sum (d : ℝ) (l : Mark) : ∑ c : Output m, weight d l c ≤ budget m l := by
  cases l
  · exact sum_local _
  · simp [weight,center,point,budget]

theorem factor_bound (d : ℝ) (l : Mark) (x y : Letter m) :
    factor x y l * exp (score d l (addLetter x y)) ≤ weight d l (addLetter x y) := by
  cases l with
  | none => simp [factor,score,weight]
  | some b =>
    rcases oriented_cases b x y with h|⟨h,he⟩
    · simp only [factor,h,mul_zero,zero_mul]
      exact weight_nonneg ..
    · simp [factor,score,weight,h,he,exp_neg_r,center,point]

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  (X : A → I → Letter m) (Y : B → I → Letter m)

omit [Fintype A] [Fintype B] in
private theorem known (w : I → Mark) (i : I) (b : Bool) (hw : w i = some b)
    (z : A × B) (hz : raw X Y w z ≠ 0) : output X Y z i = mid m := by
  rcases oriented_cases b (X z.1 i) (Y z.2 i) with h|h
  · exact (hz (prod_eq_zero (mem_univ i) (by simp [hw,factor,h]))).elim
  · exact h.2

private theorem slot (w : I → Mark) (i : I) :
    ∃ d : ℝ, ∑ z, raw X Y w z * (k * (edge (output X Y z i) - center (output X Y z i)) +
        (k-r) * marked (w i)) ≤
      ∑ z, raw X Y w z * score d (w i) (output X Y z i) := by
  cases hw : w i with
  | none =>
    simp only [marked,mul_zero,add_zero,score]
    exact choose_bias (fun a ↦ X a i) (fun b ↦ Y b i) _ (raw_nonneg X Y w) (raw_independent X Y w)
  | some b =>
    refine ⟨0, sum_le_sum ?_⟩
    intro z _
    by_cases hz : raw X Y w z = 0
    · simp [hz]
    have hl := (lo_ne m).symm
    have hh := (hi_ne m).symm
    rw [known X Y w i b hw z hz]
    simp [score,edge,point,center,marked,hl,hh]
    linarith

def charge (w : I → Mark) (z : A × B) :=
  k * (edges X Y z - centers X Y z) + (k-r) * count w

theorem rectangle (h : Decodes X Y) (w : I → Mark) :
    ∃ f : A × B → ℝ, (∑ z, raw X Y w z * charge X Y w z ≤ ∑ z, raw X Y w z * f z) ∧
      ∑ z, raw X Y w z * exp (f z) ≤ ∏ i, budget m (w i) := by
  choose d hd using slot X Y w
  refine ⟨fun z ↦ ∑ i, score (d i) (w i) (output X Y z i),?_,?_⟩
  · have hh := sum_le_sum (s := univ) (fun i _ ↦ hd i)
    rw [sum_comm,sum_comm (f := fun i z ↦ raw X Y w z * score (d i) (w i) (output X Y z i))] at hh
    simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at hh
    exact hh
  · refine le_trans ?_ (pack _ h.inj (fun i ↦ weight (d i) (w i))
      (fun _ _ ↦ weight_nonneg ..) (fun i ↦ budget m (w i)) (fun _ ↦ weight_sum ..))
    apply sum_le_sum
    intro z _
    rw [raw,exp_sum,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ mul_nonneg (factor_nonneg ..) (exp_pos _).le)
      (fun _ _ ↦ factor_bound ..)

end TruthMines.Results.IntegerAdder
