module

public import TruthMines.Results.CliqueFreeLists.Exposure

/-!
# Setting colors aside for the greedy completion
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

variable {K : Type*} {H : V → Finset K} {R D : Finset K} {i : K} {t : ℝ}

open Real

/-- A second exponential term ensures enough reserve colors in every list. -/
def reserve (H : V → Finset K) (t : ℝ) (R D : Finset K) (y : V) :=
  exp t * (3/4:ℝ)^#(H y ∩ R) * (1/2:ℝ)^#(H y ∩ D)

theorem reserve_avg (H : V → Finset K) (t : ℝ) (y : V) (fresh : i ∉ R) (new : i ∉ D) :
    (reserve H t R (insert i D) y + reserve H t R D y)/2 =
      reserve H t (insert i R) D y := by
  by_cases e : i ∈ H y
  · have eq (X : Finset K) : H y ∩ insert i X = insert i (H y ∩ X) := by
      ext; simp; grind
    unfold reserve
    rw [eq,eq,card_insert_of_notMem (by simp [new]),
      card_insert_of_notMem (by simp [fresh]),pow_succ,pow_succ]
    ring
  have eq (X : Finset K) : H y ∩ insert i X = H y ∩ X := by ext; simp; grind
  unfold reserve
  rw [eq,eq]
  ring

/-- S is the fixed vertex set, U the uncolored vertices, R the unused
colors still to be processed and D the reserve palette. -/
def penalty (G : SimpleGraph V) (f : V → ℕ) (H : V → Finset K) (d : ℕ)
    (b s t : ℝ) (S : Finset V) (R D : Finset K) (U : Finset V) :=
  ∑ y ∈ S, (exposure G f H d b s t R U y + reserve H t R D y)

theorem penalty_avg (law : Spread S d m b L) (h : Rates d m b s)
    (bound : Bound G f S d) (sub : U ⊆ S) (fresh : i ∉ R) (new : i ∉ D)
    (H : V → Finset K) (t : ℝ) :
    (penalty G f H d b s t S R (insert i D) U +
      L.E (fun I => penalty G f H d b s t S R D (left H U i I))) / 2 ≤
        penalty G f H d b s t S (insert i R) D U := by
  unfold penalty
  rw [L.sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun y hy => ?_
  rw [L.add,L.const]
  linarith only [exposure_avg law h bound sub fresh hy H t, reserve_avg H t y fresh new]

theorem choice (law : Spread S d m b L) (h : Rates d m b s)
    (bound : Bound G f S d) (sub : U ⊆ S) (fresh : i ∉ R) (new : i ∉ D)
    (ok : penalty G f H d b s t S (insert i R) D U < 1) :
    penalty G f H d b s t S R (insert i D) U < 1 ∨
      ∃ I, Independent G S I ∧ penalty G f H d b s t S R D (left H U i I) < 1 := by
  by_contra! no
  have le : 1 ≤ L.E (fun I => penalty G f H d b s t S R D (left H U i I)) :=
    (L.const 1).ge.trans (L.mono no.2)
  linarith only [ok,no.1,le,penalty_avg law h bound sub fresh new H t]

theorem finish_bound (h : Rates d m b s)
    (ok : penalty G f H d b s t S ∅ D U < 1) (hy : y ∈ S) :
    #(back G f U y) < #(H y ∩ D) := by
  have one : exposure G f H d b s t ∅ U y + reserve H t ∅ D y < 1 := by
    refine lt_of_le_of_lt (single_le_sum (f := fun z =>
      exposure G f H d b s t ∅ U z + reserve H t ∅ D z) ?_ hy) ok
    intro z _
    unfold exposure reserve
    positivity
  simp only [exposure,reserve,factor,inter_empty,card_empty,pow_zero,sum_const,
    nsmul_eq_mul,mul_one] at one
  have a : exp (s * ((#(back G f U y):ℝ)-t)) < 1 := by
    linarith [show 0 ≤ exp t * (1/2:ℝ)^#(H y ∩ D) by positivity]
  have low : (#(back G f U y):ℝ) < t :=
    sub_neg.mp (neg_of_mul_neg_right (exp_lt_one_iff.mp a) h.small.le)
  have e : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have upper : t < (#(H y ∩ D):ℝ) := by
    have le : exp (t+(#(H y ∩ D):ℝ)*(-1)) < 1 := by
      rw [exp_add,exp_nat_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (exp_pos _).le e _) (exp_pos _).le) (by linarith [exp_pos (s * ((#(back G f U y):ℝ)-t))])
    linarith [exp_lt_one_iff.mp le]
  exact_mod_cast low.trans upper

end TruthMines.Results.CliqueFreeLists
