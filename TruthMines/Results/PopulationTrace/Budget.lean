module

public import TruthMines.Results.PopulationTrace.Stability

/-!
# Dimension and conditioning of the measurement table
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

namespace Budget

variable (h : Plan p n R M S)
include h

lemma scale_le : S ≤ expense M S := by
  have hh : S ≤ S^131 := le_self_pow₀ h.one (by decide)
  exact (hh.trans (le_mul_of_one_le_left (by linarith [h.pos]) h.one_count)).trans
    (le_mul_of_one_le_left (zero_le_one.trans h.one_scale) h.one_count)

lemma degree : (↑(R*M) : ℝ) ≤ 64001*M*S^3 := by
  rw [Nat.cast_mul]
  have h₃ : 1 ≤ S^3 := one_le_pow₀ h.one
  have ht : (R:ℝ) ≤ 64001*S^3 := by linarith [h.cap]
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg M)).trans_eq (by ring)

lemma length_le : (n:ℝ)+1 ≤ exp (2*expense M S) := by
  refine le_trans ?_ (times_exp (a := S) (L := 2) (by linarith [scale_le h,h.large]))
  rw [h.scale]
  linarith [h.one,h.self]

lemma table : ((queries n (R*M)).card:ℝ)+1 ≤ exp (5*expense M S) := by
  have hS := h.pos
  have hn : (↑(n*2+1:ℕ):ℝ) ≤ exp (2*S) := by
    refine le_trans ?_ (times_exp (a := S) (L := 3) (by linarith [h.large]))
    rw [h.scale]
    push_cast
    linarith [h.one,h.self]
  have hr : (R:ℝ)*S ≤ S^131 := by
    refine le_trans ?_ (h.power (show 5 ≤ 131 by decide))
    rw [show (5:ℕ) = 4+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith [h.cost_rank]) hS.le
  have hk : exp (2*S)^(R*M) ≤ exp (2*expense M S) := by
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_mul]
    have hu : M*S^131 ≤ expense M S :=
      le_mul_of_one_le_left (zero_le_one.trans h.one_scale) h.one_count
    linarith only [hu,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg M)]
  have he : ((queries n (R*M)).card : ℝ) ≤ exp (4*expense M S) := by
    refine (Nat.cast_le.mpr (queries_card n (R*M))).trans ?_
    rw [Nat.cast_mul,Nat.cast_add (R := ℝ) n 1,Nat.cast_one,Nat.cast_pow,
      show 4*expense M S = 2*expense M S + 2*expense M S by ring,exp_add]
    exact mul_le_mul (length_le h) ((pow_le_pow_left₀ (by positivity) hn _).trans hk)
      (by positivity) (exp_pos _).le
  have hu : 1 ≤ exp (4*expense M S) := one_le_exp_iff.mpr (by linarith [scale_le h])
  refine le_trans ?_ (times_exp (a := 4*expense M S) (L := 2)
    (by linarith [scale_le h,h.large]))
  linarith

lemma accuracy (hε : 0 ≤ ε) :
    ((queries n (R*M)).card+1:ℝ) * ((n+1:ℝ)*(exp (7*expense M S)*
        (2*(ε*exp (-(20*expense M S)))))) ≤ ε := by
  set A := expense M S
  refine le_trans (b := exp (5*A) * (exp (2*A)*(exp (7*A)*(2*(ε*exp (-(20*A))))))) ?_ ?_
  · have := table h
    have := length_le h
    gcongr
  have he : 2*exp (5*A+2*A+7*A+ -(20*A)) ≤ exp 0 :=
    times_exp (by have := scale_le h; unfold A; linarith [h.large])
  rw [exp_zero,exp_add,exp_add,exp_add] at he
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left he hε).trans_eq (mul_one ε))

end Budget

end

end TruthMines.Results.PopulationTrace
