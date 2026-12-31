module

public import TruthMines.Results.VariableTrace.Estimator

/-!
# Uniform accuracy and sample size for variable positions
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y W z : ℝ} {x y : Bits} {f g : Test}

namespace Cost

variable (h : Horizon p n R S)
include h

lemma floors (k : ℕ) : S ≤ cost S k ∧ (k:ℝ)*S ≤ cost S k := by
  have hh : S ≤ S^131 := le_self_pow₀ h.one (by decide)
  have := h.pos
  have ha : 0 ≤ (k:ℝ)*S := by positivity
  have hb : 0 ≤ (k:ℝ)^2*S := by positivity
  unfold cost
  constructor <;> linarith

lemma upper (k : ℕ) : 15*cost S k ≤ 420*(S^131 + (k:ℝ)^2*S) := by
  have hh : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right hh h.pos.le,
    mul_nonneg (sq_nonneg (k:ℝ)) h.pos.le]

lemma accuracy (k : ℕ) (hε : 0 ≤ ε) :
    2*n*((2:ℝ)^k * (exp (cost S k)*(2*(ε*exp (-(5*cost S k)))))) ≤ ε := by
  set A := cost S k
  obtain ⟨h₁,h₂⟩ := floors h k
  have hn : (n:ℝ) ≤ exp A := by rw [← h.scale]; exact exp_le_exp.mpr h₁
  have hk : (2:ℝ)^k ≤ exp A := by
    refine le_trans ?_ (exp_le_exp.mpr h₂)
    rw [exp_nat_mul,h.scale]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [h.large,h.self]) k
  have he : 4 * exp (A+A+A+ -(5*A)) ≤ exp 0 :=
    times_exp (by unfold A; linarith [h.large])
  rw [exp_zero,exp_add,exp_add,exp_add] at he
  calc
    _ ≤ 2*exp A*(exp A * (exp A*(2*(ε*exp (-(5*A))))) ) := by gcongr
    _ = ε*(4*(exp A * exp A * exp A * exp (-(5*A)))) := by ring
    _ ≤ ε := mul_le_of_le_one_right hε he

lemma samples (k : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (420*(S^131 + (k:ℝ)^2*S))/ε^2 ∧
      (8:ℝ)^n * (2*exp (-((ε*exp (-(5*cost S k)))^2)*m/8)) ≤ exp (-(n:ℝ)) := by
  let A := cost S k
  let m := ⌈exp (14*A)/ε^2⌉₊
  have ha : S ≤ A := (floors h k).1
  have ha' := h.one.trans ha
  have hu : 1 ≤ exp (14*A)/ε^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ hε.le hε').trans (one_le_exp_iff.mpr (by linarith))
  have hm : exp (14*A)/ε^2 ≤ m := Nat.le_ceil _
  have hm' : 0 < (m:ℝ) := zero_lt_one.trans_le (hu.trans hm)
  refine ⟨m,by exact_mod_cast hm',?_,?_⟩
  · have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (14*A)/ε^2)
    refine hh.le.trans ?_
    have hb : 2*exp (14*A) ≤ exp (15*A) := times_exp (by linarith)
    exact (by rw [mul_div_assoc]; linarith : exp (14*A)/ε^2+1 ≤ 2*exp (14*A)/ε^2).trans
      (div_le_div_of_nonneg_right (hb.trans (exp_le_exp.mpr (upper h k))) (sq_nonneg _))
  have he : exp (4*A) ≤ (ε*exp (-(5*A)))^2*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    rw [mul_pow,← mul_div_assoc,show exp (-(5*A))^2 = exp (-(5*A) + -(5*A))
      by rw [exp_add,sq],mul_assoc,← exp_add,show -(5*A) + -(5*A) + 14*A = 4*A by ring]
    exact le_of_eq (by field_simp)
  have hn : (n:ℝ) ≤ exp A := by rw [← h.scale]; exact exp_le_exp.mpr ha
  have hb : 128*exp A ≤ exp (4*A) := times_exp (by linarith [h.large])
  have ht : (8:ℝ)^n ≤ exp (n*8) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 8]) _
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add]
  apply times_exp
  change 2 ≤ -(n:ℝ) - (n*8 + -((ε*exp (-(5*A)))^2)*m/8) + 1
  linarith only [hn,he,hb,h.one,h.self]

end Cost

end

end TruthMines.Results.VariableTrace
