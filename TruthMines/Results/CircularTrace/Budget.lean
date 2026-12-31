module

public import TruthMines.Results.CircularTrace.Statement
public import TruthMines.Results.CircularTrace.Decoder

/-!
# Balancing prefix length against the number of continuations
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

lemma choices (h : Horizon p n R S) :
    ∃ k : ℕ, Plan p n R (2*k) S ∧ 0 < k ∧ n ≤ k^3 ∧ (↑(2*k:ℕ):ℝ)^2 ≤ 16*exp (S*(2/3)) := by
  let k := ⌈exp (S/3)⌉₊
  have he : exp (S/3) ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 2*exp (S/3) := by
    have hh : 1 ≤ exp (S/3) := one_le_exp_iff.mpr (by linarith [h.pos])
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  have hk : 0 < k := by exact_mod_cast (exp_pos _).trans_le he
  refine ⟨k,⟨h,by omega⟩,hk,?_,?_⟩
  · have hh := pow_le_pow_left₀ (exp_pos _).le he 3
    rw [← exp_nat_mul,Nat.cast_ofNat,show 3*(S/3) = S by ring,h.scale] at hh
    exact_mod_cast hh
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) 2).trans_eq ?_
  rw [show 2*(2*exp (S/3)) = 4*exp (S/3) by ring,mul_pow,← exp_nat_mul,
    Nat.cast_ofNat,show 2*(S/3) = S*(2/3) by ring]
  norm_num

def count (L : ℝ) : ℕ := ⌈exp (4*L)⌉₊

lemma count_bound (hL : 1 ≤ L) : (count L:ℝ) ≤ exp (5*L) := by
  have he := (Nat.ceil_lt_add_one (exp_pos (4*L)).le).le
  have hh : 1 ≤ exp (4*L) := one_le_exp_iff.mpr (by linarith)
  exact he.trans ((show exp (4*L)+1 ≤ 2*exp (4*L) by linarith).trans (times_exp (by linarith)))

lemma finite_risk (hn : 10 ≤ (n:ℝ)) (hL : 100 ≤ L) (hs : (n:ℝ) ≤ exp L) :
    ((2:ℝ)^n*2^n)*(2*exp (-(exp (-L)^2)*count L/8)) ≤ exp (-(n:ℝ)) := by
  have hb : 80*(n:ℝ) ≤ exp (-L)^2*count L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _))
    rw [sq,← exp_add,← exp_add]
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 80)).trans (times_exp (by linarith))
  have ht := power_exp 2 (by norm_num) n
  rw [mul_comm (2^n*2^n) _,mul_assoc]
  refine le_trans (b := 2*(exp (-(exp (-L)^2)*count L/8)*(exp (n*2)*exp (n*2))))
    (by gcongr) ?_
  rw [← exp_add,← exp_add]
  exact times_exp (by linarith)

lemma risk_bound (h : Horizon p n R S) (hL : S ≤ L) :
    ((2:ℝ)^n*2^n)*(2*exp (-(exp (-L)^2)*count L/8)) ≤ exp (-(n:ℝ)) :=
  finite_risk (by linarith [h.large,h.self]) (by linarith [h.large])
    (h.scale.ge.trans (exp_le_exp.mpr hL))

lemma plan_cost (h : Plan p n R M (log n)) (hm : (M:ℝ)^2 ≤ 16*exp (log n*(2/3))) :
    5*budgetLog p M (log n) ≤ exponent p n := by
  have hp := rate_pos p
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.spos
  have hl := h.pos
  rw [exponent,Real.rpow_def_of_pos hn,budgetLog,expense]
  field_simp
  rw [← mul_div_assoc] at hm
  linarith only [hm]

end

end TruthMines.Results.CircularTrace
