module

public import TruthMines.Results.RoundAverage.Cardinality

/-!
# End-to-end risk bound with an explicit number of traces
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

def samples (p : Parameter) (m : ℕ) := ⌈exp (4*logCost p m)⌉₊

namespace Regime

variable (h : Regime p k s R n)
include h

lemma power_room :
    1280*(h.choice.B:ℝ)*(rate p)⁻¹^2 ≤ exp (2*logCost p (depth s)) := by
  let m := (depth s:ℝ)
  have he : 192 ≤ m := h.size
  have hh : (h.choice.B:ℝ) ≤ exp (m/10) := by unfold m; linarith [h.few]
  have hu : 1280 ≤ exp (10*m) := by linarith [add_one_le_exp (10*m)]
  have hp := rate_pos p
  refine (mul_le_mul (mul_le_mul hu hh (by positivity) (exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) h.reciprocal 2) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_ofNat]
  unfold m
  linarith [cost_lower p (depth s),h.size]

lemma concentration :
    -(radius p (tolerance p (depth s)))^2*↑(samples p (depth s))/8 ≤ -40*(h.choice.B:ℝ) := by
  let L := logCost p (depth s)
  have hp := rate_pos p
  have ht := h.power_room
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < rate p ^ 2)] at ht
  have he : (radius p (tolerance p (depth s)))^2 * exp (4*L) =
      exp (2*L)*rate p^2/4 := by
    simp only [radius,tolerance,div_pow,mul_pow,← exp_nat_mul,L]
    rw [div_mul_eq_mul_div,mul_assoc,← exp_add,Nat.cast_ofNat,
      show 2 * -logCost p (depth s) + 4*logCost p (depth s) = 2*logCost p (depth s) by ring]
    ring
  have hw : exp (4*L) ≤ (samples p (depth s):ℝ) := Nat.le_ceil _
  unfold L at *
  linarith only [mul_le_mul_of_nonneg_left hw
    (sq_nonneg (radius p (tolerance p (depth s)))),he,ht]

lemma test_error :
    testCost h.choice n (samples p (depth s)) (tolerance p (depth s)) ≤ exp (-12*(s:ℝ)) := by
  have he : (2:ℝ) ≤ exp s := by linarith [add_one_le_exp s,h.coarse.size]
  refine (mul_le_mul (h.total_tests _) (mul_le_mul he (exp_le_exp.mpr h.concentration)
    (exp_pos _).le (exp_pos _).le) (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [Nat.cast_le (α := ℝ) |>.mpr h.width,h.coarse.size]

lemma risk : ∃ decode : List Bits → Bits,
    averageError p n (samples p (depth s)) decode ≤ 1/n^10 := by
  refine ⟨_,(h.setup.finite_bound h.collision h.blocks _).trans ?_⟩
  have hp : 0 < (n:ℝ) := (exp_pos _).trans_le h.lower
  have he : exp (-12)^s = exp (-12*(s:ℝ)) := by rw [← exp_nat_mul,mul_comm]
  rw [he]
  refine (add_le_add (add_le_add h.marker_error le_rfl) h.test_error).trans ?_
  rw [one_div]
  refine le_trans ?_ (inv_anti₀ (pow_pos hp 10) (pow_le_pow_left₀ hp.le h.upper 10))
  rw [← exp_nat_mul,← exp_neg,show exp (-12*(s:ℝ))+exp (-12*s)+exp (-12*s) = 3*exp (-12*s) by ring]
  refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp s,h.coarse.size] :
    3 ≤ exp s) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,Nat.cast_ofNat]
  linarith [h.coarse.size]

end Regime

end

end TruthMines.Results.RoundAverage
