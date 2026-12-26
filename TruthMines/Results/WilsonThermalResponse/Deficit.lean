module

public import TruthMines.Results.WilsonThermalResponse.Ratios

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonThermalResponse

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (P : ThermalTransfer H)

def normalizedCost (v : P.Index) (t : ℕ) : ℝ :=
  ∑' i, weights P t i * (1 - (P.value i / P.value v) ^ 2)

variable {P} {v : P.Index} {m t : ℕ}

theorem weightExpansion (ht : 0 < t) : HasSum (weights P t) 1 := by
  have h := (P.powers t ht).div_const (P.Z t)
  rw [div_self (P.pos t ht).ne'] at h
  exact h

theorem value_weight (hv : 0 < P.value v) (_ht : 0 < t) (i : P.Index) :
    weights P t i = (P.value i / P.value v) ^ t / excitedTrace P v t := by
  unfold weights excitedTrace
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos hv t).ne']

theorem weights_nonneg (ht : 0 < t) (i : P.Index) : 0 ≤ weights P t i :=
  div_nonneg (pow_nonneg (P.nonneg i) _) (P.pos t ht).le

theorem weight_ratio_sum (hv : 0 < P.value v) (ht : 0 < t) (r : ℕ) :
    HasSum (fun i => weights P t i * (P.value i / P.value v)^r)
      (excitedTrace P v (t + r) / excitedTrace P v t) := by
  refine ((ratioExpansion hv (Nat.add_pos_left ht r)).div_const (excitedTrace P v t)).congr_fun
    (fun i => ?_)
  rw [value_weight hv ht, pow_add]
  ring

theorem cost_as_drop (hv : 0 < P.value v) (ht : 0 < t) :
    normalizedCost P v t = 1 - excitedTrace P v (t+2) / excitedTrace P v t := by
  have h := (weightExpansion (P := P) ht).sub (weight_ratio_sum hv ht 2)
  unfold normalizedCost
  simp_rw [mul_sub, mul_one]
  exact h.tsum_eq

theorem normalizedCost_nonneg (hv : 0 < P.value v) (hmax : ∀ i, P.value i ≤ P.value v)
    (ht : 0 < t) : 0 ≤ normalizedCost P v t := by
  rw [cost_as_drop hv ht]
  exact sub_nonneg.mpr ((div_le_one (trace_pos hv ht)).mpr (trace_mono hv hmax ht (by omega)))

theorem cost_le_twice (hv : 0 < P.value v) (ht : 0 < t) (hm : 0 < m) :
    normalizedCost P v t ≤ 2 * (contrast P m t - contrast P m (t + 1)) := by
  rw [cost_as_drop hv ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (contrast_step hv ht hm) (by norm_num : (0:ℝ) ≤ 2))
  refine hasSum_le ?_
    ((weightExpansion (P := P) ht).sub (weight_ratio_sum hv ht 2))
    (((weightExpansion (P := P) ht).sub (weight_ratio_sum hv ht 1)).mul_left 2)
  intro i
  rw [pow_one]
  nlinarith only [mul_nonneg (weights_nonneg ht i) (sq_nonneg (1 - P.value i / P.value v))]

theorem cost_anti (hv : 0 < P.value v) (hmax : ∀ i, P.value i ≤ P.value v)
    (ht : 0 < t) (hm : 0 < m) : contrast P m (t+1) ≤ contrast P m t := by
  linarith only [normalizedCost_nonneg hv hmax ht, cost_le_twice hv ht hm]

end TruthMines.Results.WilsonThermalResponse
