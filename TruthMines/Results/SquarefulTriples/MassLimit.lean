module

public import TruthMines.Results.SquarefulTriples.GcdSlices
public import TruthMines.Results.SquarefulTriples.Asymptotic

/-!
# Limit and uniform bound for the signed conic count
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form}

def signedMass (f : Form) (X : ℝ) := (#(f.points X) : ℝ) / X^2

lemma mass_limit (hf : f.Reduced) :
    Tendsto f.signedMass atTop (𝓝 (4*f.coefficient)) := by
  have ht := ((label_limit f).comp (tendsto_pow_atTop (by decide : 4 ≠ 0))).const_mul 4
  have h₁ : Tendsto (fun X : ℝ => 4*(#(f.fiber (X^4)) : ℝ) / X^2) atTop
      (𝓝 (4*f.coefficient)) := by
    apply ht.congr'
    filter_upwards with X
    dsimp only [Function.comp_apply]
    rw [show (X^4 : ℝ) = (X^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),mul_div_assoc]
  have h₂ := h₁.add ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro X
    have h := (Nat.cast_le (α := ℝ)).mpr (f.four_le X)
    push_cast at h
    rw [mul_comm] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · intro X
    have h := (Nat.cast_le (α := ℝ)).mpr (le_four hf X)
    push_cast at h
    rw [mul_comm _ (4 : ℝ)] at h
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma mass_bound (hf : f.Reduced) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 0 ≤ X → f.signedMass X ≤ K := by
  let K := cost * (f.weight : ℝ)^14
  have hk : 0 ≤ K := mul_nonneg cost_pos.le (by positivity)
  have hc := f.coefficient_nonneg
  refine ⟨4*(f.coefficient + K)+4,by positivity,?_⟩
  intro X hx
  by_cases h : 1 ≤ X
  · have hu := (abs_le.mp (f.uniform h)).2
    have hp : X^(3/2 : ℝ) ≤ X^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    have ht := (Nat.cast_le (α := ℝ)).mpr (le_four hf X)
    push_cast at ht
    rw [signedMass,div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le h))]
    change _ ≤ K * X^(3/2 : ℝ) at hu
    linarith [mul_le_mul_of_nonneg_left hp hk,one_le_pow₀ (n := 2) h]
  · have he : f.points X = ∅ := eq_empty_of_forall_notMem fun _ hp => h (one_of_point hx hp)
    rw [signedMass,he,card_empty,Nat.cast_zero,zero_div]
    positivity

end SquarefulTriples.Form
