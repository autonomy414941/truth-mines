module
public import TruthMines.Results.JointParityBarrier.Walsh
public import TruthMines.Results.JointParityBarrier.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rectangular estimates including unequal numbers of admissible masks. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

public theorem walsh_product {I : Type} [Fintype I] (X Y : I → Label n → V) :
    (∑ i, ∑ s, ∑ t, bit s t * ⟪X i s, Y i t⟫_ℝ)^2 ≤
      (2:ℝ)^n * (∑ i, ∑ s, ‖X i s‖^2) * (∑ i, ∑ t, ‖Y i t‖^2) := by
  let f := fun p : I × Label n => ‖walsh (X p.1) p.2‖
  let g := fun p : I × Label n => ‖Y p.1 p.2‖
  have h₁ : ∑ p, (f p)^2 = (2:ℝ)^n * ∑ i, ∑ s, ‖X i s‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [f, isometry, ← mul_sum]
  have h₂ : ∑ p, (g p)^2 = ∑ i, ∑ t, ‖Y i t‖^2 := by rw [Fintype.sum_prod_type]
  rw [← h₁, ← h₂]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ f g)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [Fintype.sum_prod_type]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  simp only [← real_inner_smul_left, ← sum_inner]
  exact abs_real_inner_le_norm _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ]

@[expose] public def restricted (X : Label n → Finset σ) (S : Finset (Label n))
    (b : Bool) (q : σ → Fin 3) (s : Label n) : ℝ :=
  if s ∈ S then feature b (X s) q else 0

public theorem restricted_bound {S : Finset (Label n)} {X : Label n → Finset σ}
    (h : ∀ s ∈ S, (X s).card ≤ k) (b : Bool) :
    ∑ q, ∑ s, ‖restricted X S b q s‖^2 ≤ S.card * (3:ℝ)^k := by
  rw [sum_comm]
  calc
    _ = ∑ s ∈ S, 3^(X s).card := by
      rw [← sum_filter_of_ne (s := univ) (p := fun s => s ∈ S) (by
        intro s _ hv
        by_contra h₀
        simp [restricted, h₀] at hv)]
      rw [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun s hs => ?_
      simp only [restricted, ite_eq_left hs, Real.norm_eq_abs, sq_abs, feature_sq]
    _ ≤ ∑ _s ∈ S, (3:ℝ)^k := sum_le_sum fun s hs => pow_le_pow_right₀ (by norm_num) (h s hs)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

public theorem restricted_dot {S T : Finset (Label n)} {X Y : Label n → Finset σ}
    (h : ∀ s ∈ S, ∀ t ∈ T, phase (X s) (Y t) = bit s t) :
    ∑ q, ∑ s, ∑ t, bit s t * ⟪restricted X S false q s, restricted Y T true q t⟫_ℝ =
      (S.card:ℝ)*T.card := by
  have hv (s t : Label n) :
      ∑ q, bit s t * ⟪restricted X S false q s, restricted Y T true q t⟫_ℝ =
        if s ∈ S then (if t ∈ T then (1:ℝ) else 0) else 0 := by
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ T
    · simp only [restricted, ite_eq_left hs, ite_eq_left ht, Real.inner_apply, ← mul_sum]
      simp only [feature_pair, h s hs t ht]
      rcases bit_cases s t with hk|hk <;> norm_num [hk]
    all_goals simp [restricted, hs, ht]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext s
    rw [sum_comm]
  have hi (s : Label n) :
      (∑ t : Label n, if s ∈ S then (if t ∈ T then (1:ℝ) else 0) else 0) =
        if s ∈ S then (T.card:ℝ) else 0 := by
    by_cases hs : s ∈ S <;> simp [hs]
  simp only [hv, hi]
  simp

end
end TruthMines.Results.JointParityBarrier
