module

public import TruthMines.OddTensorRank.Weighted
public import TruthMines.OddTensorRank.RealPrice

/-!
# Quadratic excess for arbitrary tensor formats

Write `W = ∑ i, log₂ dᵢ`, and let `δ` be the distance from one half to
the closest subset sum of the normalized log dimensions. The asymptotic
rank is bounded by

`2 ^ (W * (1/2 - δ + min δ (min (9 δ²) ((5/2 + 176 δ) δ²))))`.

The proof works for arbitrary upper bounds on the dimensions. If the
format size is one, the upper bound is one as well.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank

variable {K S : Type} [Field K] [Fintype S] {A : S → Type} [∀ i, Fintype (A i)]

/-- Total format size in bits. -/
def formatBits (d : S → ℕ) : ℝ := ∑ i, Real.logb 2 (d i)

/-- The normalized gap of the best split of a rectangular format. -/
def formatGap (d : S → ℕ) : ℝ :=
  imbalance (fun i => Real.logb 2 (d i) / formatBits d)

variable [Nonempty S]

theorem weighted_rank (T : (∀ i, A i) → K)
    (a : S → ℝ) (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1) {W : ℝ} (hw : 0 ≤ W)
    (size : ∀ i, Real.logb 2 (Fintype.card (A i)) ≤ W * a i) :
    asymptoticRank T ≤ (2:ℝ) ^ (W * rate (imbalance a)) := by
  have b := mul_nonneg hw (rate_nonneg (imbalance_nonneg a) (imbalance_le_half a))
  apply rank_of_prices T b
  intro F field inf σ p hp
  by_cases ht : T = 0
  · have h : (array (fun x => σ (T x))).obj = 0 := by
      by_contra h
      exact (Raw.obj_ne.mp h) (by ext; simp [ht])
    rw [h,p.zero]
    exact b
  have : ∀ i, Nonempty (A i) := by
    obtain ⟨v,_⟩ := Function.ne_iff.mp ht
    exact fun i => ⟨v i⟩
  let _ := PriceHull.of_prerequisites
  let _ := LabelCopyBound.of_prerequisites
  have law : FlatLaw := FlatLaw.of_prerequisites JointConvexity.of_prerequisites
    TriangleWidthLaw.of_prerequisites
  obtain ⟨X, _, _, _, q, x, e, rfl⟩ := PriceHull.hull p
  rw [Price.width_pull, Function.comp_id] at hp
  obtain ⟨y,hy⟩ := weighted_star law q e (pair_bound q) x hp.le a hn ha
  rw [Price.pull_apply]
  refine (relay_separate q x y (fun v => σ (T v))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hw)
  rw [Finset.mul_sum,e]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left (size i) (dist_nonneg (x := x i) (y := y))]

/-- Every array, over every field, with arbitrary positive local
dimension bounds and arbitrary positive order. -/
theorem rectangular (T : (∀ i, A i) → K) (d : S → ℕ) (hd : ∀ i, 0 < d i)
    (size : ∀ i, Fintype.card (A i) ≤ d i) :
    asymptoticRank T ≤ (2:ℝ) ^ (formatBits d * rate (formatGap d)) := by
  have nonneg (i : S) : 0 ≤ Real.logb 2 (d i) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hd i)
  have size' (i : S) : Real.logb 2 (Fintype.card (A i)) ≤ Real.logb 2 (d i) := by
    rcases (Nat.zero_le (Fintype.card (A i))).eq_or_lt with h|h
    · simpa [← h] using nonneg i
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr h) (by exact_mod_cast size i)
  have hw : 0 ≤ formatBits d := Finset.sum_nonneg fun i _ => nonneg i
  rcases hw.eq_or_lt with h|h
  · let a := fun _ : S => (1:ℝ) / Fintype.card S
    have hc : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    have ha : ∑ i, a i = 1 := by
      simp only [a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    have s (i : S) : Real.logb 2 (Fintype.card (A i)) ≤ formatBits d * a i := by
      have u : Real.logb 2 (d i) ≤ formatBits d :=
        Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
      exact (size' i).trans (u.trans (by rw [← h,zero_mul]))
    simpa only [← h,zero_mul] using weighted_rank T a (fun i => by unfold a; positivity) ha hw s
  · unfold formatGap
    apply weighted_rank T _ (fun i => div_nonneg (nonneg i) hw) _ hw
    · intro i
      rw [mul_div_cancel₀ _ h.ne']
      exact size' i
    · rw [← Finset.sum_div]
      exact div_self h.ne'

end TruthMines.OddTensorRank
