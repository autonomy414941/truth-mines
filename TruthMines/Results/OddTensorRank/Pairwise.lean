module

public import TruthMines.Results.OddTensorRank.Growth
public import TruthMines.Results.OddTensorRank.Sampling
public import TruthMines.Results.OddTensorRank.Spread

/-!
# The completely positive inequality for tensor prices

Apply the discrete growth bound to each input separately. Increasing all
degree bounds from zero to `r` by unit steps gives a logarithmic lower bound
with coefficient `2 k δ / (k + 1)` for `k` inputs and mean wire distance `δ`.
Interpolation bounds the coefficient by one. The number of inputs is arbitrary.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank

variable {K S J I : Type} [Field K] [Fintype J] {p : Price K S}

namespace Sample

open Convolution

variable (s : Sample p J) [Fintype I] [DecidableEq I]

private theorem advance (hd : 0 < s.delta) (D : I → ℕ) {r : ℕ} (hD : ∀ j, D j ≤ r+1)
    (i : I) (hi : D i = r) :
    2 * s.delta / (Fintype.card I + 1) *
        (Real.logb 2 ((r:ℝ)+1+1) - Real.logb 2 ((r:ℝ)+1)) ≤
      s.cost (Function.update D i (r+1)) - s.cost D := by
  have hs : 2*(r+1) + ∑ j, rest i D j ≤ (Fintype.card I+1)*(r+1) := by
    have e : Fintype.card I * (r+1) =
        (r+1) + ∑ _j : {j // j ≠ i}, (r+1) := by
      simpa using Fintype.sum_eq_add_sum_subtype_ne (fun _ : I => r+1) i
    rw [add_mul, e]
    have h : ∑ j, rest i D j ≤ ∑ _j : {j // j ≠ i}, (r+1) :=
      Finset.sum_le_sum fun j _ => hD j
    omega
  have v := Growth.increment (Fintype.card_pos_iff.mpr ⟨i⟩) (Nat.succ_pos r) hs hd
    (s.value D i) (fun n hn => Growth.concave hd (s.binary D i hn))
    (Growth.triple hd (s.triple D i (Nat.succ_pos r)))
  rw [s.step, s.start D i, hi]
  simpa only [Nat.cast_succ] using v

private theorem round (I : Type) [Fintype I] [DecidableEq I] (hd : 0 < s.delta)
    (r : ℕ) : Fintype.card I * (2 * s.delta / (Fintype.card I + 1)) *
        (Real.logb 2 ((r:ℝ)+1+1) - Real.logb 2 ((r:ℝ)+1)) ≤
      s.cost (fun _ : I => r+1) - s.cost (fun _ : I => r) := by
  let D (t : Finset I) := fun j => if j ∈ t then r+1 else r
  let g := 2 * s.delta / (Fintype.card I + 1) *
    (Real.logb 2 ((r:ℝ)+1+1) - Real.logb 2 ((r:ℝ)+1))
  have h (t : Finset I) : (t.card:ℝ) * g ≤ s.cost (D t) - s.cost (fun _ : I => r) := by
    induction t using Finset.induction_on with
    | empty => simp [D]
    | @insert i t hi ih =>
      have hD (j : I) : D t j ≤ r+1 := by unfold D; split <;> omega
      have e : D (insert i t) = Function.update (D t) i (r+1) := by
        funext j
        by_cases hj : j = i
        · simp [hj,D]
        · simp [D,hj]
      have a : g ≤ s.cost (Function.update (D t) i (r+1)) - s.cost (D t) :=
        s.advance hd _ hD i (by simp [D,hi])
      rw [e, Finset.card_insert_of_notMem hi, Nat.cast_succ]
      linarith only [ih,a]
  simpa only [D, Finset.mem_univ, ↓reduceIte, Finset.card_univ, g, mul_assoc] using h Finset.univ

private theorem growth (I : Type) [Fintype I] [DecidableEq I] (hd : 0 < s.delta)
    (r : ℕ) : Fintype.card I * (2 * s.delta / (Fintype.card I + 1)) *
      Real.logb 2 ((r:ℝ)+1) ≤ s.cost (fun _ : I => r) := by
  induction r with
  | zero =>
    simpa using s.cost_nn (fun _ : I => 0)
  | succ r ih =>
    rw [Nat.cast_succ]
    linarith only [ih,s.round I hd r]

variable [Infinite K]

private theorem coefficient (hd : 0 < s.delta) (k : ℕ) (hk : 0 < k) :
    k * (2 * s.delta / (k + 1)) ≤ 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h (r : ℕ) : k * (2 * s.delta / (k + 1)) * Real.logb 2 ((r:ℝ)+1) ≤
      Real.logb 2 k + Real.logb 2 ((r:ℝ)+1) := by
    have a := (s.growth (Fin k) hd r).trans (s.cost_le _)
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.cast_mul] at a
    refine a.trans ?_
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  by_contra! hgt
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.logb 2 k / ((k:ℝ) * (2 * s.delta / (k+1)) - 1))
  rw [div_lt_iff₀ (by linarith)] at hn
  have e : (((2^n-1 : ℕ) : ℝ) + 1) = (2:ℝ)^n := by
    rw [Nat.cast_sub (show 0 < (2:ℕ)^n by positivity)]
    simp
  have v := h (2^n-1)
  rw [e, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at v
  linarith only [hn,v]

theorem mean_le : 2 * s.delta ≤ 1 := by
  by_contra! h
  have hd : 0 < s.delta := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (2 * s.delta - 1))
  rw [div_lt_iff₀ (by linarith)] at hk
  have kpos : 0 < k := Nat.pos_of_ne_zero fun hz => by norm_num [hz] at hk
  have v := s.coefficient hd k kpos
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at v
  linarith only [v,hk]

end Sample

/-- Zhou's completely positive constraint in the price normalization. -/
theorem pair_bound [Infinite K] (p : Price K S) : PairBound p := by
  intro I _ x hx w hw
  let W := ∑ i, w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  rcases hW.eq_or_lt with h|h
  · have z (i : I) : w i = 0 :=
      le_antisymm ((Finset.single_le_sum (f := w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans_eq h.symm) (hw i)
    simp [z]
  let s : Sample p I := ⟨x, fun i => w i / W, fun i => div_nonneg (hw i) h.le,
    by rw [← Finset.sum_div]; exact div_self h.ne', hx⟩
  have e : (∑ i, ∑ j, w i * w j * p.d (x i) (x j)) = s.delta * W^2 := by
    simp only [Sample.delta, s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right s.mean_le (sq_nonneg W)).trans_eq (one_mul _)

end TruthMines.OddTensorRank
