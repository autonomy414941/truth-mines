module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateHeight
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# Explicit model-dependent bounds for the Tate correction

The Mathlib addition–subtraction quadrics and their homogeneous inverse
certificate give signed logarithmic bounds for the given equation using
only the values of `b₂`, `b₄`, `b₆`, `b₈` and the nonzero discriminant. The constants bound
each coefficient by a monomial in one invariant size and sum the absolute
integer coefficients before applying the reconstruction identity. The
forward row sums of absolute integer coefficients are at most 5. For the
inverse certificate the maximum is 188 (entry (1,0)), rounded up to 192.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic
open TateKummer MvPolynomial WeierstrassCurve
set_option autoImplicit false

variable {K : Type*} [Field K]

private theorem abs_nat_bound (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (v.add_le _ _).trans (add_le_add ih (by simp))

private theorem abs_ofNat_bound (v : AbsoluteValue K ℝ) (n : ℕ) [Nat.AtLeastTwo n] :
    v (ofNat(n) : K) ≤ (ofNat(n) : ℝ) :=
  abs_nat_bound v n

private theorem abs_insert_add (v : AbsoluteValue K ℝ)
    {a b : K} {r s : ℝ} (ha : v a ≤ r) (hb : v b ≤ s) :
    v (a + b) ≤ r + s := (v.add_le _ _).trans (add_le_add ha hb)

private theorem abs_insert_sub (v : AbsoluteValue K ℝ)
    {a b : K} {r s : ℝ} (ha : v a ≤ r) (hb : v b ≤ s) :
    v (a - b) ≤ r + s := by
  rw [sub_eq_add_neg]
  refine abs_insert_add v ha ?_
  simpa only [v.map_neg] using hb

private theorem abs_insert_neg (v : AbsoluteValue K ℝ)
    {a : K} {r : ℝ} (ha : v a ≤ r) : v (-a) ≤ r := by
  simpa only [v.map_neg] using ha

private theorem abs_insert_mul (v : AbsoluteValue K ℝ)
    {a b : K} {r s : ℝ} (ha : v a ≤ r) (hb : v b ≤ s) :
    v (a * b) ≤ r * s := by
  rw [v.map_mul]
  exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)

private theorem abs_insert_pow (v : AbsoluteValue K ℝ)
    {a : K} {r : ℝ} {n : ℕ} (ha : v a ≤ r) :
    v (a ^ n) ≤ r ^ n := by
  rw [v.map_pow]
  exact pow_le_pow_left₀ (v.nonneg _) ha n

/-- An explicit size of the invariants occurring in Mathlib's Kummer polynomials. -/
noncomputable def tateModelSize (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : ℝ :=
  1 + v W.b₂ + v W.b₄ + v W.b₆ + v W.b₈

private theorem bound_b_invariants (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) :
    1 ≤ tateModelSize v W ∧ v W.b₂ ≤ tateModelSize v W ∧ v W.b₄ ≤ tateModelSize v W ∧
      v W.b₆ ≤ tateModelSize v W ∧ v W.b₈ ≤ tateModelSize v W := by
  unfold tateModelSize
  have a := v.nonneg W.b₂
  have b := v.nonneg W.b₄
  have c := v.nonneg W.b₆
  have d := v.nonneg W.b₈
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem bound_addSubMap_forward (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (x : Fin 3 → K) (i : Fin 3) :
    v ((W.addSubMap i).eval x) ≤ 5 * tateModelSize v W * radius v x ^ 2 := by
  obtain ⟨hM, h₂, h₄, h₆, h₈⟩ := bound_b_invariants v W
  have hx (j : Fin 3) : v (x j) ≤ radius v x := Finite.le_ciSup (v ∘ x) j
  have p : radius v x ^ 2 ≤ tateModelSize v W * radius v x ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (sq_nonneg (radius v x))
  fin_cases i <;>
    simp only [WeierstrassCurve.addSubMap, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  all_goals
    apply le_trans
    · repeat' first
        | exact h₂
        | exact h₄
        | exact h₆
        | exact h₈
        | exact hx _
        | exact abs_ofNat_bound v _
        | apply abs_insert_add v
        | apply abs_insert_sub v
        | apply abs_insert_mul v
        | apply abs_insert_pow v
    · nlinarith only [p, sq_nonneg (radius v x)]

private theorem bound_addSubMapCoeff (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (x : Fin 3 → K) (ij : Fin 3 × Fin 3) :
    v ((W.addSubMapCoeff ij).eval x) ≤ 192 * tateModelSize v W ^ 3 * radius v x ^ 2 := by
  obtain ⟨hM, h₂, h₄, h₆, h₈⟩ := bound_b_invariants v W
  have hx (j : Fin 3) : v (x j) ≤ radius v x := Finite.le_ciSup (v ∘ x) j
  have hr : 0 ≤ radius v x ^ 2 := sq_nonneg _
  have q₀ : radius v x ^ 2 ≤ tateModelSize v W ^ 3 * radius v x ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ tateModelSize v W ^ 3 from one_le_pow₀ hM) hr
  have q₁ : tateModelSize v W * radius v x ^ 2 ≤ tateModelSize v W ^ 3 * radius v x ^ 2 := by
    simpa only [pow_one] using
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (show (1 : ℕ) ≤ 3 by decide)) hr
  have q₂ : tateModelSize v W ^ 2 * radius v x ^ 2 ≤ tateModelSize v W ^ 3 * radius v x ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) hr
  fin_cases ij <;>
    simp only [WeierstrassCurve.addSubMapCoeff, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, neg_mul, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.zero_eta, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  all_goals
    apply le_trans
    · repeat' first
        | exact h₂
        | exact h₄
        | exact h₆
        | exact h₈
        | exact hx _
        | exact abs_ofNat_bound v _
        | apply abs_insert_add v
        | apply abs_insert_sub v
        | apply abs_insert_mul v
        | apply abs_insert_neg v
        | apply abs_insert_pow v
    · nlinarith only [hr, q₀, q₁, q₂]

/-- Lower bound on the signed logarithmic Tate correction at one orbit step. -/
noncomputable def tateDuplicationLowerBound (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : ℝ :=
  -Real.log (3 * max 1 (192 * tateModelSize v W ^ 3 / v W.Δ))

/-- Upper bound on the signed logarithmic Tate correction at one orbit step. -/
noncomputable def tateDuplicationUpperBound (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : ℝ :=
  Real.log (4 * (5 * tateModelSize v W))

/-- The explicit bounds hold along the entire orbit, including after a
two-torsion point doubles to the identity. -/
theorem logDuplicationRatio_model_bounds (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    tateDuplicationLowerBound v W ≤ logDuplicationRatio v W P ∧
      logDuplicationRatio v W P ≤ tateDuplicationUpperBound v W := by
  let B := max 1 (192 * tateModelSize v W ^ 3 / v W.Δ)
  have hΔ : 0 < v W.Δ := v.pos (isUnit_iff_ne_zero.mp (W.isElliptic_iff.mp ‹W.IsElliptic›))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hM : 0 < tateModelSize v W := zero_lt_one.trans_le (bound_b_invariants v W).1
  have hBounds : 192 * tateModelSize v W ^ 3 ≤ v W.Δ * B := calc
    192 * tateModelSize v W ^ 3 ≤ B * v W.Δ :=
      (div_le_iff₀ hΔ).mp (le_max_right _ _)
    _ = _ := mul_comm _ _
  refine logDuplicationRatio_bounds_of_addSubMap_eval v W P
    (by positivity : 0 < 5 * tateModelSize v W) hB (bound_addSubMap_forward v W _) ?_
  intro ij
  rw [← mul_assoc]
  exact (bound_addSubMapCoeff v W _ ij).trans
    (mul_le_mul_of_nonneg_right hBounds (sq_nonneg _))

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
