module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.KummerDuplication
public import TruthMines.Core.NumberTheory.Arith.Place.Product

/-!
# Local decomposition of the number-field Néron–Tate height

We formalize Tate's local series in the Weierstrass normalization of
Müller–Stoll, *Computing canonical heights on elliptic curves in quasi-linear
time*, §3 (arXiv:1509.08748). Our height is relative to the number field and
uses one half of the canonical x-height. The output is the canonical height
and polarization already used in the BSD height matrix, not a parallel model.

The quartic duplication lift is the diagonal of Mathlib's `addSubMap`.
Its existing homogeneous reconstruction identity bounds the local logarithmic
distortion uniformly and gives exact equality away from finitely many finite
places. Telescope using the product formula and pass to the limit only over
the resulting finite set and the archimedean places. The public
`logDuplicationRatio_some` declaration verifies the quartics in §2, and the
bounds and finite-support theorems are the local interface for later height
calculations. The normalization theorem uses Core's `Place.abv`, `Place.weight`,
and `Place.product_formula`.
-/

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve.Affine MvPolynomial
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TateKummer

noncomputable section

variable {K : Type*} [Field K]

private theorem radius_sq_le_sym2x_self (v : AbsoluteValue K ℝ)
    {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    radius v P.xRep ^ 2 ≤ radius v (P.sym2x P) := by
  obtain ⟨i, hi⟩ := radius_eq_value v P.xRep
  rw [hi]
  fin_cases i
  · simpa [radius, Function.comp_def, Point.sym2x_eq, v.map_mul, pow_two] using
      Finite.le_ciSup (v ∘ P.sym2x P) (0 : Fin 3)
  · simpa [radius, Function.comp_def, Point.sym2x_eq, v.map_mul, pow_two] using
      Finite.le_ciSup (v ∘ P.sym2x P) (2 : Fin 3)

private theorem radius_sym2x_self_le (v : AbsoluteValue K ℝ)
    {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    radius v (P.sym2x P) ≤ 2 * radius v P.xRep ^ 2 := by
  have h (i j : Fin 2) : v (P.xRep i * P.xRep j) ≤ radius v P.xRep ^ 2 := by
    rw [v.map_mul, pow_two]
    exact mul_le_mul (Finite.le_ciSup (v ∘ P.xRep) i) (Finite.le_ciSup (v ∘ P.xRep) j)
      (v.nonneg _) (radius_nonneg _ _)
  have hh (i j : Fin 2) := (h i j).trans
    (by linarith [sq_nonneg (radius v P.xRep)] : radius v P.xRep ^ 2 ≤ 2 * radius v P.xRep ^ 2)
  apply radius_le
  intro i
  fin_cases i
  · simpa [Point.sym2x_eq] using hh 0 0
  · simp only [Point.sym2x_eq]
    exact (v.add_le _ _).trans (by linarith [h 0 1, h 1 0])
  · simpa [Point.sym2x_eq] using hh 1 1

/-- The ultrametric radius of the diagonal symmetric square is exact. -/
theorem radius_sym2x_self_eq_of_nonarch (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    radius v (P.sym2x P) = radius v P.xRep ^ 2 := by
  refine le_antisymm ?_ (radius_sq_le_sym2x_self v P)
  have h (i j : Fin 2) : v (P.xRep i * P.xRep j) ≤ radius v P.xRep ^ 2 := by
    rw [v.map_mul, pow_two]
    exact mul_le_mul (Finite.le_ciSup (v ∘ P.xRep) i) (Finite.le_ciSup (v ∘ P.xRep) j)
      (v.nonneg _) (radius_nonneg _ _)
  apply radius_le
  intro i
  fin_cases i
  · simpa [Point.sym2x_eq] using h 0 0
  · simp only [Point.sym2x_eq]
    exact (hv _ _).trans (max_le (h 0 1) (h 1 0))
  · simpa [Point.sym2x_eq] using h 1 1

private theorem radius_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : AbsoluteValue K ℝ) (x : ι → K) (n : ℕ) :
    radius v (fun i ↦ x i ^ n) = radius v x ^ n := by
  apply le_antisymm
  · apply radius_le
    intro i
    rw [v.map_pow]
    exact pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup (v ∘ x) i) n
  · obtain ⟨i, hi⟩ := radius_eq_value v x
    rw [hi, ← v.map_pow]
    exact Finite.le_ciSup (fun i ↦ v (x i ^ n)) i

private theorem iSup_eval_bound {ι ι' : Type*} [Finite ι] [Finite ι'] [Nonempty ι']
    (v : AbsoluteValue K ℝ) {p : ι' → MvPolynomial ι K} {d : ℕ}
    (hp : ∀ j, (p j).IsHomogeneous d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ι → K,
      radius v (fun j ↦ (p j).eval x) ≤ C * radius v x ^ d := by
  let S : ι' → ℝ := fun j ↦ (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)
  refine ⟨max 1 (⨆ j, S j), le_max_left _ _, ?_⟩
  intro x
  apply radius_le
  intro j
  exact (v.eval_mvPolynomial_le (hp j) x).trans
    (mul_le_mul_of_nonneg_right ((Finite.le_ciSup S j).trans (le_max_right _ _))
      (pow_nonneg (radius_nonneg _ _) _))

private theorem iSup_eval_le_of_nonarch {ι ι' : Type*} [Finite ι] [Finite ι'] [Nonempty ι']
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ι' → MvPolynomial ι K} {d : ℕ}
    (hp : ∀ j, (p j).IsHomogeneous d)
    (hunit : ∀ j s, v ((p j).coeff s) ≤ 1)
    (x : ι → K) :
    radius v (fun j ↦ (p j).eval x) ≤ radius v x ^ d := by
  apply radius_le
  intro j
  by_cases hj : p j = 0
  · simpa only [hj, eval_zero, map_zero] using pow_nonneg (radius_nonneg v x) d
  let _ : Nonempty ↥(p j).support :=
    (Finset.nonempty_coe_sort).2 (MvPolynomial.support_nonempty.mpr hj)
  exact (hv.eval_mvPolynomial_le (hp j) x).trans
    (mul_le_of_le_one_left (pow_nonneg (radius_nonneg _ _) _) (ciSup_le fun s ↦ hunit j s))

private def inversePolynomials (W : WeierstrassCurve K) [W.IsElliptic] :
    Fin 3 × Fin 3 → MvPolynomial (Fin 3) K :=
  fun ij ↦ C (↑W.Δ'⁻¹ : K) * W.addSubMapCoeff ij

private theorem isHomogeneous_inversePolynomials (W : WeierstrassCurve K) [W.IsElliptic]
    (ij : Fin 3 × Fin 3) : (inversePolynomials W ij).IsHomogeneous 2 :=
  (W.isHomogeneous_addSubMapCoeff ij).C_mul _

-- Apply the existing homogeneous inverse certificate before taking any place-dependent limits.
private theorem radius_reconstruction (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] (x : Fin 3 → K) :
    radius v (fun i ↦ ∑ j, (inversePolynomials W (i, j)).eval x * addSubEval W x j)
      = radius v x ^ 4 := by
  exact (congrArg (radius v) (funext (W.addSubMapCoeff_condition x))).trans (radius_pow v x 4)

private theorem lower_of_reconstruction {r s C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (h : r ^ 4 ≤ C * r ^ 2 * s) : r ^ 2 / C ≤ s := by
  apply (div_le_iff₀ hC).2
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < r ^ 2)).mp
  calc
    r ^ 2 * r ^ 2 = r ^ 4 := by ring
    _ ≤ C * r ^ 2 * s := h
    _ = s * C * r ^ 2 := by ring

private theorem radius_addSubEval_lower (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] (x : Fin 3 → K) (hx : x ≠ 0) {B : ℝ} (hB : 0 < B)
    (hBX : radius v (fun ij ↦ (inversePolynomials W ij).eval x) ≤ B * radius v x ^ 2) :
    radius v x ^ 2 / (3 * B) ≤ radius v (addSubEval W x) := by
  have hlinear := v.iSup_abv_linearMap_apply_le
    (fun ij ↦ (inversePolynomials W ij).eval x) (addSubEval W x)
  change radius v (fun i ↦ ∑ j, (inversePolynomials W (i, j)).eval x * addSubEval W x j) ≤
    (Nat.card (Fin 3) : ℝ) * radius v (fun ij ↦ (inversePolynomials W ij).eval x) *
      radius v (addSubEval W x) at hlinear
  rw [radius_reconstruction, Nat.card_fin] at hlinear
  apply lower_of_reconstruction (radius_pos v hx) (by positivity)
  calc
    radius v x ^ 4 ≤ (3 : ℝ) * radius v (fun ij ↦ (inversePolynomials W ij).eval x) *
        radius v (addSubEval W x) := hlinear
    _ ≤ 3 * (B * radius v x ^ 2) * radius v (addSubEval W x) := by
      gcongr
      exact radius_nonneg _ _
    _ = 3 * B * radius v x ^ 2 * radius v (addSubEval W x) := by ring

/-- Uniform two-sided radius distortion of the addition–subtraction map, using its homogeneous inverse certificate. -/
theorem radius_addSubEval_bounded (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Fin 3 → K, x ≠ 0 →
      radius v x ^ 2 / C ≤ radius v (addSubEval W x) ∧
      radius v (addSubEval W x) ≤ C * radius v x ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := iSup_eval_bound v (W.isHomogeneous_addSubMap)
  obtain ⟨B, hB, hB'⟩ := iSup_eval_bound v (isHomogeneous_inversePolynomials W)
  refine ⟨max A (3 * B), hA.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hlower := radius_addSubEval_lower v W x hx (zero_lt_one.trans_le hB) (hB' x)
  exact ⟨(div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (le_max_right _ _)).trans hlower,
    (hA' x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

private theorem radius_addSubEval_lower_of_nonarch {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (W : WeierstrassCurve K) [W.IsElliptic]
    (x : Fin 3 → K) (hx : x ≠ 0) {B : ℝ} (hB : 0 < B)
    (hBX : radius v (fun ij ↦ (inversePolynomials W ij).eval x) ≤ B * radius v x ^ 2) :
    radius v x ^ 2 / B ≤ radius v (addSubEval W x) := by
  have hlinear := hv.iSup_abv_linearMap_apply_le
    (fun ij ↦ (inversePolynomials W ij).eval x) (addSubEval W x)
  change radius v (fun i ↦ ∑ j, (inversePolynomials W (i, j)).eval x * addSubEval W x j) ≤
    radius v (fun ij ↦ (inversePolynomials W ij).eval x) * radius v (addSubEval W x) at hlinear
  rw [radius_reconstruction] at hlinear
  exact lower_of_reconstruction (radius_pos v hx) hB
    (hlinear.trans (mul_le_mul_of_nonneg_right hBX (radius_nonneg _ _)))

private theorem radius_addSubEval_eq_of_unit_coeffs {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (W : WeierstrassCurve K) [W.IsElliptic]
    (hA : ∀ j s, v ((W.addSubMap j).coeff s) ≤ 1)
    (hB : ∀ i s, v ((inversePolynomials W i).coeff s) ≤ 1)
    (x : Fin 3 → K) (hx : x ≠ 0) :
    radius v (addSubEval W x) = radius v x ^ 2 := by
  refine le_antisymm (iSup_eval_le_of_nonarch hv (W.isHomogeneous_addSubMap) hA x) ?_
  have hb := iSup_eval_le_of_nonarch hv (isHomogeneous_inversePolynomials W) hB x
  exact (div_one (radius v x ^ 2)).symm.trans_le
    (radius_addSubEval_lower_of_nonarch hv W x hx zero_lt_one (by simpa only [one_mul] using hb))

/-- Before dividing the integral inverse certificate by the discriminant,
the two-sided ultrametric distortion costs no extra dimension factor. -/
theorem radius_addSubEval_nonarch_bounds_of_unit_coeffs {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (W : WeierstrassCurve K) [W.IsElliptic]
    (hA : ∀ j s, v ((W.addSubMap j).coeff s) ≤ 1)
    (hB : ∀ ij s, v ((W.addSubMapCoeff ij).coeff s) ≤ 1)
    (x : Fin 3 → K) (hx : x ≠ 0) :
    v W.Δ * radius v x ^ 2 ≤ radius v (addSubEval W x) ∧
      radius v (addSubEval W x) ≤ radius v x ^ 2 := by
  have hvΔ : 0 < v W.Δ := v.pos W.isUnit_Δ.ne_zero
  have hb := iSup_eval_le_of_nonarch hv (W.isHomogeneous_addSubMapCoeff) hB x
  have hBX : radius v (fun ij ↦ (inversePolynomials W ij).eval x) ≤
      (v W.Δ)⁻¹ * radius v x ^ 2 := by
    apply radius_le
    intro ij
    rw [inversePolynomials, eval_mul, eval_C, Units.val_inv_eq_inv_val, W.coe_Δ', v.map_mul, map_inv₀ v]
    exact mul_le_mul_of_nonneg_left ((Finite.le_ciSup
      (fun ij ↦ v ((W.addSubMapCoeff ij).eval x)) ij).trans hb) (inv_nonneg.mpr hvΔ.le)
  have hlo := radius_addSubEval_lower_of_nonarch hv W x hx (inv_pos.mpr hvΔ) hBX
  rw [div_inv_eq_mul, mul_comm] at hlo
  exact ⟨hlo, iSup_eval_le_of_nonarch hv (W.isHomogeneous_addSubMap) hA x⟩

/-- Logarithm of the ratio between the actual quartic duplication vector's radius
and the fourth power of the input radius.  Both radii are positive. -/
def logDuplicationRatio (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ :=
  Real.log (⨆ i, v ((W.addSubMap i).eval (P.sym2x P))) - 4 * Real.log (⨆ j, v (P.xRep j))

private theorem logDuplicationRatio_eq (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) :
    logDuplicationRatio v W P =
      Real.log (radius v (addSubEval W (P.sym2x P))) - 4 * Real.log (radius v P.xRep) := rfl

theorem logDuplicationRatio_eq_log_radius_duplicationLift (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    logDuplicationRatio v W P = Real.log (radius v (duplicationLift W P.xRep)) -
      4 * Real.log (radius v P.xRep) := by
  have h := addSubMap_sym2x_self W P
  change addSubEval W (P.sym2x P) = _ at h
  rw [logDuplicationRatio_eq, h]
  have hr := radius_append_zero v (duplicationLift W P.xRep)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrArg (fun R ↦ Real.log R - 4 * Real.log (radius v P.xRep)) hr

private theorem logDuplicationRatio_bounds_of_radius (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) {A C : ℝ} (hApos : 0 < A) (hCpos : 0 < C)
    (hlowRadius : radius v (P.sym2x P) ^ 2 / C ≤ radius v (addSubEval W (P.sym2x P)))
    (huppRadius : radius v (addSubEval W (P.sym2x P)) ≤ A * radius v (P.sym2x P) ^ 2) :
    -Real.log C ≤ logDuplicationRatio v W P ∧
      logDuplicationRatio v W P ≤ Real.log (4 * A) := by
  let r := radius v P.xRep
  let s := radius v (P.sym2x P)
  let t := radius v (addSubEval W (P.sym2x P))
  have hr : 0 < r := radius_pos _ P.xRep_ne_zero
  have hs : 0 ≤ s := radius_nonneg ..
  have hlow : r ^ 4 / C ≤ t := calc
    r ^ 4 / C = (r ^ 2) ^ 2 / C := by ring
    _ ≤ s ^ 2 / C :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (radius_sq_le_sym2x_self v P) 2)
        hCpos.le
    _ ≤ t := hlowRadius
  have hupp : t ≤ (4 * A) * r ^ 4 := calc
    t ≤ A * s ^ 2 := huppRadius
    _ ≤ A * (2 * r ^ 2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (radius_sym2x_self_le v P) 2) hApos.le
    _ = (4 * A) * r ^ 4 := by ring
  have ht : 0 < t := (by positivity : 0 < r ^ 4 / C).trans_le hlow
  have hll := Real.log_le_log (by positivity : 0 < r ^ 4 / C) hlow
  have hlu := Real.log_le_log ht hupp
  rw [Real.log_div (by positivity : r ^ 4 ≠ 0) hCpos.ne', Real.log_pow] at hll
  rw [Real.log_mul (by positivity : 4 * A ≠ 0) (by positivity : r ^ 4 ≠ 0), Real.log_pow] at hlu
  change -Real.log C ≤ Real.log t - 4 * Real.log r ∧
    Real.log t - 4 * Real.log r ≤ Real.log (4 * A)
  norm_num at hll hlu
  exact ⟨by linarith only [hll], by linarith only [hlu]⟩

/-- A forward bound on the addition–subtraction map and an inverse bound on the
actual discriminant-scaled certificate give signed bounds for the duplication ratio. -/
theorem logDuplicationRatio_bounds_of_addSubMap_eval (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hforward : ∀ i, v ((W.addSubMap i).eval (P.sym2x P)) ≤ A * radius v (P.sym2x P) ^ 2)
    (hinverse : ∀ ij, v ((W.addSubMapCoeff ij).eval (P.sym2x P)) ≤
      v W.Δ * (B * radius v (P.sym2x P) ^ 2)) :
    -Real.log (3 * B) ≤ logDuplicationRatio v W P ∧
      logDuplicationRatio v W P ≤ Real.log (4 * A) := by
  have hvΔ : 0 < v W.Δ := v.pos (isUnit_iff_ne_zero.mp (W.isElliptic_iff.mp ‹W.IsElliptic›))
  have hi : radius v (fun ij ↦ (inversePolynomials W ij).eval (P.sym2x P)) ≤
      B * radius v (P.sym2x P) ^ 2 := by
    apply radius_le
    intro ij
    rw [inversePolynomials, eval_mul, eval_C, Units.val_inv_eq_inv_val, W.coe_Δ', v.map_mul,
      map_inv₀ v, ← div_eq_inv_mul, div_le_iff₀ hvΔ, mul_comm]
    exact hinverse ij
  exact logDuplicationRatio_bounds_of_radius v W P hA (by positivity)
    (radius_addSubEval_lower v W _ (P.sym2x_ne_zero P) hB hi) (radius_le v _ hforward)

/-- A single finite bound controls the local logarithmic duplication ratio
on the entire point group, including the identity and two-torsion. -/
theorem logDuplicationRatio_bounded (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : W.toAffine.Point, |logDuplicationRatio v W P| ≤ C := by
  obtain ⟨C, hC, hC'⟩ := radius_addSubEval_bounded v W
  have hCpos : 0 < C := by positivity
  have hC4 : 1 ≤ 4 * C := by linarith
  refine ⟨Real.log (4 * C), Real.log_nonneg hC4, fun P ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hC' (P.sym2x P) (P.sym2x_ne_zero P)
  obtain ⟨hl', hu'⟩ := logDuplicationRatio_bounds_of_radius v W P hCpos hCpos hl hu
  have hlg := Real.log_le_log hCpos (show C ≤ 4 * C by linarith)
  exact abs_le.mpr ⟨(neg_le_neg hlg).trans hl', hu'⟩

private theorem logDuplicationRatio_eq_zero_of_unit_coeffs
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (W : WeierstrassCurve K) [W.IsElliptic]
    (hA : ∀ j s, v ((W.addSubMap j).coeff s) ≤ 1)
    (hB : ∀ i s, v ((inversePolynomials W i).coeff s) ≤ 1)
    (P : W.toAffine.Point) : logDuplicationRatio v W P = 0 := by
  rw [logDuplicationRatio_eq,
    radius_addSubEval_eq_of_unit_coeffs hv W hA hB _ (P.sym2x_ne_zero P),
    radius_sym2x_self_eq_of_nonarch v hv, Real.log_pow, Real.log_pow]
  ring

/-- The identity's Kummer coordinates are fixed and have radius one. -/
theorem logDuplicationRatio_zero (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) :
    logDuplicationRatio v W 0 = 0 := by
  have h : addSubEval W (![1,0,0] : Fin 3 → K) = ![1,0,0] := by
    ext i : 1
    fin_cases i <;> simp [addSubEval, WeierstrassCurve.addSubMap]
  have hr {n : ℕ} : radius v (Matrix.vecCons 1 (0 : Fin n → K)) = 1 := by
    apply le_antisymm
    · apply radius_le
      intro i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
    · simpa [radius] using Finite.le_ciSup (fun i ↦ v ((Matrix.vecCons 1 (0 : Fin n → K)) i))
        (0 : Fin (n + 1))
  rw [logDuplicationRatio_eq, Point.sym2x_zero_zero, h, Point.xRep_zero]
  have h3 : (![1,0,0] : Fin 3 → K) = Matrix.vecCons 1 (0 : Fin 2 → K) := by
    ext i : 1
    fin_cases i <;> simp
  have h2 : (![1,0] : Fin 2 → K) = Matrix.vecCons 1 (0 : Fin 1 → K) := by
    ext i : 1
    fin_cases i <;> simp
  rw [h3, h2, hr, hr, Real.log_one]
  ring

section FinitePlaces

variable [NumberField K]

open NumberField

private theorem coefficientBoundsOutsideFinitePlaces {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin 3) K) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, ∀ i e, v ((p i).coeff e) ≤ 1 := by
  classical
  let B : Finset K := Finset.univ.biUnion fun i ↦ (p i).support.image ((p i).coeff)
  let places : K → Finset (FinitePlace K) :=
    fun a ↦ if ha : a = 0 then ∅ else (FinitePlace.hasFiniteMulSupport ha).toFinset
  refine ⟨B.biUnion places, fun v hv i e ↦ ?_⟩
  by_cases ha : (p i).coeff e = 0
  · simp [ha]
  have hcoeff : (p i).coeff e ∈ B := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr ha, rfl⟩⟩
  have hplaces : v ∉ places ((p i).coeff e) := fun h ↦ hv (Finset.mem_biUnion.mpr ⟨_, hcoeff, h⟩)
  have h1 : v ((p i).coeff e) = 1 := by
    simpa [places, ha, Function.mulSupport] using hplaces
  exact h1.le

/-- The exceptional finite places for the logarithmic duplication ratio
can be chosen from the curve alone, independently of the point. -/
theorem logDuplicationRatio_finiteException (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ S : Finset (FinitePlace K),
      ∀ v ∉ S, ∀ P : W.toAffine.Point, logDuplicationRatio v.val W P = 0 := by
  classical
  obtain ⟨A, hA⟩ := coefficientBoundsOutsideFinitePlaces W.addSubMap
  obtain ⟨B, hB⟩ := coefficientBoundsOutsideFinitePlaces (inversePolynomials W)
  refine ⟨A ∪ B, fun v hv P ↦ ?_⟩
  have hno : v ∉ A ∧ v ∉ B := by simpa only [Finset.mem_union, not_or] using hv
  exact logDuplicationRatio_eq_zero_of_unit_coeffs v.add_le W (hA v hno.1) (hB v hno.2) P

end FinitePlaces

section Iteration

variable [DecidableEq K]

/-- The (n)-th geometric correction along the native doubling orbit. -/
def localTateSeriesTerm (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (n + 1) * logDuplicationRatio v W ((2 ^ n) • P)

/-- The geometric correction has a summable majorant uniform in the point. -/
theorem exists_summable_bound_localTateSeriesTerm (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n P, ‖localTateSeriesTerm v W P n‖ ≤ b n := by
  obtain ⟨C, _, hC'⟩ := logDuplicationRatio_bounded v W
  refine ⟨fun n ↦ (1 / 4 : ℝ) ^ (n + 1) * C, ?_, fun n P ↦ ?_⟩
  · simpa only [pow_succ, mul_assoc] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4:ℝ) < 1)).mul_right ((1 / 4:ℝ) * C)
  · rw [localTateSeriesTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC' _) (by positivity)

/-- The bounded local distortion makes Tate's correction series summable. -/
theorem summable_localTateSeriesTerm (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    Summable (localTateSeriesTerm v W P) := by
  obtain ⟨b, hb, hBound⟩ := exists_summable_bound_localTateSeriesTerm v W
  exact Summable.of_norm_bounded hb (fun n ↦ hBound n P)

private def localCorrection (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ :=
  ∑' n, localTateSeriesTerm v W P n

private theorem localCorrection_zero (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) :
    localCorrection v W 0 = 0 := by
  simp [localCorrection, localTateSeriesTerm, logDuplicationRatio_zero]

private theorem localCorrection_eq_zero_of_logDuplicationRatio_eq_zero
    {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K} (P : W.toAffine.Point)
    (h : ∀ Q : W.toAffine.Point, logDuplicationRatio v W Q = 0) :
    localCorrection v W P = 0 := by
  simp [localCorrection, localTateSeriesTerm, h]

/-- The model-dependent local summand of the relative Néron–Tate height,
halved as in `numberFieldNeronTateHeight`. For Core's normalized `Place.abv`
this is half of Müller–Stoll's local height, before multiplying by the place
weight. For a Mathlib finite-place absolute value the local degree is already
absorbed: that value is the local degree times the normalized summand.
By Müller–Stoll Remark 3.1, the normalized summand away from the identity is
Silverman's local height plus `log |Δ|_v / 12`. The value at the identity is
the zero convention, not an assertion of continuity at the pole. -/
def localNumberFieldNeronTateHeight (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (⨆ j, v (P.xRep j)) +
    ∑' n : ℕ, localTateSeriesTerm v W P n)

private theorem localNumberFieldNeronTateHeight_eq (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight v W P =
      (1 / 2 : ℝ) * (Real.log (radius v P.xRep) + localCorrection v W P) := rfl

end Iteration

private theorem radius_abv_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : AbsoluteValue K ℝ) (d : ℕ) (h : ∀ x, v x ^ d = w x) (X : ι → K) :
    radius w X = radius v X ^ d := by
  calc
    radius w X = radius v (fun i ↦ X i ^ d) := by simp only [radius, v.map_pow, h]
    _ = radius v X ^ d := radius_pow v X d

private theorem logDuplicationRatio_abv_pow (v w : AbsoluteValue K ℝ) (d : ℕ)
    (h : ∀ x, v x ^ d = w x) (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    (d : ℝ) * logDuplicationRatio v W P = logDuplicationRatio w W P := by
  simp only [logDuplicationRatio_eq, radius_abv_pow v w d h, Real.log_pow]
  ring

/-- Raising an absolute value to an integral power scales its local height by that power.
The hypothesis requires that the resulting function is itself an absolute value. -/
theorem localNumberFieldNeronTateHeight_abv_pow [DecidableEq K] (v w : AbsoluteValue K ℝ) (d : ℕ)
    (h : ∀ x, v x ^ d = w x) (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    (d : ℝ) * localNumberFieldNeronTateHeight v W P = localNumberFieldNeronTateHeight w W P := by
  have hc : localCorrection w W P = (d : ℝ) * localCorrection v W P := by
    unfold localCorrection
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [localTateSeriesTerm, ← logDuplicationRatio_abv_pow v w d h]
    ring
  simp only [localNumberFieldNeronTateHeight_eq, hc, radius_abv_pow v w d h, Real.log_pow]
  ring

private theorem log_radius_xRep (v : AbsoluteValue K ℝ) {W : WeierstrassCurve K}
    (P : W.toAffine.Point) :
    Real.log (radius v P.xRep) = Real.posLog (v (P.xRep 0)) := by
  rw [radius_fin_two, Real.posLog_eq_log_max_one (v.nonneg _)]
  match P with
  | 0 => simp
  | .some .. => simp [max_comm]

/-- If the distortion vanishes along this orbit, the local function is exactly
half the naive local height of the point. -/
theorem localNumberFieldNeronTateHeight_eq_half_logPos_of_tateSeries_zero [DecidableEq K]
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (h : ∀ n, localTateSeriesTerm v W P n = 0) :
    localNumberFieldNeronTateHeight v W P = (1 / 2 : ℝ) * Real.posLog (v (P.xRep 0)) := by
  rw [localNumberFieldNeronTateHeight_eq, log_radius_xRep]
  simp [localCorrection, h]

/-- The extension at the identity is zero; no continuity at the pole is asserted. -/
@[simp]
theorem localNumberFieldNeronTateHeight_zero (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    [DecidableEq K] : localNumberFieldNeronTateHeight v W 0 = 0 := by
  rw [localNumberFieldNeronTateHeight_eq, localCorrection_zero, log_radius_xRep]
  simp

/-- The actual diagonal map gives the dehomogenized Kummer quartics
used by Müller–Stoll in §2, with no scaling or normalization change. -/
theorem logDuplicationRatio_some (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    logDuplicationRatio v W (Point.some x y h) =
      Real.log (max (v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈))
        (v (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))) -
        4 * Real.log (max (v x) 1) := by
  rw [logDuplicationRatio_eq_log_radius_duplicationLift, duplicationLift_eq,
    radius_fin_two, radius_fin_two]
  simp

private theorem logDuplicationRatio_eq_double_sub {W : WeierstrassCurve K} [DecidableEq K]
    (P : W.toAffine.Point) :
    ∃ t : K, t ≠ 0 ∧ ∀ v : AbsoluteValue K ℝ,
      logDuplicationRatio v W P = Real.log (v t) +
        Real.log (radius v ((2 : ℕ) • P).xRep) - 4 * Real.log (radius v P.xRep) := by
  obtain ⟨t, ht, h⟩ := duplicationLift_eq_smul_xRep P
  refine ⟨t, ht, fun v ↦ ?_⟩
  rw [logDuplicationRatio_eq_log_radius_duplicationLift, h,
    logRadius_smul v ht (((2 : ℕ) • P).xRep_ne_zero)]

section NumberField

variable [NumberField K]

open NumberField Filter Topology

private def placeSum (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∑ v : InfinitePlace K, (v.mult : ℝ) * f v.val) +
    ∑ᶠ v : FinitePlace K, f v.val

private theorem placeSum_add (f g : AbsoluteValue K ℝ → ℝ)
    (hf : Function.HasFiniteSupport (fun v : FinitePlace K ↦ f v.val))
    (hg : Function.HasFiniteSupport (fun v : FinitePlace K ↦ g v.val)) :
    placeSum (fun v ↦ f v + g v) = placeSum f + placeSum g := by
  unfold placeSum
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem placeSum_sub (f g : AbsoluteValue K ℝ → ℝ)
    (hf : Function.HasFiniteSupport (fun v : FinitePlace K ↦ f v.val))
    (hg : Function.HasFiniteSupport (fun v : FinitePlace K ↦ g v.val)) :
    placeSum (fun v ↦ f v - g v) = placeSum f - placeSum g := by
  unfold placeSum
  rw [finsum_sub_distrib hf hg]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem placeSum_mul (a : ℝ) (f : AbsoluteValue K ℝ → ℝ) :
    placeSum (fun v ↦ a * f v) = a * placeSum f := by
  unfold placeSum
  rw [mul_add, Finset.mul_sum, mul_finsum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v _ ↦ by ring) rfl

private theorem finiteSupport_mul_left (a : ℝ) {f : FinitePlace K → ℝ}
    (hf : f.HasFiniteSupport) : (fun v ↦ a * f v).HasFiniteSupport :=
  hf.fun_comp (g := fun x ↦ a * x) (mul_zero a)

private theorem finiteSupport_logAbs {a : K} (ha : a ≠ 0) :
    (fun v : FinitePlace K ↦ Real.log (v a)).HasFiniteSupport :=
  (FinitePlace.hasFiniteMulSupport ha).subset (fun v h ↦ fun hv ↦ h (by simp [hv]))

private theorem placeSum_eq_coreWeighted (f : AbsoluteValue K ℝ → ℝ)
    (hs : Function.HasFiniteSupport (fun v : Place K ↦ f v.abv))
    (hd : ∀ v : FinPlace K, (v.deg : ℝ) * f v.abv = f v.mathlib.val) :
    placeSum f = (Module.finrank ℚ K : ℝ) * ∑ᶠ v : Place K, v.weight * f v.abv := by
  have hprod : Function.HasFiniteSupport (fun v : Place K ↦ (v.deg : ℝ) * f v.abv) :=
    hs.subset (fun v hv h ↦ hv (by simp [h]))
  have hfin : (∑ᶠ v : FinPlace K, f v.mathlib.val) = ∑ᶠ v : FinitePlace K, f v.val :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v ↦ f v.val)
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  calc
    placeSum f = ∑ᶠ v : Place K, (v.deg : ℝ) * f v.abv := by
      rw [Place.finsum_split hprod]
      simp only [placeSum, Place.deg_inf, Place.abv_inf, Place.deg_fin, Place.abv_fin, hd, hfin]
    _ = (Module.finrank ℚ K : ℝ) * ∑ᶠ v : Place K, v.weight * f v.abv := by
      rw [mul_finsum]
      apply finsum_congr
      intro v
      rw [Place.weight]
      field_simp [hn]

private theorem placeSum_logAbs (a : K) :
    placeSum (fun v : AbsoluteValue K ℝ ↦ Real.log (v a)) = 0 := by
  rw [placeSum_eq_coreWeighted _ (Place.hasFiniteSupport_log a), Place.product_formula, mul_zero]
  intro v
  change (v.deg : ℝ) * Real.log (v.abv a) = Real.log (v.mathlib a)
  rw [← v.abv_pow_deg a, Real.log_pow]

private theorem finiteSupport_logRadius_xRep {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    (fun v : FinitePlace K ↦ Real.log (radius v.val P.xRep)).HasFiniteSupport := by
  simp_rw [log_radius_xRep]
  by_cases h0 : P.xRep 0 = 0
  · simp [h0, Function.HasFiniteSupport]
  · apply (FinitePlace.hasFiniteMulSupport h0).subset
    intro v h hv
    apply h
    change v.val (P.xRep 0) = 1 at hv
    change Real.posLog (v.val (P.xRep 0)) = 0
    rw [hv, Real.posLog_one]

private theorem placeSum_logRadius_xRep {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    placeSum (fun v ↦ Real.log (radius v P.xRep)) = P.naiveHeight := by
  simp only [placeSum, log_radius_xRep, Point.naiveHeight_eq_logHeight₁, NumberField.logHeight₁_eq,
    InfinitePlace.coe_apply, FinitePlace.coe_apply]

variable [DecidableEq K]

private theorem placeSum_logDuplicationRatio {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    placeSum (fun v ↦ logDuplicationRatio v W P) =
      ((2 : ℕ) • P).naiveHeight - 4 * P.naiveHeight := by
  obtain ⟨t, ht, h⟩ := logDuplicationRatio_eq_double_sub P
  simp_rw [h]
  rw [placeSum_sub _ _ (Function.HasFiniteSupport.add (finiteSupport_logAbs ht)
      (finiteSupport_logRadius_xRep ((2 : ℕ) • P)))
      (finiteSupport_mul_left _ (finiteSupport_logRadius_xRep P)),
    placeSum_add _ _ (finiteSupport_logAbs ht) (finiteSupport_logRadius_xRep ((2 : ℕ) • P)),
    placeSum_mul, placeSum_logAbs t, zero_add, placeSum_logRadius_xRep, placeSum_logRadius_xRep]

private theorem localCorrection_support {W : WeierstrassCurve K} [W.IsElliptic]
    (P : W.toAffine.Point) :
    (fun v : FinitePlace K ↦ localCorrection v.val W P).HasFiniteSupport := by
  obtain ⟨S, hS⟩ := logDuplicationRatio_finiteException W
  exact S.finite_toSet.subset (fun v hv ↦ by
    by_contra h
    exact hv (localCorrection_eq_zero_of_logDuplicationRatio_eq_zero P (hS v h)))

/-- Each local height has finite support among the finite places. -/
theorem hasFiniteSupport_localNumberFieldNeronTateHeight {W : WeierstrassCurve K} [W.IsElliptic]
    (P : W.toAffine.Point) :
    (fun v : FinitePlace K ↦ localNumberFieldNeronTateHeight v.val W P).HasFiniteSupport :=
  finiteSupport_mul_left _
    (Function.HasFiniteSupport.add (finiteSupport_logRadius_xRep P) (localCorrection_support P))

omit [DecidableEq K] in
private theorem placeSum_eq_of_zero_outside (f : AbsoluteValue K ℝ → ℝ)
    {S : Finset (FinitePlace K)} (h : ∀ v ∉ S, f v.val = 0) :
    placeSum f = (∑ v : InfinitePlace K, (v.mult : ℝ) * f v.val) + ∑ v ∈ S, f v.val := by
  unfold placeSum
  rw [finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (h v hn)

private def scaledNaive {W : WeierstrassCurve K} (P : W.toAffine.Point) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n * ((2 ^ n) • P).naiveHeight

private theorem placeSum_localTateSeriesTerm {W : WeierstrassCurve K}
    (P : W.toAffine.Point) (n : ℕ) :
    placeSum (fun v ↦ localTateSeriesTerm v W P n) = scaledNaive P (n + 1) - scaledNaive P n := by
  simp only [localTateSeriesTerm, scaledNaive]
  rw [placeSum_mul, placeSum_logDuplicationRatio]
  have h : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n) • P) := by
    rw [pow_succ, mul_nsmul]
  rw [h]
  simp only [pow_succ]
  ring

private theorem sum_placeSum_localTateSeriesTerm {W : WeierstrassCurve K}
    (P : W.toAffine.Point) (n : ℕ) :
    (∑ j ∈ Finset.range n, placeSum (fun v ↦ localTateSeriesTerm v W P j)) =
      scaledNaive P n - P.naiveHeight := by
  induction n with
  | zero => simp [scaledNaive]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, placeSum_localTateSeriesTerm]
    ring

-- Only the fixed finite exceptional set participates in the finite/infinite sum exchange.
private theorem placeSum_comm_partial_sum {W : WeierstrassCurve K}
    (P : W.toAffine.Point) (n : ℕ) {S : Finset (FinitePlace K)}
    (hS : ∀ v ∉ S, ∀ P : W.toAffine.Point, logDuplicationRatio v.val W P = 0) :
    placeSum (fun v ↦ ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j) =
      ∑ j ∈ Finset.range n, placeSum (fun v ↦ localTateSeriesTerm v W P j) := by
  have hzero (v : FinitePlace K) (hv : v ∉ S) (j : ℕ) :
      localTateSeriesTerm v.val W P j = 0 := by simp [localTateSeriesTerm, hS v hv]
  rw [placeSum_eq_of_zero_outside _ (S := S) (fun v hv ↦ by simp [hzero v hv])]
  have hterm (j : ℕ) := placeSum_eq_of_zero_outside (fun v ↦ localTateSeriesTerm v W P j)
    (S := S) (fun v hv ↦ hzero v hv j)
  simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

private theorem tendsto_placeSum_partial_sum {W : WeierstrassCurve K} [W.IsElliptic]
    (P : W.toAffine.Point) {S : Finset (FinitePlace K)}
    (hS : ∀ v ∉ S, ∀ P : W.toAffine.Point, logDuplicationRatio v.val W P = 0) :
    Tendsto (fun n ↦ placeSum (fun v ↦ ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j))
      atTop (𝓝 (placeSum (fun v ↦ localCorrection v W P))) := by
  have hterm (v : AbsoluteValue K ℝ) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j)
        atTop (𝓝 (localCorrection v W P)) :=
    (summable_localTateSeriesTerm v W P).hasSum.tendsto_sum_nat
  have hcorr := placeSum_eq_of_zero_outside (fun v ↦ localCorrection v W P) (S := S)
    (fun v hv ↦ localCorrection_eq_zero_of_logDuplicationRatio_eq_zero P (hS v hv))
  have hpart (n : ℕ) :=
    placeSum_eq_of_zero_outside (fun v ↦ ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j)
      (S := S) (fun v hv ↦ by simp [localTateSeriesTerm, hS v hv])
  rw [hcorr]
  simp_rw [hpart]
  exact (tendsto_finsetSum _ (fun v _ ↦ (hterm v.val).const_mul (v.mult : ℝ))).add
    (tendsto_finsetSum _ (fun v _ ↦ hterm v.val))

private theorem numberFieldNeronTateHeight_eq_placeSum (W : WeierstrassCurve K)
    [W.IsElliptic] (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W P = placeSum (fun v ↦ localNumberFieldNeronTateHeight v W P) := by
  obtain ⟨S, hS⟩ := logDuplicationRatio_finiteException W
  have hC := tendsto_placeSum_partial_sum P hS
  simp_rw [placeSum_comm_partial_sum P _ hS, sum_placeSum_localTateSeriesTerm P] at hC
  have hlim : Tendsto (scaledNaive P) atTop (𝓝 (2 * numberFieldNeronTateHeight W P)) := by
    change Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ)^n * ((2 ^ n) • P).naiveHeight)
      atTop (𝓝 (2 * numberFieldNeronTateHeight W P))
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      using (tendsto_numberFieldNeronTateHeight W P).const_mul (2 : ℝ)
  have heq := tendsto_nhds_unique (hlim.sub_const P.naiveHeight) hC
  simp only [localNumberFieldNeronTateHeight_eq]
  rw [placeSum_mul, placeSum_add _ _ (finiteSupport_logRadius_xRep P) (localCorrection_support P),
    placeSum_logRadius_xRep]
  linarith

/-- Tate's local decomposition of the relative canonical height for the divisor `(O)`.
Complex places occur with multiplicity two; the finite-place absolute values
are those of Mathlib's product formula, so no extra local-degree factor is needed. -/
theorem numberFieldNeronTateHeight_eq_sum_local (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W P =
      (∑ v : InfinitePlace K, (v.mult : ℝ) * localNumberFieldNeronTateHeight v.val W P) +
        ∑ᶠ v : FinitePlace K, localNumberFieldNeronTateHeight v.val W P :=
  numberFieldNeronTateHeight_eq_placeSum W P

private theorem localHeight_finDegree (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (v : FinPlace K) :
    (v.deg : ℝ) * localNumberFieldNeronTateHeight v.abv W P =
      localNumberFieldNeronTateHeight v.mathlib.val W P :=
  localNumberFieldNeronTateHeight_abv_pow v.abv v.mathlib.val v.deg v.abv_pow_deg W P

/-- The model-dependent local height has finite support on Core's normalized places. -/
theorem hasFiniteSupport_localNumberFieldNeronTateHeight_places {W : WeierstrassCurve K}
    [W.IsElliptic] (P : W.toAffine.Point) :
    (fun v : Place K ↦ localNumberFieldNeronTateHeight v.abv W P).HasFiniteSupport := by
  apply Filter.eventually_cofinite.mp
  rw [Place.eventually_iff_fin, Filter.eventually_cofinite]
  have hbase : {v : FinitePlace K | localNumberFieldNeronTateHeight v.val W P ≠ 0}.Finite :=
    hasFiniteSupport_localNumberFieldNeronTateHeight P
  refine (hbase.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v hv h
  change localNumberFieldNeronTateHeight (FinPlace.abv v) W P ≠ 0 at hv
  change localNumberFieldNeronTateHeight (FinPlace.mathlib v).val W P = 0 at h
  apply hv
  have hd : (FinPlace.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (FinPlace.deg_pos v).ne'
  exact (mul_eq_zero.mp ((localHeight_finDegree W P v).trans h)).resolve_left hd

/-- Equation (3.2) of Müller–Stoll in their place normalization, divided by
two to match Core's canonical height for the divisor `(O)`. -/
theorem numberFieldNeronTateHeight_div_degree_eq_sum_places (W : WeierstrassCurve K)
    [W.IsElliptic] (P : W.toAffine.Point) :
    numberFieldNeronTateHeight W P / (Module.finrank ℚ K : ℝ) =
      ∑ᶠ v : Place K, v.weight * localNumberFieldNeronTateHeight v.abv W P := by
  rw [numberFieldNeronTateHeight_eq_placeSum,
    placeSum_eq_coreWeighted _ (hasFiniteSupport_localNumberFieldNeronTateHeight_places P)
      (localHeight_finDegree W P)]
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  field_simp [hn]

/-- Local expansion of the polarization used by the BSD height matrix.
The summands polarize the model-dependent local heights with their zero
extension at the identity; they are not independently normalized local
Néron pairings. -/
theorem numberFieldNeronTatePairing_eq_sum_local (W : WeierstrassCurve K) [W.IsElliptic]
    (P Q : W.toAffine.Point) :
    numberFieldNeronTatePairing W P Q =
      (∑ v : InfinitePlace K, (v.mult : ℝ) *
        (localNumberFieldNeronTateHeight v.val W (P + Q) -
          localNumberFieldNeronTateHeight v.val W P - localNumberFieldNeronTateHeight v.val W Q)) +
      ∑ᶠ v : FinitePlace K, (localNumberFieldNeronTateHeight v.val W (P + Q) -
        localNumberFieldNeronTateHeight v.val W P - localNumberFieldNeronTateHeight v.val W Q) := by
  change numberFieldNeronTatePairing W P Q = placeSum (fun v ↦
    localNumberFieldNeronTateHeight v W (P + Q) - localNumberFieldNeronTateHeight v W P -
      localNumberFieldNeronTateHeight v W Q)
  rw [numberFieldNeronTatePairing, numberFieldNeronTateHeight_eq_placeSum,
    numberFieldNeronTateHeight_eq_placeSum, numberFieldNeronTateHeight_eq_placeSum,
    placeSum_sub _ _ (Function.HasFiniteSupport.sub (hasFiniteSupport_localNumberFieldNeronTateHeight (P + Q))
      (hasFiniteSupport_localNumberFieldNeronTateHeight P))
      (hasFiniteSupport_localNumberFieldNeronTateHeight Q),
    placeSum_sub _ _ (hasFiniteSupport_localNumberFieldNeronTateHeight (P + Q))
      (hasFiniteSupport_localNumberFieldNeronTateHeight P)]

end NumberField

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
