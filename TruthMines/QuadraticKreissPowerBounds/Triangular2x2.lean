import TruthMines.QuadraticKreissPowerBounds.Defs

/-!
# Two-Dimensional Euclidean Upper-Triangular Operators and Square-Zero Extremizers

This module develops the concrete operator toolkit on `EuclideanSpace ℂ (Fin 2)` needed for the
sharp quadratic Kreiss power bound:

- `upperTriOp u v w` and `squareZeroOp b`, together with their algebra, power (via `dividedDiff`),
  spectrum, and resolvent formulas;
- the exact `2 × 2` Euclidean operator-norm characterization `opNorm_upperTriOp_le_iff` (Eq. (1));
- explicit `2 × 2` unitary Schur triangularization `exists_schur_upperTriOp` with `‖c‖ ≤ ‖a‖`;
- exact power supremum and Kreiss constant formulas for the square-zero extremizer `squareZeroOp b`.
-/

set_option autoImplicit false

open scoped ENNReal

namespace TruthMines.QuadraticKreissPowerBounds

section Coordinates

private noncomputable def mk2 (x y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp] private theorem mk2_zero (x y : ℂ) : mk2 x y 0 = x := rfl
@[simp] private theorem mk2_one (x y : ℂ) : mk2 x y 1 = y := rfl

private theorem eq_of_coords2 {x y : EuclideanSpace ℂ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem norm_sq_fin2 (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

private noncomputable def e0 : EuclideanSpace ℂ (Fin 2) := mk2 1 0
private noncomputable def e1 : EuclideanSpace ℂ (Fin 2) := mk2 0 1

private theorem norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp [e0]
  nlinarith [norm_nonneg e0]

private theorem norm_e1 : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]
    simp [e1]
  nlinarith [norm_nonneg e1]

private theorem decomp_fin2 (x : EuclideanSpace ℂ (Fin 2)) :
    x = x 0 • e0 + x 1 • e1 := by
  refine eq_of_coords2 ?_ ?_ <;> simp [e0, e1]

end Coordinates

section UpperTriOp

/-- The `2 × 2` upper-triangular bounded linear operator on `EuclideanSpace ℂ (Fin 2)` sending
`(x₀, x₁)` to `(u * x₀ + v * x₁, w * x₁)`. -/
noncomputable def upperTriOp (u v w : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x => mk2 (u * x 0 + v * x 1) (w * x 1)
      map_add' := fun x y => by
        refine eq_of_coords2 ?_ ?_ <;> simp only [mk2_zero, mk2_one, PiLp.add_apply] <;> ring
      map_smul' := fun α x => by
        refine eq_of_coords2 ?_ ?_ <;>
          simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
    (‖u‖ + ‖v‖ + ‖w‖)
    (fun x => by
      have hx0 : ‖x 0‖ ≤ ‖x‖ := by
        have hsq := norm_sq_fin2 x
        nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
      have hx1 : ‖x 1‖ ≤ ‖x‖ := by
        have hsq := norm_sq_fin2 x
        nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
      have h0 : ‖u * x 0 + v * x 1‖ ≤ (‖u‖ + ‖v‖) * ‖x‖ := by
        calc ‖u * x 0 + v * x 1‖ ≤ ‖u * x 0‖ + ‖v * x 1‖ := norm_add_le _ _
          _ = ‖u‖ * ‖x 0‖ + ‖v‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖u‖ * ‖x‖ + ‖v‖ * ‖x‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hx0 (norm_nonneg u))
                (mul_le_mul_of_nonneg_left hx1 (norm_nonneg v))
          _ = (‖u‖ + ‖v‖) * ‖x‖ := by ring
      have h1 : ‖w * x 1‖ ≤ ‖w‖ * ‖x‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hx1 (norm_nonneg w)
      have hsq : ‖mk2 (u * x 0 + v * x 1) (w * x 1)‖ ^ 2 ≤ ((‖u‖ + ‖v‖ + ‖w‖) * ‖x‖) ^ 2 := by
        rw [norm_sq_fin2, mk2_zero, mk2_one]
        have hsum : ‖u * x 0 + v * x 1‖ + ‖w * x 1‖ ≤ (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖ := by linarith
        nlinarith [norm_nonneg (u * x 0 + v * x 1), norm_nonneg (w * x 1),
          mul_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖ + ‖w‖) (norm_nonneg x)]
      have hnonneg : 0 ≤ (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖ := by positivity
      change ‖mk2 (u * x 0 + v * x 1) (w * x 1)‖ ≤ (‖u‖ + ‖v‖ + ‖w‖) * ‖x‖
      nlinarith [norm_nonneg (mk2 (u * x 0 + v * x 1) (w * x 1))])

@[simp]
theorem upperTriOp_apply_zero (u v w : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTriOp u v w x 0 = u * x 0 + v * x 1 := rfl

@[simp]
theorem upperTriOp_apply_one (u v w : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTriOp u v w x 1 = w * x 1 := rfl

@[simp]
theorem upperTriOp_zero : upperTriOp 0 0 0 = 0 := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_ <;> simp

@[simp]
theorem upperTriOp_one : upperTriOp 1 0 1 = 1 := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_ <;> simp

@[simp]
theorem upperTriOp_mul (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    upperTriOp u₁ v₁ w₁ * upperTriOp u₂ v₂ w₂ =
      upperTriOp (u₁ * u₂) (u₁ * v₂ + v₁ * w₂) (w₁ * w₂) := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_
  · simp only [mul_apply_eq_comp, upperTriOp_apply_zero, upperTriOp_apply_one]
    ring
  · simp only [mul_apply_eq_comp, upperTriOp_apply_one]
    ring

@[simp]
theorem upperTriOp_add (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    upperTriOp u₁ v₁ w₁ + upperTriOp u₂ v₂ w₂ =
      upperTriOp (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_
  · simp only [add_apply, PiLp.add_apply, upperTriOp_apply_zero]
    ring
  · simp only [add_apply, PiLp.add_apply, upperTriOp_apply_one]
    ring

@[simp]
theorem upperTriOp_sub (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    upperTriOp u₁ v₁ w₁ - upperTriOp u₂ v₂ w₂ =
      upperTriOp (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_
  · simp only [sub_apply, PiLp.sub_apply, upperTriOp_apply_zero]
    ring
  · simp only [sub_apply, PiLp.sub_apply, upperTriOp_apply_one]
    ring

@[simp]
theorem upperTriOp_smul (α u v w : ℂ) :
    α • upperTriOp u v w = upperTriOp (α * u) (α * v) (α * w) := by
  refine ContinuousLinearMap.ext fun x => eq_of_coords2 ?_ ?_
  · simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, upperTriOp_apply_zero]
    ring
  · simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, upperTriOp_apply_one]
    ring

@[simp]
theorem upperTriOp_algebraMap (z : ℂ) :
    algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z =
      upperTriOp z 0 z := by
  rw [Algebra.algebraMap_eq_smul_one, ← upperTriOp_one, upperTriOp_smul]
  simp

theorem upperTriOp_pow (a b c : ℂ) (k : ℕ) :
    upperTriOp a b c ^ k = upperTriOp (a ^ k) (b * dividedDiff a c k) (c ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ih, upperTriOp_mul, dividedDiff_succ, pow_succ', pow_succ']
    congr 1
    ring

/-- The `2 × 2` square-zero upper-triangular operator `[[0, b], [0, 0]]`. -/
noncomputable def squareZeroOp (b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  upperTriOp 0 b 0

end UpperTriOp

section ResolventAndSpectrum

private theorem upperTriOp_sub_mul_resolvent {a b c z : ℂ} (ha : z ≠ a) (hc : z ≠ c) :
    (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z -
        upperTriOp a b c) *
      upperTriOp (z - a)⁻¹ (b / ((z - a) * (z - c))) (z - c)⁻¹ = 1 := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr ha
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hc
  rw [upperTriOp_algebraMap, upperTriOp_sub, upperTriOp_mul, ← upperTriOp_one]
  congr 1
  · exact mul_inv_cancel₀ hza
  · field_simp [hza, hzc]
    ring
  · exact mul_inv_cancel₀ hzc

private theorem upperTriOp_resolvent_mul_sub {a b c z : ℂ} (ha : z ≠ a) (hc : z ≠ c) :
    upperTriOp (z - a)⁻¹ (b / ((z - a) * (z - c))) (z - c)⁻¹ *
      (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z -
        upperTriOp a b c) = 1 := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr ha
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hc
  rw [upperTriOp_algebraMap, upperTriOp_sub, upperTriOp_mul, ← upperTriOp_one]
  congr 1
  · exact inv_mul_cancel₀ hza
  · field_simp [hza, hzc]
    ring
  · exact inv_mul_cancel₀ hzc

/-- Every `z ∉ {a, c}` belongs to the resolvent set of `upperTriOp a b c`. -/
theorem mem_resolventSet_upperTriOp {a b c z : ℂ} (ha : z ≠ a) (hc : z ≠ c) :
    z ∈ resolventSet ℂ (upperTriOp a b c) :=
  ⟨⟨algebraMap ℂ _ z - upperTriOp a b c,
      upperTriOp (z - a)⁻¹ (b / ((z - a) * (z - c))) (z - c)⁻¹,
      upperTriOp_sub_mul_resolvent ha hc,
      upperTriOp_resolvent_mul_sub ha hc⟩, rfl⟩

/-- Explicit resolvent formula for `upperTriOp a b c` at `z ∉ {a, c}`. -/
theorem resolvent_upperTriOp {a b c z : ℂ} (ha : z ≠ a) (hc : z ≠ c) :
    resolvent (upperTriOp a b c) z =
      upperTriOp (z - a)⁻¹ (b / ((z - a) * (z - c))) (z - c)⁻¹ :=
  TruthMines.Core.ringInverse_eq_of_mul_eq_one
    (upperTriOp_sub_mul_resolvent ha hc)
    (upperTriOp_resolvent_mul_sub ha hc)

/-- The top-left diagonal entry `a` lies in `spectrum ℂ (upperTriOp a b c)`. -/
theorem mem_spectrum_upperTriOp_left (a b c : ℂ) :
    a ∈ spectrum ℂ (upperTriOp a b c) := by
  refine TruthMines.Core.mem_spectrum_of_eigenvector (upperTriOp a b c) (v := e0) ?_ ?_
  · intro h
    have h0 : e0 0 = 0 := by rw [h]; rfl
    simp [e0] at h0
  · refine eq_of_coords2 ?_ ?_ <;> simp [e0]

/-- The bottom-right diagonal entry `c` lies in `spectrum ℂ (upperTriOp a b c)`. -/
theorem mem_spectrum_upperTriOp_right (a b c : ℂ) :
    c ∈ spectrum ℂ (upperTriOp a b c) := by
  by_cases hac : a = c
  · subst hac
    exact mem_spectrum_upperTriOp_left a b a
  · let v : EuclideanSpace ℂ (Fin 2) := mk2 b (c - a)
    refine TruthMines.Core.mem_spectrum_of_eigenvector (upperTriOp a b c) (v := v) ?_ ?_
    · intro h
      have h1 : v 1 = 0 := by rw [h]; rfl
      simp only [v, mk2_one, sub_eq_zero] at h1
      exact hac h1.symm
    · refine eq_of_coords2 ?_ ?_
      · simp only [v, upperTriOp_apply_zero, mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [v, upperTriOp_apply_one, mk2_one, PiLp.smul_apply, smul_eq_mul]

end ResolventAndSpectrum

section ExactNorm

private theorem upperTriOp_sos_identity (u v w x₀ x₁ : ℂ) (L : ℝ) :
    let D : ℝ := L ^ 2 - ‖u‖ ^ 2
    D * (L ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) - ‖u * x₀ + v * x₁‖ ^ 2 - ‖w * x₁‖ ^ 2) =
      ‖(D : ℂ) * x₀ - star u * v * x₁‖ ^ 2 +
        (D * (L ^ 2 - ‖w‖ ^ 2) - L ^ 2 * ‖v‖ ^ 2) * ‖x₁‖ ^ 2 := by
  intro D
  simp only [D, complex_norm_sq_eq, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact Euclidean operator-norm characterization for a `2 × 2` upper-triangular operator
(Eq. (1)): for `0 < L` with `‖u‖ ≤ L` and `‖w‖ ≤ L`, `‖upperTriOp u v w‖ ≤ L` holds if and only
if `L ^ 2 * ‖v‖ ^ 2 ≤ (L ^ 2 - ‖u‖ ^ 2) * (L ^ 2 - ‖w‖ ^ 2)`. -/
theorem opNorm_upperTriOp_le_iff {u v w : ℂ} {L : ℝ}
    (hL : 0 < L) (hu : ‖u‖ ≤ L) (hw : ‖w‖ ≤ L) :
    ‖upperTriOp u v w‖ ≤ L ↔ L ^ 2 * ‖v‖ ^ 2 ≤ (L ^ 2 - ‖u‖ ^ 2) * (L ^ 2 - ‖w‖ ^ 2) := by
  have hnorm_iff : ‖upperTriOp u v w‖ ≤ L ↔
      ∀ x₀ x₁ : ℂ, 0 ≤ L ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) - ‖u * x₀ + v * x₁‖ ^ 2 - ‖w * x₁‖ ^ 2 := by
    rw [ContinuousLinearMap.opNorm_le_iff hL.le]
    constructor
    · intro h x₀ x₁
      have hx := h (mk2 x₀ x₁)
      have hsq : ‖upperTriOp u v w (mk2 x₀ x₁)‖ ^ 2 ≤ (L * ‖mk2 x₀ x₁‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx 2
      rw [mul_pow, norm_sq_fin2, norm_sq_fin2, upperTriOp_apply_zero, upperTriOp_apply_one,
        mk2_zero, mk2_one] at hsq
      linarith
    · intro h x
      have hx := h (x 0) (x 1)
      have hsq : ‖upperTriOp u v w x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
        rw [mul_pow, norm_sq_fin2, norm_sq_fin2, upperTriOp_apply_zero, upperTriOp_apply_one]
        linarith
      nlinarith [norm_nonneg (upperTriOp u v w x), mul_nonneg hL.le (norm_nonneg x)]
  rw [hnorm_iff]
  rcases lt_or_eq_of_le hu with hult | hueq
  · set D : ℝ := L ^ 2 - ‖u‖ ^ 2
    have hDpos : 0 < D := by
      dsimp only [D]
      nlinarith [norm_nonneg u]
    constructor
    · intro h
      have hx := h (star u * v) (D : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hDpos.le] at hx
      have hid := upperTriOp_sos_identity u v w (star u * v) (D : ℂ) L
      dsimp only at hid
      have hzero : (D : ℂ) * (star u * v) - star u * v * (D : ℂ) = 0 := by ring
      rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
        Complex.norm_real, Real.norm_of_nonneg hDpos.le] at hid
      have hmul : 0 ≤ (D * (L ^ 2 - ‖w‖ ^ 2) - L ^ 2 * ‖v‖ ^ 2) * D ^ 2 := by
        rw [← hid]
        exact mul_nonneg hDpos.le hx
      have hD2pos : 0 < D ^ 2 := sq_pos_of_pos hDpos
      have hge : 0 ≤ D * (L ^ 2 - ‖w‖ ^ 2) - L ^ 2 * ‖v‖ ^ 2 :=
        nonneg_of_mul_nonneg_left hmul hD2pos
      linarith
    · intro h x₀ x₁
      have hid := upperTriOp_sos_identity u v w x₀ x₁ L
      dsimp only at hid
      have hrhs : 0 ≤ D * (L ^ 2 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) - ‖u * x₀ + v * x₁‖ ^ 2 - ‖w * x₁‖ ^ 2) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hrhs hDpos
  · have hD0 : L ^ 2 - ‖u‖ ^ 2 = 0 := by rw [hueq]; ring
    rw [hD0, zero_mul]
    constructor
    · intro h
      by_contra hgt
      push Not at hgt
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
      have hv2 : 0 < ‖v‖ ^ 2 := pos_of_mul_pos_right hgt hL2.le
      have hv_ne : ‖v‖ ≠ 0 := by
        intro hv0
        rw [hv0] at hv2
        norm_num at hv2
      let t : ℝ := (L ^ 2 + 1) / (2 * L ^ 2 * ‖v‖ ^ 2)
      have ht_pos : 0 < t := by positivity
      have ht_val : 2 * t * L ^ 2 * ‖v‖ ^ 2 = L ^ 2 + 1 := by
        dsimp only [t]
        field_simp [hL.ne', hv_ne]
      have hx := h ((t : ℂ) * (star u * v)) (1 : ℂ)
      have hx0_norm : ‖(t : ℂ) * (star u * v)‖ ^ 2 = t ^ 2 * L ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hueq]
        ring
      have hsum_eq : u * ((t : ℂ) * (star u * v)) + v * (1 : ℂ) =
          (((t * L ^ 2 + 1 : ℝ) : ℂ)) * v := by
        calc u * ((t : ℂ) * (star u * v)) + v * (1 : ℂ)
            = ((t : ℂ) * (u * star u) + 1) * v := by ring
          _ = (((t * L ^ 2 + 1 : ℝ) : ℂ)) * v := by
              rw [complex_mul_star_self, hueq]
              push_cast
              ring
      have hsum_norm : ‖u * ((t : ℂ) * (star u * v)) + v * (1 : ℂ)‖ ^ 2 =
          (t * L ^ 2 + 1) ^ 2 * ‖v‖ ^ 2 := by
        rw [hsum_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ t * L ^ 2 + 1)]
        ring
      rw [hx0_norm, hsum_norm, norm_one, one_pow, mul_one] at hx
      nlinarith [sq_nonneg ‖w‖]
    · intro h x₀ x₁
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
      have hv2_zero : ‖v‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h hL2) (sq_nonneg _)
      have hv0 : ‖v‖ = 0 := sq_eq_zero_iff.mp hv2_zero
      have hv : v = 0 := norm_eq_zero.mp hv0
      rw [hv, zero_mul, add_zero, norm_mul, norm_mul, mul_pow, mul_pow, hueq]
      have hw2 : ‖w‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg w]
      nlinarith [sq_nonneg ‖x₀‖, sq_nonneg ‖x₁‖]

end ExactNorm

section Schur2x2

private theorem exists_sq_eq_complex (d : ℂ) : ∃ δ : ℂ, δ ^ 2 = d := by
  let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C d
  have hdeg : p.degree ≠ 0 := by
    have hp : p.degree = (2 : ℕ) := Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) d
    rw [hp]
    simp
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨δ, ?_⟩
  have h0 : δ ^ 2 - d = 0 := by
    simpa [p, Polynomial.IsRoot] using hδ
  exact sub_eq_zero.mp h0

private noncomputable def unitary2x2 (α β : ℂ) (hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun y := mk2 (star α * y 0 + star β * y 1) (-β * y 0 + α * y 1)
  invFun x := mk2 (α * x 0 - star β * x 1) (β * x 0 + star α * x 1)
  left_inv y := by
    have hc : star α * α + star β * β = 1 := by
      rw [complex_star_mul_self, complex_star_mul_self]
      exact_mod_cast hunit
    refine eq_of_coords2 ?_ ?_ <;> simp only [mk2_zero, mk2_one]
    · linear_combination y 0 * hc
    · linear_combination y 1 * hc
  right_inv x := by
    have hc : star α * α + star β * β = 1 := by
      rw [complex_star_mul_self, complex_star_mul_self]
      exact_mod_cast hunit
    refine eq_of_coords2 ?_ ?_ <;> simp only [mk2_zero, mk2_one]
    · linear_combination x 0 * hc
    · linear_combination x 1 * hc
  map_add' x y := by
    refine eq_of_coords2 ?_ ?_ <;> simp only [mk2_zero, mk2_one, PiLp.add_apply] <;> ring
  map_smul' c x := by
    refine eq_of_coords2 ?_ ?_ <;>
      simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  norm_map' y := by
    have hsq : ‖mk2 (star α * y 0 + star β * y 1) (-β * y 0 + α * y 1)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_fin2, norm_sq_fin2, mk2_zero, mk2_one]
      have hre : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
        simpa [complex_norm_sq_eq] using hunit
      simp only [complex_norm_sq_eq, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      linear_combination ((y 0).re ^ 2 + (y 0).im ^ 2 + (y 1).re ^ 2 + (y 1).im ^ 2) * hre
    change ‖mk2 (star α * y 0 + star β * y 1) (-β * y 0 + α * y 1)‖ = ‖y‖
    nlinarith [norm_nonneg (mk2 (star α * y 0 + star β * y 1) (-β * y 0 + α * y 1)),
      norm_nonneg y]

@[simp]
private theorem unitary2x2_apply (α β : ℂ) (hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (y : EuclideanSpace ℂ (Fin 2)) :
    unitary2x2 α β hunit y = mk2 (star α * y 0 + star β * y 1) (-β * y 0 + α * y 1) := rfl

@[simp]
private theorem unitary2x2_symm_apply (α β : ℂ) (hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (x : EuclideanSpace ℂ (Fin 2)) :
    (unitary2x2 α β hunit).symm x = mk2 (α * x 0 - star β * x 1) (β * x 0 + star α * x 1) := rfl

/-- Explicit `2 × 2` unitary Schur triangularization on `EuclideanSpace ℂ (Fin 2)` with diagonal
entries ordered so that `‖c‖ ≤ ‖a‖`. -/
theorem exists_schur_upperTriOp
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ∃ (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) (a b c : ℂ),
      ‖c‖ ≤ ‖a‖ ∧ TruthMines.Core.conjIsometry U A = upperTriOp a b c := by
  let m00 : ℂ := A e0 0
  let m10 : ℂ := A e0 1
  let m01 : ℂ := A e1 0
  let m11 : ℂ := A e1 1
  have hA0 : ∀ x : EuclideanSpace ℂ (Fin 2), A x 0 = m00 * x 0 + m01 * x 1 := by
    intro x
    conv_lhs => rw [decomp_fin2 x]
    simp [m00, m01, mul_comm]
  have hA1 : ∀ x : EuclideanSpace ℂ (Fin 2), A x 1 = m10 * x 0 + m11 * x 1 := by
    intro x
    conv_lhs => rw [decomp_fin2 x]
    simp [m10, m11, mul_comm]
  obtain ⟨δ, hδ⟩ := exists_sq_eq_complex ((m00 - m11) ^ 2 + 4 * m01 * m10)
  let lam1 : ℂ := (m00 + m11 + δ) / 2
  let lam2 : ℂ := (m00 + m11 - δ) / 2
  have hsum12 : lam1 + lam2 = m00 + m11 := by
    dsimp only [lam1, lam2]
    ring
  have hprod12 : lam1 * lam2 = m00 * m11 - m01 * m10 := by
    dsimp only [lam1, lam2]
    linear_combination -hδ / 4
  have hroots : ∃ a c : ℂ, ‖c‖ ≤ ‖a‖ ∧ a + c = m00 + m11 ∧ a * c = m00 * m11 - m01 * m10 := by
    by_cases hle : ‖lam2‖ ≤ ‖lam1‖
    · exact ⟨lam1, lam2, hle, hsum12, hprod12⟩
    · exact ⟨lam2, lam1, le_of_not_ge hle, by rw [add_comm, hsum12], by rw [mul_comm, hprod12]⟩
  obtain ⟨a, c, hca, hsum, hprod⟩ := hroots
  have hchar : (a - m00) * (a - m11) = m01 * m10 := by
    linear_combination a * hsum - hprod
  have heig : ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ A v = a • v := by
    by_cases h1 : m01 ≠ 0 ∨ a - m00 ≠ 0
    · refine ⟨mk2 m01 (a - m00), ?_, ?_⟩
      · intro hv
        have hv0 : m01 = 0 := by simpa [mk2_zero] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hv
        have hv1 : a - m00 = 0 := by simpa [mk2_one] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hv
        exact h1.elim (· hv0) (· hv1)
      · refine eq_of_coords2 ?_ ?_
        · rw [hA0]
          simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul]
          ring
        · rw [hA1]
          simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul]
          linear_combination -hchar
    · push Not at h1
      have hm01 : m01 = 0 := h1.1
      have hm00 : m00 = a := (sub_eq_zero.mp h1.2).symm
      by_cases hm10 : m10 = 0
      · refine ⟨e0, ?_, ?_⟩
        · intro h
          have h0 : e0 0 = 0 := by rw [h]; rfl
          simp [e0] at h0
        · refine eq_of_coords2 ?_ ?_
          · rw [hA0, hm00, hm01]
            simp [e0]
          · rw [hA1, hm10]
            simp [e0]
      · refine ⟨mk2 (a - m11) m10, ?_, ?_⟩
        · intro hv
          have hv1 : m10 = 0 := by simpa [mk2_one] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hv
          exact hm10 hv1
        · refine eq_of_coords2 ?_ ?_
          · rw [hA0, hm00, hm01]
            simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul]
            ring
          · rw [hA1]
            simp only [mk2_zero, mk2_one, PiLp.smul_apply, smul_eq_mul]
            ring
  obtain ⟨v, hv0, hv_eig⟩ := heig
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let u₀ : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ)⁻¹) • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hnv]
  have hu₀_eig : A u₀ = a • u₀ := by
    dsimp only [u₀]
    rw [map_smul, hv_eig, smul_comm]
  let α : ℂ := u₀ 0
  let β : ℂ := u₀ 1
  have hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [hu₀_norm]; norm_num
    rw [← norm_sq_fin2 u₀]
    exact hsq
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := unitary2x2 α β hunit
  have hUsymm_e0 : U.symm e0 = u₀ := by
    refine eq_of_coords2 ?_ ?_ <;> simp [U, e0, α, β]
  have hUe0 : TruthMines.Core.conjIsometry U A e0 = a • e0 := by
    rw [TruthMines.Core.conjIsometry_apply, hUsymm_e0, hu₀_eig, map_smul, ← hUsymm_e0,
      U.apply_symm_apply]
  let b : ℂ := TruthMines.Core.conjIsometry U A e1 0
  let c' : ℂ := TruthMines.Core.conjIsometry U A e1 1
  have hc'_eq : c' = c := by
    have hc_unit : star α * α + star β * β = 1 := by
      rw [complex_star_mul_self, complex_star_mul_self]
      exact_mod_cast hunit
    have ha_val : a = star α * (m00 * α + m01 * β) + star β * (m10 * α + m11 * β) := by
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) hUe0
      simp only [TruthMines.Core.conjIsometry_apply, PiLp.smul_apply, smul_eq_mul,
        e0, mk2_zero, mul_one] at h0
      rw [← h0]
      change (U (A (U.symm e0))) 0 = _
      rw [hUsymm_e0]
      dsimp only [U]
      rw [unitary2x2_apply, mk2_zero, hA0, hA1]
    have hc'_val : c' = -β * (m00 * (-star β) + m01 * star α) +
        α * (m10 * (-star β) + m11 * star α) := by
      change (U (A (U.symm e1))) 1 = _
      have hUsymm_e1 : U.symm e1 = mk2 (-star β) (star α) := by
        refine eq_of_coords2 ?_ ?_ <;> simp [U, e1]
      rw [hUsymm_e1]
      dsimp only [U]
      rw [unitary2x2_apply, mk2_one, hA0, hA1, mk2_zero, mk2_one]
    have htr : a + c' = m00 + m11 := by
      rw [ha_val, hc'_val]
      linear_combination (m00 + m11) * hc_unit
    linear_combination htr - hsum
  refine ⟨U, a, b, c, hca, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : TruthMines.Core.conjIsometry U A x =
      x 0 • TruthMines.Core.conjIsometry U A e0 + x 1 • TruthMines.Core.conjIsometry U A e1 := by
    conv_lhs => rw [decomp_fin2 x]
    rw [map_add, map_smul, map_smul]
  rw [hx, hUe0]
  refine eq_of_coords2 ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, mk2_zero, mul_one,
      upperTriOp_apply_zero, b]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, mk2_one, mul_zero, zero_add,
      upperTriOp_apply_one, ← hc'_eq, c']
    ring

end Schur2x2

section SquareZero

/-- `squareZeroOp b` has square `0`. -/
theorem squareZeroOp_sq (b : ℂ) : squareZeroOp b ^ 2 = 0 := by
  rw [sq, squareZeroOp, upperTriOp_mul]
  simp

/-- Every power `k ≥ 2` of `squareZeroOp b` vanishes. -/
theorem squareZeroOp_pow_eq_zero (b : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    squareZeroOp b ^ k = 0 := by
  rw [← Nat.add_sub_of_le hk, pow_add, squareZeroOp_sq, zero_mul]

/-- The Euclidean operator norm of `squareZeroOp b` equals `‖b‖`. -/
theorem norm_squareZeroOp (b : ℂ) : ‖squareZeroOp b‖ = ‖b‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x => ?_
    have hsq : ‖squareZeroOp b x‖ ^ 2 ≤ (‖b‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, norm_sq_fin2, norm_sq_fin2, squareZeroOp, upperTriOp_apply_zero,
        upperTriOp_apply_one, zero_mul, zero_add, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, norm_mul, mul_pow]
      nlinarith [sq_nonneg ‖b‖, sq_nonneg ‖x 0‖]
    nlinarith [norm_nonneg (squareZeroOp b x), mul_nonneg (norm_nonneg b) (norm_nonneg x)]
  · have h1 := (squareZeroOp b).le_opNorm e1
    rw [norm_e1, mul_one] at h1
    have he1 : ‖squareZeroOp b e1‖ = ‖b‖ := by
      have hsq : ‖squareZeroOp b e1‖ ^ 2 = ‖b‖ ^ 2 := by
        rw [norm_sq_fin2, squareZeroOp, upperTriOp_apply_zero, upperTriOp_apply_one]
        simp [e1]
      nlinarith [norm_nonneg (squareZeroOp b e1), norm_nonneg b]
    rwa [he1] at h1

/-- For `b ≥ 0`, the power-norm supremum of `squareZeroOp b` is `max 1 b`. -/
theorem powerSup_squareZeroOp {b : ℝ} (hb : 0 ≤ b) :
    powerSup (squareZeroOp (b : ℂ)) = ENNReal.ofReal (max 1 b) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin 2)) := ⟨⟨e0, 0, fun h => by
    have h0 : e0 0 = 0 := by rw [h]; rfl
    simp [e0] at h0⟩⟩
  have hnorm1 : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    rw [show (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      ContinuousLinearMap.id ℂ _ from rfl, ContinuousLinearMap.norm_id]
  have hnormb : ‖squareZeroOp (b : ℂ)‖ = b := by
    rw [norm_squareZeroOp, Complex.norm_real, Real.norm_of_nonneg hb]
  apply le_antisymm
  · refine iSup_le fun k => ?_
    match k with
    | 0 =>
      rw [pow_zero, hnorm1]
      exact ENNReal.ofReal_le_ofReal (le_max_left 1 b)
    | 1 =>
      rw [pow_one, hnormb]
      exact ENNReal.ofReal_le_ofReal (le_max_right 1 b)
    | k + 2 =>
      rw [squareZeroOp_pow_eq_zero _ (by omega : 2 ≤ k + 2), norm_zero]
      exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 b))
  · rw [ENNReal.ofReal_max]
    refine max_le ?_ ?_
    · calc ENNReal.ofReal 1 = ENNReal.ofReal ‖squareZeroOp (b : ℂ) ^ 0‖ := by
              rw [pow_zero, hnorm1]
        _ ≤ powerSup (squareZeroOp (b : ℂ)) := le_iSup (fun k : ℕ => ENNReal.ofReal ‖squareZeroOp (b : ℂ) ^ k‖) 0
    · calc ENNReal.ofReal b = ENNReal.ofReal ‖squareZeroOp (b : ℂ) ^ 1‖ := by
              rw [pow_one, hnormb]
        _ ≤ powerSup (squareZeroOp (b : ℂ)) := le_iSup (fun k : ℕ => ENNReal.ofReal ‖squareZeroOp (b : ℂ) ^ k‖) 1

private theorem squareZeroOp_resolvent_bound_iff {b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K)
    {z : ℂ} (hz : 1 < ‖z‖) :
    (‖z‖ - 1) * ‖resolvent (squareZeroOp (b : ℂ)) z‖ ≤ K ↔
      K * (‖z‖ - 1) * b ≤ K ^ 2 * ‖z‖ ^ 2 - (‖z‖ - 1) ^ 2 := by
  set s : ℝ := ‖z‖ - 1
  have hs : 0 < s := by linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hKpos : 0 < K := by linarith
  let L : ℝ := K / s
  have hL : 0 < L := div_pos hKpos hs
  have hres : resolvent (squareZeroOp (b : ℂ)) z =
      upperTriOp z⁻¹ ((b : ℂ) / (z * z)) z⁻¹ := by
    simpa [squareZeroOp] using resolvent_upperTriOp (a := 0) (b := (b : ℂ)) (c := 0) hz0 hz0
  have hzinv_lt : ‖z⁻¹‖ < L := by
    rw [norm_inv]
    dsimp only [L]
    rw [inv_eq_one_div, div_lt_div_iff₀ hzpos hs]
    nlinarith
  rw [hres, show s * ‖upperTriOp z⁻¹ ((b : ℂ) / (z * z)) z⁻¹‖ ≤ K ↔
      ‖upperTriOp z⁻¹ ((b : ℂ) / (z * z)) z⁻¹‖ ≤ L by
        dsimp only [L]
        rw [le_div_iff₀ hs, mul_comm]]
  rw [opNorm_upperTriOp_le_iff hL hzinv_lt.le hzinv_lt.le]
  have hdiag_pos : 0 < L ^ 2 - ‖z⁻¹‖ ^ 2 := by nlinarith [norm_nonneg z⁻¹]
  have hv_norm : ‖(b : ℂ) / (z * z)‖ = b / ‖z‖ ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, sq]
  rw [hv_norm, norm_inv]
  have hsq_iff : L ^ 2 * (b / ‖z‖ ^ 2) ^ 2 ≤ (L ^ 2 - ‖z‖⁻¹ ^ 2) * (L ^ 2 - ‖z‖⁻¹ ^ 2) ↔
      L * (b / ‖z‖ ^ 2) ≤ L ^ 2 - ‖z‖⁻¹ ^ 2 := by
    have h1 : L ^ 2 * (b / ‖z‖ ^ 2) ^ 2 = (L * (b / ‖z‖ ^ 2)) ^ 2 := by ring
    have h2 : (L ^ 2 - ‖z‖⁻¹ ^ 2) * (L ^ 2 - ‖z‖⁻¹ ^ 2) = (L ^ 2 - ‖z‖⁻¹ ^ 2) ^ 2 := by ring
    rw [h1, h2]
    have hlhs_nn : 0 ≤ L * (b / ‖z‖ ^ 2) := by positivity
    have hrhs_nn : 0 ≤ L ^ 2 - ‖z‖⁻¹ ^ 2 := by
      simpa [norm_inv] using hdiag_pos.le
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff]
  have hpos_scale : 0 < s ^ 2 * ‖z‖ ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos_scale]
  have hLHS : s ^ 2 * ‖z‖ ^ 2 * (L * (b / ‖z‖ ^ 2)) = K * s * b := by
    dsimp only [L]
    field_simp [hs.ne', hzpos.ne']
  have hRHS : s ^ 2 * ‖z‖ ^ 2 * (L ^ 2 - ‖z‖⁻¹ ^ 2) = K ^ 2 * ‖z‖ ^ 2 - s ^ 2 := by
    dsimp only [L]
    field_simp [hs.ne', hzpos.ne']
  rw [hLHS, hRHS]

/-- For `b ≥ 0` and `K ≥ 1`, `kreissConstant (squareZeroOp b) ≤ K` holds if and only if
`b ≤ sharpKreissBound K = 2 * (K + √(K ^ 2 - 1))`. -/
theorem kreissConstant_squareZeroOp_le_iff {b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K) :
    kreissConstant (squareZeroOp (b : ℂ)) ≤ ENNReal.ofReal K ↔ b ≤ sharpKreissBound K := by
  have hK0 : 0 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  rw [kreissConstant_le_ofReal_iff hK0]
  set r : ℝ := Real.sqrt (K ^ 2 - 1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = K ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsharp : sharpKreissBound K = 2 * (K + r) := rfl
  have hquad_id : ∀ s : ℝ,
      K ^ 2 * (1 + s) ^ 2 - s ^ 2 - K * s * b =
        (K - r * s) ^ 2 + K * (sharpKreissBound K - b) * s := by
    intro s
    rw [hsharp]
    linear_combination -s ^ 2 * hr_sq
  constructor
  · intro hKB
    have hfor_s : ∀ s : ℝ, 0 < s → 0 ≤ (K - r * s) ^ 2 + K * (sharpKreissBound K - b) * s := by
      intro s hs
      let z : ℂ := ((1 + s : ℝ) : ℂ)
      have hz_norm : ‖z‖ = 1 + s := by
        dsimp only [z]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
      have hbound := (hKB z hz1).2
      rw [squareZeroOp_resolvent_bound_iff hb hK hz1, hz_norm, add_sub_cancel_left] at hbound
      linarith [hquad_id s]
    by_cases hr0 : r = 0
    · by_contra hgt
      push Not at hgt
      have hdiff : 0 < b - sharpKreissBound K := by linarith
      let s : ℝ := (K ^ 2 + 1) / (K * (b - sharpKreissBound K))
      have hs : 0 < s := by positivity
      have hineq := hfor_s s hs
      rw [hr0, zero_mul, sub_zero] at hineq
      have hprod : K * (sharpKreissBound K - b) * s = -(K ^ 2 + 1) := by
        dsimp only [s]
        have hdenom : K * (b - sharpKreissBound K) ≠ 0 := by positivity
        field_simp [hdenom]
        ring
      linarith
    · have hrpos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      let s : ℝ := K / r
      have hs : 0 < s := div_pos hKpos hrpos
      have hineq := hfor_s s hs
      have hzero : K - r * s = 0 := by
        dsimp only [s]
        field_simp [hrpos.ne']
        ring
      rw [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hineq
      have hKs : 0 < K * s := mul_pos hKpos hs
      have hge : 0 ≤ sharpKreissBound K - b := by
        have hrew : K * (sharpKreissBound K - b) * s = (sharpKreissBound K - b) * (K * s) := by
          ring
        rw [hrew] at hineq
        exact nonneg_of_mul_nonneg_left hineq hKs
      linarith
  · intro hb_le z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      linarith
    refine ⟨mem_resolventSet_upperTriOp hz0 hz0, ?_⟩
    rw [squareZeroOp_resolvent_bound_iff hb hK hz]
    set s : ℝ := ‖z‖ - 1
    have hs : 0 < s := by linarith
    have hz_eq : ‖z‖ = 1 + s := by dsimp only [s]; ring
    rw [hz_eq]
    have hnonneg : 0 ≤ (K - r * s) ^ 2 + K * (sharpKreissBound K - b) * s :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hK0 (by linarith)) hs.le)
    linarith [hquad_id s]

/-- Exact formula for the discrete-time Kreiss constant of `squareZeroOp b` (`b ≥ 0`). -/
theorem kreissConstant_squareZeroOp_eq {b : ℝ} (hb : 0 ≤ b) :
    kreissConstant (squareZeroOp (b : ℂ)) =
      if b ≤ 2 then 1 else ENNReal.ofReal ((b ^ 2 + 4) / (4 * b)) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin 2)) := ⟨⟨e0, 0, fun h => by
    have h0 : e0 0 = 0 := by rw [h]; rfl
    simp [e0] at h0⟩⟩
  split_ifs with hb2
  · apply le_antisymm
    · have hsharp1 : sharpKreissBound 1 = 2 := by
        unfold sharpKreissBound
        norm_num
      have hle : kreissConstant (squareZeroOp (b : ℂ)) ≤ ENNReal.ofReal 1 :=
        (kreissConstant_squareZeroOp_le_iff hb le_rfl).2 (by linarith)
      simpa using hle
    · exact one_le_kreissConstant (squareZeroOp (b : ℂ))
  · push Not at hb2
    have hbpos : 0 < b := by linarith
    let K₀ : ℝ := (b ^ 2 + 4) / (4 * b)
    have hK₀_gt : 1 < K₀ := by
      dsimp only [K₀]
      rw [one_lt_div (by positivity : 0 < 4 * b)]
      nlinarith
    have hK₀_sq : K₀ ^ 2 - 1 = ((b ^ 2 - 4) / (4 * b)) ^ 2 := by
      dsimp only [K₀]
      field_simp [hbpos.ne']
      ring
    have hsharp_K₀ : sharpKreissBound K₀ = b := by
      unfold sharpKreissBound
      rw [hK₀_sq, Real.sqrt_sq (by
        have : 0 ≤ b ^ 2 - 4 := by nlinarith
        positivity)]
      dsimp only [K₀]
      field_simp [hbpos.ne']
      ring
    apply le_antisymm
    · exact (kreissConstant_squareZeroOp_le_iff hb hK₀_gt.le).2 hsharp_K₀.ge
    · by_contra hlt
      push Not at hlt
      have hne_top : kreissConstant (squareZeroOp (b : ℂ)) ≠ ⊤ :=
        ne_top_of_lt (lt_of_lt_of_le hlt le_top)
      let K : ℝ := (kreissConstant (squareZeroOp (b : ℂ))).toReal
      have hK_eq : ENNReal.ofReal K = kreissConstant (squareZeroOp (b : ℂ)) :=
        ENNReal.ofReal_toReal hne_top
      have hK_ge1 : 1 ≤ K := by
        have h1 : (1 : ℝ≥0∞) ≤ kreissConstant (squareZeroOp (b : ℂ)) :=
          one_le_kreissConstant (squareZeroOp (b : ℂ))
        have h1' := ENNReal.toReal_mono hne_top h1
        simpa [K] using h1'
      have hK_lt : K < K₀ := by
        rw [← hK_eq] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt
      have hb_le : b ≤ sharpKreissBound K :=
        (kreissConstant_squareZeroOp_le_iff hb hK_ge1).1 (by rw [hK_eq])
      have hsqrt_lt : Real.sqrt (K ^ 2 - 1) < Real.sqrt (K₀ ^ 2 - 1) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      have hsharp_lt : sharpKreissBound K < sharpKreissBound K₀ := by
        unfold sharpKreissBound
        linarith
      linarith

end SquareZero

end TruthMines.QuadraticKreissPowerBounds
