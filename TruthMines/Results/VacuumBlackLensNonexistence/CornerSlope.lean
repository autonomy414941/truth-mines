module

public import TruthMines.Results.VacuumBlackLensNonexistence.PolarBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth horizon-axis turning points and axis-axis corner Gram slopes

This module formalizes the local boundary geometry at non-degenerate horizon-axis turning points
and smooth (or product-cone) axis-axis corners under the global five-dimensional doubled-area
Weyl normalization `y = 2 √(-det G)`:

1. **Horizon-axis turning point & local boundedness (`TurningPointCollar`,
   `turningPoint_local_bounds_of_chart`)**:
   In adapted coordinates `(u, v) = (p², q²)` where `(y, x) = (2 c p q, x₀ + c (q² - p²))`
   and `G = B(u, v) diag(u, v, 1) P` with smooth invertible `B` and constant invertible `P`,
   the right-current operator splits as `BLog + B diag(2 lp, 2 lq, 0) B⁻¹`. Via the exact
   chain rule from `Weyl.Chart.gram`, `(w.U, w.V)` are uniformly bounded on the entire closed
   half-disk `{0 ≤ q.1 ∧ rad x₀ q ≤ ρ}` (covering both smooth axis-axis corners and
   non-degenerate horizon turning points, and discharging the local exterior `hbound_rest`
   bound away from the degenerate puncture `x₀ ≠ 0`).
2. **Effective `U(1)²` torus action → unimodularity (`effective_torus_action_unimodular`,
   `unimodular_of_effective_basis`, `quad_eq_of_ker_unimodular`)**:
   Effectiveness of a smooth `U(1)² = (ℝ / ℤ)²` linear isotropy action on the normal slice
   `ℂ × ℂ` forces the integer weight determinant to satisfy `D = ±1`, directly discharging
   the hypotheses `he1, he2` of `unimodular_of_effective_basis` and yielding
   `(detZ vL vR)² = 1` and `index vL vR = 1`.
3. **Doubled-area iterated boundary derivative, curved Hodge star, constructed axis inverses,
   and simultaneous corner Gram slope (`GeodesicCornerData.toCornerChart`,
   `GeodesicCornerData.smooth_corner_and_periods`)**:
   From `y(p, q) = 2 √(-det G(p, q))` and the curved Hodge star `dx = *_q dy` with
   `√(q_{qq}/q_{pp}) → 1` at geodesic corners, we derive the exact boundary derivatives
   `∂_p y(0, q)` and `∂_q y(p, 0)`, prove `F_L(q)/(2 q) → r0 a_L a_R` and
   `F_R(p)/(2 p) → r0 a_L a_R`, construct the inverse axis maps `ρL, ρR` via
   `exists_strictAnti_inv` / `exists_strictMono_inv`, and build `CornerChart` unconditionally
   to discharge both `WeylBlackLens.Corner` and `WeylBlackLens.period` on both sides.
4. **Minkowski calibration (`minkowski_corner_and_periods`, `minkowski_geodesic_corner`)**:
   Explicit verification on flat 5D Minkowski space at the origin corner `x0 = 0`, `r0 = 1`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-! ## Part I: Smooth horizon-axis turning point & local boundedness via `Weyl.Chart` -/

/-- Exact right-current factorization at a smooth horizon-axis turning point:
for `G = B * diag(p², q², 1)` with `Binv * B = 1`, `BLog * B = dB`, `p * lp = dp`, `q * lq = dq`,
the right-current operator `J = BLog + B * diag(2 lp, 2 lq, 0) * Binv` satisfies `J * G = dG`
with no `1 / p` or `1 / q` singularity. -/
theorem turningPoint_rightCurrent_mul
    (B Binv dB BLog : Mat) (p q dp dq lp lq : ℝ)
    (hBB : Binv * B = 1) (hBLog : BLog * B = dB)
    (hlp : p * lp = dp) (hlq : q * lq = dq) :
    (BLog + B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv) *
      (B * Matrix.diagonal ![p ^ 2, q ^ 2, 1]) =
    dB * Matrix.diagonal ![p ^ 2, q ^ 2, 1] +
      B * Matrix.diagonal ![2 * p * dp, 2 * q * dq, 0] := by
  have hdiag :
      Matrix.diagonal ![2 * lp, 2 * lq, 0] * Matrix.diagonal ![p ^ 2, q ^ 2, 1] =
        Matrix.diagonal ![2 * p * dp, 2 * q * dq, 0] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero]
      calc (2 * lp) * p ^ 2 = 2 * p * (p * lp) := by ring
        _ = 2 * p * dp := by rw [hlp]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_one]
      calc (2 * lq) * q ^ 2 = 2 * q * (q * lq) := by ring
        _ = 2 * q * dq := by rw [hlq]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul]
  calc
    (BLog + B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv) *
        (B * Matrix.diagonal ![p ^ 2, q ^ 2, 1])
      = (BLog * B) * Matrix.diagonal ![p ^ 2, q ^ 2, 1] +
          B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * (Binv * B * Matrix.diagonal ![p ^ 2, q ^ 2, 1]) := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
    _ = dB * Matrix.diagonal ![p ^ 2, q ^ 2, 1] +
          B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * ((Binv * B) * Matrix.diagonal ![p ^ 2, q ^ 2, 1]) := by
        rw [hBLog]
    _ = dB * Matrix.diagonal ![p ^ 2, q ^ 2, 1] +
          B * (Matrix.diagonal ![2 * lp, 2 * lq, 0] * Matrix.diagonal ![p ^ 2, q ^ 2, 1]) := by
        rw [hBB, Matrix.one_mul, Matrix.mul_assoc]
    _ = dB * Matrix.diagonal ![p ^ 2, q ^ 2, 1] +
          B * Matrix.diagonal ![2 * p * dp, 2 * q * dq, 0] := by
        rw [hdiag]

/-- Exact uniform bounds on the conformal logarithmic weights of `(y ∂_y, y ∂_x)` in turning-point
coordinates `(p, q)` where `y = 2 c p q` and `x = x₀ + c (q² - p²)`. -/
theorem turningPoint_conformal_weights {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let D := p ^ 2 + q ^ 2
    0 ≤ q ^ 2 / D ∧ q ^ 2 / D ≤ 1 ∧
    0 ≤ p ^ 2 / D ∧ p ^ 2 / D ≤ 1 ∧
    |-(p * q) / D| ≤ 1 / 2 ∧
    |p * q / D| ≤ 1 / 2 ∧
    q ^ 2 / D + p ^ 2 / D = 1 := by
  intro D
  have hD : 0 < D := by dsimp [D]; positivity
  have h2pq : 2 * (p * q) ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg (p - q)]
  have hpq_le : p * q / D ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpq_nn : 0 ≤ p * q / D := div_nonneg (mul_pos hp hq).le hD.le
  refine ⟨div_nonneg (sq_nonneg q) hD.le, ?_, div_nonneg (sq_nonneg p) hD.le, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hD]; dsimp [D]; linarith [sq_nonneg p]
  · rw [div_le_one hD]; dsimp [D]; linarith [sq_nonneg q]
  · rw [neg_div, abs_neg, abs_of_nonneg hpq_nn]; exact hpq_le
  · rw [abs_of_nonneg hpq_nn]; exact hpq_le
  · dsimp [D]; field_simp [hD.ne']; ring

/-- Frobenius norm bound for a diagonal `3 × 3` matrix with zero third entry. -/
theorem norm_diagonal_three_le (a b : ℝ) :
    ‖Matrix.diagonal ![a, b, (0 : ℝ)]‖ ≤ |a| + |b| := by
  rw [Matrix.frobenius_norm_def]
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖Matrix.diagonal ![a, b, (0 : ℝ)] i j‖ ^ (2 : ℝ) =
      |a| ^ 2 + |b| ^ 2 := by
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, abs_zero, Real.rpow_two]
    ring
  rw [hsum]
  have hle : (|a| ^ 2 + |b| ^ 2) ^ (1 / 2 : ℝ) ≤ ((|a| + |b|) ^ 2) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hrhs : ((|a| + |b|) ^ 2) ^ (1 / 2 : ℝ) = |a| + |b| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  exact hle.trans_eq hrhs

/-- Uniform norm bound on the turning-point right-current operator when `B, B⁻¹, BLog` and the
logarithmic coordinate derivatives `lp, lq` are uniformly bounded. -/
theorem turningPoint_current_norm_bound
    (B Binv BLog : Mat) (lp lq : ℝ) :
    ‖BLog + B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv‖ ≤
      ‖BLog‖ + ‖B‖ * ‖Binv‖ * (2 * |lp| + 2 * |lq|) := by
  have h1 : ‖BLog + B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv‖ ≤
      ‖BLog‖ + ‖B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv‖ := norm_add_le _ _
  have h2 : ‖B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv‖ ≤
      ‖B‖ * ‖Matrix.diagonal ![2 * lp, 2 * lq, 0]‖ * ‖Binv‖ := by
    calc ‖B * Matrix.diagonal ![2 * lp, 2 * lq, 0] * Binv‖
        ≤ ‖B * Matrix.diagonal ![2 * lp, 2 * lq, 0]‖ * ‖Binv‖ := norm_mul_le _ _
      _ ≤ (‖B‖ * ‖Matrix.diagonal ![2 * lp, 2 * lq, 0]‖) * ‖Binv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  have h3 : ‖Matrix.diagonal ![2 * lp, 2 * lq, (0 : ℝ)]‖ ≤ 2 * |lp| + 2 * |lq| := by
    have := norm_diagonal_three_le (2 * lp) (2 * lq)
    simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using this
  have h4 : ‖B‖ * ‖Matrix.diagonal ![2 * lp, 2 * lq, (0 : ℝ)]‖ * ‖Binv‖ ≤
      ‖B‖ * ‖Binv‖ * (2 * |lp| + 2 * |lq|) := by
    calc ‖B‖ * ‖Matrix.diagonal ![2 * lp, 2 * lq, (0 : ℝ)]‖ * ‖Binv‖
        = ‖B‖ * ‖Binv‖ * ‖Matrix.diagonal ![2 * lp, 2 * lq, (0 : ℝ)]‖ := by ring
      _ ≤ ‖B‖ * ‖Binv‖ * (2 * |lp| + 2 * |lq|) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg B) (norm_nonneg Binv))
  exact h1.trans (add_le_add le_rfl (h2.trans h4))

/-- Squared turning-point / smooth-corner coordinate `u(y, x) = (rad x₀ (y, x) - (x - x₀)) / (2 c)`,
satisfying `y = 2 c √u √v` and `x = x₀ + c (v - u)`. -/
def tpU (x₀ c : ℝ) (p : Plane) : ℝ :=
  (rad x₀ p - (p.2 - x₀)) / (2 * c)

/-- Squared turning-point / smooth-corner coordinate `v(y, x) = (rad x₀ (y, x) + (x - x₀)) / (2 c)`. -/
def tpV (x₀ c : ℝ) (p : Plane) : ℝ :=
  (rad x₀ p + (p.2 - x₀)) / (2 * c)

private lemma hasFDerivAt_tpU (x₀ : ℝ) {c : ℝ} (hc : 0 < c) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (tpU x₀ c)
      ((sn x₀ p / (2 * c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((cs x₀ p - 1) / (2 * c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsub : HasFDerivAt (fun q : Plane => q.2 - x₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    Eq.ndrec ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p))
      (motive := fun L => HasFDerivAt (fun q : Plane => q.2 - x₀) L p) (sub_zero _)
  have hnum := (ResolvedDegenerateCollar.hasFDerivAt_rad_at x₀ hp).sub hsub
  have hdiv : HasFDerivAt (tpU x₀ c) _ p :=
    (hnum.const_smul (2 * c)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [tpU, div_eq_inv_mul, smul_eq_mul])
  refine Eq.ndrec hdiv (motive := fun L => HasFDerivAt (tpU x₀ c) L p) ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hc.ne']; ring

private lemma hasFDerivAt_tpV (x₀ : ℝ) {c : ℝ} (hc : 0 < c) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (tpV x₀ c)
      ((sn x₀ p / (2 * c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((cs x₀ p + 1) / (2 * c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsub : HasFDerivAt (fun q : Plane => q.2 - x₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    Eq.ndrec ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p))
      (motive := fun L => HasFDerivAt (fun q : Plane => q.2 - x₀) L p) (sub_zero _)
  have hnum := (ResolvedDegenerateCollar.hasFDerivAt_rad_at x₀ hp).add hsub
  have hdiv : HasFDerivAt (tpV x₀ c) _ p :=
    (hnum.const_smul (2 * c)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [tpV, div_eq_inv_mul, smul_eq_mul])
  refine Eq.ndrec hdiv (motive := fun L => HasFDerivAt (tpV x₀ c) L p) ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hc.ne']; ring

/-- Smooth local metric collar around a smooth axis-axis corner or non-degenerate horizon-axis
turning point at `(0, x₀)` in squared conformal coordinates `(u, v) = (p², q²)` where
`(y, x) = (2 c p q, x₀ + c (q² - p²))` and `G(u, v) = B(u, v) * diag(u, v, 1) * P`.
Any symmetric metric whose two vanishing Killing directions vanish linearly along `p = 0` and
`q = 0` factors in this exact form in the stationary basis `(∂_t, ∂_{φ₁}, ∂_{φ₂})`. -/
structure TurningPointCollar (x₀ : ℝ) where
  ρ : ℝ
  c : ℝ
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  B : ℝ → ℝ → Mat
  Binv : ℝ → ℝ → Mat
  Bu : ℝ → ℝ → Mat
  Bv : ℝ → ℝ → Mat
  P : Mat
  Pinv : Mat
  Pinv_mul : Pinv * P = 1
  Binv_mul : ∀ u ∈ Icc 0 (ρ / c), ∀ v ∈ Icc 0 (ρ / c), Binv u v * B u v = 1
  B_cont : ContinuousOn (fun z : ℝ × ℝ => B z.1 z.2) (Icc 0 (ρ / c) ×ˢ Icc 0 (ρ / c))
  Binv_cont : ContinuousOn (fun z : ℝ × ℝ => Binv z.1 z.2) (Icc 0 (ρ / c) ×ˢ Icc 0 (ρ / c))
  Bu_cont : ContinuousOn (fun z : ℝ × ℝ => Bu z.1 z.2) (Icc 0 (ρ / c) ×ˢ Icc 0 (ρ / c))
  Bv_cont : ContinuousOn (fun z : ℝ × ℝ => Bv z.1 z.2) (Icc 0 (ρ / c) ×ˢ Icc 0 (ρ / c))
  B_hasDeriv_u : ∀ u ∈ Ioo 0 (ρ / c), ∀ v ∈ Ioo 0 (ρ / c), ∀ i j : Fin 3,
    HasDerivAt (fun s => B s v i j) (Bu u v i j) u
  B_hasDeriv_v : ∀ u ∈ Ioo 0 (ρ / c), ∀ v ∈ Ioo 0 (ρ / c), ∀ i j : Fin 3,
    HasDerivAt (fun s => B u s i j) (Bv u v i j) v

namespace TurningPointCollar

variable {x₀ : ℝ}

/-- Gram matrix `B(u, v) * diag(u, v, 1) * P` in squared turning-point coordinates. -/
def gram (T : TurningPointCollar x₀) (u v : ℝ) : Mat :=
  T.B u v * Matrix.diagonal ![u, v, 1] * T.P

/-- Partial derivative `∂_u gram`. -/
def dgramU (T : TurningPointCollar x₀) (u v : ℝ) : Mat :=
  (T.Bu u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![1, 0, 0]) * T.P

/-- Partial derivative `∂_v gram`. -/
def dgramV (T : TurningPointCollar x₀) (u v : ℝ) : Mat :=
  (T.Bv u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![0, 1, 0]) * T.P

private lemma gram_hasDeriv_u (T : TurningPointCollar x₀)
    {u v : ℝ} (hu : u ∈ Ioo 0 (T.ρ / T.c)) (hv : v ∈ Ioo 0 (T.ρ / T.c)) (i j : Fin 3) :
    HasDerivAt (fun s => T.gram s v i j) (T.dgramU u v i j) u := by
  have hD : ∀ a b : Fin 3,
      HasDerivAt (fun s => (Matrix.diagonal ![s, v, (1 : ℝ)] : Mat) a b)
        ((Matrix.diagonal ![(1 : ℝ), 0, 0] : Mat) a b) u := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.diagonal_apply, ↓reduceIte]
    all_goals first | exact hasDerivAt_id u | exact hasDerivAt_const u _
  have hBD : ∀ a b : Fin 3,
      HasDerivAt (fun s => (T.B s v * Matrix.diagonal ![s, v, (1 : ℝ)]) a b)
        ((T.Bu u v * Matrix.diagonal ![u, v, (1 : ℝ)] + T.B u v * Matrix.diagonal ![(1 : ℝ), 0, 0] : Mat) a b) u := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ => (T.B_hasDeriv_u u hu v hv a k).mul (hD k b)
  unfold gram dgramU
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hBD i k).mul_const (T.P k j)

private lemma gram_hasDeriv_v (T : TurningPointCollar x₀)
    {u v : ℝ} (hu : u ∈ Ioo 0 (T.ρ / T.c)) (hv : v ∈ Ioo 0 (T.ρ / T.c)) (i j : Fin 3) :
    HasDerivAt (fun s => T.gram u s i j) (T.dgramV u v i j) v := by
  have hD : ∀ a b : Fin 3,
      HasDerivAt (fun s => (Matrix.diagonal ![u, s, (1 : ℝ)] : Mat) a b)
        ((Matrix.diagonal ![(0 : ℝ), 1, 0] : Mat) a b) v := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.diagonal_apply, ↓reduceIte]
    all_goals first | exact hasDerivAt_id v | exact hasDerivAt_const v _
  have hBD : ∀ a b : Fin 3,
      HasDerivAt (fun s => (T.B u s * Matrix.diagonal ![u, s, (1 : ℝ)]) a b)
        ((T.Bv u v * Matrix.diagonal ![u, v, (1 : ℝ)] + T.B u v * Matrix.diagonal ![(0 : ℝ), 1, 0] : Mat) a b) v := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ => (T.B_hasDeriv_v u hu v hv a k).mul (hD k b)
  unfold gram dgramV
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hBD i k).mul_const (T.P k j)

private lemma dgramU_cont (T : TurningPointCollar x₀) (i j : Fin 3) :
    ContinuousOn (fun z : ℝ × ℝ => T.dgramU z.1 z.2 i j)
      (Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c)) := by
  let K := Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c)
  have hdiag : ContinuousOn (fun z : ℝ × ℝ => (Matrix.diagonal ![z.1, z.2, (1 : ℝ)] : Mat)) K := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.diagonal_apply, ↓reduceIte]
    all_goals first | exact continuousOn_fst | exact continuousOn_snd | exact continuousOn_const
  have hmat : ContinuousOn (fun z : ℝ × ℝ => T.dgramU z.1 z.2) K :=
    ((T.Bu_cont.mul hdiag).add (T.B_cont.mul continuousOn_const)).mul continuousOn_const
  exact continuousOn_pi.mp (continuousOn_pi.mp hmat i) j

private lemma turningPoint_open_bound (T : TurningPointCollar x₀) (w : Weyl) (S : Finset ℝ)
    (hchart : w.Chart S)
    (hg : ∀ p : Plane, 0 < p.1 → rad x₀ p < T.ρ →
      w.g p = T.gram (tpU x₀ T.c p) (tpV x₀ T.c p))
    {MB MBi MBu MBv : ℝ}
    (hMB : ∀ z ∈ Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c), ‖T.B z.1 z.2‖ ≤ MB)
    (hMBi : ∀ z ∈ Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c), ‖T.Binv z.1 z.2‖ ≤ MBi)
    (hMBu : ∀ z ∈ Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c), ‖T.Bu z.1 z.2‖ ≤ MBu)
    (hMBv : ∀ z ∈ Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c), ‖T.Bv z.1 z.2‖ ≤ MBv)
    (hMB_nn : 0 ≤ MB) (hMBi_nn : 0 ≤ MBi) (hMBu_nn : 0 ≤ MBu) (hMBv_nn : 0 ≤ MBv)
    {p : Plane} (hp1 : 0 < p.1) (hrad : rad x₀ p < T.ρ) :
    ‖w.U p‖ ≤ 2 * (T.ρ / T.c) * (MBu + MBv) * MBi + MB * MBi * 4 ∧
      ‖w.V p‖ ≤ 2 * (T.ρ / T.c) * (MBu + MBv) * MBi + MB * MBi * 4 := by
  have hP_det_ne : T.P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det T.Pinv_mul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  set R := rad x₀ p
  set u := tpU x₀ T.c p
  set v := tpV x₀ T.c p
  have hR_pos : 0 < R := by unfold R rad; exact Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = p.1 ^ 2 + (p.2 - x₀) ^ 2 := by
    unfold R rad; exact Real.sq_sqrt (by positivity)
  have habs_lt : |p.2 - x₀| < R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hp1, hR_sq])
  have hu_pos : 0 < u := div_pos (by linarith [(abs_lt.mp habs_lt).2]) (mul_pos two_pos T.c_pos)
  have hv_pos : 0 < v := div_pos (by linarith [(abs_lt.mp habs_lt).1]) (mul_pos two_pos T.c_pos)
  have huv_sum : u + v = R / T.c := by
    unfold u v tpU tpV R; field_simp [T.c_pos.ne']; ring
  have hu_lt : u < T.ρ / T.c := by
    have : u < R / T.c := by linarith
    exact this.trans (div_lt_div_of_pos_right hrad T.c_pos)
  have hv_lt : v < T.ρ / T.c := by
    have : v < R / T.c := by linarith
    exact this.trans (div_lt_div_of_pos_right hrad T.c_pos)
  have hu_mem : u ∈ Ioo 0 (T.ρ / T.c) := ⟨hu_pos, hu_lt⟩
  have hv_mem : v ∈ Ioo 0 (T.ρ / T.c) := ⟨hv_pos, hv_lt⟩
  have huv_K : (u, v) ∈ Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c) :=
    ⟨Ioo_subset_Icc_self hu_mem, Ioo_subset_Icc_self hv_mem⟩
  set pc := Real.sqrt u
  set qc := Real.sqrt v
  have hpc_pos : 0 < pc := Real.sqrt_pos.mpr hu_pos
  have hqc_pos : 0 < qc := Real.sqrt_pos.mpr hv_pos
  have hpc_sq : pc ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hqc_sq : qc ^ 2 = v := Real.sq_sqrt hv_pos.le
  set D := pc ^ 2 + qc ^ 2
  have hD_eq : D = R / T.c := by dsimp [D]; rw [hpc_sq, hqc_sq, huv_sum]
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hR_val : R = T.c * D := by rw [hD_eq]; field_simp [T.c_pos.ne']
  have hp1_eq : p.1 = 2 * T.c * pc * qc := by
    have hsq : (2 * T.c * pc * qc) ^ 2 = p.1 ^ 2 := by
      calc (2 * T.c * pc * qc) ^ 2 = 4 * T.c ^ 2 * pc ^ 2 * qc ^ 2 := by ring
        _ = 4 * T.c ^ 2 * u * v := by rw [hpc_sq, hqc_sq]
        _ = R ^ 2 - (p.2 - x₀) ^ 2 := by unfold u v tpU tpV R; field_simp [T.c_pos.ne']; ring
        _ = p.1 ^ 2 := by linarith [hR_sq]
    nlinarith [hp1, mul_pos (mul_pos (mul_pos two_pos T.c_pos) hpc_pos) hqc_pos]
  have hU_open : IsOpen {q : Plane | 0 < q.1 ∧ rad x₀ q < T.ρ} := by
    have hrad_cont : Continuous (rad x₀) := by unfold rad; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt hrad_cont continuous_const)
  have hev : w.g =ᶠ[𝓝 p] fun q => T.gram (tpU x₀ T.c q) (tpV x₀ T.c q) := by
    filter_upwards [hU_open.mem_nhds ⟨hp1, hrad⟩] with q hq
    exact hg q hq.1 hq.2
  have hderiv_entry : ∀ i j : Fin 3,
      (w.U p * w.g p) i j =
        (p.1 * (sn x₀ p / (2 * T.c))) * T.dgramU u v i j +
          (p.1 * (sn x₀ p / (2 * T.c))) * T.dgramV u v i j ∧
      (w.V p * w.g p) i j =
        (p.1 * ((cs x₀ p - 1) / (2 * T.c))) * T.dgramU u v i j +
          (p.1 * ((cs x₀ p + 1) / (2 * T.c))) * T.dgramV u v i j := by
    intro i j
    have hF : HasFDerivAt (fun z : ℝ × ℝ => T.gram z.1 z.2 i j)
        (T.dgramU u v i j • ContinuousLinearMap.fst ℝ ℝ ℝ +
          T.dgramV u v i j • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
      ResolvedDegenerateCollar.hasFDerivAt_of_partial_continuous
        (Fy := fun a b => T.dgramV a b i j) hu_mem hv_mem
        (fun a ha b hb => T.gram_hasDeriv_u ha hb i j)
        (T.gram_hasDeriv_v hu_mem hv_mem i j)
        ((T.dgramU_cont i j).continuousAt
          (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hu_mem, hv_mem⟩)
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
    have hcomp := hF.comp p ((hasFDerivAt_tpU x₀ T.c_pos hp1).prodMk (hasFDerivAt_tpV x₀ T.c_pos hp1))
    have hproj : HasFDerivAt (fun q : Plane => w.g q i j)
        ((ResolvedDegenerateCollar.entryCLM i j).comp
          (jet (p.1⁻¹ • (w.U p * w.g p)) (p.1⁻¹ • (w.V p * w.g p)))) p :=
      (ResolvedDegenerateCollar.entryCLM i j).hasFDerivAt.comp p (hchart.gram p hp1)
    have hproj_eq : HasFDerivAt (fun q : Plane => T.gram (tpU x₀ T.c q) (tpV x₀ T.c q) i j)
        ((ResolvedDegenerateCollar.entryCLM i j).comp
          (jet (p.1⁻¹ • (w.U p * w.g p)) (p.1⁻¹ • (w.V p * w.g p)))) p :=
      hproj.congr_of_eventuallyEq (hev.mono fun q hq => by dsimp only; rw [hq])
    have huniq := hproj_eq.unique hcomp
    have h1 := congrArg (fun L => L (1, 0)) huniq
    have h2 := congrArg (fun L => L (0, 1)) huniq
    rw [ResolvedDegenerateCollar.entryCLM_jet] at h1 h2
    simp only [one_smul, zero_smul, add_zero, zero_add, ContinuousLinearMap.comp_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul,
      Matrix.smul_apply] at h1 h2
    constructor
    · have hm : (w.U p * w.g p) i j = p.1 * (p.1⁻¹ * (w.U p * w.g p) i j) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp1.ne', one_mul]
      rw [hm, h1]; dsimp only [u, v]; ring
    · have hm : (w.V p * w.g p) i j = p.1 * (p.1⁻¹ * (w.V p * w.g p) i j) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp1.ne', one_mul]
      rw [hm, h2]; dsimp only [u, v]; ring
  set lpU := qc ^ 2 / D
  set lqU := pc ^ 2 / D
  set lpV := -(pc * qc) / D
  set lqV := (pc * qc) / D
  have hwts := turningPoint_conformal_weights hpc_pos hqc_pos
  have hcne : T.c ≠ 0 := T.c_pos.ne'
  have hduU : p.1 * (sn x₀ p / (2 * T.c)) = 2 * pc ^ 2 * lpU := by
    dsimp only [lpU, sn]
    change p.1 * (p.1 / R / (2 * T.c)) = 2 * pc ^ 2 * (qc ^ 2 / D)
    rw [hp1_eq, hR_val]
    field_simp [hcne, hD_pos.ne']
  have hdvU : p.1 * (sn x₀ p / (2 * T.c)) = 2 * qc ^ 2 * lqU := by
    rw [hduU]; dsimp only [lpU, lqU]; ring
  have hduV : p.1 * ((cs x₀ p - 1) / (2 * T.c)) = 2 * pc ^ 2 * lpV := by
    have hcs1 : cs x₀ p - 1 = -(2 * T.c * pc ^ 2) / R := by
      have h1 : (p.2 - x₀) - R = -(2 * T.c * u) := by
        unfold u tpU R; field_simp [hcne]; ring
      unfold cs; change (p.2 - x₀) / R - 1 = _
      rw [div_sub_one hR_pos.ne', h1, hpc_sq]
    dsimp only [lpV]
    rw [hcs1, hp1_eq, hR_val]
    field_simp [hcne, hD_pos.ne']
  have hdvV : p.1 * ((cs x₀ p + 1) / (2 * T.c)) = 2 * qc ^ 2 * lqV := by
    have hcs2 : cs x₀ p + 1 = (2 * T.c * qc ^ 2) / R := by
      have h1 : (p.2 - x₀) + R = 2 * T.c * v := by
        unfold v tpV R; field_simp [hcne]; ring
      unfold cs; change (p.2 - x₀) / R + 1 = _
      rw [div_add_one hR_pos.ne', h1, hqc_sq]
    dsimp only [lqV]
    rw [hcs2, hp1_eq, hR_val]
    field_simp [hcne, hD_pos.ne']
  set duU := 2 * pc ^ 2 * lpU
  set dvU := 2 * qc ^ 2 * lqU
  set duV := 2 * pc ^ 2 * lpV
  set dvV := 2 * qc ^ 2 * lqV
  set BLogU := duU • (T.Bu u v * T.Binv u v) + dvU • (T.Bv u v * T.Binv u v)
  set BLogV := duV • (T.Bu u v * T.Binv u v) + dvV • (T.Bv u v * T.Binv u v)
  set JU := BLogU + T.B u v * Matrix.diagonal ![2 * lpU, 2 * lqU, 0] * T.Binv u v
  set JV := BLogV + T.B u v * Matrix.diagonal ![2 * lpV, 2 * lqV, 0] * T.Binv u v
  have hBB : T.Binv u v * T.B u v = 1 := T.Binv_mul u huv_K.1 v huv_K.2
  have hBLogU_mul : BLogU * T.B u v = duU • T.Bu u v + dvU • T.Bv u v := by
    dsimp only [BLogU]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hBB, Matrix.mul_one, Matrix.mul_one]
  have hBLogV_mul : BLogV * T.B u v = duV • T.Bu u v + dvV • T.Bv u v := by
    dsimp only [BLogV]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hBB, Matrix.mul_one, Matrix.mul_one]
  have hJU_mul : JU * T.gram u v = duU • T.dgramU u v + dvU • T.dgramV u v := by
    have hm := turningPoint_rightCurrent_mul (T.B u v) (T.Binv u v)
      (duU • T.Bu u v + dvU • T.Bv u v) BLogU pc qc (pc * lpU) (qc * lqU) lpU lqU
      hBB hBLogU_mul rfl rfl
    have hdiag_eq : Matrix.diagonal ![2 * pc * (pc * lpU), 2 * qc * (qc * lqU), (0 : ℝ)] =
        duU • Matrix.diagonal ![1, 0, 0] + dvU • Matrix.diagonal ![0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, duU, dvU] <;> ring
    rw [hpc_sq, hqc_sq, hdiag_eq] at hm
    unfold gram dgramU dgramV
    calc JU * (T.B u v * Matrix.diagonal ![u, v, 1] * T.P)
        = (JU * (T.B u v * Matrix.diagonal ![u, v, 1])) * T.P := by simp only [Matrix.mul_assoc]
      _ = ((duU • T.Bu u v + dvU • T.Bv u v) * Matrix.diagonal ![u, v, 1] +
            T.B u v * (duU • Matrix.diagonal ![1, 0, 0] + dvU • Matrix.diagonal ![0, 1, 0])) *
            T.P := by rw [hm]
      _ = duU • ((T.Bu u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![1, 0, 0]) *
            T.P) +
          dvU • ((T.Bv u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![0, 1, 0]) *
            T.P) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
        abel
  have hJV_mul : JV * T.gram u v = duV • T.dgramU u v + dvV • T.dgramV u v := by
    have hm := turningPoint_rightCurrent_mul (T.B u v) (T.Binv u v)
      (duV • T.Bu u v + dvV • T.Bv u v) BLogV pc qc (pc * lpV) (qc * lqV) lpV lqV
      hBB hBLogV_mul rfl rfl
    have hdiag_eq : Matrix.diagonal ![2 * pc * (pc * lpV), 2 * qc * (qc * lqV), (0 : ℝ)] =
        duV • Matrix.diagonal ![1, 0, 0] + dvV • Matrix.diagonal ![0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, duV, dvV] <;> ring
    rw [hpc_sq, hqc_sq, hdiag_eq] at hm
    unfold gram dgramU dgramV
    calc JV * (T.B u v * Matrix.diagonal ![u, v, 1] * T.P)
        = (JV * (T.B u v * Matrix.diagonal ![u, v, 1])) * T.P := by simp only [Matrix.mul_assoc]
      _ = ((duV • T.Bu u v + dvV • T.Bv u v) * Matrix.diagonal ![u, v, 1] +
            T.B u v * (duV • Matrix.diagonal ![1, 0, 0] + dvV • Matrix.diagonal ![0, 1, 0])) *
            T.P := by rw [hm]
      _ = duV • ((T.Bu u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![1, 0, 0]) *
            T.P) +
          dvV • ((T.Bv u v * Matrix.diagonal ![u, v, 1] + T.B u v * Matrix.diagonal ![0, 1, 0]) *
            T.P) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
        abel
  have hwg : w.g p = T.gram u v := hg p hp1 hrad
  have hB_det_ne : (T.B u v).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hBB
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdet_ne : (w.g p).det ≠ 0 := by
    rw [hwg, gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    exact mul_ne_zero (mul_ne_zero hB_det_ne (mul_ne_zero hu_pos.ne' hv_pos.ne')) hP_det_ne
  have hinv : w.g p * (w.g p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  have hUeq : w.U p = JU := by
    have hdu_eq_dv : duU = dvU := hduU.symm.trans hdvU
    have hmul : w.U p * w.g p = JU * w.g p := by
      rw [hwg, hJU_mul]
      ext i j
      have h1 := (hderiv_entry i j).1
      rw [hwg, hduU] at h1
      rw [← hdu_eq_dv]
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h1
    calc w.U p = w.U p * (w.g p * (w.g p)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (w.U p * w.g p) * (w.g p)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (JU * w.g p) * (w.g p)⁻¹ := by rw [hmul]
      _ = JU * (w.g p * (w.g p)⁻¹) := by rw [Matrix.mul_assoc]
      _ = JU := by rw [hinv, Matrix.mul_one]
  have hVeq : w.V p = JV := by
    have hmul : w.V p * w.g p = JV * w.g p := by
      rw [hwg, hJV_mul]
      ext i j
      have h2 := (hderiv_entry i j).2
      rw [hwg, hduV, hdvV] at h2
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h2
    calc w.V p = w.V p * (w.g p * (w.g p)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (w.V p * w.g p) * (w.g p)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (JV * w.g p) * (w.g p)⁻¹ := by rw [hmul]
      _ = JV * (w.g p * (w.g p)⁻¹) := by rw [Matrix.mul_assoc]
      _ = JV := by rw [hinv, Matrix.mul_one]
  have hBu_le : ‖T.Bu u v‖ ≤ MBu := hMBu (u, v) huv_K
  have hBv_le : ‖T.Bv u v‖ ≤ MBv := hMBv (u, v) huv_K
  have hB_le : ‖T.B u v‖ ≤ MB := hMB (u, v) huv_K
  have hBi_le : ‖T.Binv u v‖ ≤ MBi := hMBi (u, v) huv_K
  have hlpU_abs : |lpU| ≤ 1 := by rw [abs_of_nonneg hwts.1]; exact hwts.2.1
  have hlqU_abs : |lqU| ≤ 1 := by rw [abs_of_nonneg hwts.2.2.1]; exact hwts.2.2.2.1
  have hlpV_abs : |lpV| ≤ 1 := hwts.2.2.2.2.1.trans (by norm_num)
  have hlqV_abs : |lqV| ≤ 1 := hwts.2.2.2.2.2.1.trans (by norm_num)
  have h2ρc_nn : 0 ≤ 2 * (T.ρ / T.c) := mul_nonneg two_pos.le (div_pos T.ρ_pos T.c_pos).le
  have hduU_abs : |duU| ≤ 2 * (T.ρ / T.c) := by
    dsimp only [duU]; rw [hpc_sq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hu_pos]
    calc 2 * u * |lpU| ≤ 2 * (T.ρ / T.c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_lt.le two_pos.le) hlpU_abs (abs_nonneg _) h2ρc_nn
      _ = 2 * (T.ρ / T.c) := mul_one _
  have hdvU_abs : |dvU| ≤ 2 * (T.ρ / T.c) := by
    dsimp only [dvU]; rw [hqc_sq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hv_pos]
    calc 2 * v * |lqU| ≤ 2 * (T.ρ / T.c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_lt.le two_pos.le) hlqU_abs (abs_nonneg _) h2ρc_nn
      _ = 2 * (T.ρ / T.c) := mul_one _
  have hduV_abs : |duV| ≤ 2 * (T.ρ / T.c) := by
    dsimp only [duV]; rw [hpc_sq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hu_pos]
    calc 2 * u * |lpV| ≤ 2 * (T.ρ / T.c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_lt.le two_pos.le) hlpV_abs (abs_nonneg _) h2ρc_nn
      _ = 2 * (T.ρ / T.c) := mul_one _
  have hdvV_abs : |dvV| ≤ 2 * (T.ρ / T.c) := by
    dsimp only [dvV]; rw [hqc_sq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hv_pos]
    calc 2 * v * |lqV| ≤ 2 * (T.ρ / T.c) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_lt.le two_pos.le) hlqV_abs (abs_nonneg _) h2ρc_nn
      _ = 2 * (T.ρ / T.c) := mul_one _
  have hBLog_bound : ∀ {a b : ℝ}, |a| ≤ 2 * (T.ρ / T.c) → |b| ≤ 2 * (T.ρ / T.c) →
      ‖a • (T.Bu u v * T.Binv u v) + b • (T.Bv u v * T.Binv u v)‖ ≤
        2 * (T.ρ / T.c) * (MBu + MBv) * MBi := fun {a b} ha hb => by
    have h1 := norm_add_le (a • (T.Bu u v * T.Binv u v)) (b • (T.Bv u v * T.Binv u v))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : ‖T.Bu u v * T.Binv u v‖ ≤ MBu * MBi :=
      (norm_mul_le _ _).trans (mul_le_mul hBu_le hBi_le (norm_nonneg _) hMBu_nn)
    have h3 : ‖T.Bv u v * T.Binv u v‖ ≤ MBv * MBi :=
      (norm_mul_le _ _).trans (mul_le_mul hBv_le hBi_le (norm_nonneg _) hMBv_nn)
    have h4 : |a| * ‖T.Bu u v * T.Binv u v‖ ≤ 2 * (T.ρ / T.c) * (MBu * MBi) :=
      mul_le_mul ha h2 (norm_nonneg _) h2ρc_nn
    have h5 : |b| * ‖T.Bv u v * T.Binv u v‖ ≤ 2 * (T.ρ / T.c) * (MBv * MBi) :=
      mul_le_mul hb h3 (norm_nonneg _) h2ρc_nn
    linarith
  have hBBi : ‖T.B u v‖ * ‖T.Binv u v‖ ≤ MB * MBi :=
    mul_le_mul hB_le hBi_le (norm_nonneg _) hMB_nn
  constructor
  · rw [hUeq]
    have hb := turningPoint_current_norm_bound (T.B u v) (T.Binv u v) BLogU lpU lqU
    have hbl := hBLog_bound hduU_abs hdvU_abs
    have hw4 : 2 * |lpU| + 2 * |lqU| ≤ 4 := by linarith
    have hprod : ‖T.B u v‖ * ‖T.Binv u v‖ * (2 * |lpU| + 2 * |lqU|) ≤ MB * MBi * 4 :=
      mul_le_mul hBBi hw4 (by positivity) (mul_nonneg hMB_nn hMBi_nn)
    linarith
  · rw [hVeq]
    have hb := turningPoint_current_norm_bound (T.B u v) (T.Binv u v) BLogV lpV lqV
    have hbl := hBLog_bound hduV_abs hdvV_abs
    have hw4 : 2 * |lpV| + 2 * |lqV| ≤ 4 := by linarith
    have hprod : ‖T.B u v‖ * ‖T.Binv u v‖ * (2 * |lpV| + 2 * |lqV|) ≤ MB * MBi * 4 :=
      mul_le_mul hBBi hw4 (by positivity) (mul_nonneg hMB_nn hMBi_nn)
    linarith

/-- **Chain-rule turning-point / smooth-corner local boundedness from `Weyl.Chart`**:
if `w.Chart S` holds with no other singular endpoint in `S` within distance `T.ρ` of `x₀` and
`w.g p = T.gram (tpU x₀ T.c p) (tpV x₀ T.c p)` on `{0 < p.1 ∧ rad x₀ p < T.ρ}`, then `(w.U, w.V)`
are uniformly bounded on the entire closed half-disk `{p : Plane | 0 ≤ p.1 ∧ rad x₀ p ≤ T.ρ}`. -/
theorem turningPoint_local_bounds_of_chart (T : TurningPointCollar x₀) (w : Weyl) (S : Finset ℝ)
    (hchart : w.Chart S)
    (hS : ∀ x ∈ S, x = x₀ ∨ T.ρ < |x - x₀|)
    (hg : ∀ p : Plane, 0 < p.1 → rad x₀ p < T.ρ →
      w.g p = T.gram (tpU x₀ T.c p) (tpV x₀ T.c p)) :
    ∃ M : ℝ, ∀ p : Plane, 0 ≤ p.1 → rad x₀ p ≤ T.ρ →
      ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M := by
  let K := Icc 0 (T.ρ / T.c) ×ˢ Icc 0 (T.ρ / T.c)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MB, hMB⟩ := hK_comp.exists_bound_of_continuousOn T.B_cont
  obtain ⟨MBi, hMBi⟩ := hK_comp.exists_bound_of_continuousOn T.Binv_cont
  obtain ⟨MBu, hMBu⟩ := hK_comp.exists_bound_of_continuousOn T.Bu_cont
  obtain ⟨MBv, hMBv⟩ := hK_comp.exists_bound_of_continuousOn T.Bv_cont
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K :=
    ⟨⟨le_rfl, (div_pos T.ρ_pos T.c_pos).le⟩, ⟨le_rfl, (div_pos T.ρ_pos T.c_pos).le⟩⟩
  have hMB_nn : 0 ≤ MB := (norm_nonneg _).trans (hMB (0, 0) h0K)
  have hMBi_nn : 0 ≤ MBi := (norm_nonneg _).trans (hMBi (0, 0) h0K)
  have hMBu_nn : 0 ≤ MBu := (norm_nonneg _).trans (hMBu (0, 0) h0K)
  have hMBv_nn : 0 ≤ MBv := (norm_nonneg _).trans (hMBv (0, 0) h0K)
  set M_open := 2 * (T.ρ / T.c) * (MBu + MBv) * MBi + MB * MBi * 4
  have hopen : ∀ p : Plane, 0 < p.1 → rad x₀ p < T.ρ →
      ‖w.U p‖ ≤ M_open ∧ ‖w.V p‖ ≤ M_open := fun p hp1 hrad =>
    T.turningPoint_open_bound w S hchart hg hMB hMBi hMBu hMBv hMB_nn hMBi_nn hMBu_nn hMBv_nn
      hp1 hrad
  -- Step 2: extend from the open half-disk to `{0 ≤ p.1 ∧ rad x₀ p ≤ T.ρ}` via `Weyl.Chart`.
  let M0 := max ‖w.U (0, x₀)‖ ‖w.V (0, x₀)‖
  refine ⟨max M_open M0, fun p hp1 hrad => ?_⟩
  by_cases hp0 : p = (0, x₀)
  · subst hp0
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
           (le_max_right _ _).trans (le_max_right _ _)⟩
  · by_cases hint : 0 < p.1 ∧ rad x₀ p < T.ρ
    · obtain ⟨hu, hv⟩ := hopen p hint.1 hint.2
      exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_left _ _)⟩
    · have hrad_pos : 0 < rad x₀ p := by
        unfold rad
        apply Real.sqrt_pos.mpr
        have hne : p.1 ≠ 0 ∨ p.2 - x₀ ≠ 0 := by
          by_contra h; push Not at h
          exact hp0 (Prod.ext h.1 (by linarith [h.2]))
        rcases hne with h1 | h2
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg (p.2 - x₀)]
        · linarith [sq_nonneg p.1, sq_pos_of_ne_zero h2]
      have hsm : smoothPoint S p := by
        refine ⟨hp1, fun hp1_zero hp2S => ?_⟩
        have hrad_p : rad x₀ p = |p.2 - x₀| := by
          unfold rad; rw [hp1_zero, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
        rcases hS p.2 hp2S with h0 | hgt
        · rw [h0, sub_self, abs_zero] at hrad_p; linarith
        · rw [← hrad_p] at hgt; linarith
      have hUc : ContinuousAt (fun q => ‖w.U q‖) p := (hchart.Ujet p hsm).continuousAt.norm
      have hVc : ContinuousAt (fun q => ‖w.V q‖) p := (hchart.Vjet p hsm).continuousAt.norm
      have hpass : ‖w.U p‖ ≤ M_open ∧ ‖w.V p‖ ≤ M_open := by
        rcases eq_or_lt_of_le hp1 with hp1_zero | hp1_pos
        · have hx_ne : p.2 - x₀ ≠ 0 := by
            intro h2; exact hp0 (Prod.ext hp1_zero.symm (by linarith))
          let q : ℝ → Plane := fun τ => (τ * |p.2 - x₀|, x₀ + (1 - τ) * (p.2 - x₀))
          have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
            have hc : Continuous q := (continuous_id.mul continuous_const).prodMk
              (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
            have hq0 : q 0 = p := Prod.ext (by simp [q, hp1_zero.symm]) (by simp [q])
            rw [← hq0]
            exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hq_in : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (q τ).1 ∧ rad x₀ (q τ) < T.ρ := by
            filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
            refine ⟨mul_pos hτ.1 (abs_pos.mpr hx_ne), ?_⟩
            have hrad_p : rad x₀ p = |p.2 - x₀| := by
              unfold rad; rw [← hp1_zero, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
            have hsq_lt : (q τ).1 ^ 2 + ((q τ).2 - x₀) ^ 2 < (p.2 - x₀) ^ 2 := by
              simp only [q, add_sub_cancel_left, mul_pow, sq_abs]
              have hprod : 0 < τ * (1 - τ) := mul_pos hτ.1 (by linarith [hτ.2])
              nlinarith [sq_pos_of_ne_zero hx_ne]
            have hrad_lt : rad x₀ (q τ) < |p.2 - x₀| := by
              unfold rad
              calc Real.sqrt ((q τ).1 ^ 2 + ((q τ).2 - x₀) ^ 2)
                  < Real.sqrt ((p.2 - x₀) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
                _ = |p.2 - x₀| := Real.sqrt_sq_eq_abs _
            exact hrad_lt.trans_le (hrad_p ▸ hrad)
          exact ⟨le_of_tendsto (hUc.tendsto.comp hq_lim) (hq_in.mono fun τ hτ => (hopen (q τ) hτ.1 hτ.2).1),
                 le_of_tendsto (hVc.tendsto.comp hq_lim) (hq_in.mono fun τ hτ => (hopen (q τ) hτ.1 hτ.2).2)⟩
        · let q : ℝ → Plane := fun τ => ((1 - τ) * p.1, x₀ + (1 - τ) * (p.2 - x₀))
          have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
            have hc : Continuous q := ((continuous_const.sub continuous_id).mul continuous_const).prodMk
              (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
            have hq0 : q 0 = p := Prod.ext (by simp [q]) (by simp [q])
            rw [← hq0]
            exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hq_in : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (q τ).1 ∧ rad x₀ (q τ) < T.ρ := by
            filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
            have h1τ : 0 < 1 - τ := by linarith [hτ.2]
            refine ⟨mul_pos h1τ hp1_pos, ?_⟩
            have hrad_q : rad x₀ (q τ) = (1 - τ) * rad x₀ p := by
              unfold rad; simp only [q, add_sub_cancel_left, mul_pow, ← mul_add]
              rw [Real.sqrt_mul (sq_nonneg (1 - τ)), Real.sqrt_sq h1τ.le]
            rw [hrad_q]; nlinarith [hτ.1, hrad_pos, hrad]
          exact ⟨le_of_tendsto (hUc.tendsto.comp hq_lim) (hq_in.mono fun τ hτ => (hopen (q τ) hτ.1 hτ.2).1),
                 le_of_tendsto (hVc.tendsto.comp hq_lim) (hq_in.mono fun τ hτ => (hopen (q τ) hτ.1 hτ.2).2)⟩
      exact ⟨hpass.1.trans (le_max_left _ _), hpass.2.trans (le_max_left _ _)⟩

/-- Local exterior residual bound near any turning point or smooth corner away from the
degenerate puncture `0` (`T.ρ < |x₀|`), feeding directly into `hbound_rest` of
`polarBounds_of_collar_chart`. -/
theorem turningPoint_polarResidual_bound_of_chart (T : TurningPointCollar x₀) (w : Weyl)
    (S : Finset ℝ) (nH : Vec) (K : ℝ → Vec) (hK : Continuous K)
    (hx₀ : T.ρ < |x₀|)
    (hchart : w.Chart S)
    (hS : ∀ x ∈ S, x = x₀ ∨ T.ρ < |x - x₀|)
    (hg : ∀ p : Plane, 0 < p.1 → rad x₀ p < T.ρ →
      w.g p = T.gram (tpU x₀ T.c p) (tpV x₀ T.c p)) :
    ∃ M : ℝ, ∀ p : Plane, 0 ≤ p.1 → rad x₀ p ≤ T.ρ →
      let P := Matrix.vecMulVec (K (cs 0 p)) nH
      ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) • P‖ ≤ M ∧
      ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) • P‖ ≤ M := by
  obtain ⟨M1, hM1⟩ := T.turningPoint_local_bounds_of_chart w S hchart hS hg
  have hK_comp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨MK, hMK⟩ := hK_comp.exists_bound_of_continuousOn
    (f := fun t => Matrix.vecMulVec (K t) nH)
    (by
      refine continuous_pi (fun i => continuous_pi (fun j => ?_)) |>.continuousOn
      exact ((continuous_apply i).comp hK).mul continuous_const)
  have hMK_nn : 0 ≤ MK := (norm_nonneg _).trans (hMK 0 ⟨by norm_num, by norm_num⟩)
  set δ := |x₀| - T.ρ
  have hδ_pos : 0 < δ := sub_pos.mpr hx₀
  refine ⟨M1 + (2 / δ) * MK, fun p hp1 hrad => ?_⟩
  obtain ⟨hU, hV⟩ := hM1 p hp1 hrad
  have hrad0_ge : δ ≤ rad 0 p := by
    have h1 : |p.2 - x₀| ≤ rad x₀ p := by
      unfold rad; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
    have h2 : |p.2| ≤ rad 0 p := by
      unfold rad; rw [sub_zero, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
    have h3 : |x₀| - |p.2| ≤ |p.2 - x₀| := by
      have := abs_sub_abs_le_abs_sub x₀ p.2
      rwa [abs_sub_comm] at this
    linarith
  have hrad0_pos : 0 < rad 0 p := lt_of_lt_of_le hδ_pos hrad0_ge
  have hrad0_sq : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    unfold rad; rw [sub_zero, Real.sq_sqrt (by positivity)]
  have hcs_mem : cs 0 p ∈ Icc (-1 : ℝ) 1 := by
    rw [cs, sub_zero, mem_Icc]
    have hle : |p.2| ≤ rad 0 p := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1, hrad0_sq])
    exact abs_le.mp (by rw [abs_div, abs_of_pos hrad0_pos, div_le_one hrad0_pos]; exact hle)
  have hP_le : ‖Matrix.vecMulVec (K (cs 0 p)) nH‖ ≤ MK := hMK (cs 0 p) hcs_mem
  have hp1_le : p.1 ≤ rad 0 p := by
    rw [← Real.sqrt_sq hp1]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2, hrad0_sq])
  have hp2_le : |p.2| ≤ rad 0 p := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1, hrad0_sq])
  have hcU : |2 * p.1 ^ 2 / rad 0 p ^ 3| ≤ 2 / δ := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : 2 * p.1 ^ 2 / rad 0 p ^ 3 ≤ 2 / rad 0 p := by
      rw [div_le_div_iff₀ (pow_pos hrad0_pos 3) hrad0_pos]
      have : p.1 ^ 2 ≤ rad 0 p ^ 2 := by nlinarith [hp1, hp1_le]
      nlinarith [hrad0_pos]
    exact h1.trans (div_le_div_of_nonneg_left two_pos.le hδ_pos hrad0_ge)
  have hcV : |2 * p.2 * p.1 / rad 0 p ^ 3| ≤ 2 / δ := by
    rw [abs_div, abs_of_pos (pow_pos hrad0_pos 3), abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg hp1]
    have h1 : 2 * |p.2| * p.1 / rad 0 p ^ 3 ≤ 2 / rad 0 p := by
      rw [div_le_div_iff₀ (pow_pos hrad0_pos 3) hrad0_pos]
      have : |p.2| * p.1 ≤ rad 0 p ^ 2 := by
        calc |p.2| * p.1 ≤ rad 0 p * rad 0 p := mul_le_mul hp2_le hp1_le hp1 hrad0_pos.le
          _ = rad 0 p ^ 2 := (sq _).symm
      nlinarith [hrad0_pos]
    exact h1.trans (div_le_div_of_nonneg_left two_pos.le hδ_pos hrad0_ge)
  dsimp only
  constructor
  · calc ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) • Matrix.vecMulVec (K (cs 0 p)) nH‖
        ≤ ‖w.U p‖ + ‖(2 * p.1 ^ 2 / rad 0 p ^ 3) • Matrix.vecMulVec (K (cs 0 p)) nH‖ :=
          norm_sub_le _ _
      _ = ‖w.U p‖ + |2 * p.1 ^ 2 / rad 0 p ^ 3| * ‖Matrix.vecMulVec (K (cs 0 p)) nH‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M1 + (2 / δ) * MK :=
          add_le_add hU (mul_le_mul hcU hP_le (norm_nonneg _) (div_nonneg two_pos.le hδ_pos.le))
  · calc ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) • Matrix.vecMulVec (K (cs 0 p)) nH‖
        ≤ ‖w.V p‖ + ‖(2 * p.2 * p.1 / rad 0 p ^ 3) • Matrix.vecMulVec (K (cs 0 p)) nH‖ :=
          norm_sub_le _ _
      _ = ‖w.V p‖ + |2 * p.2 * p.1 / rad 0 p ^ 3| * ‖Matrix.vecMulVec (K (cs 0 p)) nH‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M1 + (2 / δ) * MK :=
          add_le_add hV (mul_le_mul hcV hP_le (norm_nonneg _) (div_nonneg two_pos.le hδ_pos.le))

end TurningPointCollar

/-! ## Part II: Effective `U(1)²` torus action → unimodularity and complement invariance -/

/-- Oriented `2 × 2` integer determinant of two axial Killing vectors in `ℤ²`. -/
def detZ (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

theorem detZ_antisymm (u v : ℤ × ℤ) : detZ u v = -detZ v u := by
  unfold detZ; ring

theorem detZ_sq_eq_one_iff (u v : ℤ × ℤ) :
    ((u.1 : ℝ) * (rotation v) 2 - (u.2 : ℝ) * (rotation v) 1) ^ 2 = 1 ↔ (detZ u v) ^ 2 = 1 := by
  simp only [rotation, detZ, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor
  · intro h
    have hR : (((u.1 * v.2 - u.2 * v.1) ^ 2 : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast; exact h
    exact Int.cast_injective hR
  · intro h
    have hR : (((u.1 * v.2 - u.2 * v.1) ^ 2 : ℤ) : ℝ) = (1 : ℤ) := by exact_mod_cast h
    push_cast at hR
    exact hR

/-- Effectiveness of a `U(1)²` torus action on the normal `ℝ⁴` slice at a fixed point (expressed as
integer surjectivity of the span of the two primitive isotropy generators `vL, vR ∈ ℤ²` onto `ℤ²`)
forces unimodularity `(detZ vL vR)² = 1` and `index vL vR = 1`. -/
theorem unimodular_of_effective_basis (vL vR : ℤ × ℤ)
    (he1 : ∃ a b : ℤ, a * vL.1 + b * vR.1 = 1 ∧ a * vL.2 + b * vR.2 = 0)
    (he2 : ∃ c d : ℤ, c * vL.1 + d * vR.1 = 0 ∧ c * vL.2 + d * vR.2 = 1) :
    (detZ vL vR) ^ 2 = 1 ∧ index vL vR = 1 := by
  rcases he1 with ⟨a, b, h11, h12⟩
  rcases he2 with ⟨c, d, h21, h22⟩
  have hmul : (a * d - b * c) * detZ vL vR = 1 := by
    unfold detZ
    calc (a * d - b * c) * (vL.1 * vR.2 - vL.2 * vR.1)
        = (a * vL.1 + b * vR.1) * (c * vL.2 + d * vR.2) -
            (a * vL.2 + b * vR.2) * (c * vL.1 + d * vR.1) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [h11, h22, h12, h21]
      _ = 1 := by ring
  have hpm : detZ vL vR = 1 ∨ detZ vL vR = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hmul)
  constructor
  · rcases hpm with h | h <;> simp [h]
  · unfold index
    rcases hpm with h | h <;>
      · unfold detZ at h
        have h' : vL.1 * vR.2 - vL.2 * vR.1 = 1 ∨ vL.1 * vR.2 - vL.2 * vR.1 = -1 := by
          omega
        rcases h' with h1 | h1 <;> simp [h1]

/-- **Derivation of `unimodular_of_effective_basis` from effectiveness of the smooth `U(1)²`
linear isotropy action on `ℂ × ℂ`**:
At a fixed point of an effective `U(1)² = (ℝ / ℤ)²` action with integer weight rows `m, n : ℤ × ℤ`
(acting on `(z₁, z₂) ∈ ℂ × ℂ` by `(t₁, t₂) ↦ (e^{2πi (m·t)} z₁, e^{2πi (n·t)} z₂)`), triviality of
the kernel on `ℝ² / ℤ²` forces `(detZ m n)² = 1`. Consequently, any pair of primitive isotropy
axis generators `vL, vR ∈ ℤ²` fixing the two coordinate complex lines (`n·vL = 0, m·vR = 0`) with
unit transverse weight (`m·vL = ±1, n·vR = ±1`) satisfies the integer-basis hypotheses `he1, he2`
of `unimodular_of_effective_basis`, hence `(detZ vL vR)² = 1` and `index vL vR = 1`. -/
theorem effective_torus_action_unimodular (m n vL vR : ℤ × ℤ) (εL εR : ℤ)
    (heff : ∀ t₁ t₂ : ℝ,
      (∃ k₁ k₂ : ℤ,
        (m.1 : ℝ) * t₁ + (m.2 : ℝ) * t₂ = k₁ ∧ (n.1 : ℝ) * t₁ + (n.2 : ℝ) * t₂ = k₂) →
      ∃ a₁ a₂ : ℤ, t₁ = a₁ ∧ t₂ = a₂)
    (hεL : εL ^ 2 = 1) (hεR : εR ^ 2 = 1)
    (hmL : m.1 * vL.1 + m.2 * vL.2 = εL) (hnL : n.1 * vL.1 + n.2 * vL.2 = 0)
    (hmR : m.1 * vR.1 + m.2 * vR.2 = 0) (hnR : n.1 * vR.1 + n.2 * vR.2 = εR) :
    (detZ vL vR) ^ 2 = 1 ∧ index vL vR = 1 := by
  set D : ℤ := detZ m n
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hD0' : m.1 * n.2 - m.2 * n.1 = 0 := hD0
    have hnot_all_zero : ¬(m.1 = 0 ∧ m.2 = 0 ∧ n.1 = 0 ∧ n.2 = 0) := by
      rintro ⟨hm1, hm2, _, _⟩
      rw [hm1, hm2] at hmL
      simp only [zero_mul, add_zero] at hmL
      rw [← hmL] at hεL; norm_num at hεL
    have hker_absurd : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
        (m.1 : ℝ) * (-(q : ℝ)) + (m.2 : ℝ) * (p : ℝ) = 0 →
        (n.1 : ℝ) * (-(q : ℝ)) + (n.2 : ℝ) * (p : ℝ) = 0 → False := by
      intro p q hpq hm0 hn0
      let K : ℝ := |(p : ℝ)| + |(q : ℝ)| + 1
      have hK_pos : 0 < K := by dsimp [K]; positivity
      have h2K_pos : 0 < 2 * K := by positivity
      obtain ⟨a₁, a₂, ha₁, ha₂⟩ := heff (-(q : ℝ) / (2 * K)) ((p : ℝ) / (2 * K))
        ⟨0, 0,
          by rw [Int.cast_zero]; calc
            (m.1 : ℝ) * (-(q : ℝ) / (2 * K)) + (m.2 : ℝ) * ((p : ℝ) / (2 * K))
              = ((m.1 : ℝ) * (-(q : ℝ)) + (m.2 : ℝ) * (p : ℝ)) / (2 * K) := by ring
            _ = 0 := by rw [hm0, zero_div],
          by rw [Int.cast_zero]; calc
            (n.1 : ℝ) * (-(q : ℝ) / (2 * K)) + (n.2 : ℝ) * ((p : ℝ) / (2 * K))
              = ((n.1 : ℝ) * (-(q : ℝ)) + (n.2 : ℝ) * (p : ℝ)) / (2 * K) := by ring
            _ = 0 := by rw [hn0, zero_div]⟩
      have ha1_abs : |(a₁ : ℝ)| < 1 := by
        rw [← ha₁, abs_div, abs_neg, abs_of_pos h2K_pos, div_lt_one h2K_pos]
        dsimp [K]; linarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
      have ha2_abs : |(a₂ : ℝ)| < 1 := by
        rw [← ha₂, abs_div, abs_of_pos h2K_pos, div_lt_one h2K_pos]
        dsimp [K]; linarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
      have ha1_zero : a₁ = 0 := by
        have h1 : ((|a₁| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact ha1_abs
        have h2 : |a₁| < 1 := Int.cast_lt.mp h1
        have h3 := abs_lt.mp h2
        omega
      have ha2_zero : a₂ = 0 := by
        have h1 : ((|a₂| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact ha2_abs
        have h2 : |a₂| < 1 := Int.cast_lt.mp h1
        have h3 := abs_lt.mp h2
        omega
      rw [ha1_zero, Int.cast_zero] at ha₁
      rw [ha2_zero, Int.cast_zero] at ha₂
      have hq0 : q = 0 := by
        have : (q : ℝ) = 0 := by
          have := (div_eq_zero_iff.mp ha₁).resolve_right h2K_pos.ne'
          linarith
        exact Int.cast_eq_zero.mp this
      have hp0 : p = 0 := by
        have : (p : ℝ) = 0 := (div_eq_zero_iff.mp ha₂).resolve_right h2K_pos.ne'
        exact Int.cast_eq_zero.mp this
      rcases hpq with h | h
      · exact h hp0
      · exact h hq0
    by_cases hm : m.1 ≠ 0 ∨ m.2 ≠ 0
    · exact hker_absurd m.1 m.2 hm (by ring) (by
        have hR : ((m.1 * n.2 - m.2 * n.1 : ℤ) : ℝ) = 0 := by exact_mod_cast hD0'
        push_cast at hR; linarith)
    · push Not at hm
      have hn : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
        by_contra h; push Not at h
        exact hnot_all_zero ⟨hm.1, hm.2, h.1, h.2⟩
      exact hker_absurd n.1 n.2 hn (by simp [hm.1, hm.2]) (by ring)
  have hDR_ne : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  have hD_cast : (m.1 : ℝ) * (n.2 : ℝ) - (m.2 : ℝ) * (n.1 : ℝ) = (D : ℝ) := by
    dsimp only [D, detZ]; push_cast; ring
  -- Cramer's rule on `(1, 0)` and `(0, 1)` shows `D` divides all four entries of `[m; n]`.
  obtain ⟨a₁, a₂, ha₁, ha₂⟩ := heff ((n.2 : ℝ) / (D : ℝ)) (-(n.1 : ℝ) / (D : ℝ))
    ⟨1, 0,
      by rw [Int.cast_one]; calc
          (m.1 : ℝ) * ((n.2 : ℝ) / (D : ℝ)) + (m.2 : ℝ) * (-(n.1 : ℝ) / (D : ℝ))
            = ((m.1 : ℝ) * (n.2 : ℝ) - (m.2 : ℝ) * (n.1 : ℝ)) / (D : ℝ) := by ring
          _ = (D : ℝ) / (D : ℝ) := by rw [hD_cast]
          _ = 1 := div_self hDR_ne,
      by rw [Int.cast_zero]; ring⟩
  obtain ⟨b₁, b₂, hb₁, hb₂⟩ := heff (-(m.2 : ℝ) / (D : ℝ)) ((m.1 : ℝ) / (D : ℝ))
    ⟨0, 1,
      by rw [Int.cast_zero]; ring,
      by rw [Int.cast_one]; calc
          (n.1 : ℝ) * (-(m.2 : ℝ) / (D : ℝ)) + (n.2 : ℝ) * ((m.1 : ℝ) / (D : ℝ))
            = ((m.1 : ℝ) * (n.2 : ℝ) - (m.2 : ℝ) * (n.1 : ℝ)) / (D : ℝ) := by ring
          _ = (D : ℝ) / (D : ℝ) := by rw [hD_cast]
          _ = 1 := div_self hDR_ne⟩
  have hn2_eq : n.2 = a₁ * D := by
    have hR : (n.2 : ℝ) = (a₁ : ℝ) * (D : ℝ) := by
      have := congrArg (· * (D : ℝ)) ha₁
      rwa [div_mul_cancel₀ _ hDR_ne] at this
    exact Int.cast_injective (α := ℝ) (by push_cast; exact hR)
  have hn1_eq : -n.1 = a₂ * D := by
    have hR : -(n.1 : ℝ) = (a₂ : ℝ) * (D : ℝ) := by
      have := congrArg (· * (D : ℝ)) ha₂
      rwa [div_mul_cancel₀ _ hDR_ne] at this
    exact Int.cast_injective (α := ℝ) (by push_cast; exact hR)
  have hm2_eq : -m.2 = b₁ * D := by
    have hR : -(m.2 : ℝ) = (b₁ : ℝ) * (D : ℝ) := by
      have := congrArg (· * (D : ℝ)) hb₁
      rwa [div_mul_cancel₀ _ hDR_ne] at this
    exact Int.cast_injective (α := ℝ) (by push_cast; exact hR)
  have hm1_eq : m.1 = b₂ * D := by
    have hR : (m.1 : ℝ) = (b₂ : ℝ) * (D : ℝ) := by
      have := congrArg (· * (D : ℝ)) hb₂
      rwa [div_mul_cancel₀ _ hDR_ne] at this
    exact Int.cast_injective (α := ℝ) (by push_cast; exact hR)
  have hD_mul : D * (D * (b₂ * a₁ - b₁ * a₂)) = D * 1 := by
    calc D * (D * (b₂ * a₁ - b₁ * a₂))
        = (b₂ * D) * (a₁ * D) - (b₁ * D) * (a₂ * D) := by ring
      _ = m.1 * n.2 - (-m.2) * (-n.1) := by rw [← hm1_eq, ← hn2_eq, ← hm2_eq, ← hn1_eq]
      _ = m.1 * n.2 - m.2 * n.1 := by ring
      _ = D * 1 := by dsimp [D, detZ]; ring
  have hD_unit : D * (b₂ * a₁ - b₁ * a₂) = 1 := mul_left_cancel₀ hD_ne hD_mul
  have hD_sq : D ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hD_unit with h | h <;> simp [h]
  -- Explicitly invert `vL, vR` via `D² = 1` and discharge `unimodular_of_effective_basis`.
  have hvL1 : vL.1 = D * εL * n.2 := by
    have h1 : D * vL.1 = n.2 * εL := by
      dsimp only [D, detZ]
      linear_combination n.2 * hmL - m.2 * hnL
    calc vL.1 = D ^ 2 * vL.1 := by rw [hD_sq, one_mul]
      _ = D * (D * vL.1) := by ring
      _ = D * (n.2 * εL) := by rw [h1]
      _ = D * εL * n.2 := by ring
  have hvL2 : vL.2 = -(D * εL * n.1) := by
    have h1 : D * vL.2 = -(n.1 * εL) := by
      dsimp only [D, detZ]
      linear_combination -n.1 * hmL + m.1 * hnL
    calc vL.2 = D ^ 2 * vL.2 := by rw [hD_sq, one_mul]
      _ = D * (D * vL.2) := by ring
      _ = D * (-(n.1 * εL)) := by rw [h1]
      _ = -(D * εL * n.1) := by ring
  have hvR1 : vR.1 = -(D * εR * m.2) := by
    have h1 : D * vR.1 = -(m.2 * εR) := by
      dsimp only [D, detZ]
      linear_combination n.2 * hmR - m.2 * hnR
    calc vR.1 = D ^ 2 * vR.1 := by rw [hD_sq, one_mul]
      _ = D * (D * vR.1) := by ring
      _ = D * (-(m.2 * εR)) := by rw [h1]
      _ = -(D * εR * m.2) := by ring
  have hvR2 : vR.2 = D * εR * m.1 := by
    have h1 : D * vR.2 = m.1 * εR := by
      dsimp only [D, detZ]
      linear_combination -n.1 * hmR + m.1 * hnR
    calc vR.2 = D ^ 2 * vR.2 := by rw [hD_sq, one_mul]
      _ = D * (D * vR.2) := by ring
      _ = D * (m.1 * εR) := by rw [h1]
      _ = D * εR * m.1 := by ring
  refine unimodular_of_effective_basis vL vR ?_ ?_
  · refine ⟨εL * m.1, εR * n.1, ?_, ?_⟩
    · rw [hvL1, hvR1]
      have hD_def : m.1 * n.2 - m.2 * n.1 = D := rfl
      linear_combination (D * m.1 * n.2) * hεL - (D * n.1 * m.2) * hεR + D * hD_def + hD_sq
    · rw [hvL2, hvR2]
      linear_combination -(D * m.1 * n.1) * hεL + (D * m.1 * n.1) * hεR
  · refine ⟨εL * m.2, εR * n.2, ?_, ?_⟩
    · rw [hvL1, hvR1]
      linear_combination (D * m.2 * n.2) * hεL - (D * m.2 * n.2) * hεR
    · rw [hvL2, hvR2]
      have hD_def : m.1 * n.2 - m.2 * n.1 = D := rfl
      linear_combination -(D * m.2 * n.1) * hεL + (D * n.2 * m.1) * hεR + D * hD_def + hD_sq

/-- Any two unimodular complements `u, w ∈ ℤ²` of the same primitive axis generator `v ∈ ℤ²`
differ by a sign and an integer multiple of `v`. -/
theorem unimodular_span_decomp (u w v : ℤ × ℤ)
    (hu : (detZ u v) ^ 2 = 1) (hw : (detZ w v) ^ 2 = 1) :
    ∃ ε k : ℤ, ε ^ 2 = 1 ∧
      rotation u = (ε : ℝ) • rotation w + (k : ℝ) • rotation v := by
  let Du := detZ u v
  let Dw := detZ w v
  refine ⟨Dw * Du, Dw * (u.2 * w.1 - u.1 * w.2), ?_, ?_⟩
  · calc (Dw * Du) ^ 2 = Dw ^ 2 * Du ^ 2 := by ring
      _ = 1 * 1 := by rw [hw, hu]
      _ = 1 := one_mul 1
  · have hDw : (Dw : ℝ) ^ 2 = 1 := by exact_mod_cast hw
    have h1 : (Dw : ℝ) ^ 2 * (u.1 : ℝ) =
        (Dw : ℝ) * (Du : ℝ) * (w.1 : ℝ) +
          (Dw : ℝ) * ((u.2 : ℝ) * (w.1 : ℝ) - (u.1 : ℝ) * (w.2 : ℝ)) * (v.1 : ℝ) := by
      dsimp only [Du, Dw, detZ]; push_cast; ring
    have h2 : (Dw : ℝ) ^ 2 * (u.2 : ℝ) =
        (Dw : ℝ) * (Du : ℝ) * (w.2 : ℝ) +
          (Dw : ℝ) * ((u.2 : ℝ) * (w.1 : ℝ) - (u.1 : ℝ) * (w.2 : ℝ)) * (v.2 : ℝ) := by
      dsimp only [Du, Dw, detZ]; push_cast; ring
    rw [hDw, one_mul] at h1 h2
    ext i
    fin_cases i
    · simp [rotation]
    · simp only [Fin.reduceFinMk, rotation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one]
      push_cast
      linarith
    · simp only [Fin.reduceFinMk, rotation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast
      linarith

/-- **Complement invariance along an axis**: whenever `G` is symmetric and `rotation v ∈ ker G`,
every unimodular complement `u` of `v` gives the exact same squared norm
`rotation u ⬝ᵥ G *ᵥ rotation u`. -/
theorem quad_eq_of_ker_unimodular (G : Mat) (hG : Gᵀ = G) (u w v : ℤ × ℤ)
    (hker : G *ᵥ rotation v = 0)
    (hu : (detZ u v) ^ 2 = 1) (hw : (detZ w v) ^ 2 = 1) :
    rotation u ⬝ᵥ G *ᵥ rotation u = rotation w ⬝ᵥ G *ᵥ rotation w := by
  obtain ⟨ε, k, hε, hdecomp⟩ := unimodular_span_decomp u w v hu hw
  have hεR : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
  have hGv_left : ∀ x : Vec, rotation v ⬝ᵥ G *ᵥ x = 0 := fun x => by
    calc rotation v ⬝ᵥ G *ᵥ x = (rotation v ᵥ* G) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (Gᵀ *ᵥ rotation v) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (G *ᵥ rotation v) ⬝ᵥ x := by rw [hG]
      _ = 0 ⬝ᵥ x := by rw [hker]
      _ = 0 := zero_dotProduct x
  rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hker, smul_zero,
    add_zero, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    hGv_left, smul_zero, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    hεR, one_mul]

/-! ## Part III: Doubled-area expansion, iterated boundary derivatives, and Weyl distance -/

/-- Exact `3 × 3` determinant asymptotic at a corner: in adapted coordinates `(t, ψ_L, ψ_R)` where
`G_{00} → -r0²`, `G_{11} / p² → a_L²`, `G_{22} / q² → a_R²`, and the off-diagonal terms satisfy
`G_{01} / p → 0`, `G_{02} / q → 0`, `G_{12} / (p q) → 0` along a filter `l` where `p > 0, q > 0`,
the doubled Weyl radius `y = 2 √(-det G)` obeys `y / (2 p q) → r0 a_L a_R`. -/
theorem corner_doubled_area_tendsto {α : Type*} {l : Filter α}
    (G : α → Mat) (p q : α → ℝ) (r0 a_L a_R : ℝ)
    (hr : 0 < r0) (haL : 0 < a_L) (haR : 0 < a_R)
    (hp : ∀ᶠ x in l, 0 < p x) (hq : ∀ᶠ x in l, 0 < q x)
    (hsymm : ∀ᶠ x in l, (G x)ᵀ = G x)
    (h00 : Tendsto (fun x => G x 0 0) l (𝓝 (-(r0 ^ 2))))
    (h11 : Tendsto (fun x => G x 1 1 / p x ^ 2) l (𝓝 (a_L ^ 2)))
    (h22 : Tendsto (fun x => G x 2 2 / q x ^ 2) l (𝓝 (a_R ^ 2)))
    (h01 : Tendsto (fun x => G x 0 1 / p x) l (𝓝 0))
    (h02 : Tendsto (fun x => G x 0 2 / q x) l (𝓝 0))
    (h12 : Tendsto (fun x => G x 1 2 / (p x * q x)) l (𝓝 0)) :
    Tendsto (fun x => (2 * Real.sqrt (-(G x).det)) / (2 * p x * q x)) l
      (𝓝 (r0 * a_L * a_R)) := by
  have hdet_ratio :
      Tendsto (fun x => -(G x).det / (p x ^ 2 * q x ^ 2)) l (𝓝 (r0 ^ 2 * a_L ^ 2 * a_R ^ 2)) := by
    have hlim :
        Tendsto (fun x =>
          -(G x 0 0 * (G x 1 1 / p x ^ 2) * (G x 2 2 / q x ^ 2)
            + 2 * (G x 0 1 / p x) * (G x 1 2 / (p x * q x)) * (G x 0 2 / q x)
            - G x 0 0 * (G x 1 2 / (p x * q x)) ^ 2
            - (G x 1 1 / p x ^ 2) * (G x 0 2 / q x) ^ 2
            - (G x 2 2 / q x ^ 2) * (G x 0 1 / p x) ^ 2)) l
          (𝓝 (-((-(r0 ^ 2)) * a_L ^ 2 * a_R ^ 2 + 2 * 0 * 0 * 0
            - (-(r0 ^ 2)) * 0 ^ 2 - a_L ^ 2 * 0 ^ 2 - a_R ^ 2 * 0 ^ 2))) := by
      exact (((((h00.mul h11).mul h22).add
        ((((tendsto_const_nhds.mul h01).mul h12).mul h02))).sub
        (h00.mul (h12.pow 2))).sub
        (h11.mul (h02.pow 2))).sub
        (h22.mul (h01.pow 2)) |>.neg
    have htarget :
        -((-(r0 ^ 2)) * a_L ^ 2 * a_R ^ 2 + 2 * 0 * 0 * 0
          - (-(r0 ^ 2)) * 0 ^ 2 - a_L ^ 2 * 0 ^ 2 - a_R ^ 2 * 0 ^ 2) =
        r0 ^ 2 * a_L ^ 2 * a_R ^ 2 := by ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [hp, hq, hsymm] with x hpx hqx hsx
    have h10 : G x 1 0 = G x 0 1 := by
      have := congrFun (congrFun hsx 0) 1
      simpa [Matrix.transpose_apply] using this
    have h20 : G x 2 0 = G x 0 2 := by
      have := congrFun (congrFun hsx 0) 2
      simpa [Matrix.transpose_apply] using this
    have h21 : G x 2 1 = G x 1 2 := by
      have := congrFun (congrFun hsx 1) 2
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.det_fin_three, h10, h20, h21]
    have hp0 : p x ≠ 0 := hpx.ne'
    have hq0 : q x ≠ 0 := hqx.ne'
    field_simp [hp0, hq0]
    ring
  have hsqrt :
      Tendsto (fun x => Real.sqrt (-(G x).det / (p x ^ 2 * q x ^ 2))) l
        (𝓝 (Real.sqrt (r0 ^ 2 * a_L ^ 2 * a_R ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp hdet_ratio
  have hsqrt_val : Real.sqrt (r0 ^ 2 * a_L ^ 2 * a_R ^ 2) = r0 * a_L * a_R := by
    rw [show r0 ^ 2 * a_L ^ 2 * a_R ^ 2 = (r0 * a_L * a_R) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_val] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hp, hq] with x hpx hqx
  have hpq : 0 < p x * q x := mul_pos hpx hqx
  have hsq : Real.sqrt (p x ^ 2 * q x ^ 2) = p x * q x := by
    rw [show p x ^ 2 * q x ^ 2 = (p x * q x) ^ 2 by ring, Real.sqrt_sq hpq.le]
  rw [Real.sqrt_div' _ (by positivity), hsq]
  field_simp [hpx.ne', hqx.ne']

/-- Exact normal boundary derivative `∂_p y(0, q)` of `y(p, q) = 2 √(-det G(p, q))` along the
left axis `p = 0`: when `G(p, q)` is symmetric with `G(0, q).det = 0`, `G(p, q) 1 1 / p² → A`,
`G(p, q) 0 1 / p → 0`, `G(p, q) 1 2 / p → 0`, and `G(p, q)_{00, 22, 02} → G(0, q)_{00, 22, 02}`,
the right-hand `p`-derivative of `y` at `0` equals
`2 √(A * (G(0, q) 0 2 ^ 2 - G(0, q) 0 0 * G(0, q) 2 2))`. -/
theorem corner_boundary_deriv_L {G : ℝ → Mat} {A : ℝ}
    (hdet0 : (G 0).det = 0)
    (hsymm : ∀ᶠ p in 𝓝[>] (0 : ℝ), (G p)ᵀ = G p)
    (h00 : Tendsto (fun p => G p 0 0) (𝓝[>] 0) (𝓝 (G 0 0 0)))
    (h22 : Tendsto (fun p => G p 2 2) (𝓝[>] 0) (𝓝 (G 0 2 2)))
    (h02 : Tendsto (fun p => G p 0 2) (𝓝[>] 0) (𝓝 (G 0 0 2)))
    (h11 : Tendsto (fun p => G p 1 1 / p ^ 2) (𝓝[>] 0) (𝓝 A))
    (h01 : Tendsto (fun p => G p 0 1 / p) (𝓝[>] 0) (𝓝 0))
    (h12 : Tendsto (fun p => G p 1 2 / p) (𝓝[>] 0) (𝓝 0)) :
    HasDerivWithinAt (fun p => 2 * Real.sqrt (-(G p).det))
      (2 * Real.sqrt (A * (G 0 0 2 ^ 2 - G 0 0 0 * G 0 2 2))) (Ici 0) 0 := by
  have hdet_ratio : Tendsto (fun p => -(G p).det / p ^ 2) (𝓝[>] 0)
      (𝓝 (A * (G 0 0 2 ^ 2 - G 0 0 0 * G 0 2 2))) := by
    have hlim :
        Tendsto (fun p =>
          -(G p 0 0 * (G p 1 1 / p ^ 2) * G p 2 2
            + 2 * (G p 0 1 / p) * (G p 1 2 / p) * G p 0 2
            - G p 0 0 * (G p 1 2 / p) ^ 2
            - (G p 1 1 / p ^ 2) * G p 0 2 ^ 2
            - G p 2 2 * (G p 0 1 / p) ^ 2)) (𝓝[>] 0)
          (𝓝 (-(G 0 0 0 * A * G 0 2 2 + 2 * 0 * 0 * G 0 0 2 - G 0 0 0 * 0 ^ 2 -
            A * G 0 0 2 ^ 2 - G 0 2 2 * 0 ^ 2))) :=
      (((((h00.mul h11).mul h22).add
        (((tendsto_const_nhds.mul h01).mul h12).mul h02)).sub
        (h00.mul (h12.pow 2))).sub
        (h11.mul (h02.pow 2))).sub
        (h22.mul (h01.pow 2)) |>.neg
    have htarget :
        -(G 0 0 0 * A * G 0 2 2 + 2 * 0 * 0 * G 0 0 2 - G 0 0 0 * 0 ^ 2 -
          A * G 0 0 2 ^ 2 - G 0 2 2 * 0 ^ 2) =
        A * (G 0 0 2 ^ 2 - G 0 0 0 * G 0 2 2) := by ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsymm] with p (hp : 0 < p) hsp
    have h10 : G p 1 0 = G p 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsp 0) 1
    have h20 : G p 2 0 = G p 0 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsp 0) 2
    have h21 : G p 2 1 = G p 1 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsp 1) 2
    rw [Matrix.det_fin_three, h10, h20, h21]
    field_simp [hp.ne']; ring
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hdet_ratio
  have hslope : Tendsto (fun p => (2 * Real.sqrt (-(G p).det) - 2 * Real.sqrt (-(G 0).det)) / (p - 0))
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt (A * (G 0 0 2 ^ 2 - G 0 0 0 * G 0 2 2)))) := by
    refine (tendsto_const_nhds.mul hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    simp only [Function.comp_apply, hdet0, neg_zero, Real.sqrt_zero, mul_zero, sub_zero]
    rw [Real.sqrt_div' _ (sq_nonneg p), Real.sqrt_sq hp.le]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  exact hslope.congr fun p => (slope_def_field _ _ _).symm

/-- Exact normal boundary derivative `∂_q y(p, 0)` of `y(p, q) = 2 √(-det G(p, q))` along the
right axis `q = 0`. -/
theorem corner_boundary_deriv_R {G : ℝ → Mat} {B : ℝ}
    (hdet0 : (G 0).det = 0)
    (hsymm : ∀ᶠ q in 𝓝[>] (0 : ℝ), (G q)ᵀ = G q)
    (h00 : Tendsto (fun q => G q 0 0) (𝓝[>] 0) (𝓝 (G 0 0 0)))
    (h11 : Tendsto (fun q => G q 1 1) (𝓝[>] 0) (𝓝 (G 0 1 1)))
    (h01 : Tendsto (fun q => G q 0 1) (𝓝[>] 0) (𝓝 (G 0 0 1)))
    (h22 : Tendsto (fun q => G q 2 2 / q ^ 2) (𝓝[>] 0) (𝓝 B))
    (h02 : Tendsto (fun q => G q 0 2 / q) (𝓝[>] 0) (𝓝 0))
    (h12 : Tendsto (fun q => G q 1 2 / q) (𝓝[>] 0) (𝓝 0)) :
    HasDerivWithinAt (fun q => 2 * Real.sqrt (-(G q).det))
      (2 * Real.sqrt (B * (G 0 0 1 ^ 2 - G 0 0 0 * G 0 1 1))) (Ici 0) 0 := by
  have hdet_ratio : Tendsto (fun q => -(G q).det / q ^ 2) (𝓝[>] 0)
      (𝓝 (B * (G 0 0 1 ^ 2 - G 0 0 0 * G 0 1 1))) := by
    have hlim :
        Tendsto (fun q =>
          -(G q 0 0 * G q 1 1 * (G q 2 2 / q ^ 2)
            + 2 * G q 0 1 * (G q 1 2 / q) * (G q 0 2 / q)
            - G q 0 0 * (G q 1 2 / q) ^ 2
            - G q 1 1 * (G q 0 2 / q) ^ 2
            - (G q 2 2 / q ^ 2) * G q 0 1 ^ 2)) (𝓝[>] 0)
          (𝓝 (-(G 0 0 0 * G 0 1 1 * B + 2 * G 0 0 1 * 0 * 0 - G 0 0 0 * 0 ^ 2 -
            G 0 1 1 * 0 ^ 2 - B * G 0 0 1 ^ 2))) :=
      (((((h00.mul h11).mul h22).add
        (((tendsto_const_nhds.mul h01).mul h12).mul h02)).sub
        (h00.mul (h12.pow 2))).sub
        (h11.mul (h02.pow 2))).sub
        (h22.mul (h01.pow 2)) |>.neg
    have htarget :
        -(G 0 0 0 * G 0 1 1 * B + 2 * G 0 0 1 * 0 * 0 - G 0 0 0 * 0 ^ 2 -
          G 0 1 1 * 0 ^ 2 - B * G 0 0 1 ^ 2) =
        B * (G 0 0 1 ^ 2 - G 0 0 0 * G 0 1 1) := by ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsymm] with q (hq : 0 < q) hsq
    have h10 : G q 1 0 = G q 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsq 0) 1
    have h20 : G q 2 0 = G q 0 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsq 0) 2
    have h21 : G q 2 1 = G q 1 2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsq 1) 2
    rw [Matrix.det_fin_three, h10, h20, h21]
    field_simp [hq.ne']; ring
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hdet_ratio
  have hslope : Tendsto (fun q => (2 * Real.sqrt (-(G q).det) - 2 * Real.sqrt (-(G 0).det)) / (q - 0))
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt (B * (G 0 0 1 ^ 2 - G 0 0 0 * G 0 1 1)))) := by
    refine (tendsto_const_nhds.mul hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    simp only [Function.comp_apply, hdet0, neg_zero, Real.sqrt_zero, mul_zero, sub_zero]
    rw [Real.sqrt_div' _ (sq_nonneg q), Real.sqrt_sq hq.le]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  exact hslope.congr fun p => (slope_def_field _ _ _).symm

/-- Harmonic-conjugate FTC asymptotic: if a flux density `F` is continuous on `[0, δ]` with
`F(s) / (2 s) → c` as `s → 0⁺`, then `(∫_0^u F(s) ds) / u² → c` as `u → 0⁺`. -/
theorem integral_div_sq_tendsto {F : ℝ → ℝ} {δ c : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn F (Icc 0 δ))
    (hF_lim : Tendsto (fun s => F s / (2 * s)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u => (∫ s in (0 : ℝ)..u, F s) / u ^ 2) (𝓝[>] 0) (𝓝 c) := by
  have hF0 : F 0 = 0 := by
    have h2s : Tendsto (fun s : ℝ => (2 : ℝ) * s) (𝓝[>] 0) (𝓝 (2 * 0)) :=
      ((continuous_const.mul continuous_id).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have hmul : Tendsto (fun s : ℝ => (2 * s) * (F s / (2 * s))) (𝓝[>] 0) (𝓝 ((2 * 0) * c)) :=
      h2s.mul hF_lim
    simp only [mul_zero, zero_mul] at hmul
    have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      field_simp [hs.ne']
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo 0 δ] 0 :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Ioo_mem_nhdsGT hδ))
    have hcont_gt : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      ((hF_cont 0 ⟨le_rfl, hδ.le⟩).mono Ioo_subset_Icc_self).mono_left hle_nhds
    exact tendsto_nhds_unique hcont_gt hF_lim0
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_ev := (Metric.tendsto_nhds.mp hF_lim) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim_ev
  rcases hlim_ev with ⟨η, hη_pos, hη⟩
  set ρ := min δ η
  have hρ_pos : 0 < ρ := lt_min hδ hη_pos
  have hIoo : Ioo 0 ρ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hρ_pos
  filter_upwards [hIoo] with u hu
  have hu_pos : 0 < u := hu.1
  have hu_le_δ : u ≤ δ := hu.2.le.trans (min_le_left _ _)
  have hu_lt_η : u < η := hu.2.trans_le (min_le_right _ _)
  have hsub_u : Icc 0 u ⊆ Icc 0 δ := Icc_subset_Icc_right hu_le_δ
  have hint_F : IntervalIntegrable F MeasureTheory.volume 0 u :=
    (hF_cont.mono hsub_u).intervalIntegrable_of_Icc hu_pos.le
  have hint_lin : IntervalIntegrable (fun s : ℝ => 2 * c * s) MeasureTheory.volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  have hlin_val : ∫ s in (0 : ℝ)..u, (2 * c * s) = c * u ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (f := fun s => c * s ^ 2) (f' := fun s => 2 * c * s)
      (fun s _ => by
        convert (hasDerivAt_pow 2 s).const_mul c using 1
        ring)
      hint_lin
    simpa using h1
  have hdiff : (∫ s in (0 : ℝ)..u, F s) / u ^ 2 - c =
      (∫ s in (0 : ℝ)..u, (F s - 2 * c * s)) / u ^ 2 := by
    rw [intervalIntegral.integral_sub hint_F hint_lin, hlin_val]
    field_simp [hu_pos.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
  have hpt : ∀ s ∈ Icc (0 : ℝ) u, ‖F s - 2 * c * s‖ ≤ ε * s := by
    intro s hs
    rw [Real.norm_eq_abs]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [hF0]
    · have hs_dist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact hs.2.trans_lt hu_lt_η
      have hlt := hη hs_dist hs_pos
      rw [Real.dist_eq] at hlt
      have heq : F s - 2 * c * s = (2 * s) * (F s / (2 * s) - c) := by
        field_simp [hs_pos.ne']
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * s)]
      nlinarith
  have hnorm_le : ‖∫ s in (0 : ℝ)..u, (F s - 2 * c * s)‖ ≤ ∫ s in (0 : ℝ)..u, ε * s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hu_pos.le
      (Filter.Eventually.of_forall fun s hs => hpt s (Ioc_subset_Icc_self hs))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
  have hrhs_val : ∫ s in (0 : ℝ)..u, ε * s = (ε / 2) * u ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (f := fun s => (ε / 2) * s ^ 2) (f' := fun s => ε * s)
      (fun s _ => by
        convert (hasDerivAt_pow 2 s).const_mul (ε / 2) using 1
        ring)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
    simpa using h1
  rw [Real.norm_eq_abs, hrhs_val] at hnorm_le
  have hdiv_le : |∫ s in (0 : ℝ)..u, (F s - 2 * c * s)| / u ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
    exact hnorm_le
  linarith

/-- Construct a local right-axis inverse `ρR` for `xR(p) = x0 + ∫₀ᵖ FR` from `FR(p) / (2 p) → c > 0`. -/
theorem exists_right_corner_inverse {F : ℝ → ℝ} {x0 δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hF_cont : ContinuousOn F (Icc 0 δ))
    (hF_lim : Tendsto (fun s => F s / (2 * s)) (𝓝[>] 0) (𝓝 c)) :
    ∃ ρR : ℝ → ℝ,
      Tendsto ρR (End.right.germ x0) (𝓝[>] 0) ∧
      ∀ᶠ z in End.right.germ x0, x0 + (∫ s in (0 : ℝ)..ρR z, F s) = z := by
  have hev := hF_lim.eventually (Ioi_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη_pos, hη⟩ := hev
  set δ₁ := min (η / 2) δ
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη_pos) hδ
  have hδ₁_le : δ₁ ≤ δ := min_le_right _ _
  have hF_pos : ∀ s ∈ Ioo 0 δ₁, 0 < F s := fun s hs => by
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hη_pos).le)
    have hdiv : 0 < F s / (2 * s) := hη hdist hs.1
    exact (div_pos_iff_of_pos_right (by positivity [hs.1])).mp hdiv
  let xR : ℝ → ℝ := fun p => x0 + ∫ s in (0 : ℝ)..p, F s
  have hF_cont1 : ContinuousOn F (Icc 0 δ₁) := hF_cont.mono (Icc_subset_Icc_right hδ₁_le)
  have hxR_cont : ContinuousOn xR (Icc 0 δ₁) := by
    have hint : IntervalIntegrable F MeasureTheory.volume 0 δ₁ :=
      hF_cont1.intervalIntegrable_of_Icc hδ₁_pos.le
    have hc_int := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le hδ₁_pos.le]; exact ⟨le_rfl, hδ₁_pos.le⟩)
    rw [uIcc_of_le hδ₁_pos.le] at hc_int
    exact continuousOn_const.add hc_int
  have hxR_mono : StrictMonoOn xR (Icc 0 δ₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ₁) hxR_cont
    intro p hp
    rw [interior_Icc] at hp
    have hint : IntervalIntegrable F MeasureTheory.volume 0 p :=
      (hF_cont1.mono (Icc_subset_Icc_right hp.2.le)).intervalIntegrable_of_Icc hp.1.le
    have hderiv_int := intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioo 0 δ₁, isOpen_Ioo.mem_nhds hp,
        (hF_cont1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hF_cont1.continuousAt (Icc_mem_nhds hp.1 hp.2))
    have hd : HasDerivAt xR (F p) p := hderiv_int.const_add x0
    rw [hd.deriv]
    exact hF_pos p hp
  have hxR0 : xR 0 = x0 := by simp [xR]
  have hxR_gt : x0 < xR δ₁ := by
    rw [← hxR0]; exact hxR_mono ⟨le_rfl, hδ₁_pos.le⟩ ⟨hδ₁_pos.le, le_rfl⟩ hδ₁_pos
  obtain ⟨ρR, h0, _, _, hmap_oo, hcont_ρ, _, hright⟩ :=
    exists_strictMono_inv hδ₁_pos hxR_cont hxR_mono
  rw [hxR0] at h0 hmap_oo hcont_ρ hright
  refine ⟨ρR, ?_, ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hle : End.right.germ x0 ≤ 𝓝[Icc x0 (xR δ₁)] x0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsGT hxR_gt] with z hz
          exact Ioo_subset_Icc_self hz))
      have ht := (hcont_ρ x0 ⟨le_rfl, hxR_gt.le⟩).tendsto.mono_left hle
      rwa [h0] at ht
    · filter_upwards [Ioo_mem_nhdsGT hxR_gt] with z hz
      exact (hmap_oo hz).1
  · filter_upwards [Ioo_mem_nhdsGT hxR_gt] with z hz
    exact hright z (Ioo_subset_Icc_self hz)

/-- Construct a local left-axis inverse `ρL` for `xL(q) = x0 - ∫₀^q FL` from `FL(q) / (2 q) → c > 0`. -/
theorem exists_left_corner_inverse {F : ℝ → ℝ} {x0 δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hF_cont : ContinuousOn F (Icc 0 δ))
    (hF_lim : Tendsto (fun s => F s / (2 * s)) (𝓝[>] 0) (𝓝 c)) :
    ∃ ρL : ℝ → ℝ,
      Tendsto ρL (End.left.germ x0) (𝓝[>] 0) ∧
      ∀ᶠ z in End.left.germ x0, x0 - (∫ s in (0 : ℝ)..ρL z, F s) = z := by
  have hev := hF_lim.eventually (Ioi_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη_pos, hη⟩ := hev
  set δ₁ := min (η / 2) δ
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hη_pos) hδ
  have hδ₁_le : δ₁ ≤ δ := min_le_right _ _
  have hF_pos : ∀ s ∈ Ioo 0 δ₁, 0 < F s := fun s hs => by
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hη_pos).le)
    have hdiv : 0 < F s / (2 * s) := hη hdist hs.1
    exact (div_pos_iff_of_pos_right (by positivity [hs.1])).mp hdiv
  let xL : ℝ → ℝ := fun q => x0 - ∫ s in (0 : ℝ)..q, F s
  have hF_cont1 : ContinuousOn F (Icc 0 δ₁) := hF_cont.mono (Icc_subset_Icc_right hδ₁_le)
  have hxL_cont : ContinuousOn xL (Icc 0 δ₁) := by
    have hint : IntervalIntegrable F MeasureTheory.volume 0 δ₁ :=
      hF_cont1.intervalIntegrable_of_Icc hδ₁_pos.le
    have hc_int := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le hδ₁_pos.le]; exact ⟨le_rfl, hδ₁_pos.le⟩)
    rw [uIcc_of_le hδ₁_pos.le] at hc_int
    exact continuousOn_const.sub hc_int
  have hxL_anti : StrictAntiOn xL (Icc 0 δ₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 δ₁) hxL_cont
    intro q hq
    rw [interior_Icc] at hq
    have hint : IntervalIntegrable F MeasureTheory.volume 0 q :=
      (hF_cont1.mono (Icc_subset_Icc_right hq.2.le)).intervalIntegrable_of_Icc hq.1.le
    have hderiv_int := intervalIntegral.integral_hasDerivAt_right hint
      ⟨Ioo 0 δ₁, isOpen_Ioo.mem_nhds hq,
        (hF_cont1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hF_cont1.continuousAt (Icc_mem_nhds hq.1 hq.2))
    have hd : HasDerivAt xL (-F q) q := hderiv_int.const_sub x0
    rw [hd.deriv]
    exact neg_lt_zero.mpr (hF_pos q hq)
  have hxL0 : xL 0 = x0 := by simp [xL]
  have hxL_lt : xL δ₁ < x0 := by
    rw [← hxL0]; exact hxL_anti ⟨le_rfl, hδ₁_pos.le⟩ ⟨hδ₁_pos.le, le_rfl⟩ hδ₁_pos
  obtain ⟨ρL, _, h0, _, hmap_oo, hcont_ρ, _, hright⟩ :=
    exists_strictAnti_inv hδ₁_pos hxL_cont hxL_anti
  rw [hxL0] at h0 hmap_oo hcont_ρ hright
  refine ⟨ρL, ?_, ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hle : End.left.germ x0 ≤ 𝓝[Icc (xL δ₁) x0] x0 :=
        le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT hxL_lt] with z hz
          exact Ioo_subset_Icc_self hz))
      have ht := (hcont_ρ x0 ⟨hxL_lt.le, le_rfl⟩).tendsto.mono_left hle
      rwa [h0] at ht
    · filter_upwards [Ioo_mem_nhdsLT hxL_lt] with z hz
      exact (hmap_oo hz).1
  · filter_upwards [Ioo_mem_nhdsLT hxL_lt] with z hz
    exact hright z (Ioo_subset_Icc_self hz)

/-- One-sided quotient limit pulled back along a boundary parametrization `φ` with inverse `ρ`. -/
theorem quotient_slope_along_param {d : End} {x0 c A : ℝ} (hc : c ≠ 0)
    {f φ ρ : ℝ → ℝ}
    (hρ : Tendsto ρ (d.germ x0) (𝓝[>] 0))
    (hinv : ∀ᶠ z in d.germ x0, φ (ρ z) = z)
    (hφ_sq : Tendsto (fun s => d.sign * (φ s - x0) / s ^ 2) (𝓝[>] 0) (𝓝 c))
    (hf_sq : Tendsto (fun s => f (φ s) / s ^ 2) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun z => f z / (d.sign * (z - x0))) (d.germ x0) (𝓝 (A / c)) := by
  have hratio : Tendsto (fun s => (f (φ s) / s ^ 2) / (d.sign * (φ s - x0) / s ^ 2))
      (𝓝[>] 0) (𝓝 (A / c)) := hf_sq.div hφ_sq hc
  have hcomp := hratio.comp hρ
  refine hcomp.congr' ?_
  have hρ_pos : ∀ᶠ z in d.germ x0, 0 < ρ z := hρ.eventually self_mem_nhdsWithin
  filter_upwards [hinv, hρ_pos] with z hfz hρz
  dsimp only [Function.comp_apply]
  rw [hfz]
  have hsq : ρ z ^ 2 ≠ 0 := pow_ne_zero 2 hρz.ne'
  field_simp [hsq]

/-! ## Part IV: Geodesic corner bridge to `CornerChart` and simultaneous periods -/

/-- Local product-cone / smooth axis-axis corner chart at `x0` under the global doubled-area Weyl
normalization `y = 2 √(-det G)`. Smooth corners correspond to `a_L = a_R = 1`. -/
structure CornerChart (w : Weyl) (e : Pattern) (x0 r0 a_L a_R : ℝ) where
  r_pos : 0 < r0
  aL_pos : 0 < a_L
  aR_pos : 0 < a_R
  vL : ℤ × ℤ
  vR : ℤ × ℤ
  unimodular : (detZ vL vR) ^ 2 = 1
  face_left : e.face .left x0 = rotation vL
  face_right : e.face .right x0 = rotation vR
  metric_at : w.g (0, x0) = -(r0 ^ 2) • Matrix.vecMulVec time time
  metric_cont : ContinuousAt (fun z => w.g (0, z)) x0
  δ : ℝ
  δ_pos : 0 < δ
  -- Curved Hodge-star boundary flux densities
  -- `F_L(q) = √(q_{qq}/q_{pp})(0, q) ∂_p y(0, q)` and `F_R(p) = √(q_{pp}/q_{qq})(p, 0) ∂_q y(p, 0)`
  FL : ℝ → ℝ
  FR : ℝ → ℝ
  FL_cont : ContinuousOn FL (Icc 0 δ)
  FR_cont : ContinuousOn FR (Icc 0 δ)
  FL_lim : Tendsto (fun q => FL q / (2 * q)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R))
  FR_lim : Tendsto (fun p => FR p / (2 * p)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R))
  -- Geodesic inverse radii on left and right axes
  ρL : ℝ → ℝ
  ρR : ℝ → ℝ
  ρL_lim : Tendsto ρL (End.left.germ x0) (𝓝[>] 0)
  ρR_lim : Tendsto ρR (End.right.germ x0) (𝓝[>] 0)
  xL_inv : ∀ᶠ z in End.left.germ x0, x0 - (∫ s in (0 : ℝ)..ρL z, FL s) = z
  xR_inv : ∀ᶠ z in End.right.germ x0, x0 + (∫ s in (0 : ℝ)..ρR z, FR s) = z
  -- Quadratic normal-metric growth of the surviving Killing field on each axis
  gram_left_lim :
    Tendsto (fun q =>
      (rotation vR ⬝ᵥ w.g (0, x0 - ∫ s in (0 : ℝ)..q, FL s) *ᵥ rotation vR) / q ^ 2)
      (𝓝[>] 0) (𝓝 (a_R ^ 2))
  gram_right_lim :
    Tendsto (fun p =>
      (rotation vL ⬝ᵥ w.g (0, x0 + ∫ s in (0 : ℝ)..p, FR s) *ᵥ rotation vL) / p ^ 2)
      (𝓝[>] 0) (𝓝 (a_L ^ 2))

namespace CornerChart

theorem lapse_eq {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (C : CornerChart w e x0 r0 a_L a_R) :
    lapse w x0 = r0 := by
  unfold lapse
  rw [C.metric_at]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, time, Matrix.cons_val_zero,
    mul_one, smul_eq_mul, neg_neg]
  exact Real.sqrt_sq C.r_pos.le

/-- Exact discharge of `WeylBlackLens.Corner w x0 (lapse w x0)`. -/
theorem corner {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (C : CornerChart w e x0 r0 a_L a_R) :
    Corner w x0 (lapse w x0) := by
  rw [C.lapse_eq]
  exact ⟨C.r_pos, C.metric_at, C.metric_cont⟩

/-- Exact discharge of `WeylBlackLens.period w e .left x0 a_L a_R` on the left axis. -/
theorem period_left {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (C : CornerChart w e x0 r0 a_L a_R) :
    period w e .left x0 a_L a_R := by
  unfold period
  rw [C.face_left, C.lapse_eq]
  refine ⟨C.vR, ?_, ?_⟩
  · rw [detZ_sq_eq_one_iff, detZ_antisymm, neg_sq]
    exact C.unimodular
  · have hφ : Tendsto (fun q =>
        End.left.sign * ((x0 - ∫ s in (0 : ℝ)..q, C.FL s) - x0) / q ^ 2)
        (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
      refine (integral_div_sq_tendsto C.δ_pos C.FL_cont C.FL_lim).congr fun q => ?_
      simp [End.sign]
    have hq := quotient_slope_along_param (d := .left) (x0 := x0)
      (c := r0 * a_L * a_R) (A := a_R ^ 2)
      (f := fun z => rotation C.vR ⬝ᵥ w.g (0, z) *ᵥ rotation C.vR)
      (φ := fun q => x0 - ∫ s in (0 : ℝ)..q, C.FL s)
      (ρ := C.ρL)
      (by positivity [C.r_pos, C.aL_pos, C.aR_pos])
      C.ρL_lim C.xL_inv hφ C.gram_left_lim
    have hval : a_R ^ 2 / (r0 * a_L * a_R) = a_R / (a_L * r0) := by
      field_simp [C.r_pos.ne', C.aL_pos.ne', C.aR_pos.ne']
    rwa [hval] at hq

/-- Exact discharge of `WeylBlackLens.period w e .right x0 a_R a_L` on the right axis. -/
theorem period_right {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (C : CornerChart w e x0 r0 a_L a_R) :
    period w e .right x0 a_R a_L := by
  unfold period
  rw [C.face_right, C.lapse_eq]
  refine ⟨C.vL, ?_, ?_⟩
  · rw [detZ_sq_eq_one_iff]
    exact C.unimodular
  · have hφ : Tendsto (fun p =>
        End.right.sign * ((x0 + ∫ s in (0 : ℝ)..p, C.FR s) - x0) / p ^ 2)
        (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
      refine (integral_div_sq_tendsto C.δ_pos C.FR_cont C.FR_lim).congr fun p => ?_
      simp [End.sign]
    have hq := quotient_slope_along_param (d := .right) (x0 := x0)
      (c := r0 * a_L * a_R) (A := a_L ^ 2)
      (f := fun z => rotation C.vL ⬝ᵥ w.g (0, z) *ᵥ rotation C.vL)
      (φ := fun p => x0 + ∫ s in (0 : ℝ)..p, C.FR s)
      (ρ := C.ρR)
      (by positivity [C.r_pos, C.aL_pos, C.aR_pos])
      C.ρR_lim C.xR_inv hφ C.gram_right_lim
    have hval : a_L ^ 2 / (r0 * a_L * a_R) = a_L / (a_R * r0) := by
      field_simp [C.r_pos.ne', C.aL_pos.ne', C.aR_pos.ne']
    rwa [hval] at hq

/-- **Simultaneous smooth corner Gram slope theorem**: at a smooth axis-axis corner (`a_L = a_R = 1`),
both `WeylBlackLens.Corner` and `WeylBlackLens.period ... 1 1` hold simultaneously on both sides
under the single global normalization `y = 2 √(-det G)`, with one-sided slope `1 / lapse w x0`. -/
theorem smooth_corner_and_periods {w : Weyl} {e : Pattern} {x0 r0 : ℝ}
    (C : CornerChart w e x0 r0 1 1) :
    Corner w x0 (lapse w x0) ∧
      period w e .left x0 1 1 ∧
      period w e .right x0 1 1 :=
  ⟨C.corner, C.period_left, C.period_right⟩

end CornerChart

/-- Geometric geodesic-corner data on `[0, δ] × [0, δ]`:
combines an effective `U(1)²` linear isotropy action (`m, n, heff`), the adapted `3 × 3`
symmetric Killing Gram matrix `G(p, q)` with `y = 2 √(-det G)`, and the curved orthogonal
orbit-space metric ratios `qpp, qqq > 0` satisfying `q_{qq}/q_{pp} → 1` at the geodesic corner.
From these primitive geometric inputs alone, `toCornerChart` derives unimodularity, the exact
normal boundary derivatives `∂_p y(0, q)` and `∂_q y(p, 0)`, the curved Hodge-star flux limits
`FL(q)/(2q) → r0 a_L a_R` and `FR(p)/(2p) → r0 a_L a_R`, and constructs the inverse axis maps
`ρL, ρR`. -/
structure GeodesicCornerData (w : Weyl) (e : Pattern) (x0 r0 a_L a_R : ℝ) where
  r_pos : 0 < r0
  aL_pos : 0 < a_L
  aR_pos : 0 < a_R
  -- Effective `U(1)²` isotropy action on the normal `ℂ × ℂ` slice
  m : ℤ × ℤ
  n : ℤ × ℤ
  vL : ℤ × ℤ
  vR : ℤ × ℤ
  εL : ℤ
  εR : ℤ
  heff : ∀ t₁ t₂ : ℝ,
    (∃ k₁ k₂ : ℤ,
      (m.1 : ℝ) * t₁ + (m.2 : ℝ) * t₂ = k₁ ∧ (n.1 : ℝ) * t₁ + (n.2 : ℝ) * t₂ = k₂) →
    ∃ a₁ a₂ : ℤ, t₁ = a₁ ∧ t₂ = a₂
  hεL : εL ^ 2 = 1
  hεR : εR ^ 2 = 1
  hmL : m.1 * vL.1 + m.2 * vL.2 = εL
  hnL : n.1 * vL.1 + n.2 * vL.2 = 0
  hmR : m.1 * vR.1 + m.2 * vR.2 = 0
  hnR : n.1 * vR.1 + n.2 * vR.2 = εR
  face_left : e.face .left x0 = rotation vL
  face_right : e.face .right x0 = rotation vR
  metric_at : w.g (0, x0) = -(r0 ^ 2) • Matrix.vecMulVec time time
  metric_cont : ContinuousAt (fun z => w.g (0, z)) x0
  δ : ℝ
  δ_pos : 0 < δ
  -- Adapted `3 × 3` Killing Gram matrix `G(p, q)` on `[0, δ] × [0, δ]`
  G : ℝ → ℝ → Mat
  G_symm : ∀ p ∈ Icc 0 δ, ∀ q ∈ Icc 0 δ, (G p q)ᵀ = G p q
  G_det_left : ∀ q ∈ Icc 0 δ, (G 0 q).det = 0
  G_det_right : ∀ p ∈ Icc 0 δ, (G p 0).det = 0
  -- Boundary normal expansions along `p → 0⁺` (fixed `q ∈ (0, δ]`) and `q → 0⁺` (fixed `p ∈ (0, δ]`)
  aL_sq : ℝ → ℝ
  aR_sq : ℝ → ℝ
  aL_sq_cont : ContinuousOn aL_sq (Icc 0 δ)
  aR_sq_cont : ContinuousOn aR_sq (Icc 0 δ)
  aL_sq_lim : Tendsto aL_sq (𝓝[>] 0) (𝓝 (a_L ^ 2))
  aR_sq_lim : Tendsto aR_sq (𝓝[>] 0) (𝓝 (a_R ^ 2))
  G_cont_left : ContinuousOn (fun q => G 0 q) (Icc 0 δ)
  G_cont_right : ContinuousOn (fun p => G p 0) (Icc 0 δ)
  G_lim_p_00 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 0 0) (𝓝[>] 0) (𝓝 (G 0 q 0 0))
  G_lim_p_22 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 2 2) (𝓝[>] 0) (𝓝 (G 0 q 2 2))
  G_lim_p_02 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 0 2) (𝓝[>] 0) (𝓝 (G 0 q 0 2))
  G_lim_p_11 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 1 1 / p ^ 2) (𝓝[>] 0) (𝓝 (aL_sq q))
  G_lim_p_01 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 0 1 / p) (𝓝[>] 0) (𝓝 0)
  G_lim_p_12 : ∀ q ∈ Ioc 0 δ, Tendsto (fun p => G p q 1 2 / p) (𝓝[>] 0) (𝓝 0)
  G_lim_q_00 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 0 0) (𝓝[>] 0) (𝓝 (G p 0 0 0))
  G_lim_q_11 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 1 1) (𝓝[>] 0) (𝓝 (G p 0 1 1))
  G_lim_q_01 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 0 1) (𝓝[>] 0) (𝓝 (G p 0 0 1))
  G_lim_q_22 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 2 2 / q ^ 2) (𝓝[>] 0) (𝓝 (aR_sq p))
  G_lim_q_02 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 0 2 / q) (𝓝[>] 0) (𝓝 0)
  G_lim_q_12 : ∀ p ∈ Ioc 0 δ, Tendsto (fun q => G p q 1 2 / q) (𝓝[>] 0) (𝓝 0)
  -- Corner asymptotics along both boundary axes
  G0_lim_00_L : Tendsto (fun q => G 0 q 0 0) (𝓝[>] 0) (𝓝 (-(r0 ^ 2)))
  G0_lim_22_L : Tendsto (fun q => G 0 q 2 2 / q ^ 2) (𝓝[>] 0) (𝓝 (a_R ^ 2))
  G0_lim_02_L : Tendsto (fun q => G 0 q 0 2 / q) (𝓝[>] 0) (𝓝 0)
  G0_lim_00_R : Tendsto (fun p => G p 0 0 0) (𝓝[>] 0) (𝓝 (-(r0 ^ 2)))
  G0_lim_11_R : Tendsto (fun p => G p 0 1 1 / p ^ 2) (𝓝[>] 0) (𝓝 (a_L ^ 2))
  G0_lim_01_R : Tendsto (fun p => G p 0 0 1 / p) (𝓝[>] 0) (𝓝 0)
  -- Curved orthogonal orbit-space metric ratios `q_{pp}, q_{qq}` on the two boundary axes
  -- (`√(q_{qq}/q_{pp}) → 1` at geodesic corners)
  qpp_L : ℝ → ℝ
  qqq_L : ℝ → ℝ
  qpp_R : ℝ → ℝ
  qqq_R : ℝ → ℝ
  qpp_L_pos : ∀ q ∈ Icc 0 δ, 0 < qpp_L q
  qqq_L_pos : ∀ q ∈ Icc 0 δ, 0 < qqq_L q
  qpp_R_pos : ∀ p ∈ Icc 0 δ, 0 < qpp_R p
  qqq_R_pos : ∀ p ∈ Icc 0 δ, 0 < qqq_R p
  qpp_L_cont : ContinuousOn qpp_L (Icc 0 δ)
  qqq_L_cont : ContinuousOn qqq_L (Icc 0 δ)
  qpp_R_cont : ContinuousOn qpp_R (Icc 0 δ)
  qqq_R_cont : ContinuousOn qqq_R (Icc 0 δ)
  hodge_ratio_L : Tendsto (fun q => qqq_L q / qpp_L q) (𝓝[>] 0) (𝓝 1)
  hodge_ratio_R : Tendsto (fun p => qpp_R p / qqq_R p) (𝓝[>] 0) (𝓝 1)
  -- Agreement of `G` with `w.g` along the harmonic-conjugate boundary curves `x_L(q), x_R(p)`
  gram_eq_left : ∀ q ∈ Ioc 0 δ,
    let FL := fun s =>
      Real.sqrt (qqq_L s / qpp_L s) *
        (2 * Real.sqrt (aL_sq s * (G 0 s 0 2 ^ 2 - G 0 s 0 0 * G 0 s 2 2)))
    rotation vR ⬝ᵥ w.g (0, x0 - ∫ s in (0 : ℝ)..q, FL s) *ᵥ rotation vR = G 0 q 2 2
  gram_eq_right : ∀ p ∈ Ioc 0 δ,
    let FR := fun s =>
      Real.sqrt (qpp_R s / qqq_R s) *
        (2 * Real.sqrt (aR_sq s * (G s 0 0 1 ^ 2 - G s 0 0 0 * G s 0 1 1)))
    rotation vL ⬝ᵥ w.g (0, x0 + ∫ s in (0 : ℝ)..p, FR s) *ᵥ rotation vL = G p 0 1 1

namespace GeodesicCornerData

/-- Normal derivative `∂_p y(0, q)` of `y = 2 √(-det G)` along the left axis `p = 0`. -/
def dyDpL {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) (q : ℝ) : ℝ :=
  2 * Real.sqrt (D.aL_sq q * (D.G 0 q 0 2 ^ 2 - D.G 0 q 0 0 * D.G 0 q 2 2))

/-- Normal derivative `∂_q y(p, 0)` of `y = 2 √(-det G)` along the right axis `q = 0`. -/
def dyDqR {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) (p : ℝ) : ℝ :=
  2 * Real.sqrt (D.aR_sq p * (D.G p 0 0 1 ^ 2 - D.G p 0 0 0 * D.G p 0 1 1))

/-- Curved Hodge-star boundary flux density `F_L(q) = √(q_{qq}/q_{pp})(0, q) ∂_p y(0, q)`. -/
def FL {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) (q : ℝ) : ℝ :=
  Real.sqrt (D.qqq_L q / D.qpp_L q) * D.dyDpL q

/-- Curved Hodge-star boundary flux density `F_R(p) = √(q_{pp}/q_{qq})(p, 0) ∂_q y(p, 0)`. -/
def FR {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) (p : ℝ) : ℝ :=
  Real.sqrt (D.qpp_R p / D.qqq_R p) * D.dyDqR p

/-- Exact verification that `dyDpL q` is the right `p`-derivative of `y(p, q) = 2 √(-det G(p, q))`. -/
theorem hasDeriv_y_left {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) {q : ℝ} (hq : q ∈ Ioc 0 D.δ) :
    HasDerivWithinAt (fun p => 2 * Real.sqrt (-(D.G p q).det)) (D.dyDpL q) (Ici 0) 0 := by
  refine corner_boundary_deriv_L (D.G_det_left q (Ioc_subset_Icc_self hq)) ?_
    (D.G_lim_p_00 q hq) (D.G_lim_p_22 q hq) (D.G_lim_p_02 q hq)
    (D.G_lim_p_11 q hq) (D.G_lim_p_01 q hq) (D.G_lim_p_12 q hq)
  filter_upwards [Ioo_mem_nhdsGT D.δ_pos] with p hp
  exact D.G_symm p (Ioo_subset_Icc_self hp) q (Ioc_subset_Icc_self hq)

/-- Exact verification that `dyDqR p` is the right `q`-derivative of `y(p, q) = 2 √(-det G(p, q))`. -/
theorem hasDeriv_y_right {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) {p : ℝ} (hp : p ∈ Ioc 0 D.δ) :
    HasDerivWithinAt (fun q => 2 * Real.sqrt (-(D.G p q).det)) (D.dyDqR p) (Ici 0) 0 := by
  refine corner_boundary_deriv_R (D.G_det_right p (Ioc_subset_Icc_self hp)) ?_
    (D.G_lim_q_00 p hp) (D.G_lim_q_11 p hp) (D.G_lim_q_01 p hp)
    (D.G_lim_q_22 p hp) (D.G_lim_q_02 p hp) (D.G_lim_q_12 p hp)
  filter_upwards [Ioo_mem_nhdsGT D.δ_pos] with q hq
  exact D.G_symm p (Ioc_subset_Icc_self hp) q (Ioo_subset_Icc_self hq)

theorem FL_tendsto {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) :
    Tendsto (fun q => D.FL q / (2 * q)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
  have hinner :
      Tendsto (fun q => D.aL_sq q * ((D.G 0 q 0 2 / q) ^ 2 - D.G 0 q 0 0 * (D.G 0 q 2 2 / q ^ 2)))
        (𝓝[>] 0) (𝓝 (a_L ^ 2 * (0 ^ 2 - (-(r0 ^ 2)) * a_R ^ 2))) :=
    D.aL_sq_lim.mul ((D.G0_lim_02_L.pow 2).sub (D.G0_lim_00_L.mul D.G0_lim_22_L))
  have hval : a_L ^ 2 * (0 ^ 2 - (-(r0 ^ 2)) * a_R ^ 2) = (r0 * a_L * a_R) ^ 2 := by ring
  rw [hval] at hinner
  have hsqrt_y : Tendsto (fun q => D.dyDpL q / (2 * q)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp hinner
    rw [Real.sqrt_sq (by positivity [D.r_pos, D.aL_pos, D.aR_pos])] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    dsimp only [Function.comp_apply, dyDpL]
    have hq_sq : Real.sqrt (q ^ 2) = q := Real.sqrt_sq hq.le
    have hinside : D.aL_sq q * (D.G 0 q 0 2 ^ 2 - D.G 0 q 0 0 * D.G 0 q 2 2) / q ^ 2 =
        D.aL_sq q * ((D.G 0 q 0 2 / q) ^ 2 - D.G 0 q 0 0 * (D.G 0 q 2 2 / q ^ 2)) := by
      field_simp [hq.ne']
    rw [← hinside, Real.sqrt_div' _ (sq_nonneg q), hq_sq]
    field_simp [hq.ne']
  have hhodge : Tendsto (fun q => Real.sqrt (D.qqq_L q / D.qpp_L q)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by simpa using Real.continuous_sqrt.tendsto 1
    exact h1.comp D.hodge_ratio_L
  have hmul := hhodge.mul hsqrt_y
  rw [one_mul] at hmul
  refine hmul.congr fun q => ?_
  dsimp only [FL]; ring

theorem FR_tendsto {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) :
    Tendsto (fun p => D.FR p / (2 * p)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
  have hinner :
      Tendsto (fun p => D.aR_sq p * ((D.G p 0 0 1 / p) ^ 2 - D.G p 0 0 0 * (D.G p 0 1 1 / p ^ 2)))
        (𝓝[>] 0) (𝓝 (a_R ^ 2 * (0 ^ 2 - (-(r0 ^ 2)) * a_L ^ 2))) :=
    D.aR_sq_lim.mul ((D.G0_lim_01_R.pow 2).sub (D.G0_lim_00_R.mul D.G0_lim_11_R))
  have hval : a_R ^ 2 * (0 ^ 2 - (-(r0 ^ 2)) * a_L ^ 2) = (r0 * a_L * a_R) ^ 2 := by ring
  rw [hval] at hinner
  have hsqrt_y : Tendsto (fun p => D.dyDqR p / (2 * p)) (𝓝[>] 0) (𝓝 (r0 * a_L * a_R)) := by
    have h1 := (Real.continuous_sqrt.tendsto _).comp hinner
    rw [Real.sqrt_sq (by positivity [D.r_pos, D.aL_pos, D.aR_pos])] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    dsimp only [Function.comp_apply, dyDqR]
    have hp_sq : Real.sqrt (p ^ 2) = p := Real.sqrt_sq hp.le
    have hinside : D.aR_sq p * (D.G p 0 0 1 ^ 2 - D.G p 0 0 0 * D.G p 0 1 1) / p ^ 2 =
        D.aR_sq p * ((D.G p 0 0 1 / p) ^ 2 - D.G p 0 0 0 * (D.G p 0 1 1 / p ^ 2)) := by
      field_simp [hp.ne']
    rw [← hinside, Real.sqrt_div' _ (sq_nonneg p), hp_sq]
    field_simp [hp.ne']
  have hhodge : Tendsto (fun p => Real.sqrt (D.qpp_R p / D.qqq_R p)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto Real.sqrt (𝓝 1) (𝓝 1) := by simpa using Real.continuous_sqrt.tendsto 1
    exact h1.comp D.hodge_ratio_R
  have hmul := hhodge.mul hsqrt_y
  rw [one_mul] at hmul
  refine hmul.congr fun p => ?_
  dsimp only [FR]; ring

theorem FL_cont {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) :
    ContinuousOn D.FL (Icc 0 D.δ) := by
  have hG00 : ContinuousOn (fun q => D.G 0 q 0 0) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_left 0) 0
  have hG22 : ContinuousOn (fun q => D.G 0 q 2 2) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_left 2) 2
  have hG02 : ContinuousOn (fun q => D.G 0 q 0 2) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_left 0) 2
  have hdy : ContinuousOn D.dyDpL (Icc 0 D.δ) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (D.aL_sq_cont.mul ((hG02.pow 2).sub (hG00.mul hG22))))
  exact (Real.continuous_sqrt.comp_continuousOn
    (D.qqq_L_cont.div D.qpp_L_cont fun q hq => (D.qpp_L_pos q hq).ne')).mul hdy

theorem FR_cont {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) :
    ContinuousOn D.FR (Icc 0 D.δ) := by
  have hG00 : ContinuousOn (fun p => D.G p 0 0 0) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_right 0) 0
  have hG11 : ContinuousOn (fun p => D.G p 0 1 1) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_right 1) 1
  have hG01 : ContinuousOn (fun p => D.G p 0 0 1) (Icc 0 D.δ) :=
    continuousOn_pi.mp (continuousOn_pi.mp D.G_cont_right 0) 1
  have hdy : ContinuousOn D.dyDqR (Icc 0 D.δ) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (D.aR_sq_cont.mul ((hG01.pow 2).sub (hG00.mul hG11))))
  exact (Real.continuous_sqrt.comp_continuousOn
    (D.qpp_R_cont.div D.qqq_R_cont fun p hp => (D.qqq_R_pos p hp).ne')).mul hdy

/-- **End-to-end geodesic-corner bridge to `CornerChart`**:
derives unimodularity from `effective_torus_action_unimodular`, computes `FL, FR` and their
asymptotics from `y = 2 √(-det G)` and the curved Hodge star `*_q`, and constructs the inverse
axis parametrizations `ρL, ρR`. -/
def toCornerChart {w : Weyl} {e : Pattern} {x0 r0 a_L a_R : ℝ}
    (D : GeodesicCornerData w e x0 r0 a_L a_R) :
    CornerChart w e x0 r0 a_L a_R :=
  let hc : 0 < r0 * a_L * a_R := by positivity [D.r_pos, D.aL_pos, D.aR_pos]
  let hρL := exists_left_corner_inverse (x0 := x0) D.δ_pos hc D.FL_cont D.FL_tendsto
  let hρR := exists_right_corner_inverse (x0 := x0) D.δ_pos hc D.FR_cont D.FR_tendsto
  { r_pos := D.r_pos
    aL_pos := D.aL_pos
    aR_pos := D.aR_pos
    vL := D.vL
    vR := D.vR
    unimodular :=
      (effective_torus_action_unimodular D.m D.n D.vL D.vR D.εL D.εR
        D.heff D.hεL D.hεR D.hmL D.hnL D.hmR D.hnR).1
    face_left := D.face_left
    face_right := D.face_right
    metric_at := D.metric_at
    metric_cont := D.metric_cont
    δ := D.δ
    δ_pos := D.δ_pos
    FL := D.FL
    FR := D.FR
    FL_cont := D.FL_cont
    FR_cont := D.FR_cont
    FL_lim := D.FL_tendsto
    FR_lim := D.FR_tendsto
    ρL := Classical.choose hρL
    ρR := Classical.choose hρR
    ρL_lim := (Classical.choose_spec hρL).1
    ρR_lim := (Classical.choose_spec hρR).1
    xL_inv := (Classical.choose_spec hρL).2
    xR_inv := (Classical.choose_spec hρR).2
    gram_left_lim := by
      refine D.G0_lim_22_L.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT D.δ_pos] with q hq
      dsimp only [FL, dyDpL]
      rw [D.gram_eq_left q (Ioo_subset_Ioc_self hq)]
    gram_right_lim := by
      refine D.G0_lim_11_R.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT D.δ_pos] with p hp
      dsimp only [FR, dyDqR]
      rw [D.gram_eq_right p (Ioo_subset_Ioc_self hp)] }

/-- Unconditional smooth-corner and simultaneous period discharge directly from
`GeodesicCornerData`. -/
theorem smooth_corner_and_periods {w : Weyl} {e : Pattern} {x0 r0 : ℝ}
    (D : GeodesicCornerData w e x0 r0 1 1) :
    Corner w x0 (lapse w x0) ∧
      period w e .left x0 1 1 ∧
      period w e .right x0 1 1 :=
  D.toCornerChart.smooth_corner_and_periods

end GeodesicCornerData

/-! ## Part V: Calibration on flat 5D Minkowski space -/

/-- Flat 5D Minkowski Gram matrix in doubled Weyl coordinates `(y, x)`:
`G(y, x) = diag(-1, (√(y² + x²) - x) / 2, (√(y² + x²) + x) / 2)`. -/
def minkowskiGram (p : Plane) : Mat :=
  let R := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  Matrix.diagonal ![-1, (R - p.2) / 2, (R + p.2) / 2]

theorem minkowskiGram_det (p : Plane) :
    (minkowskiGram p).det = -p.1 ^ 2 / 4 := by
  unfold minkowskiGram
  rw [Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

/-- End-to-end calibration of `GeodesicCornerData` (hence `effective_torus_action_unimodular`,
iterated boundary derivatives, curved Hodge star, and constructed axis inverses) on flat 5D
Minkowski space at `x0 = 0`, `r0 = 1`, `vL = (0, 1)`, `vR = (1, 0)`. -/
theorem minkowski_corner_and_periods (w : Weyl) (e : Pattern)
    (hg : ∀ z : ℝ, w.g (0, z) = minkowskiGram (0, z))
    (hfaceL : e.face .left 0 = rotation (0, 1))
    (hfaceR : e.face .right 0 = rotation (1, 0)) :
    lapse w 0 = 1 ∧
      Corner w 0 (lapse w 0) ∧
      period w e .left 0 1 1 ∧
      period w e .right 0 1 1 := by
  have h0 : w.g (0, 0) = -(1 ^ 2 : ℝ) • Matrix.vecMulVec time time := by
    rw [hg 0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiGram, time]
  have hcont : ContinuousAt (fun z => w.g (0, z)) 0 := by
    have hfun : (fun z => w.g (0, z)) = fun z => minkowskiGram (0, z) := funext hg
    rw [hfun]
    have hcont_all : Continuous (fun z : ℝ => minkowskiGram (0, z)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [minkowskiGram, Matrix.diagonal_apply, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
      all_goals fun_prop
    exact hcont_all.continuousAt
  -- Adapted geodesic Gram matrix `G(p, q) = diag(-1, p², q²)` for `(t, ψ_L, ψ_R)`.
  let Gm : ℝ → ℝ → Mat := fun p q => Matrix.diagonal ![-1, p ^ 2, q ^ 2]
  have hF_eval : ∀ s : ℝ, 0 ≤ s →
      Real.sqrt ((1 : ℝ) / 1) *
        (2 * Real.sqrt (1 * (Gm 0 s 0 2 ^ 2 - Gm 0 s 0 0 * Gm 0 s 2 2))) = 2 * s := by
    intro s hs
    simp only [Gm, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_self one_ne_zero,
      Real.sqrt_one, one_mul, zero_pow (by norm_num : 2 ≠ 0), neg_one_mul, sub_neg_eq_add, zero_add]
    rw [Real.sqrt_sq hs]
  have hF_eval_R : ∀ s : ℝ, 0 ≤ s →
      Real.sqrt ((1 : ℝ) / 1) *
        (2 * Real.sqrt (1 * (Gm s 0 0 1 ^ 2 - Gm s 0 0 0 * Gm s 0 1 1))) = 2 * s := by
    intro s hs
    simp only [Gm, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_self one_ne_zero,
      Real.sqrt_one, one_mul, zero_pow (by norm_num : 2 ≠ 0), neg_one_mul, sub_neg_eq_add, zero_add]
    rw [Real.sqrt_sq hs]
  have hint2 : ∀ u : ℝ, 0 ≤ u →
      ∫ s in (0 : ℝ)..u,
        Real.sqrt ((1 : ℝ) / 1) *
          (2 * Real.sqrt (1 * (Gm 0 s 0 2 ^ 2 - Gm 0 s 0 0 * Gm 0 s 2 2))) = u ^ 2 := by
    intro u hu
    have hcongr : EqOn
        (fun s => Real.sqrt ((1 : ℝ) / 1) *
          (2 * Real.sqrt (1 * (Gm 0 s 0 2 ^ 2 - Gm 0 s 0 0 * Gm 0 s 2 2))))
        (fun s => 2 * s) (uIcc 0 u) := by
      intro s hs; rw [uIcc_of_le hu] at hs; exact hF_eval s hs.1
    rw [intervalIntegral.integral_congr hcongr]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (f := fun s => s ^ 2) (f' := fun s => 2 * s)
      (fun s _ => by convert hasDerivAt_pow 2 s using 1; norm_num)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
    simpa using h1
  have hint2_R : ∀ u : ℝ, 0 ≤ u →
      ∫ s in (0 : ℝ)..u,
        Real.sqrt ((1 : ℝ) / 1) *
          (2 * Real.sqrt (1 * (Gm s 0 0 1 ^ 2 - Gm s 0 0 0 * Gm s 0 1 1))) = u ^ 2 := by
    intro u hu
    have hcongr : EqOn
        (fun s => Real.sqrt ((1 : ℝ) / 1) *
          (2 * Real.sqrt (1 * (Gm s 0 0 1 ^ 2 - Gm s 0 0 0 * Gm s 0 1 1))))
        (fun s => 2 * s) (uIcc 0 u) := by
      intro s hs; rw [uIcc_of_le hu] at hs; exact hF_eval_R s hs.1
    rw [intervalIntegral.integral_congr hcongr]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (f := fun s => s ^ 2) (f' := fun s => 2 * s)
      (fun s _ => by convert hasDerivAt_pow 2 s using 1; norm_num)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
    simpa using h1
  let D : GeodesicCornerData w e 0 1 1 1 :=
    { r_pos := zero_lt_one
      aL_pos := zero_lt_one
      aR_pos := zero_lt_one
      m := (0, 1)
      n := (1, 0)
      vL := (0, 1)
      vR := (1, 0)
      εL := 1
      εR := 1
      heff := fun t₁ t₂ ⟨k₁, k₂, h1, h2⟩ => ⟨k₂, k₁, by simpa using h2, by simpa using h1⟩
      hεL := by norm_num
      hεR := by norm_num
      hmL := by norm_num
      hnL := by norm_num
      hmR := by norm_num
      hnR := by norm_num
      face_left := hfaceL
      face_right := hfaceR
      metric_at := h0
      metric_cont := hcont
      δ := 1
      δ_pos := zero_lt_one
      G := Gm
      G_symm := fun p _ q _ => Matrix.diagonal_transpose _
      G_det_left := fun q _ => by
        simp [Gm, Matrix.det_diagonal, Fin.prod_univ_three]
      G_det_right := fun p _ => by
        simp [Gm, Matrix.det_diagonal, Fin.prod_univ_three]
      aL_sq := fun _ => 1
      aR_sq := fun _ => 1
      aL_sq_cont := continuousOn_const
      aR_sq_cont := continuousOn_const
      aL_sq_lim := by simp
      aR_sq_lim := by simp
      G_cont_left := by
        refine continuous_pi (fun i => continuous_pi (fun j => ?_)) |>.continuousOn
        fin_cases i <;> fin_cases j <;>
          simp only [Gm, Matrix.diagonal_apply, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
        all_goals fun_prop
      G_cont_right := by
        refine continuous_pi (fun i => continuous_pi (fun j => ?_)) |>.continuousOn
        fin_cases i <;> fin_cases j <;>
          simp only [Gm, Matrix.diagonal_apply, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
        all_goals fun_prop
      G_lim_p_00 := fun q _ => by simp [Gm]
      G_lim_p_22 := fun q _ => by simp [Gm]
      G_lim_p_02 := fun q _ => by simp [Gm]
      G_lim_p_11 := fun q _ => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
        simp [Gm, div_self (pow_ne_zero 2 hp.ne')]
      G_lim_p_01 := fun q _ => by simp [Gm]
      G_lim_p_12 := fun q _ => by simp [Gm]
      G_lim_q_00 := fun p _ => by simp [Gm]
      G_lim_q_11 := fun p _ => by simp [Gm]
      G_lim_q_01 := fun p _ => by simp [Gm]
      G_lim_q_22 := fun p _ => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
        simp [Gm, div_self (pow_ne_zero 2 hq.ne')]
      G_lim_q_02 := fun p _ => by simp [Gm]
      G_lim_q_12 := fun p _ => by simp [Gm]
      G0_lim_00_L := by simp [Gm]
      G0_lim_22_L := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
        simp [Gm, div_self (pow_ne_zero 2 hq.ne')]
      G0_lim_02_L := by simp [Gm]
      G0_lim_00_R := by simp [Gm]
      G0_lim_11_R := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
        simp [Gm, div_self (pow_ne_zero 2 hp.ne')]
      G0_lim_01_R := by simp [Gm]
      qpp_L := fun _ => 1
      qqq_L := fun _ => 1
      qpp_R := fun _ => 1
      qqq_R := fun _ => 1
      qpp_L_pos := fun _ _ => zero_lt_one
      qqq_L_pos := fun _ _ => zero_lt_one
      qpp_R_pos := fun _ _ => zero_lt_one
      qqq_R_pos := fun _ _ => zero_lt_one
      qpp_L_cont := continuousOn_const
      qqq_L_cont := continuousOn_const
      qpp_R_cont := continuousOn_const
      qqq_R_cont := continuousOn_const
      hodge_ratio_L := by simp
      hodge_ratio_R := by simp
      gram_eq_left := fun q hq => by
        dsimp only
        rw [hint2 q hq.1.le, zero_sub, hg (-q ^ 2)]
        have hsq : Real.sqrt (0 ^ 2 + (-q ^ 2) ^ 2) = q ^ 2 := by
          rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, neg_sq, Real.sqrt_sq (sq_nonneg q)]
        simp only [minkowskiGram, Gm, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsq]
        ring
      gram_eq_right := fun p hp => by
        dsimp only
        rw [hint2_R p hp.1.le, zero_add, hg (p ^ 2)]
        have hsq : Real.sqrt (0 ^ 2 + (p ^ 2) ^ 2) = p ^ 2 := by
          rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq (sq_nonneg p)]
        simp only [minkowskiGram, Gm, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsq]
        ring }
  exact ⟨D.toCornerChart.lapse_eq, D.smooth_corner_and_periods⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence
