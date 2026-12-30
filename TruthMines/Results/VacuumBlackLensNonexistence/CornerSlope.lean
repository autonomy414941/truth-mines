module

public import TruthMines.Results.WeylBlackLens.Statement.Exterior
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

1. **Horizon-axis turning point (`turningPoint_rightCurrent_mul`, `turningPoint_conformal_weights`)**:
   In adapted coordinates `(p, q)` where `G = B(p², q²) diag(p², q², 1)` with invertible smooth `B`,
   the right-current operator splits as `BLog + B diag(2 L p / p, 2 L q / q, 0) B⁻¹`. Under the
   exact harmonic Weyl map `(y, x) = (2 p q, q² - p²)`, the scaled derivations `y ∂_y` and `y ∂_x`
   have uniformly bounded logarithmic weights on the entire open quadrant `(0, ∞)²`, yielding
   bounded `U, V` (`K = 0` in `Weyl.PolarBounds`).
2. **Axis-axis corner unimodularity (`unimodular_of_effective_basis`, `quad_eq_of_ker_unimodular`)**:
   An effective `U(1)²` torus action on the normal `ℝ⁴` slice forces `|det(v_-, v_+)| = 1`
   (`index v_- v_+ = 1`), and any unimodular complement `u` of the vanishing axis generator `v`
   yields the exact same squared norm `rotation u ⬝ᵥ G *ᵥ rotation u` along that axis.
3. **Doubled-area expansion & simultaneous one-sided corner Gram slope
   (`corner_area_ratio`, `integral_div_sq_tendsto`, `CornerChart.smooth_corner_and_periods`)**:
   From `y = 2 √(-det G)` and the harmonic-conjugate flux integrals along both adjacent axes,
   the Weyl distance grows quadratically with coefficient `r0 a_L a_R`, discharging both
   `WeylBlackLens.Corner w x0 (lapse w x0)` and `WeylBlackLens.period w e d x0` simultaneously
   on `d = .left` and `d = .right` (with slope `1 / lapse w x0` on both sides for smooth corners
   `a_L = a_R = 1`).
4. **Minkowski calibration (`minkowski_corner_and_periods`)**:
   Explicit verification on flat 5D Minkowski space at the origin corner `x0 = 0`, `r0 = 1`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-! ## Part I: Smooth horizon-axis turning point -/

/-- Exact right-current factorization at a smooth horizon-axis turning point:
for `G = B * diag(p², q², 1)` with `B * Binv = 1`, `BLog * B = dB`, `p * lp = dp`, `q * lq = dq`,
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
coordinates `(p, q)` where `y = 2 p q` and `x = q² - p²`. -/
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

/-! ## Part II: Axis-axis corner unimodularity and complement invariance -/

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

/-! ## Part III: Doubled-area expansion and harmonic-conjugate Weyl distance -/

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

/-! ## Part IV: Simultaneous corner and period theorem -/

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
  -- Harmonic-conjugate boundary flux densities `F_L(q) = ∂_p y(0, q)` and `F_R(p) = ∂_q y(p, 0)`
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

/-- Calibration of `CornerChart` on flat 5D Minkowski space at `x0 = 0` with `r0 = 1` and
axes `vL = (0, 1)`, `vR = (1, 0)`: recovers `Corner`, `lapse = 1`, and simultaneous slope `1` on
both sides `d = .left` and `d = .right`. -/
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
  have hint2 : ∀ u : ℝ, ∫ s in (0 : ℝ)..u, (2 * s) = u ^ 2 := fun u => by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (f := fun s => s ^ 2) (f' := fun s => 2 * s)
      (fun s _ => by convert hasDerivAt_pow 2 s using 1; norm_num)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
    simpa using h1
  let C : CornerChart w e 0 1 1 1 :=
    { r_pos := zero_lt_one
      aL_pos := zero_lt_one
      aR_pos := zero_lt_one
      vL := (0, 1)
      vR := (1, 0)
      unimodular := by norm_num [detZ]
      face_left := hfaceL
      face_right := hfaceR
      metric_at := h0
      metric_cont := hcont
      δ := 1
      δ_pos := zero_lt_one
      FL := fun s => 2 * s
      FR := fun s => 2 * s
      FL_cont := (continuous_const.mul continuous_id).continuousOn
      FR_cont := (continuous_const.mul continuous_id).continuousOn
      FL_lim := by
        have h : (fun q : ℝ => (2 * q) / (2 * q)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
          field_simp [hq.ne']
        simpa using tendsto_const_nhds.congr' h.symm
      FR_lim := by
        have h : (fun p : ℝ => (2 * p) / (2 * p)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
          field_simp [hp.ne']
        simpa using tendsto_const_nhds.congr' h.symm
      ρL := fun z => Real.sqrt (-z)
      ρR := fun z => Real.sqrt z
      ρL_lim := by
        rw [End.germ]
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : ContinuousAt (fun z : ℝ => Real.sqrt (-z)) 0 :=
            (Real.continuous_sqrt.comp continuous_neg).continuousAt
          have ht : Tendsto (fun z : ℝ => Real.sqrt (-z)) (𝓝[<] 0) (𝓝 (Real.sqrt (-0))) :=
            h0.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        · filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
          exact Real.sqrt_pos.mpr (by linarith)
      ρR_lim := by
        rw [End.germ]
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have ht : Tendsto (fun z : ℝ => Real.sqrt z) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
            (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
          exact Real.sqrt_pos.mpr hz
      xL_inv := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
        rw [hint2, Real.sq_sqrt (by linarith)]; ring
      xR_inv := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        rw [hint2, Real.sq_sqrt hz.le]; ring
      gram_left_lim := by
        have h : (fun q : ℝ =>
            (rotation (1, 0) ⬝ᵥ w.g (0, 0 - ∫ s in (0 : ℝ)..q, 2 * s) *ᵥ rotation (1, 0)) / q ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
            fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
          rw [hint2, zero_sub, hg (-q ^ 2)]
          have hsq : Real.sqrt (0 ^ 2 + (-q ^ 2) ^ 2) = q ^ 2 := by
            rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, neg_sq, Real.sqrt_sq (sq_nonneg q)]
          simp only [minkowskiGram, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsq]
          field_simp [hq.ne']; ring
        simpa using tendsto_const_nhds.congr' h.symm
      gram_right_lim := by
        have h : (fun p : ℝ =>
            (rotation (0, 1) ⬝ᵥ w.g (0, 0 + ∫ s in (0 : ℝ)..p, 2 * s) *ᵥ rotation (0, 1)) / p ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
            fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
          rw [hint2, zero_add, hg (p ^ 2)]
          have hsq : Real.sqrt (0 ^ 2 + (p ^ 2) ^ 2) = p ^ 2 := by
            rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq (sq_nonneg p)]
          simp only [minkowskiGram, rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsq]
          field_simp [hp.ne']; ring
        simpa using tendsto_const_nhds.congr' h.symm }
  exact ⟨C.lapse_eq, C.smooth_corner_and_periods⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence
