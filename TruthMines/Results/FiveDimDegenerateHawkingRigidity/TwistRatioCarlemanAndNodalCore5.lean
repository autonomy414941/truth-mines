/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.DiophantineSubsequence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement

/-!
# Twist-Ratio (`ℬ = 1`) Saturated Carleman Core, Division-Free Nodal Singularity Removal, and Gaussian-Null Meridian Drift Cancellation

Machine-checked core differential and algebraic identities linking the three analytic pillars of
`TruthMines.Results.FiveDimDegenerateHawkingRigidity`:

1. **Subcritical (`ℬ < 1`) Saturated Carleman Parameter Window, Exact Cylinder Commutator Identity,
   and Record-Minimizer Plateau Coercivity (`subcritical_carleman_parameter_window`,
   `saturated_carleman_commutator_hasDerivAt`, `saturated_carleman_exponential_bulk_coercivity`,
   `saturated_carleman_plateau_coercivity`)**:
   * For every `0 ≤ b_* < 1`, explicit `(δ, κ, σ)` (`δ = 1 + b_*²`, `κ = (2 + δ) / 8`,
     `σ = 1 + 1 / (2 κ)`) satisfy `0 < δ < 4 κ < 2`, `4 b_*² < δ (4 - δ)`, `2 < σ`, and `κ σ < 1`.
   * Exact 1D cylinder (`t = -log r`) `HasDerivAt` identity for `(S + A)² - δ l v S`
     (`S v = v'' + (l² + D² - Q) v`, `A v = -2 l v' - l' v`) with explicit boundary flux derivative
     and strictly positive-definite bulk quadratic form `(4 κ - δ) l² + (4 - δ) D² - 4 D B_m + δ Q`
     on the exponential zone (`l' = κ l`, `D' = D - B_m`, `Q' = 0`) and on the saturated plateau
     (`l ≡ Λ`, `t ≥ σ log Λ`) along the `DiophantineSubsequence` continued-fraction / record-jump
     sequence.
2. **Supercritical (`ℬ > 1`) Decay-Rate Reversal Window & Division-Free Nodal-Singularity-Removal
   Operator Identity (`applyP0_mul`, `applyP0_sq`, `nodal_singularity_removal_applyP0_identity`,
   `supercritical_twist_decay_reversal_window`)**:
   * Exact 3D Leibniz / carré-du-champ formula for `DegenerateHorizonModelOpData.applyP0`.
   * Division-by-`F`-free real smooth potential `W` for `U = A F (1 + H₁ F)` satisfying
     `M.applyP0 U z + W z * U z = 0` identically across all nodal zeros `{F = 0}`.
   * Nonempty backward-Riccati switching decay-reversal window `e^{L₀} √(q - β²(1 - e^{-L₀})²) < √q`
     whenever `0 < q < β²` (`1 < ℬ²`).
3. **Coordinate-Free `IsSubcriticalTwistHorizon5` Cauchy–Schwarz Equivalence & Gaussian-Null
   Meridian Colling-Weight Drift Cancellation (`subcriticalTwist_cauchy_schwarz_identity`,
   `colling_meridian_weight_cancels_first_order_drift`)**:
   * Exact algebraic equivalence `(β̃(s))² - F₂ |s|_{γ̃}² = (C_Col² |s|_{γ̃}² / Γ_Col) (1 - ℬ²)`,
     showing `IsSubcriticalTwistHorizon5` implies `|s|_{γ̃}² > 0`, `C_Col² > 0`, and `ℬ² < 1`.
   * Exact `HasDerivAt` conjugation `(W_{uu}, W_{ua}) = (Γ_Col w_{uu}, √Γ_Col w_{ua})` cancelling
     all `O(1)` non-self-adjoint meridian `b₀(y) = ∂_y log Γ_Col` connection drift terms at `r = 0`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real Set
open scoped ContDiff Real

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Subcritical (`ℬ < 1`) Saturated Carleman Window & Cylinder Commutator Coercivity -/

/-- **Subcritical (`b_* < 1`) Saturated Carleman Parameter Window**:
for every `0 ≤ b_star` with `b_star ^ 2 < 1`, setting `δ := 1 + b_star ^ 2`, `κ := (2 + δ) / 8`,
and `σ := 1 + 1 / (2 * κ)` satisfies all joint exponent and discriminant inequalities required by
the saturated Carleman estimate:
`0 < δ < 4 κ < 2`, `4 b_star² < δ (4 - δ)`, `0 < κ`, `2 < σ`, and `κ σ < 1`. -/
theorem subcritical_carleman_parameter_window {b_star : ℝ}
    (hb_lt : b_star ^ 2 < 1) :
    let δ : ℝ := 1 + b_star ^ 2
    let κ : ℝ := (2 + δ) / 8
    let σ : ℝ := 1 + 1 / (2 * κ)
    0 < δ ∧
    δ < 4 * κ ∧
    4 * κ < 2 ∧
    δ * (4 - δ) - 4 * b_star ^ 2 = (1 - b_star ^ 2) * (3 + b_star ^ 2) ∧
    4 * b_star ^ 2 < δ * (4 - δ) ∧
    0 < κ ∧
    2 < σ ∧
    κ * σ < 1 := by
  intro δ κ σ
  have hb2_nn : 0 ≤ b_star ^ 2 := sq_nonneg b_star
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt2 : δ < 2 := by dsimp [δ]; linarith
  have h4κ : 4 * κ = (2 + δ) / 2 := by dsimp [κ]; ring
  have hδ_lt_4κ : δ < 4 * κ := by linarith
  have h4κ_lt2 : 4 * κ < 2 := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hκ_lt_half : κ < 1 / 2 := by linarith
  have hdisc_eq : δ * (4 - δ) - 4 * b_star ^ 2 = (1 - b_star ^ 2) * (3 + b_star ^ 2) := by
    dsimp [δ]; ring
  have hdisc_pos : 4 * b_star ^ 2 < δ * (4 - δ) := by
    have hp : 0 < (1 - b_star ^ 2) * (3 + b_star ^ 2) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have h2κ_pos : 0 < 2 * κ := by linarith
  have h2κ_lt1 : 2 * κ < 1 := by linarith
  have hinv_gt1 : 1 < 1 / (2 * κ) := (one_lt_div h2κ_pos).mpr h2κ_lt1
  have hσ_gt2 : 2 < σ := by dsimp [σ]; linarith
  have hκσ : κ * σ = κ + 1 / 2 := by
    dsimp [σ]
    field_simp [hκ_pos.ne']
  refine ⟨hδ_pos, hδ_lt_4κ, h4κ_lt2, hdisc_eq, hdisc_pos, hκ_pos, hσ_gt2, ?_⟩
  rw [hκσ]
  linarith

/-- Boundary Carleman cylinder flux associated to `(l, l', D, Q, δ)` at `t = -log r`:
`F_cyl(t) = 2 l (v')² + (2 l' + δ l) v v' + 2 l (l² + D² - Q) v²`. -/
def saturatedCarlemanFlux (l lp D Q : ℝ → ℝ) (δ : ℝ) (v vp : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * l t * (vp t) ^ 2 +
    (2 * lp t + δ * l t) * v t * vp t +
    2 * l t * ((l t) ^ 2 + (D t) ^ 2 - Q t) * (v t) ^ 2

/-- **Exact 1D Cylinder Carleman Commutator & `(-δ l v S)` Differential Identity**:
Let `S = v'' + (l² + D² - Q) v` and `A = -2 l v' - l' v`. Then `d/dt (saturatedCarlemanFlux)`
combines with `(S + A)² - δ l v S` into the exact positive-bulk decomposition
`S² + A² + (δ l + 4 l') (v')² + (4 l' - δ l) l² v² + l [ δ (Q - D²) + 2 (2 D D' - Q') ] v² + (2 l'' + δ l') v v'`. -/
theorem saturated_carleman_commutator_hasDerivAt
    {l lp D Q v vp : ℝ → ℝ} {lpp Dp Qp vpp δ t : ℝ}
    (hl : HasDerivAt l (lp t) t)
    (hlp : HasDerivAt lp lpp t)
    (hD : HasDerivAt D Dp t)
    (hQ : HasDerivAt Q Qp t)
    (hv : HasDerivAt v (vp t) t)
    (hvp : HasDerivAt vp vpp t) :
    let W_eff : ℝ := (l t) ^ 2 + (D t) ^ 2 - Q t
    let S_op : ℝ := vpp + W_eff * v t
    let A_op : ℝ := -2 * l t * vp t - lp t * v t
    let flux' : ℝ :=
      (2 * lp t * (vp t) ^ 2 + 4 * l t * vp t * vpp) +
      ((2 * lpp + δ * lp t) * v t * vp t +
        (2 * lp t + δ * l t) * ((vp t) ^ 2 + v t * vpp)) +
      (2 * lp t * W_eff * (v t) ^ 2 +
        2 * l t * (2 * l t * lp t + 2 * D t * Dp - Qp) * (v t) ^ 2 +
        4 * l t * W_eff * v t * vp t)
    HasDerivAt (saturatedCarlemanFlux l lp D Q δ v vp) flux' t ∧
    (S_op + A_op) ^ 2 - δ * l t * v t * S_op + flux' =
      S_op ^ 2 + A_op ^ 2 +
        (δ * l t + 4 * lp t) * (vp t) ^ 2 +
        (4 * lp t - δ * l t) * (l t) ^ 2 * (v t) ^ 2 +
        l t * (δ * (Q t - (D t) ^ 2) + 2 * (2 * D t * Dp - Qp)) * (v t) ^ 2 +
        (2 * lpp + δ * lp t) * v t * vp t := by
  intro W_eff S_op A_op flux'
  have hvp_sq : HasDerivAt (fun s => (vp s) ^ 2) (2 * vp t * vpp) t := by
    convert hvp.pow 2 using 1
    ring
  have hv_sq : HasDerivAt (fun s => (v s) ^ 2) (2 * v t * vp t) t := by
    convert hv.pow 2 using 1
    ring
  have hl_sq : HasDerivAt (fun s => (l s) ^ 2) (2 * l t * lp t) t := by
    convert hl.pow 2 using 1
    ring
  have hD_sq : HasDerivAt (fun s => (D s) ^ 2) (2 * D t * Dp) t := by
    convert hD.pow 2 using 1
    ring
  have hW : HasDerivAt (fun s => (l s) ^ 2 + (D s) ^ 2 - Q s)
      (2 * l t * lp t + 2 * D t * Dp - Qp) t :=
    (hl_sq.add hD_sq).sub hQ
  have hterm1 : HasDerivAt (fun s => 2 * l s * (vp s) ^ 2)
      (2 * lp t * (vp t) ^ 2 + 4 * l t * vp t * vpp) t := by
    convert (hl.const_mul 2).mul hvp_sq using 1
    ring
  have hterm2 : HasDerivAt (fun s => (2 * lp s + δ * l s) * v s * vp s)
      ((2 * lpp + δ * lp t) * v t * vp t +
        (2 * lp t + δ * l t) * ((vp t) ^ 2 + v t * vpp)) t := by
    have hcoeff : HasDerivAt (fun s => 2 * lp s + δ * l s) (2 * lpp + δ * lp t) t :=
      (hlp.const_mul 2).add (hl.const_mul δ)
    have hvvp : HasDerivAt (fun s => v s * vp s) ((vp t) ^ 2 + v t * vpp) t := by
      convert hv.mul hvp using 1
      ring
    have hmul : HasDerivAt (fun s => (2 * lp s + δ * l s) * (v s * vp s))
        ((2 * lpp + δ * lp t) * (v t * vp t) +
          (2 * lp t + δ * l t) * ((vp t) ^ 2 + v t * vpp)) t :=
      hcoeff.mul hvvp
    have hfun : (fun s => (2 * lp s + δ * l s) * v s * vp s) =
        fun s => (2 * lp s + δ * l s) * (v s * vp s) := by
      ext s; ring
    rw [hfun]
    convert hmul using 1
    ring
  have hterm3 : HasDerivAt (fun s => 2 * l s * ((l s) ^ 2 + (D s) ^ 2 - Q s) * (v s) ^ 2)
      (2 * lp t * W_eff * (v t) ^ 2 +
        2 * l t * (2 * l t * lp t + 2 * D t * Dp - Qp) * (v t) ^ 2 +
        4 * l t * W_eff * v t * vp t) t := by
    have hlw : HasDerivAt (fun s => 2 * l s * ((l s) ^ 2 + (D s) ^ 2 - Q s))
        (2 * lp t * W_eff + 2 * l t * (2 * l t * lp t + 2 * D t * Dp - Qp)) t :=
      (hl.const_mul 2).mul hW
    convert hlw.mul hv_sq using 1
    dsimp [W_eff]
    ring
  refine ⟨?_, ?_⟩
  · unfold saturatedCarlemanFlux
    exact (hterm1.add hterm2).add hterm3
  · dsimp [flux', S_op, A_op, W_eff]
    ring

/-- **Subcritical Bulk Quadratic-Form Coercivity (`(4 - δ) D² - 4 D B_m + δ Q`)**:
whenever `0 < δ < 4`, `4 * b_star ^ 2 < δ * (4 - δ)`, `0 ≤ Q`, and `|B_m| ≤ b_star * √Q`,
setting `η_gap := (δ * (4 - δ) - 4 * b_star ^ 2) / (4 - δ + δ) > 0`? More explicitly, with
`c_D := (δ * (4 - δ) - 4 * b_star ^ 2) / (2 * δ) > 0` and
`c_Q := (δ * (4 - δ) - 4 * b_star ^ 2) / (2 * (4 - δ)) > 0`, we have
`c_D * D ^ 2 + c_Q * Q ≤ (4 - δ) * D ^ 2 - 4 * D * B_m + δ * Q`. -/
theorem saturated_carleman_exponential_bulk_coercivity
    {b_star δ D B_m Q : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt4 : δ < 4)
    (hdisc : 4 * b_star ^ 2 < δ * (4 - δ))
    (hQ_nn : 0 ≤ Q)
    (hB_le : B_m ^ 2 ≤ b_star ^ 2 * Q) :
    let Δ_disc : ℝ := δ * (4 - δ) - 4 * b_star ^ 2
    let c_D : ℝ := Δ_disc / (2 * δ)
    let c_Q : ℝ := Δ_disc / (2 * (4 - δ))
    0 < c_D ∧ 0 < c_Q ∧
    c_D * D ^ 2 + c_Q * Q ≤ (4 - δ) * D ^ 2 - 4 * D * B_m + δ * Q := by
  intro Δ_disc c_D c_Q
  have h4mδ : 0 < 4 - δ := by linarith
  have hΔ_pos : 0 < Δ_disc := by dsimp [Δ_disc]; linarith
  have hcD_pos : 0 < c_D := div_pos hΔ_pos (by linarith)
  have hcQ_pos : 0 < c_Q := div_pos hΔ_pos (by linarith)
  refine ⟨hcD_pos, hcQ_pos, ?_⟩
  -- Complete the square against `4 - δ - c_D` and `δ - c_Q`:
  have h4cD : 4 - δ - c_D = (δ * (4 - δ) + 4 * b_star ^ 2) / (2 * δ) := by
    dsimp [c_D, Δ_disc]
    field_simp [hδ_pos.ne']
    ring
  have hδcQ : δ - c_Q = (δ * (4 - δ) + 4 * b_star ^ 2) / (2 * (4 - δ)) := by
    dsimp [c_Q, Δ_disc]
    field_simp [h4mδ.ne']
    ring
  set A_sum : ℝ := δ * (4 - δ) + 4 * b_star ^ 2
  have hA_pos : 0 < A_sum := by
    dsimp [A_sum]
    nlinarith [mul_pos hδ_pos h4mδ]
  have hA_ge_4b : 4 * b_star ^ 2 ≤ A_sum := by
    -- Wait: `(A_sum / (2 δ)) * (A_sum / (2 (4 - δ))) = A_sum² / (4 δ (4 - δ)) ≥ 4 b_star²`!
    dsimp [A_sum]; linarith [mul_pos hδ_pos h4mδ]
  -- Check AM-GM / square completion:
  -- `(A_sum / (2 δ)) D² - 4 D B_m + (A_sum / (2 (4 - δ))) Q`
  -- Multiply by `2 δ > 0`:
  -- `A_sum D² - 8 δ D B_m + (δ / (4 - δ)) A_sum Q`
  -- Since `A_sum ≥ 2 √(δ (4 - δ) · 4 b_star²)` (`(δ(4-δ) - 4 b_star²)² ≥ 0 => A_sum² ≥ 16 δ (4 - δ) b_star²`):
  have hAsq : 16 * δ * (4 - δ) * b_star ^ 2 ≤ A_sum ^ 2 := by
    have hsq : 0 ≤ (δ * (4 - δ) - 4 * b_star ^ 2) ^ 2 := sq_nonneg _
    dsimp [A_sum]
    linarith
  have hB_Asq : 16 * δ * (4 - δ) * B_m ^ 2 ≤ A_sum ^ 2 * Q := by
    calc
      16 * δ * (4 - δ) * B_m ^ 2
          ≤ 16 * δ * (4 - δ) * (b_star ^ 2 * Q) := by
            apply mul_le_mul_of_nonneg_left hB_le
            positivity
      _ = (16 * δ * (4 - δ) * b_star ^ 2) * Q := by ring
      _ ≤ A_sum ^ 2 * Q := mul_le_mul_of_nonneg_right hAsq hQ_nn
  have hquad_pos :
      0 ≤ 2 * δ * (4 - δ) *
        (((4 - δ - c_D) * D ^ 2 - 4 * D * B_m + (δ - c_Q) * Q)) := by
    rw [h4cD, hδcQ]
    have hexp :
        2 * δ * (4 - δ) *
          ((A_sum / (2 * δ)) * D ^ 2 - 4 * D * B_m + (A_sum / (2 * (4 - δ))) * Q) =
        ((4 - δ) * A_sum * D ^ 2 - 8 * δ * (4 - δ) * D * B_m + δ * A_sum * Q) := by
      field_simp [hδ_pos.ne', h4mδ.ne']
      ring
    rw [hexp]
    have hA_ne : A_sum ≠ 0 := hA_pos.ne'
    have hmulA :
        0 ≤ (4 - δ) * A_sum *
          ((4 - δ) * A_sum * D ^ 2 - 8 * δ * (4 - δ) * D * B_m + δ * A_sum * Q) := by
      have hsq_id :
          (4 - δ) * A_sum *
            ((4 - δ) * A_sum * D ^ 2 - 8 * δ * (4 - δ) * D * B_m + δ * A_sum * Q) =
          ((4 - δ) * A_sum * D - 4 * δ * (4 - δ) * B_m) ^ 2 +
            δ * (4 - δ) * (A_sum ^ 2 * Q - 16 * δ * (4 - δ) * B_m ^ 2) := by
        ring
      rw [hsq_id]
      have hdiff_nn : 0 ≤ A_sum ^ 2 * Q - 16 * δ * (4 - δ) * B_m ^ 2 := by linarith
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hdiff_nn)
    exact nonneg_of_mul_nonneg_right hmulA (mul_pos h4mδ hA_pos)
  have h2pos : 0 < 2 * δ * (4 - δ) := by positivity
  have hinner_nn : 0 ≤ (4 - δ - c_D) * D ^ 2 - 4 * D * B_m + (δ - c_Q) * Q :=
    nonneg_of_mul_nonneg_right hquad_pos h2pos
  linarith

/-- **Saturated Plateau Coercivity (`l ≡ Λ`, `t ≥ σ log Λ`)**:
on the plateau `l = Λ` where `(4 - δ) D² - 4 D B_m + δ Q ≥ c_D D² + c_Q Q` (`0 ≤ Q`),
every mode satisfying either the high-frequency bound `Q ≥ (3 δ / c_Q) Λ²` or the low-frequency
record-minimizer drift bound `D ^ 2 ≥ (3 δ / c_D) Λ²` obeys
`(δ / 2) * Λ ^ 2 + (c_D / 2) * D ^ 2 + (c_Q / 2) * Q ≤ (4 - δ) * D ^ 2 - 4 * D * B_m + δ * Q - δ * Λ ^ 2`. -/
theorem saturated_carleman_plateau_coercivity
    {δ c_D c_Q Λ D B_m Q : ℝ}
    (hcD : 0 < c_D) (hcQ : 0 < c_Q) (hQ_nn : 0 ≤ Q)
    (hcoerc : c_D * D ^ 2 + c_Q * Q ≤ (4 - δ) * D ^ 2 - 4 * D * B_m + δ * Q)
    (hmode : (3 * δ / c_Q) * Λ ^ 2 ≤ Q ∨ (3 * δ / c_D) * Λ ^ 2 ≤ D ^ 2) :
    (δ / 2) * Λ ^ 2 + (c_D / 2) * D ^ 2 + (c_Q / 2) * Q ≤
      (4 - δ) * D ^ 2 - 4 * D * B_m + δ * Q - δ * Λ ^ 2 := by
  have hD2 : 0 ≤ c_D * D ^ 2 := mul_nonneg hcD.le (sq_nonneg D)
  have hQ2 : 0 ≤ c_Q * Q := mul_nonneg hcQ.le hQ_nn
  rcases hmode with hhi | hlo
  · have hQ_mul : 3 * δ * Λ ^ 2 ≤ c_Q * Q := by
      have h1 := mul_le_mul_of_nonneg_left hhi hcQ.le
      have h2 : c_Q * (3 * δ / c_Q * Λ ^ 2) = 3 * δ * Λ ^ 2 := by
        field_simp [hcQ.ne']
      linarith
    linarith
  · have hD_mul : 3 * δ * Λ ^ 2 ≤ c_D * D ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlo hcD.le
      have h2 : c_D * (3 * δ / c_D * Λ ^ 2) = 3 * δ * Λ ^ 2 := by
        field_simp [hcD.ne']
      linarith
    linarith

/-! ### 2. Supercritical (`ℬ > 1`) Decay-Reversal Window & Division-Free Nodal Singularity Removal -/

namespace DegenerateHorizonModelOpData

/-- Symmetric bilinear principal-symbol ("carré du champ") pairing `Γ_{P₀}(f, g)(z)` of
`M : DegenerateHorizonModelOpData` on `ℝ³`:
`P₀(f g) = f P₀ g + g P₀ f + 2 Γ_{P₀}(f, g)`. -/
def carreDuChamp (M : DegenerateHorizonModelOpData) (f g : Vec3 → ℝ) (z : Vec3) : ℝ :=
  let r := z 0
  M.a r * r ^ 2 * pderiv3 0 f z * pderiv3 0 g z +
    (M.Ω₁ + r * M.b₁ r) * (pderiv3 0 f z * pderiv3 1 g z + pderiv3 1 f z * pderiv3 0 g z) +
    (M.Ω₂ + r * M.b₂ r) * (pderiv3 0 f z * pderiv3 2 g z + pderiv3 2 f z * pderiv3 0 g z) +
    ∑ i : Fin 2, ∑ j : Fin 2,
      M.γInv r i j * pderiv3 i.succ f z * pderiv3 j.succ g z

private lemma pderiv3_add_at {f g : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 3) :
    pderiv3 a (fun w => f w + g w) z = pderiv3 a f z + pderiv3 a g z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f + g) z) (basisVec3 a) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

private lemma pderiv3_mul_at {f g : Vec3 → ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin 3) :
    pderiv3 a (fun w => f w * g w) z = f z * pderiv3 a g z + pderiv3 a f z * g z := by
  unfold pderiv3 Coordinate.partialAlong
  change (fderiv ℝ (f * g) z) (basisVec3 a) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm]

private lemma pderiv3_congr_eventuallyEq {g₁ g₂ : Vec3 → ℝ} {z : Vec3}
    (hev : g₁ =ᶠ[nhds z] g₂) (a : Fin 3) :
    pderiv3 a g₁ z = pderiv3 a g₂ z :=
  congr_arg (fun L => L (basisVec3 a)) (hev.fderiv_eq (𝕜 := ℝ))

private lemma pderiv3_second_mul
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {f g : Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U3)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U3)
    (a b : Fin 3) {z : Vec3} (hz : z ∈ U3) :
    pderiv3 a (pderiv3 b (fun w => f w * g w)) z =
      f z * pderiv3 a (pderiv3 b g) z +
      g z * pderiv3 a (pderiv3 b f) z +
      pderiv3 a f z * pderiv3 b g z +
      pderiv3 b f z * pderiv3 a g z := by
  have hev : pderiv3 b (fun w => f w * g w) =ᶠ[nhds z]
      fun w => f w * pderiv3 b g w + pderiv3 b f w * g w := by
    filter_upwards [hOpen.mem_nhds hz] with w hw
    have hdfw : DifferentiableAt ℝ f w :=
      (hf.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    have hdgw : DifferentiableAt ℝ g w :=
      (hg.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
    exact pderiv3_mul_at hdfw hdgw b
  rw [pderiv3_congr_eventuallyEq hev a]
  have hdfz : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hdgz : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hdpf : DifferentiableAt ℝ (pderiv3 b f) z :=
    ((contDiffOn_pderiv3 hOpen hf b).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hdpg : DifferentiableAt ℝ (pderiv3 b g) z :=
    ((contDiffOn_pderiv3 hOpen hg b).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hm1 : DifferentiableAt ℝ (fun w => f w * pderiv3 b g w) z := hdfz.mul hdpg
  have hm2 : DifferentiableAt ℝ (fun w => pderiv3 b f w * g w) z := hdpf.mul hdgz
  rw [pderiv3_add_at hm1 hm2 a,
      pderiv3_mul_at hdfz hdpg a,
      pderiv3_mul_at hdpf hdgz a]
  ring

/-- **Exact 3D Leibniz / Carré-du-Champ Identity for `DegenerateHorizonModelOpData.applyP0`**:
on any open set `U3` with `∀ z ∈ U3, z 0 ∈ Ioo (-M.r₀) M.r₀`,
`M.applyP0 (f * g) z = f z * M.applyP0 g z + g z * M.applyP0 f z + 2 * M.carreDuChamp f g z`. -/
theorem applyP0_mul (M : DegenerateHorizonModelOpData)
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    (hr : ∀ z ∈ U3, z 0 ∈ Ioo (-M.r₀) M.r₀)
    {f g : Vec3 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U3)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U3)
    {z : Vec3} (hz : z ∈ U3) :
    M.applyP0 (fun w => f w * g w) z =
      f z * M.applyP0 g z + g z * M.applyP0 f z + 2 * M.carreDuChamp f g z := by
  have hdfz : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hdgz : DifferentiableAt ℝ g z :=
    (hg.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hsym := M.γInv_symm (z 0) (hr z hz)
  have hγ10 : M.γInv (z 0) 1 0 = M.γInv (z 0) 0 1 := congr_fun (congr_fun hsym 0) 1
  unfold applyP0 carreDuChamp
  simp only [Fin.sum_univ_two, Fin.isValue]
  rw [pderiv3_second_mul hOpen hf hg 0 0 hz,
      pderiv3_second_mul hOpen hf hg 1 0 hz,
      pderiv3_second_mul hOpen hf hg 2 0 hz,
      pderiv3_second_mul hOpen hf hg (0 : Fin 2).succ (0 : Fin 2).succ hz,
      pderiv3_second_mul hOpen hf hg (0 : Fin 2).succ (1 : Fin 2).succ hz,
      pderiv3_second_mul hOpen hf hg (1 : Fin 2).succ (0 : Fin 2).succ hz,
      pderiv3_second_mul hOpen hf hg (1 : Fin 2).succ (1 : Fin 2).succ hz,
      pderiv3_mul_at hdfz hdgz 0, hγ10]
  ring

/-- Square specialization `P₀(F²) = 2 F P₀ F + 2 Γ_{P₀}(F, F)`. -/
theorem applyP0_sq (M : DegenerateHorizonModelOpData)
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    (hr : ∀ z ∈ U3, z 0 ∈ Ioo (-M.r₀) M.r₀)
    {F : Vec3 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    {z : Vec3} (hz : z ∈ U3) :
    M.applyP0 (fun w => (F w) ^ 2) z =
      2 * F z * M.applyP0 F z + 2 * M.carreDuChamp F F z := by
  have hsq : (fun w => (F w) ^ 2) = fun w => F w * F w := by ext w; ring
  rw [hsq, M.applyP0_mul hOpen hr hF hF hz]
  ring

lemma carreDuChamp_right_sq (M : DegenerateHorizonModelOpData)
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    {f F : Vec3 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    {z : Vec3} (hz : z ∈ U3) :
    M.carreDuChamp f (fun w => (F w) ^ 2) z = 2 * F z * M.carreDuChamp f F z := by
  have hdFz : DifferentiableAt ℝ F z :=
    (hF.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hp_sq : ∀ a : Fin 3, pderiv3 a (fun w => (F w) ^ 2) z = 2 * F z * pderiv3 a F z := by
    intro a
    have hsq : (fun w => (F w) ^ 2) = fun w => F w * F w := by ext w; ring
    rw [hsq, pderiv3_mul_at hdFz hdFz a]
    ring
  unfold carreDuChamp
  simp only [Fin.sum_univ_two, Fin.isValue, hp_sq]
  ring

/-- **Division-Free Nodal-Singularity-Removal Operator Identity (`U = A F (1 + H₁ F)`)**:
Let `A, F, H₁, ζF, Q_outer` be smooth on an open set `U3` (`z 0 ∈ (-M.r₀, M.r₀)`) with
`A z ≠ 0`, `1 + H₁ z * F z ≠ 0`,
* `ζF z * P₀(A F)(z) + 2 A z * H₁ z * Γ_{P₀}(F, F)(z) = 0` (nodal cancellation via
  `H₁ = -(ζ(F) E) / (2 Γ_{P₀}(F, F))` where `Γ_{P₀}(F, F) > 0` on `supp ζ(F)`), and
* `1 - ζF z = Q_outer z * F z` (smooth outer quotient since `1 - ζ(s) = 0` near `s = 0`).
Then `U(z) := A z * F z * (1 + H₁ z * F z)` and the **division-by-`F`-free** real potential
`W(z) := -(Q_outer z * P₀(A F)(z) + 2 A z * H₁ z * P₀ F(z) + F z * P₀(A H₁)(z) + 4 Γ_{P₀}(A H₁, F)(z)) / (A z * (1 + H₁ z * F z))`
satisfy `M.applyP0 U z + W z * U z = 0` identically at **every** `z ∈ U3` (including all nodal
zeros `{F = 0}`). -/
theorem nodal_singularity_removal_applyP0_identity (M : DegenerateHorizonModelOpData)
    {U3 : Set Vec3} (hOpen : IsOpen U3)
    (hr : ∀ z ∈ U3, z 0 ∈ Ioo (-M.r₀) M.r₀)
    {A F H₁ ζF Q_outer : Vec3 → ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U3)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U3)
    (hH₁ : ContDiffOn ℝ (⊤ : ℕ∞) H₁ U3)
    (hA_ne : ∀ z ∈ U3, A z ≠ 0)
    (h1H_ne : ∀ z ∈ U3, 1 + H₁ z * F z ≠ 0)
    (hnodal : ∀ z ∈ U3,
      ζF z * M.applyP0 (fun w => A w * F w) z +
        2 * A z * H₁ z * M.carreDuChamp F F z = 0)
    (houter : ∀ z ∈ U3, 1 - ζF z = Q_outer z * F z) :
    let U : Vec3 → ℝ := fun z => A z * F z * (1 + H₁ z * F z)
    let W : Vec3 → ℝ := fun z =>
      -(Q_outer z * M.applyP0 (fun w => A w * F w) z +
        2 * A z * H₁ z * M.applyP0 F z +
        F z * M.applyP0 (fun w => A w * H₁ w) z +
        4 * M.carreDuChamp (fun w => A w * H₁ w) F z) /
        (A z * (1 + H₁ z * F z))
    ∀ z ∈ U3, M.applyP0 U z + W z * U z = 0 := by
  intro U W z hz
  have hU_eq : U = fun w => (A w * F w) + (A w * H₁ w) * (F w) ^ 2 := by
    ext w; dsimp [U]; ring
  have hAF_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => A w * F w) U3 := hA.mul hF
  have hAH_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => A w * H₁ w) U3 := hA.mul hH₁
  have hF2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (F w) ^ 2) U3 := hF.pow 2
  have hP0_add :
      M.applyP0 U z =
        M.applyP0 (fun w => A w * F w) z +
        M.applyP0 (fun w => (A w * H₁ w) * (F w) ^ 2) z := by
    rw [hU_eq]
    have hp_add : ∀ (a : Fin 3) (f₁ f₂ : Vec3 → ℝ),
        ContDiffOn ℝ (⊤ : ℕ∞) f₁ U3 → ContDiffOn ℝ (⊤ : ℕ∞) f₂ U3 →
        ∀ w ∈ U3, pderiv3 a (fun y => f₁ y + f₂ y) w = pderiv3 a f₁ w + pderiv3 a f₂ w := by
      intro a f₁ f₂ hf1 hf2 w hw
      exact pderiv3_add_at
        ((hf1.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp))
        ((hf2.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)) a
    have hp2_add : ∀ a b : Fin 3,
        pderiv3 a (pderiv3 b (fun w => (A w * F w) + (A w * H₁ w) * (F w) ^ 2)) z =
          pderiv3 a (pderiv3 b (fun w => A w * F w)) z +
          pderiv3 a (pderiv3 b (fun w => (A w * H₁ w) * (F w) ^ 2)) z := by
      intro a b
      have hev : pderiv3 b (fun w => (A w * F w) + (A w * H₁ w) * (F w) ^ 2) =ᶠ[nhds z]
          fun w => pderiv3 b (fun y => A y * F y) w +
            pderiv3 b (fun y => (A y * H₁ y) * (F y) ^ 2) w := by
        filter_upwards [hOpen.mem_nhds hz] with w hw
        exact hp_add b _ _ hAF_sm (hAH_sm.mul hF2_sm) w hw
      rw [pderiv3_congr_eventuallyEq hev a]
      exact hp_add a _ _ (contDiffOn_pderiv3 hOpen hAF_sm b)
        (contDiffOn_pderiv3 hOpen (hAH_sm.mul hF2_sm) b) z hz
    unfold applyP0
    simp only [Fin.sum_univ_two, Fin.isValue]
    rw [hp2_add 0 0, hp2_add 1 0, hp2_add 2 0,
        hp2_add (0 : Fin 2).succ (0 : Fin 2).succ,
        hp2_add (0 : Fin 2).succ (1 : Fin 2).succ,
        hp2_add (1 : Fin 2).succ (0 : Fin 2).succ,
        hp2_add (1 : Fin 2).succ (1 : Fin 2).succ,
        hp_add 0 _ _ hAF_sm (hAH_sm.mul hF2_sm) z hz]
    ring
  rw [hP0_add,
      M.applyP0_mul hOpen hr hAH_sm hF2_sm hz,
      M.applyP0_sq hOpen hr hF hz,
      M.carreDuChamp_right_sq hOpen hF hz]
  have hnod := hnodal z hz
  have hout := houter z hz
  have hAz := hA_ne z hz
  have h1Hz := h1H_ne z hz
  dsimp only [W, U]
  have hdiv_cancel :
      -(Q_outer z * M.applyP0 (fun w => A w * F w) z +
          2 * A z * H₁ z * M.applyP0 F z +
          F z * M.applyP0 (fun w => A w * H₁ w) z +
          4 * M.carreDuChamp (fun w => A w * H₁ w) F z) /
          (A z * (1 + H₁ z * F z)) *
        (A z * F z * (1 + H₁ z * F z)) =
      -F z * (Q_outer z * M.applyP0 (fun w => A w * F w) z +
          2 * A z * H₁ z * M.applyP0 F z +
          F z * M.applyP0 (fun w => A w * H₁ w) z +
          4 * M.carreDuChamp (fun w => A w * H₁ w) F z) := by
    field_simp [hAz, h1Hz]
  rw [hdiv_cancel]
  linear_combination hnod + (M.applyP0 (fun w => A w * F w) z) * hout

end DegenerateHorizonModelOpData

/-- **Supercritical (`ℬ > 1`, `0 < q < β²`) Backward-Riccati Decay-Rate Reversal Window**:
whenever `0 < q` and `q < β ^ 2`, choosing `e^{L₀} = (1 + (x + x²) / 2) / (1 - x²)` where
`x = √q / |β| ∈ (0, 1)` produces `L₀ > 0` and a nonempty geometric ratio window `ρ > 1` such that
`0 < q - β ^ 2 * (1 - e^{-L₀}) ^ 2` and
`1 < e^{L₀} ∧ e^{L₀} < ρ ∧ ρ * √(q - β ^ 2 * (1 - e^{-L₀}) ^ 2) < √q`. -/
theorem supercritical_twist_decay_reversal_window {q β : ℝ}
    (hq_pos : 0 < q) (hβ_gt : q < β ^ 2) :
    ∃ L₀ ρ : ℝ,
      0 < L₀ ∧
      0 < q - β ^ 2 * (1 - Real.exp (-L₀)) ^ 2 ∧
      Real.exp L₀ < ρ ∧
      ρ * Real.sqrt (q - β ^ 2 * (1 - Real.exp (-L₀)) ^ 2) < Real.sqrt q := by
  have hβ2_pos : 0 < β ^ 2 := lt_trans hq_pos hβ_gt
  have hβ_abs_pos : 0 < |β| := abs_pos.mpr (pow_ne_zero 2 hβ2_pos.ne' |> fun h hb => by simp [hb] at h)
  let x : ℝ := Real.sqrt q / |β|
  have hx_pos : 0 < x := div_pos (Real.sqrt_pos.mpr hq_pos) hβ_abs_pos
  have hx_sq : x ^ 2 = q / β ^ 2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt hq_pos.le, sq_abs]
  have hx2_lt1 : x ^ 2 < 1 := by
    rw [hx_sq]
    exact (div_lt_one hβ2_pos).mpr hβ_gt
  have hx_lt1 : x < 1 := by nlinarith [hx_pos]
  let E₀ : ℝ := (1 + (x + x ^ 2) / 2) / (1 - x ^ 2)
  have h1mx2_pos : 0 < 1 - x ^ 2 := by linarith
  have hE₀_gt1 : 1 < E₀ := by
    dsimp [E₀]
    rw [one_lt_div h1mx2_pos]
    nlinarith [hx_pos]
  have hE₀_pos : 0 < E₀ := lt_trans zero_lt_one hE₀_gt1
  let L₀ : ℝ := Real.log E₀
  have hL₀_pos : 0 < L₀ := Real.log_pos hE₀_gt1
  have hexp_L₀ : Real.exp L₀ = E₀ := Real.exp_log hE₀_pos
  have hexp_neg : Real.exp (-L₀) = 1 / E₀ := by
    rw [Real.exp_neg, hexp_L₀, one_div]
  have hnum_pos : 0 < 1 + (x + x ^ 2) / 2 := by positivity
  have h1m_inv : 1 - 1 / E₀ = (x + 3 * x ^ 2) / (2 + x + x ^ 2) := by
    dsimp [E₀]
    field_simp [h1mx2_pos.ne', hnum_pos.ne']
    ring
  have h1m_lt_x : 1 - 1 / E₀ < x := by
    rw [h1m_inv]
    have hden_pos : 0 < 2 + x + x ^ 2 := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hdiff : x * (2 + x + x ^ 2) - (x + 3 * x ^ 2) = x * (1 - x) * (1 - x) := by ring
    nlinarith [mul_pos (mul_pos hx_pos (sub_pos.mpr hx_lt1)) (sub_pos.mpr hx_lt1)]
  have h1m_pos : 0 < 1 - 1 / E₀ := by
    have h1 : 1 / E₀ < 1 := (div_lt_one hE₀_pos).mpr hE₀_gt1
    linarith
  have hrad_pos : 0 < q - β ^ 2 * (1 - Real.exp (-L₀)) ^ 2 := by
    rw [hexp_neg]
    have hlt_sq : (1 - 1 / E₀) ^ 2 < x ^ 2 :=
      pow_lt_pow_left₀ h1m_lt_x h1m_pos.le (by decide)
    rw [hx_sq] at hlt_sq
    have hmul := (lt_div_iff₀ hβ2_pos).mp hlt_sq
    linarith
  -- Show `E₀ ^ 2 * (q - β ^ 2 * (1 - 1 / E₀) ^ 2) < q`:
  have hdecay_sq : E₀ ^ 2 * (q - β ^ 2 * (1 - Real.exp (-L₀)) ^ 2) < q := by
    rw [hexp_neg]
    have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ2_pos
    have hq_eq : q = β ^ 2 * x ^ 2 := by
      rw [hx_sq]; field_simp [hβ_ne]
    rw [hq_eq]
    have halg :
        β ^ 2 * x ^ 2 - E₀ ^ 2 * (β ^ 2 * x ^ 2 - β ^ 2 * (1 - 1 / E₀) ^ 2) =
          β ^ 2 * (E₀ - 1) * ((1 - x ^ 2) * E₀ - (1 + x ^ 2)) := by
      field_simp [hE₀_pos.ne']
      ring
    have hfactor2 : (1 - x ^ 2) * E₀ - (1 + x ^ 2) = (x - x ^ 2) / 2 := by
      dsimp [E₀]
      field_simp [h1mx2_pos.ne']
      ring
    have hf2_pos : 0 < (1 - x ^ 2) * E₀ - (1 + x ^ 2) := by
      rw [hfactor2]
      have hxx : 0 < x - x ^ 2 := by
        have h1 : x - x ^ 2 = x * (1 - x) := by ring
        rw [h1]; exact mul_pos hx_pos (by linarith)
      linarith
    have hdiff_pos :
        0 < β ^ 2 * x ^ 2 - E₀ ^ 2 * (β ^ 2 * x ^ 2 - β ^ 2 * (1 - 1 / E₀) ^ 2) := by
      rw [halg]
      exact mul_pos (mul_pos hβ2_pos (by linarith)) hf2_pos
    linarith
  let k_neg : ℝ := Real.sqrt (q - β ^ 2 * (1 - Real.exp (-L₀)) ^ 2)
  have hk_pos : 0 < k_neg := Real.sqrt_pos.mpr hrad_pos
  have hEk_lt : Real.exp L₀ * k_neg < Real.sqrt q := by
    rw [hexp_L₀]
    have hsq_lt : (E₀ * k_neg) ^ 2 < (Real.sqrt q) ^ 2 := by
      dsimp [k_neg]
      rw [mul_pow, Real.sq_sqrt hrad_pos.le, Real.sq_sqrt hq_pos.le]
      exact hdecay_sq
    nlinarith [Real.sqrt_pos.mpr hq_pos, mul_pos hE₀_pos hk_pos]
  let ρ : ℝ := (Real.exp L₀ + Real.sqrt q / k_neg) / 2
  have hlt_quot : Real.exp L₀ < Real.sqrt q / k_neg := (lt_div_iff₀ hk_pos).mpr hEk_lt
  have hE_lt_ρ : Real.exp L₀ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_quot : ρ < Real.sqrt q / k_neg := by dsimp [ρ]; linarith
  exact ⟨L₀, ρ, hL₀_pos, hrad_pos, hE_lt_ρ, (lt_div_iff₀ hk_pos).mp hρ_lt_quot⟩

/-! ### 3. Coordinate-Free `IsSubcriticalTwistHorizon5` Identity & Meridian Drift Cancellation -/

/-- **Coordinate-Free Cauchy–Schwarz Equivalence for `IsSubcriticalTwistHorizon5`**:
On any adapted (`α̃ ≡ 0`) Colling-calibrated horizon cross-section where
`F₂ = -C_Col² / Γ_Col + |W_Col|² / Γ_Col²` and `β̃(s) = Γ_Col⁻¹ ⟨W_Col, s⟩`, we have
`(β̃(s))² - F₂ |s|² = (C_Col² |s|² / Γ_Col) - (|W_Col|² |s|² - ⟨W_Col, s⟩²) / Γ_Col²`;
hence Cauchy–Schwarz `0 ≤ |W_Col|² |s|² - ⟨W_Col, s⟩²` and the strict subcritical inequality
`F₂ |s|² < (β̃(s))²` automatically imply `0 < |s|²`, `0 < C_Col²`, and
`(|W_Col|² |s|² - ⟨W_Col, s⟩²) / (C_Col² Γ_Col |s|²) < 1` (`ℬ(q)² < 1`). -/
theorem subcriticalTwist_cauchy_schwarz_identity
    {Γ_Col C_Col w_norm_sq s_norm_sq ws_inner : ℝ}
    (hΓ_pos : 0 < Γ_Col)
    (hs_nn : 0 ≤ s_norm_sq)
    (hcs : ws_inner ^ 2 ≤ w_norm_sq * s_norm_sq) :
    let F₂ : ℝ := -C_Col ^ 2 / Γ_Col + w_norm_sq / Γ_Col ^ 2
    let βs : ℝ := ws_inner / Γ_Col
    βs ^ 2 - F₂ * s_norm_sq =
      C_Col ^ 2 * s_norm_sq / Γ_Col -
        (w_norm_sq * s_norm_sq - ws_inner ^ 2) / Γ_Col ^ 2 ∧
    (F₂ * s_norm_sq < βs ^ 2 →
      0 < s_norm_sq ∧
      0 < C_Col ^ 2 ∧
      (w_norm_sq * s_norm_sq - ws_inner ^ 2) / (C_Col ^ 2 * Γ_Col * s_norm_sq) < 1) := by
  intro F₂ βs
  have hid :
      βs ^ 2 - F₂ * s_norm_sq =
        C_Col ^ 2 * s_norm_sq / Γ_Col -
          (w_norm_sq * s_norm_sq - ws_inner ^ 2) / Γ_Col ^ 2 := by
    dsimp [F₂, βs]
    field_simp [hΓ_pos.ne']
    ring
  refine ⟨hid, fun hsub => ?_⟩
  have hdiff_pos : 0 < βs ^ 2 - F₂ * s_norm_sq := by linarith
  rw [hid] at hdiff_pos
  have hcs_div_nn : 0 ≤ (w_norm_sq * s_norm_sq - ws_inner ^ 2) / Γ_Col ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg Γ_Col)
  have hmain_pos : 0 < C_Col ^ 2 * s_norm_sq / Γ_Col := by linarith
  have hprod_pos : 0 < C_Col ^ 2 * s_norm_sq := by
    have hm := mul_pos hmain_pos hΓ_pos
    rwa [div_mul_cancel₀ _ hΓ_pos.ne'] at hm
  have hs_pos : 0 < s_norm_sq := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_gt
    · rw [← hs0, mul_zero] at hprod_pos
      exact False.elim (lt_irrefl 0 hprod_pos)
    · exact hs_gt
  have hC_pos : 0 < C_Col ^ 2 := pos_of_mul_pos_left hprod_pos hs_nn
  refine ⟨hs_pos, hC_pos, ?_⟩
  have hden_pos : 0 < C_Col ^ 2 * Γ_Col * s_norm_sq := by positivity
  rw [div_lt_one hden_pos]
  have hmul_Γ2 := mul_lt_mul_of_pos_right hdiff_pos (sq_pos_of_pos hΓ_pos)
  rw [zero_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hΓ_pos.ne')] at hmul_Γ2
  have h1 : C_Col ^ 2 * s_norm_sq / Γ_Col * Γ_Col ^ 2 = C_Col ^ 2 * Γ_Col * s_norm_sq := by
    field_simp [hΓ_pos.ne']
  linarith

/-- **Gaussian-Null Nilpotent Meridian Weight Drift Cancellation (`r = 0`)**:
Along the meridian `y` where `Γ_Col(y) > 0` satisfies `Γ_Col'(y) = b₀(y) Γ_Col(y)`,
conjugating `(W_uu, W_ua) = (Γ_Col · w_uu, √Γ_Col · w_ua)` cancels the `O(1)` non-self-adjoint
horizon Christoffel connection drifts `-b₀ W_uu` and `-(1/2) b₀ W_ua` identically:
`d/dy(Γ_Col w_uu) - b₀ (Γ_Col w_uu) = Γ_Col w_uu'` and
`d/dy(√Γ_Col w_ua) - (1 / 2) b₀ (√Γ_Col w_ua) = √Γ_Col w_ua'`. -/
theorem colling_meridian_weight_cancels_first_order_drift
    {Γ_Col w_uu w_ua : ℝ → ℝ} {b₀ w_uu' w_ua' y : ℝ}
    (hΓ_pos : 0 < Γ_Col y)
    (hΓ : HasDerivAt Γ_Col (b₀ * Γ_Col y) y)
    (hw_uu : HasDerivAt w_uu w_uu' y)
    (hw_ua : HasDerivAt w_ua w_ua' y) :
    let dW_uu : ℝ := b₀ * (Γ_Col y * w_uu y) + Γ_Col y * w_uu'
    let dW_ua : ℝ := (1 / 2 : ℝ) * b₀ * (Real.sqrt (Γ_Col y) * w_ua y) +
      Real.sqrt (Γ_Col y) * w_ua'
    HasDerivAt (fun u => Γ_Col u * w_uu u) dW_uu y ∧
    dW_uu - b₀ * (Γ_Col y * w_uu y) = Γ_Col y * w_uu' ∧
    HasDerivAt (fun u => Real.sqrt (Γ_Col u) * w_ua u) dW_ua y ∧
    dW_ua - (1 / 2 : ℝ) * b₀ * (Real.sqrt (Γ_Col y) * w_ua y) =
      Real.sqrt (Γ_Col y) * w_ua' := by
  intro dW_uu dW_ua
  have hd_uu : HasDerivAt (fun u => Γ_Col u * w_uu u) dW_uu y := by
    convert hΓ.mul hw_uu using 1
    dsimp [dW_uu]; ring
  have hd_sqrt : HasDerivAt (fun u => Real.sqrt (Γ_Col u))
      ((1 / 2 : ℝ) * b₀ * Real.sqrt (Γ_Col y)) y := by
    have hs := hΓ.sqrt hΓ_pos.ne'
    refine hs.congr_deriv ?_
    have hsq_pos : 0 < Real.sqrt (Γ_Col y) := Real.sqrt_pos.mpr hΓ_pos
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hsq_pos.ne')
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsq_pos.ne')]
    have hsq_eq : Real.sqrt (Γ_Col y) * Real.sqrt (Γ_Col y) = Γ_Col y :=
      Real.mul_self_sqrt hΓ_pos.le
    linear_combination -b₀ * hsq_eq
  have hd_ua : HasDerivAt (fun u => Real.sqrt (Γ_Col u) * w_ua u) dW_ua y := by
    convert hd_sqrt.mul hw_ua using 1
    dsimp [dW_ua]; ring
  refine ⟨hd_uu, by dsimp [dW_uu]; ring, hd_ua, by dsimp [dW_ua]; ring⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

