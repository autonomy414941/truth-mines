/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.KroneckerTorus
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.TwistRatioCarlemanAndNodalCore5

/-!
# Diophantine-Free Saturated Carleman Unique Continuation in the Subcritical Twist Regime (`ℬ < 1`)

Proves `subcritical_model_unique_continuation3` (the full subcritical part `(1)` of
`Claim.sharp_twist_ratio_degenerate_horizon_unique_continuation_dichotomy` in `Statement.lean`):
for every doubly-characteristic degenerate Killing-horizon scalar model operator
`M : DegenerateHorizonModelOpData` on `[0, r₀) × 𝕋²` with irrational angular-velocity ratio
`M.Ω₁ ≠ 0 ∧ Irrational (M.Ω₂ / M.Ω₁)` (Diophantine and transcendental Liouville slopes alike) and
subcritical transverse twist ratio `M.twistRatioSq < 1` (`ℬ < 1`), and for arbitrary smooth
`(2π, 2π)`-periodic (possibly non-flat and non-autonomous) lower-order perturbations
`V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W`, every smooth `(2π, 2π)`-periodic `O(r^∞)`-flat solution `u`
of `(P₀ + V₀ r ∂_r + V₁ ∂_{φ₁} + V₂ ∂_{φ₂} + W) u = 0` on `modelPosSlab3 M.r₀` vanishes identically
on `modelPosSlab3 r_final` for some `r_final ∈ (0, M.r₀]`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Interval Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Globally `C²` Exponential-Quartic-Plateau Saturation Weight `(Ψ_Λ, l_Λ)` -/

/-- Quartic transition polynomial `P_κ(s)` on `[0, 1]` matching `(P(0), P'(0), P''(0)) = (1, κ, κ²)`
and `(P'(1), P''(1)) = (0, 0)` with strictly nonnegative slope `P'(s) = (1 - s)² (κ + (2 κ + κ²) s)`. -/
def satTransPoly (κ s : ℝ) : ℝ :=
  1 + κ * s + (κ ^ 2 / 2) * s ^ 2 - (κ + 2 * κ ^ 2 / 3) * s ^ 3 +
    ((2 * κ + κ ^ 2) / 4) * s ^ 4

/-- First derivative `P_κ'(s) = (1 - s)² (κ + (2 κ + κ²) s)` of `satTransPoly κ`. -/
def satTransDeriv1 (κ s : ℝ) : ℝ :=
  (1 - s) ^ 2 * (κ + (2 * κ + κ ^ 2) * s)

/-- Second derivative `P_κ''(s) = (1 - s) (κ² - (6 κ + 3 κ²) s)` of `satTransPoly κ`. -/
def satTransDeriv2 (κ s : ℝ) : ℝ :=
  (1 - s) * (κ ^ 2 - (6 * κ + 3 * κ ^ 2) * s)

/-- Polynomial antiderivative `∫_0^s P_κ(u) du` of `satTransPoly κ`. -/
def satTransIntPoly (κ s : ℝ) : ℝ :=
  s + (κ / 2) * s ^ 2 + (κ ^ 2 / 6) * s ^ 3 -
    ((κ + 2 * κ ^ 2 / 3) / 4) * s ^ 4 + ((2 * κ + κ ^ 2) / 20) * s ^ 5

lemma hasDerivAt_satTransIntPoly (κ s : ℝ) :
    HasDerivAt (satTransIntPoly κ) (satTransPoly κ s) s := by
  unfold satTransIntPoly satTransPoly
  have h1 : HasDerivAt (fun y : ℝ => y) 1 s := hasDerivAt_id s
  have h2 := (hasDerivAt_pow 2 s).const_mul (κ / 2)
  have h3 := (hasDerivAt_pow 3 s).const_mul (κ ^ 2 / 6)
  have h4 := (hasDerivAt_pow 4 s).const_mul ((κ + 2 * κ ^ 2 / 3) / 4)
  have h5 := (hasDerivAt_pow 5 s).const_mul ((2 * κ + κ ^ 2) / 20)
  exact ((((h1.add h2).add h3).sub h4).add h5).congr_deriv (by push_cast; ring)

lemma hasDerivAt_satTransPoly (κ s : ℝ) :
    HasDerivAt (satTransPoly κ) (satTransDeriv1 κ s) s := by
  unfold satTransPoly satTransDeriv1
  have h0 := hasDerivAt_const s (1 : ℝ)
  have h1 : HasDerivAt (fun y : ℝ => κ * y) (κ * 1) s := (hasDerivAt_id s).const_mul κ
  have h2 := (hasDerivAt_pow 2 s).const_mul (κ ^ 2 / 2)
  have h3 := (hasDerivAt_pow 3 s).const_mul (κ + 2 * κ ^ 2 / 3)
  have h4 := (hasDerivAt_pow 4 s).const_mul ((2 * κ + κ ^ 2) / 4)
  exact ((((h0.add h1).add h2).sub h3).add h4).congr_deriv (by push_cast; ring)

lemma hasDerivAt_satTransDeriv1 (κ s : ℝ) :
    HasDerivAt (satTransDeriv1 κ) (satTransDeriv2 κ s) s := by
  have heq : satTransDeriv1 κ = fun u =>
      κ + κ ^ 2 * u - (3 * κ + 2 * κ ^ 2) * u ^ 2 + (2 * κ + κ ^ 2) * u ^ 3 := by
    ext u; unfold satTransDeriv1; ring
  rw [heq]
  unfold satTransDeriv2
  have h0 := hasDerivAt_const s κ
  have h1 : HasDerivAt (fun y : ℝ => κ ^ 2 * y) (κ ^ 2 * 1) s := (hasDerivAt_id s).const_mul (κ ^ 2)
  have h2 := (hasDerivAt_pow 2 s).const_mul (3 * κ + 2 * κ ^ 2)
  have h3 := (hasDerivAt_pow 3 s).const_mul (2 * κ + κ ^ 2)
  exact (((h0.add h1).sub h2).add h3).congr_deriv (by push_cast; ring)

lemma satTransPoly_bounds {κ s : ℝ} (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 ≤ satTransPoly κ s ∧
    satTransPoly κ s ≤ satTransPoly κ 1 ∧
    satTransPoly κ 1 < 2 ∧
    0 ≤ satTransDeriv1 κ s ∧
    satTransDeriv1 κ s ≤ 2 ∧
    |satTransDeriv2 κ s| ≤ 4 := by
  have hd1_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ satTransDeriv1 κ u := by
    intro u ⟨hu0, _⟩
    unfold satTransDeriv1
    exact mul_nonneg (sq_nonneg _) (by nlinarith)
  have hmono : MonotoneOn (satTransPoly κ) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (ContDiff.continuous (by
        unfold satTransPoly; fun_prop : ContDiff ℝ (⊤ : ℕ∞) (satTransPoly κ))).continuousOn
    · intro u _
      exact (hasDerivAt_satTransPoly κ u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_satTransPoly κ u).deriv]
      exact hd1_nn u (Ioo_subset_Icc_self hu)
  have hP0 : satTransPoly κ 0 = 1 := by unfold satTransPoly; ring
  have hP1 : satTransPoly κ 1 = 1 + κ / 2 + κ ^ 2 / 12 := by unfold satTransPoly; ring
  have hge1 : 1 ≤ satTransPoly κ s := by
    rw [← hP0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  have hleP1 : satTransPoly κ s ≤ satTransPoly κ 1 :=
    hmono ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1
  have hP1_lt2 : satTransPoly κ 1 < 2 := by
    rw [hP1]; nlinarith
  have hd1_le : satTransDeriv1 κ s ≤ 2 := by
    unfold satTransDeriv1
    have h1ms : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have hlin : κ + (2 * κ + κ ^ 2) * s ≤ 2 := by nlinarith
    have hlin_nn : 0 ≤ κ + (2 * κ + κ ^ 2) * s := by nlinarith
    calc
      (1 - s) ^ 2 * (κ + (2 * κ + κ ^ 2) * s)
          ≤ 1 * (κ + (2 * κ + κ ^ 2) * s) := mul_le_mul_of_nonneg_right h1ms hlin_nn
      _ ≤ 2 := by linarith
  have hd2_abs : |satTransDeriv2 κ s| ≤ 4 := by
    unfold satTransDeriv2
    have h1ms_nn : 0 ≤ 1 - s := by linarith
    have h1ms_le1 : 1 - s ≤ 1 := by linarith
    have hq_lo : -4 ≤ κ ^ 2 - (6 * κ + 3 * κ ^ 2) * s := by nlinarith
    have hq_hi : κ ^ 2 - (6 * κ + 3 * κ ^ 2) * s ≤ 4 := by nlinarith
    rw [abs_mul, abs_of_nonneg h1ms_nn]
    have hq_abs : |κ ^ 2 - (6 * κ + 3 * κ ^ 2) * s| ≤ 4 := abs_le.mpr ⟨hq_lo, hq_hi⟩
    calc
      (1 - s) * |κ ^ 2 - (6 * κ + 3 * κ ^ 2) * s|
          ≤ 1 * 4 := mul_le_mul h1ms_le1 hq_abs (abs_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  exact ⟨hge1, hleP1, hP1_lt2, hd1_nn s ⟨hs0, hs1⟩, hd1_le, hd2_abs⟩

/-- Gluing lemma: matching left and right `HasDerivWithinAt` at a seam `c` gives `HasDerivAt`. -/
private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {c f' : ℝ}
    (hL : HasDerivWithinAt f f' (Iic c) c)
    (hR : HasDerivWithinAt f f' (Ici c) c) :
    HasDerivAt f f' c := by
  have hu : HasDerivWithinAt f f' (Iic c ∪ Ici c) c := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Saturation transition start point `T_sat(σ, Λ) = σ log Λ`. -/
def satTime (σ Λ : ℝ) : ℝ :=
  σ * Real.log Λ

/-- Globally `C²` Carleman weight slope `l_Λ(t)` matching `Λ^{1 - κ σ} e^{κ t}` on `(-∞, σ log Λ]`
and saturating smoothly to constant `P_κ(1) Λ` on `[σ log Λ + 1, ∞)`. -/
def satSlope (κ σ Λ t : ℝ) : ℝ :=
  let T := satTime σ Λ
  if t ≤ T then
    Λ ^ (1 - κ * σ) * Real.exp (κ * t)
  else if t ≤ T + 1 then
    Λ * satTransPoly κ (t - T)
  else
    Λ * satTransPoly κ 1

/-- First derivative `l_Λ'(t)` of `satSlope κ σ Λ`. -/
def satSlopeDeriv1 (κ σ Λ t : ℝ) : ℝ :=
  let T := satTime σ Λ
  if t ≤ T then
    κ * (Λ ^ (1 - κ * σ) * Real.exp (κ * t))
  else if t ≤ T + 1 then
    Λ * satTransDeriv1 κ (t - T)
  else
    0

/-- Second derivative `l_Λ''(t)` of `satSlope κ σ Λ`. -/
def satSlopeDeriv2 (κ σ Λ t : ℝ) : ℝ :=
  let T := satTime σ Λ
  if t ≤ T then
    κ ^ 2 * (Λ ^ (1 - κ * σ) * Real.exp (κ * t))
  else if t ≤ T + 1 then
    Λ * satTransDeriv2 κ (t - T)
  else
    0

/-- Explicit globally `C³` antiderivative `Ψ_Λ(t)` satisfying `Ψ_Λ'(t) = satSlope κ σ Λ t`. -/
def satWeight (κ σ Λ t : ℝ) : ℝ :=
  let T := satTime σ Λ
  if t ≤ T then
    (1 / κ) * (Λ ^ (1 - κ * σ) * Real.exp (κ * t))
  else if t ≤ T + 1 then
    (1 / κ) * Λ + Λ * satTransIntPoly κ (t - T)
  else
    (1 / κ) * Λ + Λ * satTransIntPoly κ 1 + Λ * satTransPoly κ 1 * (t - (T + 1))

private lemma rpow_mul_exp_at_satTime {κ σ Λ : ℝ} (hΛ : 0 < Λ) :
    Λ ^ (1 - κ * σ) * Real.exp (κ * satTime σ Λ) = Λ := by
  unfold satTime
  have hexp : Real.exp (κ * (σ * Real.log Λ)) = Λ ^ (κ * σ) := by
    rw [Real.rpow_def_of_pos hΛ]
    congr 1; ring
  rw [hexp, ← Real.rpow_add hΛ]
  have hsum : (1 - κ * σ) + κ * σ = 1 := by ring
  rw [hsum, Real.rpow_one]

/-- General two-seam (`T` and `T + 1`) `HasDerivAt` gluing lemma for 3-piece splines. -/
private lemma hasDerivAt_three_piece
    {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → ℝ} {T : ℝ}
    (hd₁ : ∀ u, HasDerivAt f₁ (f₁' u) u)
    (hd₂ : ∀ u, HasDerivAt f₂ (f₂' u) u)
    (hd₃ : ∀ u, HasDerivAt f₃ (f₃' u) u)
    (hval1 : f₁ T = f₂ T)
    (hder1 : f₁' T = f₂' T)
    (hval2 : f₂ (T + 1) = f₃ (T + 1))
    (hder2 : f₂' (T + 1) = f₃' (T + 1)) (t : ℝ) :
    let f := fun s => if s ≤ T then f₁ s else if s ≤ T + 1 then f₂ s else f₃ s
    let f' := fun s => if s ≤ T then f₁' s else if s ≤ T + 1 then f₂' s else f₃' s
    HasDerivAt f (f' t) t := by
  intro f f'
  rcases lt_trichotomy t T with ht_lt | rfl | ht_gt
  · have hev : f =ᶠ[𝓝 t] f₁ := by
      filter_upwards [gt_mem_nhds ht_lt] with s hs
      dsimp [f]; simp only [hs.le, ↓reduceIte]
    have hfv : f' t = f₁' t := by dsimp [f']; simp only [ht_lt.le, ↓reduceIte]
    rw [hfv]
    exact (hd₁ t).congr_of_eventuallyEq hev
  · have hfv : f' t = f₁' t := by dsimp [f']; simp only [le_rfl, ↓reduceIte]
    rw [hfv]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · refine (hd₁ t).hasDerivWithinAt.congr (fun s hs => ?_) ?_
      · have hs' : s ≤ t := hs
        dsimp [f]; simp only [hs', ↓reduceIte]
      · dsimp [f]; simp only [le_rfl, ↓reduceIte]
    · rw [hder1]
      have hmem : Ici t ∩ Iio (t + 1) ∈ 𝓝[≥] t :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one t)))
      refine (hd₂ t).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hmem] with s ⟨hs_ge, hs_lt⟩
        have hs_ge' : t ≤ s := hs_ge
        have hs_lt' : s < t + 1 := hs_lt
        dsimp [f]
        rcases eq_or_lt_of_le hs_ge' with rfl | hs_gt
        · simp only [le_rfl, ↓reduceIte, hval1]
        · simp only [not_le.mpr hs_gt, hs_lt'.le, ↓reduceIte]
      · dsimp [f]; simp only [le_rfl, ↓reduceIte, hval1]
  · rcases lt_trichotomy t (T + 1) with ht1_lt | rfl | ht1_gt
    · have hev : f =ᶠ[𝓝 t] f₂ := by
        filter_upwards [Ioo_mem_nhds ht_gt ht1_lt] with s ⟨hs1, hs2⟩
        dsimp [f]; simp only [not_le.mpr hs1, hs2.le, ↓reduceIte]
      have hfv : f' t = f₂' t := by
        dsimp [f']; simp only [not_le.mpr ht_gt, ht1_lt.le, ↓reduceIte]
      rw [hfv]
      exact (hd₂ t).congr_of_eventuallyEq hev
    · have hnot : ¬ T + 1 ≤ T := by linarith
      have hfv : f' (T + 1) = f₂' (T + 1) := by
        dsimp [f']; simp only [hnot, le_rfl, ↓reduceIte]
      rw [hfv]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hmem : Iic (T + 1) ∩ Ioi T ∈ 𝓝[≤] (T + 1) :=
          inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (lt_mem_nhds (lt_add_one T)))
        refine (hd₂ (T + 1)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hmem] with s ⟨hs_le, hs_gt⟩
          have hs_le' : s ≤ T + 1 := hs_le
          have hs_gt' : T < s := hs_gt
          dsimp [f]; simp only [not_le.mpr hs_gt', hs_le', ↓reduceIte]
        · dsimp [f]; simp only [hnot, le_rfl, ↓reduceIte]
      · rw [hder2]
        refine (hd₃ (T + 1)).hasDerivWithinAt.congr (fun s hs => ?_) ?_
        · have hs' : T + 1 ≤ s := hs
          dsimp [f]
          rcases eq_or_lt_of_le hs' with rfl | hs_gt
          · simp only [hnot, le_rfl, ↓reduceIte, hval2]
          · have hnot1 : ¬ s ≤ T := by linarith
            simp only [hnot1, not_le.mpr hs_gt, ↓reduceIte]
        · dsimp [f]; simp only [hnot, le_rfl, ↓reduceIte, hval2]
    · have hnot0 : ¬ t ≤ T := by linarith
      have hev : f =ᶠ[𝓝 t] f₃ := by
        filter_upwards [lt_mem_nhds ht1_gt] with s hs
        have hn1 : ¬ s ≤ T := by linarith
        dsimp [f]; simp only [hn1, not_le.mpr hs, ↓reduceIte]
      have hfv : f' t = f₃' t := by
        dsimp [f']; simp only [hnot0, not_le.mpr ht1_gt, ↓reduceIte]
      rw [hfv]
      exact (hd₃ t).congr_of_eventuallyEq hev

lemma hasDerivAt_satWeight {κ σ Λ : ℝ} (hκ : κ ≠ 0) (hΛ : 0 < Λ) (t : ℝ) :
    HasDerivAt (satWeight κ σ Λ) (satSlope κ σ Λ t) t := by
  set T := satTime σ Λ
  have hseam0 : Λ ^ (1 - κ * σ) * Real.exp (κ * T) = Λ := rpow_mul_exp_at_satTime hΛ
  refine hasDerivAt_three_piece (T := T)
    (f₁ := fun s => (1 / κ) * (Λ ^ (1 - κ * σ) * Real.exp (κ * s)))
    (f₂ := fun s => (1 / κ) * Λ + Λ * satTransIntPoly κ (s - T))
    (f₃ := fun s => (1 / κ) * Λ + Λ * satTransIntPoly κ 1 + Λ * satTransPoly κ 1 * (s - (T + 1)))
    (f₁' := fun s => Λ ^ (1 - κ * σ) * Real.exp (κ * s))
    (f₂' := fun s => Λ * satTransPoly κ (s - T))
    (f₃' := fun _ => Λ * satTransPoly κ 1)
    (fun u => by
      have h1 : HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul κ).exp
      exact ((h1.const_mul (Λ ^ (1 - κ * σ))).const_mul (1 / κ)).congr_deriv (by field_simp [hκ]))
    (fun u => by
      have hsub : HasDerivAt (fun s => s - T) 1 u := (hasDerivAt_id u).sub_const T
      have hc0 := (hasDerivAt_satTransIntPoly κ (u - T)).comp u hsub
      have hc : HasDerivAt (fun s => satTransIntPoly κ (s - T))
          (satTransPoly κ (u - T) * 1) u := hc0
      exact ((hasDerivAt_const u ((1 / κ) * Λ)).add (hc.const_mul Λ)).congr_deriv (by ring))
    (fun u => by
      have hsub : HasDerivAt (fun s => s - (T + 1)) 1 u := (hasDerivAt_id u).sub_const (T + 1)
      exact ((hasDerivAt_const u ((1 / κ) * Λ + Λ * satTransIntPoly κ 1)).add
        (hsub.const_mul (Λ * satTransPoly κ 1))).congr_deriv (by ring))
    (by rw [hseam0, sub_self]; unfold satTransIntPoly; ring)
    (by rw [hseam0, sub_self]; unfold satTransPoly; ring)
    (by rw [add_sub_cancel_left]; ring)
    (by rw [add_sub_cancel_left]) t

lemma hasDerivAt_satSlope {κ σ Λ : ℝ} (hΛ : 0 < Λ) (t : ℝ) :
    HasDerivAt (satSlope κ σ Λ) (satSlopeDeriv1 κ σ Λ t) t := by
  set T := satTime σ Λ
  have hseam0 : Λ ^ (1 - κ * σ) * Real.exp (κ * T) = Λ := rpow_mul_exp_at_satTime hΛ
  refine hasDerivAt_three_piece (T := T)
    (f₁ := fun s => Λ ^ (1 - κ * σ) * Real.exp (κ * s))
    (f₂ := fun s => Λ * satTransPoly κ (s - T))
    (f₃ := fun _ => Λ * satTransPoly κ 1)
    (f₁' := fun s => κ * (Λ ^ (1 - κ * σ) * Real.exp (κ * s)))
    (f₂' := fun s => Λ * satTransDeriv1 κ (s - T))
    (f₃' := fun _ => 0)
    (fun u => by
      have h1 : HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul κ).exp
      exact (h1.const_mul (Λ ^ (1 - κ * σ))).congr_deriv (by ring))
    (fun u => by
      have hsub : HasDerivAt (fun s => s - T) 1 u := (hasDerivAt_id u).sub_const T
      have hc0 := (hasDerivAt_satTransPoly κ (u - T)).comp u hsub
      have hc : HasDerivAt (fun s => satTransPoly κ (s - T))
          (satTransDeriv1 κ (u - T) * 1) u := hc0
      exact (hc.const_mul Λ).congr_deriv (by ring))
    (fun u => hasDerivAt_const u _)
    (by rw [hseam0, sub_self]; unfold satTransPoly; ring)
    (by rw [hseam0, sub_self]; unfold satTransDeriv1; ring)
    (by rw [add_sub_cancel_left])
    (by rw [add_sub_cancel_left]; unfold satTransDeriv1; ring) t

lemma hasDerivAt_satSlopeDeriv1 {κ σ Λ : ℝ} (hΛ : 0 < Λ) (t : ℝ) :
    HasDerivAt (satSlopeDeriv1 κ σ Λ) (satSlopeDeriv2 κ σ Λ t) t := by
  set T := satTime σ Λ
  have hseam0 : Λ ^ (1 - κ * σ) * Real.exp (κ * T) = Λ := rpow_mul_exp_at_satTime hΛ
  refine hasDerivAt_three_piece (T := T)
    (f₁ := fun s => κ * (Λ ^ (1 - κ * σ) * Real.exp (κ * s)))
    (f₂ := fun s => Λ * satTransDeriv1 κ (s - T))
    (f₃ := fun _ => 0)
    (f₁' := fun s => κ ^ 2 * (Λ ^ (1 - κ * σ) * Real.exp (κ * s)))
    (f₂' := fun s => Λ * satTransDeriv2 κ (s - T))
    (f₃' := fun _ => 0)
    (fun u => by
      have h1 : HasDerivAt (fun s => Real.exp (κ * s)) (κ * Real.exp (κ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul κ).exp
      exact ((h1.const_mul (Λ ^ (1 - κ * σ))).const_mul κ).congr_deriv (by ring))
    (fun u => by
      have hsub : HasDerivAt (fun s => s - T) 1 u := (hasDerivAt_id u).sub_const T
      have hc0 := (hasDerivAt_satTransDeriv1 κ (u - T)).comp u hsub
      have hc : HasDerivAt (fun s => satTransDeriv1 κ (s - T))
          (satTransDeriv2 κ (u - T) * 1) u := hc0
      exact (hc.const_mul Λ).congr_deriv (by ring))
    (fun u => hasDerivAt_const u _)
    (by rw [hseam0, sub_self]; unfold satTransDeriv1; ring)
    (by rw [hseam0, sub_self]; unfold satTransDeriv2; ring)
    (by rw [add_sub_cancel_left]; unfold satTransDeriv1; ring)
    (by rw [add_sub_cancel_left]; unfold satTransDeriv2; ring) t

lemma satSlope_global_bounds {κ σ Λ : ℝ}
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2) (hΛ : 0 < Λ) (t : ℝ) :
    0 < satSlope κ σ Λ t ∧
    satSlope κ σ Λ t < 2 * Λ ∧
    0 ≤ satSlopeDeriv1 κ σ Λ t ∧
    satSlopeDeriv1 κ σ Λ t ≤ 2 * satSlope κ σ Λ t ∧
    |satSlopeDeriv2 κ σ Λ t| ≤ 4 * satSlope κ σ Λ t ∧
    (satTime σ Λ ≤ t → Λ ≤ satSlope κ σ Λ t) := by
  set T := satTime σ Λ
  have hseam0 : Λ ^ (1 - κ * σ) * Real.exp (κ * T) = Λ := rpow_mul_exp_at_satTime hΛ
  by_cases ht1 : t ≤ T
  · have hexp_pos : 0 < Λ ^ (1 - κ * σ) * Real.exp (κ * t) :=
      mul_pos (Real.rpow_pos_of_pos hΛ _) (Real.exp_pos _)
    have hexp_le : Λ ^ (1 - κ * σ) * Real.exp (κ * t) ≤ Λ := by
      calc
        Λ ^ (1 - κ * σ) * Real.exp (κ * t)
            ≤ Λ ^ (1 - κ * σ) * Real.exp (κ * T) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht1 hκ_pos.le))
                (Real.rpow_pos_of_pos hΛ _).le
        _ = Λ := hseam0
    have hl_eq : satSlope κ σ Λ t = Λ ^ (1 - κ * σ) * Real.exp (κ * t) := by
      unfold satSlope; change (if t ≤ T then _ else _) = _; simp only [ht1, ↓reduceIte]
    have hlp_eq : satSlopeDeriv1 κ σ Λ t = κ * satSlope κ σ Λ t := by
      unfold satSlopeDeriv1; change (if t ≤ T then _ else _) = _
      simp only [ht1, ↓reduceIte, hl_eq]
    have hlpp_eq : satSlopeDeriv2 κ σ Λ t = κ ^ 2 * satSlope κ σ Λ t := by
      unfold satSlopeDeriv2; change (if t ≤ T then _ else _) = _
      simp only [ht1, ↓reduceIte, hl_eq]
    rw [hlp_eq, hlpp_eq, hl_eq]
    have hκ2_lt4 : κ ^ 2 ≤ 4 := by nlinarith
    refine ⟨hexp_pos, by linarith, mul_nonneg hκ_pos.le hexp_pos.le, by nlinarith, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (sq_pos_of_pos hκ_pos), abs_of_pos hexp_pos]
      exact mul_le_mul_of_nonneg_right hκ2_lt4 hexp_pos.le
    · intro hge
      have hteq : t = T := le_antisymm ht1 hge
      rw [hteq, hseam0]
  · have ht_gt : T < t := not_le.mp ht1
    by_cases ht2 : t ≤ T + 1
    · obtain ⟨hP_ge1, hPs_leP1, hP1_lt2, hd1_nn, hd1_le2, hd2_le4⟩ :=
        satTransPoly_bounds hκ_pos hκ_half (s := t - T) (by linarith) (by linarith)
      have hl_eq : satSlope κ σ Λ t = Λ * satTransPoly κ (t - T) := by
        unfold satSlope
        change (if t ≤ T then _ else if t ≤ T + 1 then Λ * satTransPoly κ (t - T) else _) = _
        simp only [ht1, ht2, ↓reduceIte]
      have hlp_eq : satSlopeDeriv1 κ σ Λ t = Λ * satTransDeriv1 κ (t - T) := by
        unfold satSlopeDeriv1
        change (if t ≤ T then _ else if t ≤ T + 1 then Λ * satTransDeriv1 κ (t - T) else _) = _
        simp only [ht1, ht2, ↓reduceIte]
      have hlpp_eq : satSlopeDeriv2 κ σ Λ t = Λ * satTransDeriv2 κ (t - T) := by
        unfold satSlopeDeriv2
        change (if t ≤ T then _ else if t ≤ T + 1 then Λ * satTransDeriv2 κ (t - T) else _) = _
        simp only [ht1, ht2, ↓reduceIte]
      rw [hl_eq, hlp_eq, hlpp_eq]
      refine ⟨mul_pos hΛ (by linarith), by nlinarith, mul_nonneg hΛ.le hd1_nn,
        by nlinarith, ?_, fun _ => by nlinarith⟩
      rw [abs_mul, abs_of_pos hΛ]
      nlinarith
    · obtain ⟨hP1_ge1, _, hP1_lt2, _, _, _⟩ :=
        satTransPoly_bounds hκ_pos hκ_half (s := 1) zero_le_one le_rfl
      have hl_eq : satSlope κ σ Λ t = Λ * satTransPoly κ 1 := by
        unfold satSlope
        change (if t ≤ T then _ else if t ≤ T + 1 then _ else Λ * satTransPoly κ 1) = _
        simp only [ht1, ht2, ↓reduceIte]
      have hlp_eq : satSlopeDeriv1 κ σ Λ t = 0 := by
        unfold satSlopeDeriv1
        change (if t ≤ T then _ else if t ≤ T + 1 then _ else 0) = _
        simp only [ht1, ht2, ↓reduceIte]
      have hlpp_eq : satSlopeDeriv2 κ σ Λ t = 0 := by
        unfold satSlopeDeriv2
        change (if t ≤ T then _ else if t ≤ T + 1 then _ else 0) = _
        simp only [ht1, ht2, ↓reduceIte]
      rw [hl_eq, hlp_eq, hlpp_eq]
      refine ⟨mul_pos hΛ (by linarith), by nlinarith, le_rfl, by positivity, ?_,
        fun _ => by nlinarith⟩
      rw [abs_zero]
      positivity

lemma satSlope_monotone {κ σ Λ : ℝ}
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2) (hΛ : 0 < Λ) :
    Monotone (satSlope κ σ Λ) := by
  refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_satSlope hΛ t).differentiableAt) fun t => ?_
  rw [(hasDerivAt_satSlope hΛ t).deriv]
  exact (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ t).2.2.1

lemma satWeight_sub_ge {κ σ Λ t₁ t₂ : ℝ}
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2) (hΛ : 0 < Λ) (hle : t₁ ≤ t₂) :
    (t₂ - t₁) * satSlope κ σ Λ t₁ ≤ satWeight κ σ Λ t₂ - satWeight κ σ Λ t₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (satWeight κ σ Λ) (Icc t₁ t₂) :=
      fun t _ => (hasDerivAt_satWeight hκ_pos.ne' hΛ t).continuousAt.continuousWithinAt
    have hder : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (satWeight κ σ Λ) (satSlope κ σ Λ t) t :=
      fun t _ => hasDerivAt_satWeight hκ_pos.ne' hΛ t
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (satWeight κ σ Λ) (satSlope κ σ Λ)
      hlt hcont hder
    have hmono := satSlope_monotone (σ := σ) hκ_pos hκ_half hΛ hc.1.le
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have heq : satWeight κ σ Λ t₂ - satWeight κ σ Λ t₁ = (t₂ - t₁) * satSlope κ σ Λ c := by
      rw [hslope]; field_simp [hsub_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmono hsub_pos.le

lemma satWeight_sub_le {κ σ Λ t₁ t₂ : ℝ}
    (hκ_pos : 0 < κ) (hκ_half : κ < 1 / 2) (hΛ : 0 < Λ) (hle : t₁ ≤ t₂) :
    satWeight κ σ Λ t₂ - satWeight κ σ Λ t₁ ≤ 2 * Λ * (t₂ - t₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn (satWeight κ σ Λ) (Icc t₁ t₂) :=
      fun t _ => (hasDerivAt_satWeight hκ_pos.ne' hΛ t).continuousAt.continuousWithinAt
    have hder : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (satWeight κ σ Λ) (satSlope κ σ Λ t) t :=
      fun t _ => hasDerivAt_satWeight hκ_pos.ne' hΛ t
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (satWeight κ σ Λ) (satSlope κ σ Λ)
      hlt hcont hder
    have hub := (satSlope_global_bounds (σ := σ) hκ_pos hκ_half hΛ c).2.1.le
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have heq : satWeight κ σ Λ t₂ - satWeight κ σ Λ t₁ = satSlope κ σ Λ c * (t₂ - t₁) := by
      rw [hslope]; field_simp [hsub_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hub hsub_pos.le

/-! ### 2. `2 × 2` Anisotropic `γInv`-Orthogonal Subcritical Collar Calibration -/

/-- Exact `2 × 2` trace-determinant eigenvalue lower bound: for any symmetric `G` with `G₀₀ > 0`,
`G₁₁ > 0`, and `det G = G₀₀ G₁₁ - G₀₁² > 0`,
`(det G / (G₀₀ + G₁₁)) (v₀² + v₁²) ≤ G₀₀ v₀² + 2 G₀₁ v₀ v₁ + G₁₁ v₁²`. -/
lemma symm2x2_quadForm_lower_bound {g₀₀ g₀₁ g₁₁ v₀ v₁ : ℝ}
    (h00 : 0 < g₀₀) (h11 : 0 < g₁₁) :
    ((g₀₀ * g₁₁ - g₀₁ ^ 2) / (g₀₀ + g₁₁)) * (v₀ ^ 2 + v₁ ^ 2) ≤
      g₀₀ * v₀ ^ 2 + 2 * g₀₁ * v₀ * v₁ + g₁₁ * v₁ ^ 2 := by
  have htr : 0 < g₀₀ + g₁₁ := add_pos h00 h11
  rw [div_mul_eq_mul_div, div_le_iff₀ htr]
  have hid :
      (g₀₀ * v₀ ^ 2 + 2 * g₀₁ * v₀ * v₁ + g₁₁ * v₁ ^ 2) * (g₀₀ + g₁₁) -
        (g₀₀ * g₁₁ - g₀₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) =
        (g₀₀ * v₀ + g₀₁ * v₁) ^ 2 + (g₀₁ * v₀ + g₁₁ * v₁) ^ 2 := by
    ring
  have hnn : 0 ≤ (g₀₀ * v₀ + g₀₁ * v₁) ^ 2 + (g₀₁ * v₀ + g₁₁ * v₁) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Exact `2 × 2` anisotropic `G₀`-orthogonal decomposition & Lagrange–Gram identity along
`e = (-Ω₂, Ω₁) ⊥ Ω`. -/
lemma anisotropic2x2_twist_orthogonal_identities
    (g₀₀ g₀₁ g₁₁ Ω₁ Ω₂ b₁ b₂ m₁ m₂ : ℝ) :
    let e₁ := -Ω₂
    let e₂ := Ω₁
    let eGe := g₀₀ * e₁ ^ 2 + 2 * g₀₁ * e₁ * e₂ + g₁₁ * e₂ ^ 2
    let mGm := g₀₀ * m₁ ^ 2 + 2 * g₀₁ * m₁ * m₂ + g₁₁ * m₂ ^ 2
    let eGm := g₀₀ * e₁ * m₁ + g₀₁ * (e₁ * m₂ + e₂ * m₁) + g₁₁ * e₂ * m₂
    eGe * (b₁ * m₁ + b₂ * m₂) =
      (b₁ * e₁ + b₂ * e₂) * eGm +
        (b₁ * (g₁₁ * Ω₁ - g₀₁ * Ω₂) + b₂ * (g₀₀ * Ω₂ - g₀₁ * Ω₁)) * (Ω₁ * m₁ + Ω₂ * m₂) ∧
    eGe * mGm - eGm ^ 2 =
      (g₀₀ * g₁₁ - g₀₁ ^ 2) * (Ω₁ * m₁ + Ω₂ * m₂) ^ 2 := by
  constructor <;> ring

namespace DegenerateHorizonModelOpData

/-- Cylinder angular drift `D_m(t) = ((e^t Ω₁ + b₁(e^{-t})) m₁ + (e^t Ω₂ + b₂(e^{-t})) m₂) / a(e^{-t})`. -/
def cylDrift (M : DegenerateHorizonModelOpData) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  let r := Real.exp (-t)
  ((Real.exp t * M.Ω₁ + M.b₁ r) * (m₁ : ℝ) +
   (Real.exp t * M.Ω₂ + M.b₂ r) * (m₂ : ℝ)) / M.a r

/-- First `t`-derivative `D_m'(t)` of `M.cylDrift m₁ m₂`. -/
def cylDriftDeriv (M : DegenerateHorizonModelOpData) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let ω₀ := M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)
  (Real.exp t / M.a r + deriv M.a r / (M.a r) ^ 2) * ω₀ -
    r * deriv (fun s => M.b₁ s / M.a s) r * (m₁ : ℝ) -
    r * deriv (fun s => M.b₂ s / M.a s) r * (m₂ : ℝ)

/-- Cylinder angular quadratic form `Q_m(t) = (∑_{i,j} γ^{ij}(e^{-t}) m_i m_j) / a(e^{-t})`. -/
def cylQuad (M : DegenerateHorizonModelOpData) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let mv : Fin 2 → ℝ := ![((m₁ : ℝ)), ((m₂ : ℝ))]
  (∑ i : Fin 2, ∑ j : Fin 2, M.γInv r i j * mv i * mv j) / M.a r

/-- First `t`-derivative `Q_m'(t)` of `M.cylQuad m₁ m₂`. -/
def cylQuadDeriv (M : DegenerateHorizonModelOpData) (m₁ m₂ : ℤ) (t : ℝ) : ℝ :=
  let r := Real.exp (-t)
  let mv : Fin 2 → ℝ := ![((m₁ : ℝ)), ((m₂ : ℝ))]
  (-r) * (∑ i : Fin 2, ∑ j : Fin 2,
    deriv (fun s => M.γInv s i j / M.a s) r * mv i * mv j)

lemma γInv_zero_pos_props (M : DegenerateHorizonModelOpData) :
    let g₀₀ := M.γInv 0 0 0
    let g₀₁ := M.γInv 0 0 1
    let g₁₁ := M.γInv 0 1 1
    0 < g₀₀ ∧ 0 < g₁₁ ∧ 0 < g₀₀ * g₁₁ - g₀₁ ^ 2 ∧
    0 < g₀₀ * M.Ω₂ ^ 2 - 2 * g₀₁ * M.Ω₁ * M.Ω₂ + g₁₁ * M.Ω₁ ^ 2 := by
  intro g₀₀ g₀₁ g₁₁
  have hsym := M.γInv_symm 0 ⟨by linarith [M.hr₀], M.hr₀⟩
  have h10 : M.γInv 0 1 0 = g₀₁ := congr_fun (congr_fun hsym 0) 1
  have h00 : 0 < g₀₀ := by
    have h := M.γInv_pos ![1, 0] (Or.inl one_ne_zero)
    simpa [Fin.sum_univ_two, g₀₀] using h
  have h11 : 0 < g₁₁ := by
    have h := M.γInv_pos ![0, 1] (Or.inr one_ne_zero)
    simpa [Fin.sum_univ_two, g₁₁] using h
  have hdet : 0 < g₀₀ * g₁₁ - g₀₁ ^ 2 := by
    have h := M.γInv_pos ![-g₀₁, g₀₀] (Or.inr h00.ne')
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h10] at h
    have hrew : g₀₀ * (-g₀₁) * (-g₀₁) + g₀₁ * (-g₀₁) * g₀₀ +
        (g₀₁ * g₀₀ * (-g₀₁) + g₁₁ * g₀₀ * g₀₀) =
        g₀₀ * (g₀₀ * g₁₁ - g₀₁ ^ 2) := by
      dsimp [g₀₀, g₀₁, g₁₁]; ring
    rw [hrew] at h
    exact pos_of_mul_pos_right h h00.le
  have heGe : 0 < g₀₀ * M.Ω₂ ^ 2 - 2 * g₀₁ * M.Ω₁ * M.Ω₂ + g₁₁ * M.Ω₁ ^ 2 := by
    have hne : (-M.Ω₂ ≠ 0 ∨ M.Ω₁ ≠ 0) := by
      rcases M.nonzero_Ω with h1 | h2
      · exact Or.inr h1
      · exact Or.inl (neg_ne_zero.mpr h2)
    have h := M.γInv_pos ![-M.Ω₂, M.Ω₁] hne
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h10] at h
    convert h using 1
    dsimp [g₀₀, g₀₁, g₁₁]; ring
  exact ⟨h00, h11, hdet, heGe⟩

lemma hasDerivAt_cylDrift_and_cylQuad (M : DegenerateHorizonModelOpData)
    {t : ℝ} (hr_mem : Real.exp (-t) ∈ Ioo (-M.r₀) M.r₀)
    (ha_ne : M.a (Real.exp (-t)) ≠ 0) (m₁ m₂ : ℤ) :
    HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ t) t ∧
    HasDerivAt (M.cylQuad m₁ m₂) (M.cylQuadDeriv m₁ m₂ t) t := by
  set r := Real.exp (-t)
  have hnhds : Ioo (-M.r₀) M.r₀ ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr_mem
  have hd_neg_exp : HasDerivAt (fun s => Real.exp (-s)) (-r) t := by
    simpa [r] using (hasDerivAt_id t).neg.exp
  have hda : DifferentiableAt ℝ M.a r :=
    (M.smooth_a.contDiffAt hnhds).differentiableAt (by simp)
  have hdb1 : DifferentiableAt ℝ M.b₁ r :=
    (M.smooth_b₁.contDiffAt hnhds).differentiableAt (by simp)
  have hdb2 : DifferentiableAt ℝ M.b₂ r :=
    (M.smooth_b₂.contDiffAt hnhds).differentiableAt (by simp)
  have hd_inv_a : HasDerivAt (fun s => 1 / M.a s) (-deriv M.a r / (M.a r) ^ 2) r :=
    ((hasDerivAt_const r (1 : ℝ)).div hda.hasDerivAt ha_ne).congr_deriv (by ring)
  have hdH1 : HasDerivAt (fun s => M.b₁ s / M.a s) (deriv (fun s => M.b₁ s / M.a s) r) r :=
    (hdb1.div hda ha_ne).hasDerivAt
  have hdH2 : HasDerivAt (fun s => M.b₂ s / M.a s) (deriv (fun s => M.b₂ s / M.a s) r) r :=
    (hdb2.div hda ha_ne).hasDerivAt
  constructor
  · have hfun : M.cylDrift m₁ m₂ = fun s =>
        Real.exp s * (1 / M.a (Real.exp (-s))) * (M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ)) +
        (M.b₁ (Real.exp (-s)) / M.a (Real.exp (-s))) * (m₁ : ℝ) +
        (M.b₂ (Real.exp (-s)) / M.a (Real.exp (-s))) * (m₂ : ℝ) := by
      ext s; unfold cylDrift; ring
    rw [hfun]
    have hc_inva0 := hd_inv_a.comp t hd_neg_exp
    have hc_inva : HasDerivAt (fun s => 1 / M.a (Real.exp (-s)))
        ((-deriv M.a r / (M.a r) ^ 2) * (-r)) t := hc_inva0
    have hc_exp_a : HasDerivAt (fun s => Real.exp s * (1 / M.a (Real.exp (-s))))
        (Real.exp t * (1 / M.a r) + Real.exp t * ((-deriv M.a r / (M.a r) ^ 2) * (-r))) t :=
      (Real.hasDerivAt_exp t).mul hc_inva
    have hc1_0 := (hdH1.comp t hd_neg_exp).mul_const (m₁ : ℝ)
    have hc1 : HasDerivAt (fun s => (M.b₁ (Real.exp (-s)) / M.a (Real.exp (-s))) * (m₁ : ℝ))
        ((deriv (fun s => M.b₁ s / M.a s) r * (-r)) * (m₁ : ℝ)) t := hc1_0
    have hc2_0 := (hdH2.comp t hd_neg_exp).mul_const (m₂ : ℝ)
    have hc2 : HasDerivAt (fun s => (M.b₂ (Real.exp (-s)) / M.a (Real.exp (-s))) * (m₂ : ℝ))
        ((deriv (fun s => M.b₂ s / M.a s) r * (-r)) * (m₂ : ℝ)) t := hc2_0
    have hexp_prod : Real.exp t * r = 1 := by
      dsimp [r]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine (((hc_exp_a.mul_const _).add hc1).add hc2).congr_deriv ?_
    unfold cylDriftDeriv
    dsimp only
    linear_combination (deriv M.a r / (M.a r) ^ 2 * (M.Ω₁ * (m₁ : ℝ) + M.Ω₂ * (m₂ : ℝ))) * hexp_prod
  · let mv : Fin 2 → ℝ := ![((m₁ : ℝ)), ((m₂ : ℝ))]
    have hfun : M.cylQuad m₁ m₂ = fun s =>
        ∑ i : Fin 2, ∑ j : Fin 2,
          (M.γInv (Real.exp (-s)) i j / M.a (Real.exp (-s))) * (mv i * mv j) := by
      ext s; unfold cylQuad; simp [div_eq_mul_inv, mv]; ring
    rw [hfun]
    have hd_ij : ∀ i j : Fin 2,
        HasDerivAt (fun s => (M.γInv (Real.exp (-s)) i j / M.a (Real.exp (-s))) * (mv i * mv j))
          ((deriv (fun s => M.γInv s i j / M.a s) r * (-r)) * (mv i * mv j)) t := by
      intro i j
      have hdγ : DifferentiableAt ℝ (fun s => M.γInv s i j) r :=
        ((M.smooth_γInv i j).contDiffAt hnhds).differentiableAt (by simp)
      have hdg : HasDerivAt (fun s => M.γInv s i j / M.a s)
          (deriv (fun s => M.γInv s i j / M.a s) r) r :=
        (hdγ.div hda ha_ne).hasDerivAt
      exact (hdg.comp t hd_neg_exp).mul_const _
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => hd_ij i j
    refine hsum.congr_deriv ?_
    unfold cylQuadDeriv
    simp [Fin.sum_univ_two, mv]
    ring

private lemma continuousAt_deriv_of_contDiffOn_Ioo {a b r : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b)) (hr : r ∈ Ioo a b) :
    ContinuousAt (deriv f) r := by
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (fderiv ℝ f s) 1) (Ioo a b) :=
    (hf.fderiv_of_isOpen isOpen_Ioo (by simp)).clm_apply contDiffOn_const
  exact hc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr)

private lemma exists_collar_continuity_radius (M : DegenerateHorizonModelOpData)
    {ε_G δ_ε : ℝ} (hεG_pos : 0 < ε_G) (hδε_pos : 0 < δ_ε) :
    ∃ (r_nbhd C_b M_da M_dH M_dG : ℝ),
      0 < r_nbhd ∧ 0 < C_b ∧ 0 ≤ M_da ∧ 0 < M_dH ∧ 0 < M_dG ∧
      ∀ s : ℝ, dist s 0 < r_nbhd →
        M.a 0 / 2 ≤ M.a s ∧ M.a s ≤ 2 * M.a 0 ∧
        |M.b₁ s| ≤ C_b ∧ |M.b₂ s| ≤ C_b ∧
        |deriv M.a s| ≤ M_da ∧
        |deriv (fun u => M.b₁ u / M.a u) s| + |deriv (fun u => M.b₂ u / M.a u) s| ≤ M_dH ∧
        (∑ i : Fin 2, ∑ j : Fin 2, |deriv (fun u => M.γInv u i j / M.a u) s|) ≤ M_dG ∧
        (∀ i j : Fin 2, |M.γInv s i j / M.a s - M.γInv 0 i j / M.a 0| ≤ ε_G) ∧
        |M.b₁ s / M.a s - M.b₁ 0 / M.a 0| ≤ δ_ε / 6 ∧
        |M.b₂ s / M.a s - M.b₂ 0 / M.a 0| ≤ δ_ε / 6 := by
  have h0_nhds : Ioo (-M.r₀) M.r₀ ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [M.hr₀], M.hr₀⟩
  have hca_at0 : ContinuousAt M.a 0 := (M.smooth_a.contDiffAt h0_nhds).continuousAt
  have hcb1_at0 : ContinuousAt M.b₁ 0 := (M.smooth_b₁.contDiffAt h0_nhds).continuousAt
  have hcb2_at0 : ContinuousAt M.b₂ 0 := (M.smooth_b₂.contDiffAt h0_nhds).continuousAt
  have hcγ_at0 : ∀ i j : Fin 2, ContinuousAt (fun s => M.γInv s i j / M.a s) 0 := fun i j =>
    ((M.smooth_γInv i j).contDiffAt h0_nhds).continuousAt.div hca_at0 M.a_pos.ne'
  have hcbH1_at0 : ContinuousAt (fun s => M.b₁ s / M.a s) 0 := hcb1_at0.div hca_at0 M.a_pos.ne'
  have hcbH2_at0 : ContinuousAt (fun s => M.b₂ s / M.a s) 0 := hcb2_at0.div hca_at0 M.a_pos.ne'
  obtain ⟨δ_a, hδa_pos, hδa_sub⟩ := Metric.mem_nhds_iff.mp
    ((hca_at0.eventually (lt_mem_nhds (half_lt_self M.a_pos))).and h0_nhds)
  have h0_in_δa : (0 : ℝ) ∈ Ioo (-δ_a) δ_a := ⟨by linarith, hδa_pos⟩
  have hsub_δa : Ioo (-δ_a) δ_a ⊆ Ioo (-M.r₀) M.r₀ := fun s hs =>
    (hδa_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).2
  have ha_ne_δa : ∀ s ∈ Ioo (-δ_a) δ_a, M.a s ≠ 0 := fun s hs =>
    (lt_trans (half_pos M.a_pos)
      (hδa_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).1).ne'
  have hcda_at0 : ContinuousAt (deriv M.a) 0 :=
    continuousAt_deriv_of_contDiffOn_Ioo (M.smooth_a.mono hsub_δa) h0_in_δa
  have hcdH1_at0 : ContinuousAt (deriv (fun s => M.b₁ s / M.a s)) 0 :=
    continuousAt_deriv_of_contDiffOn_Ioo
      ((M.smooth_b₁.mono hsub_δa).div (M.smooth_a.mono hsub_δa) ha_ne_δa) h0_in_δa
  have hcdH2_at0 : ContinuousAt (deriv (fun s => M.b₂ s / M.a s)) 0 :=
    continuousAt_deriv_of_contDiffOn_Ioo
      ((M.smooth_b₂.mono hsub_δa).div (M.smooth_a.mono hsub_δa) ha_ne_δa) h0_in_δa
  have hcdG_at0 : ∀ i j : Fin 2, ContinuousAt (deriv (fun s => M.γInv s i j / M.a s)) 0 :=
    fun i j =>
      continuousAt_deriv_of_contDiffOn_Ioo
        (((M.smooth_γInv i j).mono hsub_δa).div (M.smooth_a.mono hsub_δa) ha_ne_δa) h0_in_δa
  let C_b : ℝ := |M.b₁ 0| + |M.b₂ 0| + 1
  let M_da : ℝ := |deriv M.a 0| + 1
  let M_dH : ℝ := |deriv (fun s => M.b₁ s / M.a s) 0| + |deriv (fun s => M.b₂ s / M.a s) 0| + 1
  let dG0 : Fin 2 → Fin 2 → ℝ := fun i j => |deriv (fun s => M.γInv s i j / M.a s) 0|
  let M_dG : ℝ := dG0 0 0 + dG0 0 1 + dG0 1 0 + dG0 1 1 + 4
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      M.a 0 / 2 ≤ M.a s ∧ M.a s ≤ 2 * M.a 0 ∧
      |M.b₁ s| ≤ C_b ∧ |M.b₂ s| ≤ C_b ∧
      |deriv M.a s| ≤ M_da ∧
      |deriv (fun u => M.b₁ u / M.a u) s| + |deriv (fun u => M.b₂ u / M.a u) s| ≤ M_dH ∧
      (∑ i : Fin 2, ∑ j : Fin 2, |deriv (fun u => M.γInv u i j / M.a u) s|) ≤ M_dG ∧
      (∀ i j : Fin 2, |M.γInv s i j / M.a s - M.γInv 0 i j / M.a 0| ≤ ε_G) ∧
      |M.b₁ s / M.a s - M.b₁ 0 / M.a 0| ≤ δ_ε / 6 ∧
      |M.b₂ s / M.a s - M.b₂ 0 / M.a 0| ≤ δ_ε / 6 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), M.a 0 / 2 < M.a s ∧ M.a s < 2 * M.a 0 :=
      (hca_at0.eventually (lt_mem_nhds (half_lt_self M.a_pos))).and
        (hca_at0.eventually (gt_mem_nhds (by linarith [M.a_pos])))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |M.b₁ s - M.b₁ 0| < 1 / 2 ∧ |M.b₂ s - M.b₂ 0| < 1 / 2 :=
      ((Metric.tendsto_nhds.mp hcb1_at0 (1 / 2) (by norm_num)).and
       (Metric.tendsto_nhds.mp hcb2_at0 (1 / 2) (by norm_num)))
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), |deriv M.a s - deriv M.a 0| < 1 :=
      Metric.tendsto_nhds.mp hcda_at0 1 zero_lt_one
    have h4 : ∀ᶠ s in 𝓝 (0 : ℝ),
        |deriv (fun u => M.b₁ u / M.a u) s - deriv (fun u => M.b₁ u / M.a u) 0| < 1 / 2 ∧
        |deriv (fun u => M.b₂ u / M.a u) s - deriv (fun u => M.b₂ u / M.a u) 0| < 1 / 2 :=
      (Metric.tendsto_nhds.mp hcdH1_at0 (1 / 2) (by norm_num)).and
      (Metric.tendsto_nhds.mp hcdH2_at0 (1 / 2) (by norm_num))
    have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin 2,
        |deriv (fun u => M.γInv u i j / M.a u) s - deriv (fun u => M.γInv u i j / M.a u) 0| < 1 :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        (Metric.tendsto_nhds.mp (hcdG_at0 i j) 1 zero_lt_one).mono fun s hs => by
          rwa [Real.dist_eq] at hs
    have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin 2,
        |M.γInv s i j / M.a s - M.γInv 0 i j / M.a 0| < ε_G :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        (Metric.tendsto_nhds.mp (hcγ_at0 i j) ε_G hεG_pos).mono fun s hs => by
          rwa [Real.dist_eq] at hs
    have h7 : ∀ᶠ s in 𝓝 (0 : ℝ),
        |M.b₁ s / M.a s - M.b₁ 0 / M.a 0| < δ_ε / 6 ∧
        |M.b₂ s / M.a s - M.b₂ 0 / M.a 0| < δ_ε / 6 :=
      (Metric.tendsto_nhds.mp hcbH1_at0 (δ_ε / 6) (by positivity)).and
      (Metric.tendsto_nhds.mp hcbH2_at0 (δ_ε / 6) (by positivity))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with s hs1 hs2 hs3 hs4 hs5 hs6 hs7
    refine ⟨hs1.1.le, hs1.2.le, ?_, ?_, ?_, ?_, ?_, fun i j => (hs6 i j).le, hs7.1.le, hs7.2.le⟩
    · dsimp [C_b]; linarith [abs_sub_abs_le_abs_sub (M.b₁ s) (M.b₁ 0), abs_nonneg (M.b₂ 0)]
    · dsimp [C_b]; linarith [abs_sub_abs_le_abs_sub (M.b₂ s) (M.b₂ 0), abs_nonneg (M.b₁ 0)]
    · dsimp [M_da]; linarith [abs_sub_abs_le_abs_sub (deriv M.a s) (deriv M.a 0)]
    · dsimp [M_dH]
      linarith [abs_sub_abs_le_abs_sub (deriv (fun u => M.b₁ u / M.a u) s)
                  (deriv (fun u => M.b₁ u / M.a u) 0),
                abs_sub_abs_le_abs_sub (deriv (fun u => M.b₂ u / M.a u) s)
                  (deriv (fun u => M.b₂ u / M.a u) 0)]
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have b00 : |deriv (fun u => M.γInv u 0 0 / M.a u) s| ≤ dG0 0 0 + 1 := by
        linarith [abs_sub_abs_le_abs_sub (deriv (fun u => M.γInv u 0 0 / M.a u) s)
          (deriv (fun u => M.γInv u 0 0 / M.a u) 0), hs5 0 0]
      have b01 : |deriv (fun u => M.γInv u 0 1 / M.a u) s| ≤ dG0 0 1 + 1 := by
        linarith [abs_sub_abs_le_abs_sub (deriv (fun u => M.γInv u 0 1 / M.a u) s)
          (deriv (fun u => M.γInv u 0 1 / M.a u) 0), hs5 0 1]
      have b10 : |deriv (fun u => M.γInv u 1 0 / M.a u) s| ≤ dG0 1 0 + 1 := by
        linarith [abs_sub_abs_le_abs_sub (deriv (fun u => M.γInv u 1 0 / M.a u) s)
          (deriv (fun u => M.γInv u 1 0 / M.a u) 0), hs5 1 0]
      have b11 : |deriv (fun u => M.γInv u 1 1 / M.a u) s| ≤ dG0 1 1 + 1 := by
        linarith [abs_sub_abs_le_abs_sub (deriv (fun u => M.γInv u 1 1 / M.a u) s)
          (deriv (fun u => M.γInv u 1 1 / M.a u) 0), hs5 1 1]
      change _ ≤ dG0 0 0 + dG0 0 1 + dG0 1 0 + dG0 1 1 + 4
      linarith
  obtain ⟨r_nbhd, hr_nbhd_pos, hr_nbhd⟩ := Metric.eventually_nhds_iff.mp hev
  have hdG_pos : 0 < M_dG := by
    have p00 : 0 ≤ dG0 0 0 := abs_nonneg _
    have p01 : 0 ≤ dG0 0 1 := abs_nonneg _
    have p10 : 0 ≤ dG0 1 0 := abs_nonneg _
    have p11 : 0 ≤ dG0 1 1 := abs_nonneg _
    change 0 < dG0 0 0 + dG0 0 1 + dG0 1 0 + dG0 1 1 + 4
    linarith
  exact ⟨r_nbhd, C_b, M_da, M_dH, M_dG, hr_nbhd_pos,
    by dsimp [C_b]; positivity, by dsimp [M_da]; positivity,
    by dsimp [M_dH]; positivity, hdG_pos, hr_nbhd⟩

private lemma horizon_cylQuad_bounds (M : DegenerateHorizonModelOpData)
    {c_q0 C_Q0 η_Q t : ℝ}
    (hg00 : 0 < M.γInv 0 0 0) (hg11 : 0 < M.γInv 0 1 1)
    (hg10_0 : M.γInv 0 1 0 = M.γInv 0 0 1)
    (hcq0_def : c_q0 = (M.γInv 0 0 0 * M.γInv 0 1 1 - (M.γInv 0 0 1) ^ 2) /
      (M.a 0 * (M.γInv 0 0 0 + M.γInv 0 1 1)))
    (hCQ0_def : C_Q0 = (M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) / M.a 0 + 1)
    (hcq0_pos : 0 < c_q0) (hηQ_pos : 0 < η_Q) (hηQ_half : η_Q ≤ 1 / 2)
    (ha_pos : 0 < M.a (Real.exp (-t)))
    (hG_diff : ∀ i j : Fin 2,
      |M.γInv (Real.exp (-t)) i j / M.a (Real.exp (-t)) - M.γInv 0 i j / M.a 0| ≤ η_Q * c_q0 / 4)
    (m₁ m₂ : ℤ) :
    let x₁ : ℝ := (m₁ : ℝ)
    let x₂ : ℝ := (m₂ : ℝ)
    let m_norm_sq : ℝ := x₁ ^ 2 + x₂ ^ 2
    let Q₀ : ℝ :=
      (M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2) / M.a 0
    0 ≤ Q₀ ∧
    (1 - η_Q) * Q₀ ≤ M.cylQuad m₁ m₂ t ∧
    (c_q0 / 2) * m_norm_sq ≤ M.cylQuad m₁ m₂ t ∧
    M.cylQuad m₁ m₂ t ≤ (2 * C_Q0) * m_norm_sq ∧
    0 ≤ M.cylQuad m₁ m₂ t := by
  intro x₁ x₂ m_norm_sq Q₀
  set r := Real.exp (-t)
  let ε_G : ℝ := η_Q * c_q0 / 4
  have hεG_pos : 0 < ε_G := div_pos (mul_pos hηQ_pos hcq0_pos) (by norm_num)
  have hm_nn : 0 ≤ m_norm_sq := add_nonneg (sq_nonneg x₁) (sq_nonneg x₂)
  have hQ0_lb : c_q0 * m_norm_sq ≤ Q₀ := by
    have hlb := symm2x2_quadForm_lower_bound (g₀₁ := M.γInv 0 0 1) (v₀ := x₁) (v₁ := x₂) hg00 hg11
    have hdiv := div_le_div_of_nonneg_right hlb M.a_pos.le
    have hlhs :
        ((M.γInv 0 0 0 * M.γInv 0 1 1 - (M.γInv 0 0 1) ^ 2) /
          (M.γInv 0 0 0 + M.γInv 0 1 1)) * (x₁ ^ 2 + x₂ ^ 2) / M.a 0 =
        c_q0 * m_norm_sq := by
      rw [hcq0_def]
      dsimp [m_norm_sq]
      field_simp [M.a_pos.ne', (add_pos hg00 hg11).ne']
    rwa [hlhs] at hdiv
  have hQ0_ub : Q₀ ≤ C_Q0 * m_norm_sq := by
    rw [hCQ0_def]
    dsimp [Q₀, m_norm_sq]
    have h2x : |2 * M.γInv 0 0 1 * x₁ * x₂| ≤ |M.γInv 0 0 1| * (x₁ ^ 2 + x₂ ^ 2) := by
      have hxy : 2 * |x₁| * |x₂| ≤ x₁ ^ 2 + x₂ ^ 2 := by
        have hsq : 0 ≤ (|x₁| - |x₂|) ^ 2 := sq_nonneg _
        nlinarith only [hsq, sq_abs x₁, sq_abs x₂]
      calc
        |2 * M.γInv 0 0 1 * x₁ * x₂|
            = |M.γInv 0 0 1| * (2 * |x₁| * |x₂|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
        _ ≤ |M.γInv 0 0 1| * (x₁ ^ 2 + x₂ ^ 2) :=
              mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    have hnum_le :
        M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2 ≤
          (M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) * (x₁ ^ 2 + x₂ ^ 2) := by
      have hp1 : 0 ≤ M.γInv 0 0 0 * x₂ ^ 2 := mul_nonneg hg00.le (sq_nonneg x₂)
      have hp2 : 0 ≤ M.γInv 0 1 1 * x₁ ^ 2 := mul_nonneg hg11.le (sq_nonneg x₁)
      linarith only [le_abs_self (2 * M.γInv 0 0 1 * x₁ * x₂), h2x, hp1, hp2]
    have h1 := div_le_div_of_nonneg_right hnum_le M.a_pos.le
    calc
      (M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2) / M.a 0
          ≤ (M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) * (x₁ ^ 2 + x₂ ^ 2) / M.a 0 := h1
      _ = ((M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) / M.a 0) * (x₁ ^ 2 + x₂ ^ 2) := by
          ring
      _ ≤ ((M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) / M.a 0 + 1) * (x₁ ^ 2 + x₂ ^ 2) := by
          have hx_nn : 0 ≤ x₁ ^ 2 + x₂ ^ 2 := hm_nn
          linarith only [hx_nn]
  have hQr_diff : |M.cylQuad m₁ m₂ t - Q₀| ≤ η_Q * Q₀ := by
    have hQ_exp : M.cylQuad m₁ m₂ t - Q₀ =
        (M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2 +
        (M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂) +
        (M.γInv r 1 0 / M.a r - M.γInv 0 1 0 / M.a 0) * (x₂ * x₁) +
        (M.γInv r 1 1 / M.a r - M.γInv 0 1 1 / M.a 0) * x₂ ^ 2 := by
      change (∑ i : Fin 2, ∑ j : Fin 2, M.γInv r i j * (![x₁, x₂] i) * (![x₁, x₂] j)) / M.a r -
        (M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2) / M.a 0 = _
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hg10_0]
      field_simp [ha_pos.ne', M.a_pos.ne']
      ring
    rw [hQ_exp]
    have hprod_le : |x₁ * x₂| ≤ m_norm_sq := by
      have hsq : 0 ≤ (|x₁| - |x₂|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      dsimp [m_norm_sq]
      nlinarith only [hsq, sq_abs x₁, sq_abs x₂, abs_nonneg x₁, abs_nonneg x₂]
    have htri :
        |(M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2 +
         (M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂) +
         (M.γInv r 1 0 / M.a r - M.γInv 0 1 0 / M.a 0) * (x₂ * x₁) +
         (M.γInv r 1 1 / M.a r - M.γInv 0 1 1 / M.a 0) * x₂ ^ 2| ≤
        4 * ε_G * m_norm_sq := by
      have t1 : |(M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2| ≤ ε_G * m_norm_sq := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x₁)]
        exact mul_le_mul (hG_diff 0 0) (by dsimp [m_norm_sq]; linarith only [sq_nonneg x₂]) (sq_nonneg x₁) hεG_pos.le
      have t2 : |(M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂)| ≤ ε_G * m_norm_sq := by
        rw [abs_mul]
        exact mul_le_mul (hG_diff 0 1) hprod_le (abs_nonneg _) hεG_pos.le
      have t3 : |(M.γInv r 1 0 / M.a r - M.γInv 0 1 0 / M.a 0) * (x₂ * x₁)| ≤ ε_G * m_norm_sq := by
        rw [abs_mul, mul_comm x₂ x₁]
        exact mul_le_mul (hG_diff 1 0) hprod_le (abs_nonneg _) hεG_pos.le
      have t4 : |(M.γInv r 1 1 / M.a r - M.γInv 0 1 1 / M.a 0) * x₂ ^ 2| ≤ ε_G * m_norm_sq := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg x₂)]
        exact mul_le_mul (hG_diff 1 1) (by dsimp [m_norm_sq]; linarith only [sq_nonneg x₁]) (sq_nonneg x₂) hεG_pos.le
      linarith only [t1, t2, t3, t4,
                abs_add_le
                  ((M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2 +
                   (M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂) +
                   (M.γInv r 1 0 / M.a r - M.γInv 0 1 0 / M.a 0) * (x₂ * x₁))
                  ((M.γInv r 1 1 / M.a r - M.γInv 0 1 1 / M.a 0) * x₂ ^ 2),
                abs_add_le
                  ((M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2 +
                   (M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂))
                  ((M.γInv r 1 0 / M.a r - M.γInv 0 1 0 / M.a 0) * (x₂ * x₁)),
                abs_add_le
                  ((M.γInv r 0 0 / M.a r - M.γInv 0 0 0 / M.a 0) * x₁ ^ 2)
                  ((M.γInv r 0 1 / M.a r - M.γInv 0 0 1 / M.a 0) * (x₁ * x₂))]
    calc
      _ ≤ 4 * ε_G * m_norm_sq := htri
      _ = η_Q * (c_q0 * m_norm_sq) := by dsimp [ε_G]; ring
      _ ≤ η_Q * Q₀ := mul_le_mul_of_nonneg_left hQ0_lb hηQ_pos.le
  have hQm_lo_Q0 : (1 - η_Q) * Q₀ ≤ M.cylQuad m₁ m₂ t := by
    linarith only [(abs_le.mp hQr_diff).1]
  have hQm_hi_Q0 : M.cylQuad m₁ m₂ t ≤ (1 + η_Q) * Q₀ := by
    linarith only [(abs_le.mp hQr_diff).2]
  have hQ0_nn : 0 ≤ Q₀ := le_trans (mul_nonneg hcq0_pos.le hm_nn) hQ0_lb
  have hQm_lb : (c_q0 / 2) * m_norm_sq ≤ M.cylQuad m₁ m₂ t := by
    have h1 : (1 / 2 : ℝ) * Q₀ ≤ (1 - η_Q) * Q₀ :=
      mul_le_mul_of_nonneg_right (by linarith only [hηQ_half]) hQ0_nn
    calc
      (c_q0 / 2) * m_norm_sq = (1 / 2 : ℝ) * (c_q0 * m_norm_sq) := by ring
      _ ≤ (1 / 2 : ℝ) * Q₀ := mul_le_mul_of_nonneg_left hQ0_lb (by norm_num)
      _ ≤ (1 - η_Q) * Q₀ := h1
      _ ≤ M.cylQuad m₁ m₂ t := hQm_lo_Q0
  have hQm_ub : M.cylQuad m₁ m₂ t ≤ (2 * C_Q0) * m_norm_sq := by
    calc
      M.cylQuad m₁ m₂ t ≤ (1 + η_Q) * Q₀ := hQm_hi_Q0
      _ ≤ 2 * Q₀ := mul_le_mul_of_nonneg_right (by linarith only [hηQ_half]) hQ0_nn
      _ ≤ 2 * (C_Q0 * m_norm_sq) := mul_le_mul_of_nonneg_left hQ0_ub zero_le_two
      _ = (2 * C_Q0) * m_norm_sq := by ring
  have hQm_nn : 0 ≤ M.cylQuad m₁ m₂ t := le_trans (mul_nonneg (half_pos hcq0_pos).le hm_nn) hQm_lb
  exact ⟨hQ0_nn, hQm_lo_Q0, hQm_lb, hQm_ub, hQm_nn⟩

private lemma horizon_cylDrift_tilde_decomp (M : DegenerateHorizonModelOpData)
    {c_q0 η_Q b_low_sq b_mid_sq b_star θ_Y δ_ε eGe_val κ_par
     C_b M_da M_dH M_par t : ℝ}
    (hdet0 : 0 < M.γInv 0 0 0 * M.γInv 0 1 1 - (M.γInv 0 0 1) ^ 2)
    (heGe_eq : eGe_val =
      M.γInv 0 0 0 * M.Ω₂ ^ 2 - 2 * M.γInv 0 0 1 * M.Ω₁ * M.Ω₂ + M.γInv 0 1 1 * M.Ω₁ ^ 2)
    (heGe_def : eGe_val = M.γInv 0 0 0 * (-M.Ω₂) ^ 2 +
      2 * M.γInv 0 0 1 * (-M.Ω₂) * M.Ω₁ + M.γInv 0 1 1 * M.Ω₁ ^ 2)
    (heGe_pos : 0 < eGe_val)
    (hκ_par_def : κ_par =
      (M.b₁ 0 * (M.γInv 0 1 1 * M.Ω₁ - M.γInv 0 0 1 * M.Ω₂) +
       M.b₂ 0 * (M.γInv 0 0 0 * M.Ω₂ - M.γInv 0 0 1 * M.Ω₁)) / (M.a 0 * eGe_val))
    (hb_low_pos : 0 < b_low_sq)
    (htw_le_low : M.twistRatioSq ≤ (1 - η_Q) * b_low_sq)
    (hθY_pos : 0 < θ_Y)
    (hθY_prod : (1 + θ_Y) * b_low_sq = b_mid_sq)
    (hb_mid_lt_star : b_mid_sq < b_star ^ 2)
    (hδε_pos : 0 < δ_ε)
    (hδε_sq : (1 + 1 / θ_Y) * δ_ε ^ 2 ≤ (b_star ^ 2 - b_mid_sq) * (c_q0 / 2))
    (hCb_pos : 0 < C_b) (hMda_pos : 0 ≤ M_da) (hMpar_pos : 0 < M_par)
    (hMpar_ge : |κ_par| + M_da / (M.a 0 / 2) ^ 2 ≤ M_par)
    (hMdH_pos : 0 < 3 * (M_dH + 2 * M_par * C_b + 1))
    (ha_lo : M.a 0 / 2 ≤ M.a (Real.exp (-t)))
    (hb1_bd : |M.b₁ (Real.exp (-t))| ≤ C_b)
    (hb2_bd : |M.b₂ (Real.exp (-t))| ≤ C_b)
    (hda_bd : |deriv M.a (Real.exp (-t))| ≤ M_da)
    (hdH_bd : |deriv (fun u => M.b₁ u / M.a u) (Real.exp (-t))| +
              |deriv (fun u => M.b₂ u / M.a u) (Real.exp (-t))| ≤ M_dH)
    (hH1_diff : |M.b₁ (Real.exp (-t)) / M.a (Real.exp (-t)) - M.b₁ 0 / M.a 0| ≤ δ_ε / 6)
    (hH2_diff : |M.b₂ (Real.exp (-t)) / M.a (Real.exp (-t)) - M.b₂ 0 / M.a 0| ≤ δ_ε / 6)
    (hr_small1 : Real.exp (-t) ≤ δ_ε / (3 * (M_dH + 2 * M_par * C_b + 1)))
    (m₁ m₂ : ℤ)
    (hQ0_nn : 0 ≤ (M.γInv 0 0 0 * (m₁ : ℝ) ^ 2 + 2 * M.γInv 0 0 1 * (m₁ : ℝ) * (m₂ : ℝ) +
      M.γInv 0 1 1 * (m₂ : ℝ) ^ 2) / M.a 0)
    (hQm_lo_Q0 : (1 - η_Q) *
      ((M.γInv 0 0 0 * (m₁ : ℝ) ^ 2 + 2 * M.γInv 0 0 1 * (m₁ : ℝ) * (m₂ : ℝ) +
        M.γInv 0 1 1 * (m₂ : ℝ) ^ 2) / M.a 0) ≤ M.cylQuad m₁ m₂ t)
    (hQm_lb : (c_q0 / 2) * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ t) :
    ∃ B_tilde c_eta : ℝ,
      M.cylDrift m₁ m₂ t - M.cylDriftDeriv m₁ m₂ t =
        B_tilde + c_eta * M.cylDrift m₁ m₂ t ∧
      B_tilde ^ 2 ≤ b_star ^ 2 * M.cylQuad m₁ m₂ t ∧
      |c_eta| ≤ M_par * Real.exp (-t) * M.a (Real.exp (-t)) := by
  set r := Real.exp (-t)
  have hr_pos : 0 < r := Real.exp_pos (-t)
  have ha_pos : 0 < M.a r := lt_of_lt_of_le (half_pos M.a_pos) ha_lo
  set x₁ : ℝ := (m₁ : ℝ)
  set x₂ : ℝ := (m₂ : ℝ)
  set m_norm_sq : ℝ := x₁ ^ 2 + x₂ ^ 2
  have hm_nn : 0 ≤ m_norm_sq := add_nonneg (sq_nonneg x₁) (sq_nonneg x₂)
  let Q₀ : ℝ :=
    (M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2) / M.a 0
  set D_val := M.cylDrift m₁ m₂ t
  set Dp_val := M.cylDriftDeriv m₁ m₂ t
  set Q_val := M.cylQuad m₁ m₂ t
  set ω₀ : ℝ := M.Ω₁ * x₁ + M.Ω₂ * x₂
  have hω0_eq : ω₀ = r * (M.a r * D_val - M.b₁ r * x₁ - M.b₂ r * x₂) := by
    have hexp_prod : r * Real.exp t = 1 := by
      dsimp [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hD_def : M.a r * D_val =
        (Real.exp t * M.Ω₁ + M.b₁ r) * x₁ + (Real.exp t * M.Ω₂ + M.b₂ r) * x₂ :=
      mul_div_cancel₀ _ ha_pos.ne'
    rw [hD_def]
    dsimp [ω₀]
    linear_combination (M.Ω₁ * x₁ + M.Ω₂ * x₂) * hexp_prod.symm
  let eGm : ℝ := M.γInv 0 0 0 * (-M.Ω₂) * x₁ +
    M.γInv 0 0 1 * ((-M.Ω₂) * x₂ + M.Ω₁ * x₁) + M.γInv 0 1 1 * M.Ω₁ * x₂
  let B_perp : ℝ := ((-M.b₁ 0 * M.Ω₂ + M.b₂ 0 * M.Ω₁) * eGm) / (M.a 0 * eGe_val)
  obtain ⟨horth_b, horth_gram⟩ := anisotropic2x2_twist_orthogonal_identities
    (M.γInv 0 0 0) (M.γInv 0 0 1) (M.γInv 0 1 1) M.Ω₁ M.Ω₂ (M.b₁ 0) (M.b₂ 0) x₁ x₂
  have hb0_decomp : (M.b₁ 0 * x₁ + M.b₂ 0 * x₂) / M.a 0 = B_perp + κ_par * ω₀ := by
    rw [hκ_par_def]
    dsimp [B_perp, ω₀]
    apply mul_left_cancel₀ (mul_ne_zero M.a_pos.ne' heGe_pos.ne')
    have h1 : M.a 0 * eGe_val * ((M.b₁ 0 * x₁ + M.b₂ 0 * x₂) / M.a 0) =
        eGe_val * (M.b₁ 0 * x₁ + M.b₂ 0 * x₂) := by
      field_simp [M.a_pos.ne']
    have h2 : M.a 0 * eGe_val *
        (((-M.b₁ 0 * M.Ω₂ + M.b₂ 0 * M.Ω₁) * eGm) / (M.a 0 * eGe_val) +
         ((M.b₁ 0 * (M.γInv 0 1 1 * M.Ω₁ - M.γInv 0 0 1 * M.Ω₂) +
           M.b₂ 0 * (M.γInv 0 0 0 * M.Ω₂ - M.γInv 0 0 1 * M.Ω₁)) / (M.a 0 * eGe_val)) *
           (M.Ω₁ * x₁ + M.Ω₂ * x₂)) =
        (M.b₁ 0 * (-M.Ω₂) + M.b₂ 0 * M.Ω₁) * eGm +
          (M.b₁ 0 * (M.γInv 0 1 1 * M.Ω₁ - M.γInv 0 0 1 * M.Ω₂) +
           M.b₂ 0 * (M.γInv 0 0 0 * M.Ω₂ - M.γInv 0 0 1 * M.Ω₁)) *
            (M.Ω₁ * x₁ + M.Ω₂ * x₂) := by
      field_simp [M.a_pos.ne', heGe_pos.ne']
    rw [h1, h2, heGe_def]
    exact horth_b
  have hBperp_sq : B_perp ^ 2 ≤ b_low_sq * Q_val := by
    have heGm_sq : eGm ^ 2 ≤ eGe_val * (M.a 0 * Q₀) := by
      have hmGm_eq : M.a 0 * Q₀ =
          M.γInv 0 0 0 * x₁ ^ 2 + 2 * M.γInv 0 0 1 * x₁ * x₂ + M.γInv 0 1 1 * x₂ ^ 2 := by
        dsimp [Q₀]; field_simp [M.a_pos.ne']
      rw [hmGm_eq, heGe_def]
      have hnn : 0 ≤ (M.γInv 0 0 0 * M.γInv 0 1 1 - (M.γInv 0 0 1) ^ 2) *
          (M.Ω₁ * x₁ + M.Ω₂ * x₂) ^ 2 :=
        mul_nonneg hdet0.le (sq_nonneg _)
      linarith only [horth_gram, hnn]
    have hBp_Q0 : B_perp ^ 2 ≤ M.twistRatioSq * Q₀ := by
      dsimp [B_perp]
      unfold twistRatioSq
      rw [← heGe_eq]
      have hden_pos : 0 < (M.a 0 * eGe_val) ^ 2 := sq_pos_of_pos (mul_pos M.a_pos heGe_pos)
      rw [div_pow, div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left heGm_sq (sq_nonneg (-M.b₁ 0 * M.Ω₂ + M.b₂ 0 * M.Ω₁))
      have hrhs : (-M.b₁ 0 * M.Ω₂ + M.b₂ 0 * M.Ω₁) ^ 2 / (M.a 0 * eGe_val) * Q₀ *
          (M.a 0 * eGe_val) ^ 2 =
          (-M.b₁ 0 * M.Ω₂ + M.b₂ 0 * M.Ω₁) ^ 2 * (eGe_val * (M.a 0 * Q₀)) := by
        field_simp [M.a_pos.ne', heGe_pos.ne']
      linarith only [hmul, hrhs]
    calc
      B_perp ^ 2 ≤ M.twistRatioSq * Q₀ := hBp_Q0
      _ ≤ ((1 - η_Q) * b_low_sq) * Q₀ := mul_le_mul_of_nonneg_right htw_le_low hQ0_nn
      _ = b_low_sq * ((1 - η_Q) * Q₀) := by ring
      _ ≤ b_low_sq * Q_val := mul_le_mul_of_nonneg_left hQm_lo_Q0 hb_low_pos.le
  set ε_m : ℝ :=
    (M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
    (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂ +
    r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
    r * deriv (fun s => M.b₂ s / M.a s) r * x₂ -
    (κ_par - deriv M.a r / (M.a r) ^ 2) * r * (M.b₁ r * x₁ + M.b₂ r * x₂)
  set B_tilde : ℝ := B_perp + ε_m
  set c_eta : ℝ := (κ_par - deriv M.a r / (M.a r) ^ 2) * r * M.a r
  have hBm_eq : D_val - Dp_val = B_tilde + c_eta * D_val := by
    have hD_minus_Dp :
        D_val - Dp_val =
          (M.b₁ 0 * x₁ + M.b₂ 0 * x₂) / M.a 0 +
          ((M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
           (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂ +
           r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
           r * deriv (fun s => M.b₂ s / M.a s) r * x₂) -
          (deriv M.a r / (M.a r) ^ 2) * ω₀ := by
      have ha_exp_ne : M.a (Real.exp (-t)) ≠ 0 := ha_pos.ne'
      dsimp [D_val, Dp_val, ω₀, r, x₁, x₂]
      unfold cylDrift cylDriftDeriv
      dsimp only
      field_simp [ha_exp_ne, M.a_pos.ne']
      ring
    rw [hD_minus_Dp, hb0_decomp]
    dsimp [B_tilde, ε_m, c_eta]
    linear_combination (κ_par - deriv M.a r / (M.a r) ^ 2) * hω0_eq
  have hpar_le : |κ_par - deriv M.a r / (M.a r) ^ 2| ≤ M_par := by
    have hdiv_le : |deriv M.a r / (M.a r) ^ 2| ≤ M_da / (M.a 0 / 2) ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos ha_pos)]
      have hsq_lo : (M.a 0 / 2) ^ 2 ≤ (M.a r) ^ 2 :=
        pow_le_pow_left₀ (half_pos M.a_pos).le ha_lo 2
      exact div_le_div₀ hMda_pos hda_bd
        (sq_pos_of_pos (half_pos M.a_pos)) hsq_lo
    have htri : |κ_par - deriv M.a r / (M.a r) ^ 2| ≤ |κ_par| + |deriv M.a r / (M.a r) ^ 2| := by
      simpa [sub_eq_add_neg] using abs_add_le κ_par (-(deriv M.a r / (M.a r) ^ 2))
    linarith only [htri, hdiv_le, hMpar_ge]
  have hεm_sq : ε_m ^ 2 ≤ δ_ε ^ 2 * m_norm_sq := by
    have hx1_le : |x₁| ≤ Real.sqrt m_norm_sq := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [m_norm_sq]; linarith only [sq_nonneg x₂])
    have hx2_le : |x₂| ≤ Real.sqrt m_norm_sq := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by dsimp [m_norm_sq]; linarith only [sq_nonneg x₁])
    have hsqrt_nn : 0 ≤ Real.sqrt m_norm_sq := Real.sqrt_nonneg _
    have h1 : |(M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁| ≤ (δ_ε / 6) * Real.sqrt m_norm_sq := by
      rw [abs_mul]; exact mul_le_mul hH1_diff hx1_le (abs_nonneg _) (div_nonneg hδε_pos.le (by norm_num))
    have h2 : |(M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂| ≤ (δ_ε / 6) * Real.sqrt m_norm_sq := by
      rw [abs_mul]; exact mul_le_mul hH2_diff hx2_le (abs_nonneg _) (div_nonneg hδε_pos.le (by norm_num))
    have h3 : |r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
               r * deriv (fun s => M.b₂ s / M.a s) r * x₂| ≤
        r * M_dH * Real.sqrt m_norm_sq := by
      have ha1 : |r * deriv (fun s => M.b₁ s / M.a s) r * x₁| ≤
          r * |deriv (fun s => M.b₁ s / M.a s) r| * Real.sqrt m_norm_sq := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_left hx1_le (mul_nonneg hr_pos.le (abs_nonneg _))
      have ha2 : |r * deriv (fun s => M.b₂ s / M.a s) r * x₂| ≤
          r * |deriv (fun s => M.b₂ s / M.a s) r| * Real.sqrt m_norm_sq := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_left hx2_le (mul_nonneg hr_pos.le (abs_nonneg _))
      have hsum_le := (abs_add_le _ _).trans (add_le_add ha1 ha2)
      refine hsum_le.trans ?_
      have hrew : r * |deriv (fun s => M.b₁ s / M.a s) r| * Real.sqrt m_norm_sq +
          r * |deriv (fun s => M.b₂ s / M.a s) r| * Real.sqrt m_norm_sq =
          r * (|deriv (fun s => M.b₁ s / M.a s) r| + |deriv (fun s => M.b₂ s / M.a s) r|) *
            Real.sqrt m_norm_sq := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdH_bd hr_pos.le) hsqrt_nn
    have h4 : |(κ_par - deriv M.a r / (M.a r) ^ 2) * r * (M.b₁ r * x₁ + M.b₂ r * x₂)| ≤
        r * (2 * M_par * C_b) * Real.sqrt m_norm_sq := by
      have hbx : |M.b₁ r * x₁ + M.b₂ r * x₂| ≤ 2 * C_b * Real.sqrt m_norm_sq := by
        have hb_x1 : |M.b₁ r * x₁| ≤ C_b * Real.sqrt m_norm_sq := by
          rw [abs_mul]; exact mul_le_mul hb1_bd hx1_le (abs_nonneg _) hCb_pos.le
        have hb_x2 : |M.b₂ r * x₂| ≤ C_b * Real.sqrt m_norm_sq := by
          rw [abs_mul]; exact mul_le_mul hb2_bd hx2_le (abs_nonneg _) hCb_pos.le
        linarith only [hb_x1, hb_x2, abs_add_le (M.b₁ r * x₁) (M.b₂ r * x₂)]
      rw [abs_mul, abs_mul, abs_of_pos hr_pos]
      have hp1 : |κ_par - deriv M.a r / (M.a r) ^ 2| * r ≤ M_par * r :=
        mul_le_mul_of_nonneg_right hpar_le hr_pos.le
      calc
        |κ_par - deriv M.a r / (M.a r) ^ 2| * r * |M.b₁ r * x₁ + M.b₂ r * x₂|
            ≤ (M_par * r) * (2 * C_b * Real.sqrt m_norm_sq) :=
              mul_le_mul hp1 hbx (abs_nonneg _) (mul_nonneg hMpar_pos.le hr_pos.le)
        _ = r * (2 * M_par * C_b) * Real.sqrt m_norm_sq := by ring
    have hr_term_le : r * (M_dH + 2 * M_par * C_b) ≤ δ_ε / 3 := by
      have hm := (le_div_iff₀' hMdH_pos).mp hr_small1
      linarith only [hm, hr_pos]
    have habs_ε : |ε_m| ≤ δ_ε * Real.sqrt m_norm_sq := by
      dsimp [ε_m]
      have htri1 := abs_sub
        ((M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
         (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂ +
         (r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
          r * deriv (fun s => M.b₂ s / M.a s) r * x₂))
        ((κ_par - deriv M.a r / (M.a r) ^ 2) * r * (M.b₁ r * x₁ + M.b₂ r * x₂))
      have htri2 := abs_add_le
        ((M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
         (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂)
        (r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
         r * deriv (fun s => M.b₂ s / M.a s) r * x₂)
      have htri3 := abs_add_le
        ((M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁)
        ((M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂)
      have hassoc :
          (M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
          (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂ +
          r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
          r * deriv (fun s => M.b₂ s / M.a s) r * x₂ =
          (M.b₁ r / M.a r - M.b₁ 0 / M.a 0) * x₁ +
          (M.b₂ r / M.a r - M.b₂ 0 / M.a 0) * x₂ +
          (r * deriv (fun s => M.b₁ s / M.a s) r * x₁ +
           r * deriv (fun s => M.b₂ s / M.a s) r * x₂) := by ring
      rw [hassoc]
      have hcomb : (δ_ε / 6 + δ_ε / 6 + r * (M_dH + 2 * M_par * C_b)) * Real.sqrt m_norm_sq ≤
          δ_ε * Real.sqrt m_norm_sq :=
        mul_le_mul_of_nonneg_right (by linarith only [hr_term_le, hδε_pos]) hsqrt_nn
      linarith only [htri1, htri2, htri3, h1, h2, h3, h4, hcomb]
    have hsq_le := pow_le_pow_left₀ (abs_nonneg ε_m) habs_ε 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hm_nn] at hsq_le
    exact hsq_le
  have hBtilde_sq : B_tilde ^ 2 ≤ b_star ^ 2 * Q_val := by
    have hyoung : B_tilde ^ 2 ≤ (1 + θ_Y) * B_perp ^ 2 + (1 + 1 / θ_Y) * ε_m ^ 2 := by
      dsimp [B_tilde]
      have hsq2 : 0 ≤ (θ_Y * B_perp - ε_m) ^ 2 := sq_nonneg _
      have hdiv_nn : 0 ≤ (θ_Y * B_perp - ε_m) ^ 2 / θ_Y := div_nonneg hsq2 hθY_pos.le
      have hid : (1 + θ_Y) * B_perp ^ 2 + (1 + 1 / θ_Y) * ε_m ^ 2 - (B_perp + ε_m) ^ 2 =
          (θ_Y * B_perp - ε_m) ^ 2 / θ_Y := by
        field_simp [hθY_pos.ne']; ring
      linarith only [hdiv_nn, hid]
    have h1 : (1 + θ_Y) * B_perp ^ 2 ≤ b_mid_sq * Q_val := by
      calc
        (1 + θ_Y) * B_perp ^ 2 ≤ (1 + θ_Y) * (b_low_sq * Q_val) :=
          mul_le_mul_of_nonneg_left hBperp_sq (by linarith only [hθY_pos])
        _ = ((1 + θ_Y) * b_low_sq) * Q_val := by ring
        _ = b_mid_sq * Q_val := by rw [hθY_prod]
    have hgap_pos : 0 < b_star ^ 2 - b_mid_sq := sub_pos.mpr hb_mid_lt_star
    have h2 : (1 + 1 / θ_Y) * ε_m ^ 2 ≤ (b_star ^ 2 - b_mid_sq) * Q_val := by
      have h1θ_nn : 0 ≤ 1 + 1 / θ_Y := add_nonneg zero_le_one (div_nonneg zero_le_one hθY_pos.le)
      calc
        (1 + 1 / θ_Y) * ε_m ^ 2
            ≤ (1 + 1 / θ_Y) * (δ_ε ^ 2 * m_norm_sq) :=
              mul_le_mul_of_nonneg_left hεm_sq h1θ_nn
        _ = ((1 + 1 / θ_Y) * δ_ε ^ 2) * m_norm_sq := by ring
        _ ≤ ((b_star ^ 2 - b_mid_sq) * (c_q0 / 2)) * m_norm_sq :=
              mul_le_mul_of_nonneg_right hδε_sq hm_nn
        _ = (b_star ^ 2 - b_mid_sq) * ((c_q0 / 2) * m_norm_sq) := by ring
        _ ≤ (b_star ^ 2 - b_mid_sq) * Q_val := mul_le_mul_of_nonneg_left hQm_lb hgap_pos.le
    calc
      B_tilde ^ 2 ≤ b_mid_sq * Q_val + (b_star ^ 2 - b_mid_sq) * Q_val := by
        linarith only [hyoung, h1, h2]
      _ = b_star ^ 2 * Q_val := by ring
  have hc_eta_abs : |c_eta| ≤ M_par * r * M.a r := by
    dsimp [c_eta]
    rw [abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos ha_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpar_le hr_pos.le) ha_pos.le
  exact ⟨B_tilde, c_eta, hBm_eq, hBtilde_sq, hc_eta_abs⟩

/-- **Uniform Subcritical (`ℬ < 1`) Collar Calibration**:
Whenever `M.twistRatioSq < 1`, there exist a thin positive collar radius `r₁ ∈ (0, M.r₀ / 2]` and
positive coercivity constants `(δ, κ, σ, c_a, c_q, C_Q, C_b, c_D', c_Q', C_Dp)` such that on
`t ≥ T₁ := -log r₁` (`r = e^{-t} ∈ (0, r₁]`), all modes `(m₁, m₂) ∈ ℤ²` satisfy uniform bulk
positivity for `saturated_carleman_commutator_hasDerivAt`. -/
theorem exists_subcritical_collar_calibration (M : DegenerateHorizonModelOpData)
    (hsub : M.twistRatioSq < 1) :
    ∃ (r₁ δ κ σ c_a c_q C_Q C_b c_D' c_Q' C_Dp : ℝ),
      0 < r₁ ∧ r₁ ≤ M.r₀ / 2 ∧
      0 < δ ∧ δ < 4 * κ ∧ 4 * κ < 2 ∧ 0 < κ ∧ κ < 1 / 2 ∧ 2 < σ ∧ κ * σ < 1 ∧
      0 < c_a ∧ 0 < c_q ∧ 0 < C_Q ∧ 0 < C_b ∧ 0 < c_D' ∧ 0 < c_Q' ∧ 0 < C_Dp ∧
      ∀ t : ℝ, -Real.log r₁ ≤ t →
        let r := Real.exp (-t)
        r ∈ Ioo (-M.r₀) M.r₀ ∧
        c_a ≤ M.a r ∧ M.a r ≤ 2 * M.a 0 ∧
        |M.b₁ r| ≤ C_b ∧ |M.b₂ r| ≤ C_b ∧
        ∀ m₁ m₂ : ℤ,
          HasDerivAt (M.cylDrift m₁ m₂) (M.cylDriftDeriv m₁ m₂ t) t ∧
          HasDerivAt (M.cylQuad m₁ m₂) (M.cylQuadDeriv m₁ m₂ t) t ∧
          c_q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ≤ M.cylQuad m₁ m₂ t ∧
          M.cylQuad m₁ m₂ t ≤ C_Q * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) ∧
          c_D' * (M.cylDrift m₁ m₂ t) ^ 2 + c_Q' * M.cylQuad m₁ m₂ t ≤
            δ * (M.cylQuad m₁ m₂ t - (M.cylDrift m₁ m₂ t) ^ 2) +
              2 * (2 * M.cylDrift m₁ m₂ t * M.cylDriftDeriv m₁ m₂ t -
                M.cylQuadDeriv m₁ m₂ t) ∧
          (M.cylDriftDeriv m₁ m₂ t) ^ 2 ≤
            C_Dp * ((M.cylDrift m₁ m₂ t) ^ 2 + M.cylQuad m₁ m₂ t) := by
  obtain ⟨hg00, hg11, hdet0, heGe0⟩ := M.γInv_zero_pos_props
  have hsym0 := M.γInv_symm 0 ⟨by linarith [M.hr₀], M.hr₀⟩
  have hg10_0 : M.γInv 0 1 0 = M.γInv 0 0 1 := congr_fun (congr_fun hsym0 0) 1
  have hb0_nn : 0 ≤ M.twistRatioSq := by
    unfold twistRatioSq
    exact div_nonneg (sq_nonneg _) (mul_pos M.a_pos heGe0).le
  let b_mid_sq : ℝ := (2 * M.twistRatioSq + 1) / 3
  let b_star : ℝ := Real.sqrt ((M.twistRatioSq + 2) / 3)
  have hb_star_sq : b_star ^ 2 = (M.twistRatioSq + 2) / 3 := Real.sq_sqrt (by linarith)
  have hb_mid_lt_star : b_mid_sq < b_star ^ 2 := by rw [hb_star_sq]; dsimp [b_mid_sq]; linarith
  have hb_star_lt1 : b_star ^ 2 < 1 := by rw [hb_star_sq]; linarith
  obtain ⟨hδ_pos, hδ_lt_4κ, h4κ_lt2, _, hdisc_pos, hκ_pos, hσ_gt2, hκσ_lt1⟩ :=
    subcritical_carleman_parameter_window (b_star := b_star) hb_star_lt1
  set δ : ℝ := 1 + b_star ^ 2
  set κ : ℝ := (2 + δ) / 8
  set σ : ℝ := 1 + 1 / (2 * κ)
  have hδ_lt4 : δ < 4 := by linarith
  set Δ_disc : ℝ := δ * (4 - δ) - 4 * b_star ^ 2
  set c_D : ℝ := Δ_disc / (2 * δ)
  set c_Q : ℝ := Δ_disc / (2 * (4 - δ))
  have hΔ_pos : 0 < Δ_disc := by dsimp [Δ_disc]; linarith
  have hcD_pos : 0 < c_D := div_pos hΔ_pos (by linarith)
  have hcQ_pos : 0 < c_Q := div_pos hΔ_pos (by linarith)
  have hcD_le4 : c_D ≤ 4 := by
    dsimp [c_D, Δ_disc]
    have : δ * (4 - δ) - 4 * b_star ^ 2 ≤ 4 * δ := by nlinarith only [sq_nonneg δ, sq_nonneg b_star]
    rw [div_le_iff₀ (by linarith only [hδ_pos] : 0 < 2 * δ)]
    linarith only [this, hδ_pos]
  let c_q0 : ℝ := (M.γInv 0 0 0 * M.γInv 0 1 1 - (M.γInv 0 0 1) ^ 2) /
    (M.a 0 * (M.γInv 0 0 0 + M.γInv 0 1 1))
  have hcq0_pos : 0 < c_q0 := div_pos hdet0 (mul_pos M.a_pos (add_pos hg00 hg11))
  let C_Q0 : ℝ := (M.γInv 0 0 0 + |M.γInv 0 0 1| + M.γInv 0 1 1) / M.a 0 + 1
  have hCQ0_pos : 0 < C_Q0 :=
    add_pos (div_pos (add_pos (add_pos_of_pos_of_nonneg hg00 (abs_nonneg _)) hg11) M.a_pos)
      zero_lt_one
  let b_low_sq : ℝ := (M.twistRatioSq + b_mid_sq) / 2
  have hb_low_gt : M.twistRatioSq < b_low_sq := by dsimp [b_low_sq, b_mid_sq]; linarith
  have hb_low_lt_mid : b_low_sq < b_mid_sq := by dsimp [b_low_sq, b_mid_sq]; linarith
  have hb_low_pos : 0 < b_low_sq := lt_of_le_of_lt hb0_nn hb_low_gt
  let η_Q : ℝ := min (1 / 2) ((b_low_sq - M.twistRatioSq) / (2 * b_low_sq))
  have hηQ_pos : 0 < η_Q := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hηQ_half : η_Q ≤ 1 / 2 := min_le_left _ _
  have htw_le_low : M.twistRatioSq ≤ (1 - η_Q) * b_low_sq := by
    have hle : η_Q ≤ (b_low_sq - M.twistRatioSq) / (2 * b_low_sq) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hb_low_pos.le
    have hsimp : (b_low_sq - M.twistRatioSq) / (2 * b_low_sq) * b_low_sq =
        (b_low_sq - M.twistRatioSq) / 2 := by
      field_simp [hb_low_pos.ne']
    rw [hsimp] at hmul
    linarith
  let ε_G : ℝ := η_Q * c_q0 / 4
  have hεG_pos : 0 < ε_G := div_pos (mul_pos hηQ_pos hcq0_pos) (by norm_num)
  let eGe_val : ℝ := M.γInv 0 0 0 * (-M.Ω₂) ^ 2 +
    2 * M.γInv 0 0 1 * (-M.Ω₂) * M.Ω₁ + M.γInv 0 1 1 * M.Ω₁ ^ 2
  have heGe_eq : eGe_val =
      M.γInv 0 0 0 * M.Ω₂ ^ 2 - 2 * M.γInv 0 0 1 * M.Ω₁ * M.Ω₂ + M.γInv 0 1 1 * M.Ω₁ ^ 2 := by
    change M.γInv 0 0 0 * (-M.Ω₂) ^ 2 +
      2 * M.γInv 0 0 1 * (-M.Ω₂) * M.Ω₁ + M.γInv 0 1 1 * M.Ω₁ ^ 2 = _
    ring
  have heGe_pos : 0 < eGe_val := heGe_eq.symm ▸ heGe0
  let κ_par : ℝ :=
    (M.b₁ 0 * (M.γInv 0 1 1 * M.Ω₁ - M.γInv 0 0 1 * M.Ω₂) +
     M.b₂ 0 * (M.γInv 0 0 0 * M.Ω₂ - M.γInv 0 0 1 * M.Ω₁)) / (M.a 0 * eGe_val)
  let θ_Y : ℝ := (b_mid_sq - b_low_sq) / b_low_sq
  have hθY_pos : 0 < θ_Y := div_pos (by linarith) hb_low_pos
  have hθY_prod : (1 + θ_Y) * b_low_sq = b_mid_sq := by
    dsimp [θ_Y]; field_simp [hb_low_pos.ne']; ring
  let gap_sq : ℝ := b_star ^ 2 - b_mid_sq
  have hgap_pos : 0 < gap_sq := sub_pos.mpr hb_mid_lt_star
  let δ_ε : ℝ := Real.sqrt (gap_sq * (c_q0 / 2) / (2 * (1 + 1 / θ_Y)))
  have hδε_pos : 0 < δ_ε := Real.sqrt_pos.mpr
    (div_pos (mul_pos hgap_pos (half_pos hcq0_pos)) (by positivity))
  have hδε_sq : (1 + 1 / θ_Y) * δ_ε ^ 2 ≤ (b_star ^ 2 - b_mid_sq) * (c_q0 / 2) := by
    dsimp [δ_ε, gap_sq]
    rw [Real.sq_sqrt (div_pos (mul_pos hgap_pos (half_pos hcq0_pos)) (by positivity)).le]
    have hden : 0 < 1 + 1 / θ_Y := by positivity
    have heq : (1 + 1 / θ_Y) * ((b_star ^ 2 - b_mid_sq) * (c_q0 / 2) / (2 * (1 + 1 / θ_Y))) =
        (b_star ^ 2 - b_mid_sq) * (c_q0 / 2) / 2 := by
      field_simp [hden.ne']
    rw [heq]; linarith [mul_pos hgap_pos hcq0_pos]
  obtain ⟨r_nbhd, C_b, M_da, M_dH, M_dG, hr_nbhd_pos, hCb_pos, hMda_pos, hMdH_pos0, hMdG_pos, hr_nbhd⟩ :=
    M.exists_collar_continuity_radius hεG_pos hδε_pos
  let M_par : ℝ := |κ_par| + M_da / (M.a 0 / 2) ^ 2 + 1
  have hMpar_pos : 0 < M_par :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (abs_nonneg _) (div_nonneg hMda_pos (sq_nonneg _))) zero_lt_one
  have hMdH_pos : 0 < 3 * (M_dH + 2 * M_par * C_b + 1) := by positivity
  have h32_pos : 0 < 32 * M_par * M.a 0 + 1 :=
    add_pos (mul_pos (mul_pos (by norm_num) hMpar_pos) M.a_pos) zero_lt_one
  have h8MdG_pos : 0 < 8 * M_dG + 1 := by positivity
  have hMpar_ge : |κ_par| + M_da / (M.a 0 / 2) ^ 2 ≤ M_par := by change _ ≤ _ + 1; linarith
  let r_cap1 : ℝ := min (M.r₀ / 2) (r_nbhd / 2)
  let r_cap2 : ℝ := min (δ_ε / (3 * (M_dH + 2 * M_par * C_b + 1)))
    (min (c_D / (32 * M_par * M.a 0 + 1)) (c_Q * (c_q0 / 2) / (8 * M_dG + 1)))
  let r₁ : ℝ := min r_cap1 r_cap2
  have hr₁_pos : 0 < r₁ :=
    lt_min (lt_min (half_pos M.hr₀) (half_pos hr_nbhd_pos))
      (lt_min (div_pos hδε_pos hMdH_pos)
        (lt_min (div_pos hcD_pos h32_pos)
          (div_pos (mul_pos hcQ_pos (half_pos hcq0_pos)) h8MdG_pos)))
  have hr₁_le_half : r₁ ≤ M.r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr1_le_nbhd : r₁ ≤ r_nbhd / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr1_cap1 : r₁ ≤ δ_ε / (3 * (M_dH + 2 * M_par * C_b + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hr1_cap2 : r₁ ≤ c_D / (32 * M_par * M.a 0 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1_cap3 : r₁ ≤ c_Q * (c_q0 / 2) / (8 * M_dG + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r₁, δ, κ, σ, M.a 0 / 2, c_q0 / 2, 2 * C_Q0, C_b,
    (3 / 4 : ℝ) * c_D, (3 / 4 : ℝ) * c_Q, 8 + 4 * b_star ^ 2,
    hr₁_pos, hr₁_le_half, hδ_pos, hδ_lt_4κ, h4κ_lt2, hκ_pos, by linarith only [h4κ_lt2],
    hσ_gt2, hκσ_lt1,
    half_pos M.a_pos, half_pos hcq0_pos, mul_pos two_pos hCQ0_pos, hCb_pos,
    mul_pos (by norm_num) hcD_pos, mul_pos (by norm_num) hcQ_pos,
    by linarith only [sq_nonneg b_star], ?_⟩
  intro t ht
  set r := Real.exp (-t)
  have hr_pos : 0 < r := Real.exp_pos (-t)
  have hr_le_r1 : r ≤ r₁ := by
    have h1 : -t ≤ Real.log r₁ := by linarith only [ht]
    calc
      r = Real.exp (-t) := rfl
      _ ≤ Real.exp (Real.log r₁) := Real.exp_le_exp.mpr h1
      _ = r₁ := Real.exp_log hr₁_pos
  have hr_mem : r ∈ Ioo (-M.r₀) M.r₀ :=
    ⟨by linarith only [M.hr₀, hr_pos], by linarith only [M.hr₀, hr_le_r1, hr₁_le_half]⟩
  have hr_dist : dist r 0 < r_nbhd := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    linarith only [hr_le_r1, hr1_le_nbhd, hr_nbhd_pos]
  obtain ⟨ha_lo, ha_hi, hb1_bd, hb2_bd, hda_bd, hdH_bd, hdG_bd, hG_diff, hH1_diff, hH2_diff⟩ :=
    hr_nbhd r hr_dist
  have ha_pos : 0 < M.a r := lt_of_lt_of_le (half_pos M.a_pos) ha_lo
  refine ⟨hr_mem, ha_lo, ha_hi, hb1_bd, hb2_bd, fun m₁ m₂ => ?_⟩
  obtain ⟨hdD, hdQ⟩ := M.hasDerivAt_cylDrift_and_cylQuad hr_mem ha_pos.ne' m₁ m₂
  obtain ⟨hQ0_nn, hQm_lo_Q0, hQm_lb, hQm_ub, hQm_nn⟩ :=
    M.horizon_cylQuad_bounds hg00 hg11 hg10_0 rfl rfl hcq0_pos hηQ_pos hηQ_half ha_pos hG_diff m₁ m₂
  obtain ⟨B_tilde, c_eta, hBm_eq, hBtilde_sq, hc_eta_abs⟩ :=
    M.horizon_cylDrift_tilde_decomp hdet0 heGe_eq rfl heGe_pos rfl hb_low_pos htw_le_low
      hθY_pos hθY_prod hb_mid_lt_star hδε_pos hδε_sq hCb_pos hMda_pos hMpar_pos hMpar_ge
      hMdH_pos ha_lo hb1_bd hb2_bd hda_bd hdH_bd hH1_diff hH2_diff (hr_le_r1.trans hr1_cap1)
      m₁ m₂ hQ0_nn hQm_lo_Q0 hQm_lb
  set D_val := M.cylDrift m₁ m₂ t
  set Dp_val := M.cylDriftDeriv m₁ m₂ t
  set Q_val := M.cylQuad m₁ m₂ t
  set Qp_val := M.cylQuadDeriv m₁ m₂ t
  obtain ⟨_, _, hcoerc_tilde0⟩ := saturated_carleman_exponential_bulk_coercivity (D := D_val)
    hδ_pos hδ_lt4 hdisc_pos hQm_nn hBtilde_sq
  have hcoerc_tilde : c_D * D_val ^ 2 + c_Q * Q_val ≤
      (4 - δ) * D_val ^ 2 - 4 * D_val * B_tilde + δ * Q_val := hcoerc_tilde0
  have hc_eta_bd : 4 * |c_eta| ≤ c_D / 4 := by
    have hr_small2 : r ≤ c_D / (32 * M_par * M.a 0 + 1) := hr_le_r1.trans hr1_cap2
    have hm := (le_div_iff₀' h32_pos).mp hr_small2
    have hprod1 : M_par * r * M.a r ≤ M_par * r * (2 * M.a 0) :=
      mul_le_mul_of_nonneg_left ha_hi (mul_nonneg hMpar_pos.le hr_pos.le)
    linarith only [hc_eta_abs, hprod1, hm, hr_pos]
  have hQp_bd : 2 * |Qp_val| ≤ (c_Q / 4) * Q_val := by
    set x₁ : ℝ := (m₁ : ℝ)
    set x₂ : ℝ := (m₂ : ℝ)
    set m_norm_sq : ℝ := x₁ ^ 2 + x₂ ^ 2
    have hm_nn : 0 ≤ m_norm_sq := add_nonneg (sq_nonneg x₁) (sq_nonneg x₂)
    dsimp [Qp_val]
    unfold cylQuadDeriv
    dsimp only
    rw [abs_mul, abs_neg, abs_of_pos hr_pos]
    let mv : Fin 2 → ℝ := ![x₁, x₂]
    have hmv_le : ∀ i j : Fin 2, |mv i * mv j| ≤ m_norm_sq := by
      intro i j
      rw [abs_mul]
      fin_cases i <;> fin_cases j <;> simp [mv]
      · dsimp [m_norm_sq]; nlinarith only [sq_abs x₁, sq_nonneg x₂]
      · have hsq : 0 ≤ (|x₁| - |x₂|) ^ 2 := sq_nonneg _
        dsimp [m_norm_sq]; nlinarith only [hsq, sq_abs x₁, sq_abs x₂, abs_nonneg x₁, abs_nonneg x₂]
      · have hsq : 0 ≤ (|x₁| - |x₂|) ^ 2 := sq_nonneg _
        dsimp [m_norm_sq]; nlinarith only [hsq, sq_abs x₁, sq_abs x₂, abs_nonneg x₁, abs_nonneg x₂]
      · dsimp [m_norm_sq]; nlinarith only [sq_abs x₂, sq_nonneg x₁]
    have hsum_abs :
        |∑ i : Fin 2, ∑ j : Fin 2, deriv (fun s => M.γInv s i j / M.a s) r * mv i * mv j| ≤
        M_dG * m_norm_sq := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hinner : ∀ i : Fin 2,
          |∑ j : Fin 2, deriv (fun s => M.γInv s i j / M.a s) r * mv i * mv j| ≤
          ∑ j : Fin 2, |deriv (fun s => M.γInv s i j / M.a s) r| * m_norm_sq := by
        intro i
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (hmv_le i j) (abs_nonneg _)
      refine (Finset.sum_le_sum fun i _ => hinner i).trans ?_
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hdG_bd hm_nn
    have hr_small3 : r ≤ c_Q * (c_q0 / 2) / (8 * M_dG + 1) := hr_le_r1.trans hr1_cap3
    have hm := (le_div_iff₀' h8MdG_pos).mp hr_small3
    have h2r : 2 * r * M_dG ≤ (c_Q / 4) * (c_q0 / 2) := by
      linarith only [hm, hr_pos]
    calc
      2 * (r * |∑ i : Fin 2, ∑ j : Fin 2,
          deriv (fun s => M.γInv s i j / M.a s) r * (![(m₁ : ℝ), (m₂ : ℝ)] i) *
            (![(m₁ : ℝ), (m₂ : ℝ)] j)|)
          ≤ 2 * (r * (M_dG * m_norm_sq)) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left hsum_abs hr_pos.le
            · exact zero_le_two
      _ = (2 * r * M_dG) * m_norm_sq := by ring
      _ ≤ ((c_Q / 4) * (c_q0 / 2)) * m_norm_sq := mul_le_mul_of_nonneg_right h2r hm_nn
      _ = (c_Q / 4) * ((c_q0 / 2) * m_norm_sq) := by ring
      _ ≤ (c_Q / 4) * Q_val := mul_le_mul_of_nonneg_left hQm_lb (div_nonneg hcQ_pos.le (by norm_num))
  have hDp_eq : Dp_val = D_val - B_tilde - c_eta * D_val := by
    linarith only [hBm_eq]
  refine ⟨hdD, hdQ, hQm_lb, hQm_ub, ?_, ?_⟩
  · have hid_bulk :
        δ * (Q_val - D_val ^ 2) + 2 * (2 * D_val * Dp_val - Qp_val) =
          ((4 - δ) * D_val ^ 2 - 4 * D_val * B_tilde + δ * Q_val) -
          4 * c_eta * D_val ^ 2 - 2 * Qp_val := by
      rw [hDp_eq]; ring
    rw [hid_bulk]
    have h1 : 4 * c_eta * D_val ^ 2 ≤ (c_D / 4) * D_val ^ 2 := by
      calc
        4 * c_eta * D_val ^ 2 ≤ 4 * |c_eta| * D_val ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [le_abs_self c_eta]) (sq_nonneg D_val)
        _ ≤ (c_D / 4) * D_val ^ 2 :=
          mul_le_mul_of_nonneg_right hc_eta_bd (sq_nonneg D_val)
    have h2 : 2 * Qp_val ≤ (c_Q / 4) * Q_val :=
      le_trans (by linarith only [le_abs_self Qp_val]) hQp_bd
    linarith only [hcoerc_tilde, h1, h2]
  · have hDp_eq2 : Dp_val = (1 - c_eta) * D_val - B_tilde := by
      linarith only [hDp_eq]
    have hc_eta_le1 : |c_eta| ≤ 1 := by
      linarith only [hc_eta_bd, hcD_le4, abs_nonneg c_eta]
    have h1mc_sq : (1 - c_eta) ^ 2 ≤ 4 := by
      have hlo := (abs_le.mp hc_eta_le1).1
      have hhi := (abs_le.mp hc_eta_le1).2
      nlinarith only [hlo, hhi]
    have hsq2 : Dp_val ^ 2 ≤ 2 * ((1 - c_eta) ^ 2 * D_val ^ 2) + 2 * B_tilde ^ 2 := by
      rw [hDp_eq2]
      have h0 : 0 ≤ ((1 - c_eta) * D_val + B_tilde) ^ 2 := sq_nonneg _
      nlinarith only [h0]
    calc
      Dp_val ^ 2 ≤ 2 * (4 * D_val ^ 2) + 2 * (b_star ^ 2 * Q_val) := by
        nlinarith only [hsq2, h1mc_sq, sq_nonneg D_val, hBtilde_sq]
      _ ≤ (8 + 4 * b_star ^ 2) * (D_val ^ 2 + Q_val) := by
        nlinarith only [sq_nonneg D_val, hQm_nn, sq_nonneg b_star]

end DegenerateHorizonModelOpData

/-! ### 3. All-Order `O(r^N)` Horizon Taylor Flatness From `z 0 ≤ 0 → f z = 0` -/

lemma isOpen_modelSlab3 (r₀ : ℝ) : IsOpen (modelSlab3 r₀) :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const

lemma hasDerivAt_mkVec3_zero {f : Vec3 → ℝ} {r₀ r φ₁ φ₂ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀)) (hr : r < r₀) :
    HasDerivAt (fun s => f (mkVec3 s φ₁ φ₂)) (pderiv3 0 f (mkVec3 r φ₁ φ₂)) r := by
  let z := mkVec3 r φ₁ φ₂
  have hz : z ∈ modelSlab3 r₀ := hr
  have hdf : DifferentiableAt ℝ f z :=
    (hf.contDiffAt ((isOpen_modelSlab3 r₀).mem_nhds hz)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => (s - r) • basisVec3 0) (basisVec3 0) r := by
    simpa using ((hasDerivAt_id r).sub_const r).smul_const (basisVec3 0)
  have hγ : HasDerivAt (fun s : ℝ => z + (s - r) • basisVec3 0) (basisVec3 0) r :=
    ((hasDerivAt_const r z).add h1).congr_deriv (zero_add _)
  have hz0 : z + (r - r) • basisVec3 0 = z := by simp
  have hdf' : DifferentiableAt ℝ f (z + (r - r) • basisVec3 0) := by rwa [hz0]
  have hcomp0 := hdf'.hasFDerivAt.comp_hasDerivAt r hγ
  have hcomp : HasDerivAt (fun s : ℝ => f (z + (s - r) • basisVec3 0))
      (fderiv ℝ f z (basisVec3 0)) r := by
    simpa only [Function.comp_def, hz0] using hcomp0
  have hpath : (fun s : ℝ => f (z + (s - r) • basisVec3 0)) = fun s : ℝ => f (mkVec3 s φ₁ φ₂) := by
    ext s; congr 1; ext a; fin_cases a <;> simp [z, mkVec3, basisVec3, EuclideanSpace.single]
  rw [← hpath]
  exact hcomp

lemma pderiv3_zero_on_nonpos {f : Vec3 → ℝ} {r₀ : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀))
    (hzero : ∀ z ∈ modelSlab3 r₀, z 0 ≤ 0 → f z = 0)
    (a : Fin 3) {z : Vec3} (hz : z ∈ modelSlab3 r₀) (hz0 : z 0 ≤ 0) :
    pderiv3 a f z = 0 := by
  have hOpen := isOpen_modelSlab3 r₀
  rcases lt_or_eq_of_le hz0 with hlt | heq
  · have hneg_open : IsOpen {w : Vec3 | w 0 < 0 ∧ w 0 < r₀} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter hOpen
    have hev : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hneg_open.mem_nhds ⟨hlt, hz⟩] with w ⟨hw0, hwr⟩
      exact hzero w hwr hw0.le
    have hfd := congr_arg (fun L => L (basisVec3 a)) (hev.fderiv_eq (𝕜 := ℝ))
    simpa [pderiv3, Coordinate.partialAlong] using hfd
  · have hcont_p : ContinuousOn (pderiv3 a f) (modelSlab3 r₀) :=
      (contDiffOn_pderiv3 hOpen hf a).continuousOn
    have hca : ContinuousAt (pderiv3 a f) z :=
      hcont_p.continuousAt (hOpen.mem_nhds hz)
    have hcurve_cont : Continuous fun s : ℝ => mkVec3 s (z 1) (z 2) := by
      have hsum : (fun s : ℝ => mkVec3 s (z 1) (z 2)) =
          fun s : ℝ => s • basisVec3 0 + (z 1) • basisVec3 1 + (z 2) • basisVec3 2 := by
        ext s b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
      rw [hsum]
      fun_prop
    have hz_eq : mkVec3 0 (z 1) (z 2) = z := by
      ext b; fin_cases b <;> simp [mkVec3, heq]
    have htend : Tendsto (fun n : ℕ => pderiv3 a f (mkVec3 (-(1 / ((n : ℝ) + 1))) (z 1) (z 2)))
        atTop (𝓝 (pderiv3 a f z)) := by
      have hseq : Tendsto (fun n : ℕ => (-(1 / ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have hcomp := hcurve_cont.continuousAt.tendsto.comp hseq
      rw [Function.comp_def, hz_eq] at hcomp
      exact hca.tendsto.comp hcomp
    have hz_lt_r0 : z 0 < r₀ := hz
    have hhr0_pos : 0 < r₀ := by linarith [heq, hz_lt_r0]
    have hval0 : ∀ n : ℕ, pderiv3 a f (mkVec3 (-(1 / ((n : ℝ) + 1))) (z 1) (z 2)) = 0 := by
      intro n
      have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      have hmem : mkVec3 (-(1 / ((n : ℝ) + 1))) (z 1) (z 2) ∈ modelSlab3 r₀ := by
        change -(1 / ((n : ℝ) + 1)) < r₀
        linarith
      have hneg_open : IsOpen {w : Vec3 | w 0 < 0 ∧ w 0 < r₀} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter hOpen
      have hev : f =ᶠ[𝓝 (mkVec3 (-(1 / ((n : ℝ) + 1))) (z 1) (z 2))] fun _ => (0 : ℝ) := by
        filter_upwards [hneg_open.mem_nhds ⟨hneg, hmem⟩] with w ⟨hw0, hwr⟩
        exact hzero w hwr hw0.le
      have hfd := congr_arg (fun L => L (basisVec3 a)) (hev.fderiv_eq (𝕜 := ℝ))
      simpa [pderiv3, Coordinate.partialAlong] using hfd
    simp_rw [hval0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds

/-- **All-Order `O(r^N)` Horizon Taylor Flatness**:
Every `f : Vec3 → ℝ` smooth on `modelSlab3 r₀` (`r₀ > 0`) vanishing on `z 0 ≤ 0` obeys
`|f (mkVec3 r φ₁ φ₂)| ≤ C_N * r ^ N` on `[0, r₁] × [0, 2π]²` (`0 < r₁ < r₀`) for every `N : ℕ`. -/
theorem flat_pow_bound_of_nonpos_zero {r₀ r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < r₀) :
    ∀ (N : ℕ) {f : Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀) →
      (∀ z ∈ modelSlab3 r₀, z 0 ≤ 0 → f z = 0) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ r ∈ Icc (0 : ℝ) r₁,
          ∀ φ₁ ∈ Icc (0 : ℝ) (2 * Real.pi),
            ∀ φ₂ ∈ Icc (0 : ℝ) (2 * Real.pi),
              |f (mkVec3 r φ₁ φ₂)| ≤ C * r ^ N
  | 0, f, hf, _ => by
      have hmap_cont : Continuous fun p : ℝ × ℝ × ℝ => mkVec3 p.1 p.2.1 p.2.2 := by
        have hsum : (fun p : ℝ × ℝ × ℝ => mkVec3 p.1 p.2.1 p.2.2) =
            fun p : ℝ × ℝ × ℝ =>
              p.1 • basisVec3 0 + p.2.1 • basisVec3 1 + p.2.2 • basisVec3 2 := by
          ext p b; fin_cases b <;> simp [mkVec3, basisVec3, EuclideanSpace.single]
        rw [hsum]; fun_prop
      let K : Set (ℝ × ℝ × ℝ) :=
        Icc (0 : ℝ) r₁ ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))
      have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hcontK : ContinuousOn (fun p : ℝ × ℝ × ℝ => |f (mkVec3 p.1 p.2.1 p.2.2)|) K := by
        refine (hf.continuousOn.comp hmap_cont.continuousOn ?_).abs
        intro p hp
        change p.1 < r₀
        exact lt_of_le_of_lt hp.1.2 hr₁_lt
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcontK
      refine ⟨max C 0, le_max_right _ _, fun r hr φ₁ hφ1 φ₂ hφ2 => ?_⟩
      have hb := hC (r, φ₁, φ₂) ⟨hr, hφ1, hφ2⟩
      simpa [Real.norm_eq_abs] using hb.trans (le_max_left C 0)
  | N + 1, f, hf, hzero => by
      have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 0 f) (modelSlab3 r₀) :=
        contDiffOn_pderiv3 (isOpen_modelSlab3 r₀) hf 0
      have hzero' : ∀ z ∈ modelSlab3 r₀, z 0 ≤ 0 → pderiv3 0 f z = 0 :=
        fun z hz hz0 => pderiv3_zero_on_nonpos hf hzero 0 hz hz0
      obtain ⟨C, hC_nn, hC⟩ := flat_pow_bound_of_nonpos_zero hr₁_pos hr₁_lt N hf' hzero'
      refine ⟨C, hC_nn, fun r hr φ₁ hφ1 φ₂ hφ2 => ?_⟩
      have hf0 : f (mkVec3 0 φ₁ φ₂) = 0 :=
        hzero (mkVec3 0 φ₁ φ₂) (by change (0 : ℝ) < r₀; linarith) le_rfl
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp [hf0]
      · have hder : ∀ s ∈ Icc (0 : ℝ) r,
            HasDerivAt (fun u => f (mkVec3 u φ₁ φ₂)) (pderiv3 0 f (mkVec3 s φ₁ φ₂)) s :=
          fun s hs => hasDerivAt_mkVec3_zero hf (lt_of_le_of_lt (hs.2.trans hr.2) hr₁_lt)
        have hcont : ContinuousOn (fun u => f (mkVec3 u φ₁ φ₂)) (Icc (0 : ℝ) r) :=
          fun s hs => (hder s hs).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => f (mkVec3 u φ₁ φ₂))
          (fun u => pderiv3 0 f (mkVec3 u φ₁ φ₂)) hr_pos hcont fun s hs =>
            hder s (Ioo_subset_Icc_self hs)
        have hc_mem : c ∈ Icc (0 : ℝ) r₁ := ⟨hc.1.le, hc.2.le.trans hr.2⟩
        have hbd_c := hC c hc_mem φ₁ hφ1 φ₂ hφ2
        have hc_pow : c ^ N ≤ r ^ N := pow_le_pow_left₀ hc.1.le hc.2.le N
        have hval_eq : f (mkVec3 r φ₁ φ₂) = r * pderiv3 0 f (mkVec3 c φ₁ φ₂) := by
          rw [hf0, sub_zero, sub_zero] at hslope
          rw [hslope]; field_simp [hr_pos.ne']
        rw [hval_eq, abs_mul, abs_of_pos hr_pos]
        calc
          r * |pderiv3 0 f (mkVec3 c φ₁ φ₂)|
              ≤ r * (C * c ^ N) := mul_le_mul_of_nonneg_left hbd_c hr_pos.le
          _ ≤ r * (C * r ^ N) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_pow hC_nn) hr_pos.le
          _ = C * r ^ (N + 1) := by ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
