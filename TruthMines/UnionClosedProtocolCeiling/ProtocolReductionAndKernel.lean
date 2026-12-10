import TruthMines.UnionClosedProtocolCeiling.UniversalCeiling

/-!
# Log-Supermodularity of the Parameterized Example-Five Kernel and Exact Finite-Family Reduction

This module connects the protocol ceiling theory of `CeilingConstant.lean` and
`UniversalCeiling.lean` directly to arbitrary finite union-closed set systems
`ℱ : Finset (Finset α)`:

1. **Parameterized Example-Five `BernoulliProtocol` and Global Log-Supermodularity**:
   For every correlation parameter `τ ∈ [0, 1]`, `exampleFiveProtocol τ` is a valid
   `BernoulliProtocol` with complemented union-zero probability
   `exampleFiveProb τ x y = x y (1 + τ (1 - x) (1 - y))`.
   Across the entire ceiling-attaining regime `0 ≤ τ ≤ 1 / 2` (spanning both `τ = 0` independent
   sampling and the exact ceiling-tangency parameter `τ = liuTangencyTau ∈ (0, 1 / 2)`), we prove
   globally on `[0, 1]^2` without interval arithmetic:
   `binEntropy (exampleFiveProb τ x x) * binEntropy (exampleFiveProb τ y y) ≤
     (binEntropy (exampleFiveProb τ x y)) ^ 2`.
2. **Finitary Fair-Sign Sequential Coupling and Zero-Penalty Finite-Family Reduction**:
   For every finite union-closed family `ℱ` with `2 ≤ ℱ.card`, every `0 ≤ τ ≤ 1 / 2`, every convex
   combination `wZero + wOne = 1` (`wZero, wOne ≥ 0`), and every `m ∈ (0, 1)`, if
   `x * binEntropy y + y * binEntropy x ≤
     2 * m * (wZero * binEntropy (x * y) +
       wOne * √(binEntropy (exampleFiveProb τ x x)) * √(binEntropy (exampleFiveProb τ y y)))`
   holds on `[0, 1]^2`, then `ℱ` contains an element `a ∈ ℱ.biUnion id` with exact frequency
   `1 - m ≤ elemFreq ℱ a` (with zero finite-size penalty). Conversely, by
   `costa_sadhu_mean_constrained_product_sharp` and `liu_c_three_multi_arity_ceiling`, no choice of
   `(wZero, wOne, τ)` — and no extension to arbitrary multi-arity independent unions and arbitrary
   unrelaxed `C_3^{fin}(P)` protocols — can push `1 - m` past `liuCeilingConst < 38288526 / 10^8`.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosedProtocolCeiling

open Real Set

/-! ### Section 1: Parameterized Example-Five protocol and global log-supermodularity -/

/-- Complemented union-zero probability `I_τ(x, y) = x y (1 + τ (1 - x) (1 - y))` of Liu's
parameterized Example-Five protocol (`τ = ℓ^2 ∈ [0, 1]`). -/
def exampleFiveProb (τ x y : ℝ) : ℝ :=
  x * y * (1 + τ * (1 - x) * (1 - y))

lemma exampleFiveProb_symm (τ x y : ℝ) :
    exampleFiveProb τ x y = exampleFiveProb τ y x := by
  unfold exampleFiveProb
  ring

lemma exampleFiveProb_zero_tau (x y : ℝ) :
    exampleFiveProb 0 x y = x * y := by
  unfold exampleFiveProb
  ring

lemma exampleFiveProb_mem_Icc {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    exampleFiveProb τ x y ∈ Icc (0 : ℝ) 1 := by
  unfold exampleFiveProb
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have h1my : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  constructor
  · positivity
  · have hxy : x * y ≤ 1 := mul_le_one₀ hx.2 hy.1 hy.2
    have hpert : τ * (x * y) * ((1 - x) * (1 - y)) ≤ 1 * 1 * ((1 - x) * (1 - y)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h1mx h1my)
      exact mul_le_one₀ hτ1 (mul_nonneg hx.1 hy.1) hxy
    have hexpand :
        x * y * (1 + τ * (1 - x) * (1 - y)) =
          x * y + τ * (x * y) * ((1 - x) * (1 - y)) := by ring
    rw [hexpand]
    have hsum_le : x * y + (1 - x) * (1 - y) ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith

lemma exampleFiveProb_mem_Ioo {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    exampleFiveProb τ x y ∈ Ioo (0 : ℝ) 1 := by
  unfold exampleFiveProb
  have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
  have h1my : 0 < 1 - y := sub_pos.mpr hy.2
  constructor
  · have hbr : 0 < 1 + τ * (1 - x) * (1 - y) := by positivity
    positivity
  · have hxy : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left (le_of_lt hx.1) hx.2 (le_of_lt hy.2)
    have hpert : τ * (x * y) * ((1 - x) * (1 - y)) ≤ (1 - x) * (1 - y) := by
      have h1 : τ * (x * y) ≤ 1 := mul_le_one₀ hτ1 (le_of_lt (mul_pos hx.1 hy.1)) (le_of_lt hxy)
      simpa using mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos h1mx h1my))
    have hexpand :
        x * y * (1 + τ * (1 - x) * (1 - y)) =
          x * y + τ * (x * y) * ((1 - x) * (1 - y)) := by ring
    rw [hexpand]
    have hsum_lt : x * y + (1 - x) * (1 - y) < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith

/-- Parameterized Example-Five protocol packaged as a `BernoulliProtocol` for any `τ ∈ [0, 1]`. -/
def exampleFiveProtocol (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : BernoulliProtocol where
  pZeroZero := fun s t => (1 - s) * (1 - t) + τ * s * (1 - s) * t * (1 - t)
  pZeroOne := fun s t => (1 - s) * t * (1 - τ * s * (1 - t))
  pOneZero := fun s t => s * (1 - t) * (1 - τ * (1 - s) * t)
  pOneOne := fun s t => s * t + τ * s * (1 - s) * t * (1 - t)
  nonneg := fun s hs t ht => by
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hp1 : τ * s * (1 - t) ≤ 1 := by
      have hts : s * (1 - t) ≤ 1 := mul_le_one₀ hs.2 ht1 (by linarith [ht.1])
      simpa [mul_assoc] using mul_le_one₀ hτ1 (mul_nonneg hs.1 ht1) hts
    have hp2 : τ * (1 - s) * t ≤ 1 := by
      have hst : (1 - s) * t ≤ 1 := mul_le_one₀ (by linarith [hs.1]) ht.1 ht.2
      simpa [mul_assoc] using mul_le_one₀ hτ1 (mul_nonneg hs1 ht.1) hst
    refine ⟨by positivity, ?_, ?_, by positivity⟩
    · exact mul_nonneg (mul_nonneg hs1 ht.1) (sub_nonneg.mpr hp1)
    · exact mul_nonneg (mul_nonneg hs.1 ht1) (sub_nonneg.mpr hp2)
  first_marginal_one := fun _ _ _ _ => by ring
  second_marginal_one := fun _ _ _ _ => by ring
  total_mass := fun _ _ _ _ => by ring

lemma exampleFiveProtocol_kernel (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (x y : ℝ) :
    (exampleFiveProtocol τ hτ0 hτ1).kernel x y = binEntropy (exampleFiveProb τ x y) := by
  unfold BernoulliProtocol.kernel exampleFiveProtocol exampleFiveProb
  congr 1
  ring

/-- Elementary cubic lower bound `1 + u + u^2 / 2 + u^3 / 6 ≤ exp u` for `0 ≤ u`, implying
`u + u^2 < exp u`. -/
private lemma add_sq_lt_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u + u ^ 2 < Real.exp u := by
  -- Prove `1 + t + t^2 / 2 + t^3 / 6 ≤ exp t` by four short monotonicity steps from `0` to `u`:
  let p1 : ℝ → ℝ := fun t => Real.exp t - (1 + t)
  have hp1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ p1 t := by
    intro t _
    dsimp [p1]
    linarith [Real.add_one_le_exp t]
  let p2 : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hd_p2 : ∀ t : ℝ, HasDerivAt p2 (p1 t) t := by
    intro t
    have dq : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have d0 := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
      have d1 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert d0.add d1 using 1
      ring
    exact (Real.hasDerivAt_exp t).sub dq
  have hp2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ p2 t := by
    intro t ht
    have hmono : MonotoneOn p2 (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd_p2 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd_p2 s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hd_p2 s).deriv]
      exact hp1 s (le_of_lt hs.1)
    have h0 : p2 0 = 0 := by simp [p2]
    have hle := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    linarith
  let p3 : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hd_p3 : ∀ t : ℝ, HasDerivAt p3 (p2 t) t := by
    intro t
    have dc : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6) (1 + t + t ^ 2 / 2) t := by
      have d0 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      have d1 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      convert d0.add d1 using 1
      ring
    exact (Real.hasDerivAt_exp t).sub dc
  have hp3 : 0 ≤ p3 u := by
    have hmono : MonotoneOn p3 (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun s _ => (hd_p3 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd_p3 s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      rw [(hd_p3 s).deriv]
      exact hp2 s (le_of_lt hs.1)
    have h0 : p3 0 = 0 := by simp [p3]
    have hle := hmono ⟨le_refl 0, hu⟩ ⟨hu, le_refl u⟩ hu
    linarith
  dsimp [p3] at hp3
  -- Now `1 + u + u^2 / 2 + u^3 / 6 - (u + u^2) = ((u - 2)^2 * (u + 1) + 2) / 6 > 0`!
  have hpoly : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 - (u + u ^ 2) := by
    have hrew : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 - (u + u ^ 2) =
        ((u - 2) ^ 2 * (u + 1) + 2) / 6 := by ring
    rw [hrew]
    positivity
  linarith

/-- One-variable log-entropy curvature inequality (`Sadhu–Ursin eq. 2.5`) on `(0, 1 / 2)`:
`z * (-H(z) / (z (1 - z)) - H'(z)^2) + (1 + z) * H'(z) * H(z) ≤ 0`. -/
private lemma log_binEntropy_curvature_nonpos {z : ℝ} (hz0 : 0 < z) (hzhalf : z < 1 / 2) :
    let ω := Real.log (1 - z) - Real.log z
    -(binEntropy z / (1 - z)) - z * ω ^ 2 + (1 + z) * ω * binEntropy z ≤ 0 := by
  intro ω
  have h1mz : 0 < 1 - z := by linarith
  have hω_pos : 0 < ω := by
    dsimp [ω]
    rw [sub_pos]
    exact Real.log_lt_log hz0 (by linarith)
  have hexp_ω : Real.exp ω = (1 - z) / z := by
    dsimp [ω]
    rw [← Real.log_div (ne_of_gt h1mz) (ne_of_gt hz0), Real.exp_log (div_pos h1mz hz0)]
  have hzω_lt : z * ω + z * ω ^ 2 < 1 - z := by
    have hlt := add_sq_lt_exp_of_nonneg (le_of_lt hω_pos)
    rw [hexp_ω, lt_div_iff₀ hz0] at hlt
    nlinarith
  let ℓ := -Real.log (1 - z)
  have hH_eq : binEntropy z = z * ω + ℓ := by
    dsimp [ω, ℓ]
    unfold binEntropy
    ring
  have hℓ_ge : z ≤ ℓ := by
    dsimp [ℓ]
    have h := Real.log_le_sub_one_of_pos h1mz
    linarith
  have hℓ_le : ℓ ≤ z / (1 - z) := by
    dsimp [ℓ]
    have hinv_pos : 0 < 1 / (1 - z) := by positivity
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [one_div, Real.log_inv] at h
    have hrew : (1 - z)⁻¹ - 1 = z / (1 - z) := by
      field_simp [ne_of_gt h1mz]
      ring
    linarith
  -- Rewrite the target expression divided by `-z`:
  have hdecomp :
      -(-(binEntropy z / (1 - z)) - z * ω ^ 2 + (1 + z) * ω * binEntropy z) =
        z * (ω / (1 - z) - z * ω ^ 2) + ℓ * (1 / (1 - z) - (1 + z) * ω) := by
    rw [hH_eq]
    field_simp [ne_of_gt h1mz]
    ring
  suffices hpos : 0 ≤ z * (ω / (1 - z) - z * ω ^ 2) + ℓ * (1 / (1 - z) - (1 + z) * ω) by
    linarith
  rcases le_or_gt 0 (1 / (1 - z) - (1 + z) * ω) with hcoef | hcoef
  · have hmul : z * (1 / (1 - z) - (1 + z) * ω) ≤ ℓ * (1 / (1 - z) - (1 + z) * ω) :=
      mul_le_mul_of_nonneg_right hℓ_ge hcoef
    have hbase : 0 < z * (ω / (1 - z) - z * ω ^ 2) + z * (1 / (1 - z) - (1 + z) * ω) := by
      have hrew :
          z * (ω / (1 - z) - z * ω ^ 2) + z * (1 / (1 - z) - (1 + z) * ω) =
            z * ((1 + z ^ 2 * ω) / (1 - z) - z * ω ^ 2) := by
        field_simp [ne_of_gt h1mz]
        ring
      rw [hrew]
      refine mul_pos hz0 ?_
      have h1_lt : 1 < (1 + z ^ 2 * ω) / (1 - z) := by
        rw [one_lt_div h1mz]
        nlinarith
      have hzw2_lt1 : z * ω ^ 2 < 1 := by nlinarith
      linarith
    linarith
  · have hmul :
        (z / (1 - z)) * (1 / (1 - z) - (1 + z) * ω) ≤ ℓ * (1 / (1 - z) - (1 + z) * ω) :=
      mul_le_mul_of_nonpos_right hℓ_le (le_of_lt hcoef)
    have hbase :
        0 < z * (ω / (1 - z) - z * ω ^ 2) + (z / (1 - z)) * (1 / (1 - z) - (1 + z) * ω) := by
      have hrew :
          z * (ω / (1 - z) - z * ω ^ 2) + (z / (1 - z)) * (1 / (1 - z) - (1 + z) * ω) =
            (z / (1 - z) ^ 2) * (1 - (1 - z) * (z * ω) - (1 - z) ^ 2 * (z * ω ^ 2)) := by
        field_simp [ne_of_gt h1mz]
        ring
      rw [hrew]
      refine mul_pos (div_pos hz0 (sq_pos_of_pos h1mz)) ?_
      have h1 : (1 - z) * (z * ω) ≤ z * ω := mul_le_of_le_one_left (by positivity) (by linarith)
      have h2 : (1 - z) ^ 2 ≤ 1 := by nlinarith
      have h3 : (1 - z) ^ 2 * (z * ω ^ 2) ≤ z * ω ^ 2 :=
        mul_le_of_le_one_left (by positivity) h2
      linarith
    linarith

/-- Polynomial domination `A * B * C ≥ τ` on `[0, 1]^2` for `0 ≤ τ ≤ 1 / 2`
(`Sadhu–Ursin eq. 2.6`). -/
private lemma exampleFive_abc_ge_tau {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    τ ≤ (1 + τ * (1 - x) * (1 - y)) *
        (1 + τ * (1 - y) * (1 - 2 * x)) *
        (1 + τ * (1 - x) * (1 - 2 * y)) := by
  have hA : 1 ≤ 1 + τ * (1 - x) * (1 - y) := by
    have : 0 ≤ τ * (1 - x) * (1 - y) :=
      mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
    linarith
  rcases le_or_gt x (1 / 2) with hxl | hxh
  · rcases le_or_gt y (1 / 2) with hyl | hyh
    · have hB : 1 ≤ 1 + τ * (1 - y) * (1 - 2 * x) := by
        have : 0 ≤ τ * (1 - y) * (1 - 2 * x) :=
          mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hy1)) (by linarith)
        linarith
      have hC : 1 ≤ 1 + τ * (1 - x) * (1 - 2 * y) := by
        have : 0 ≤ τ * (1 - x) * (1 - 2 * y) :=
          mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hx1)) (by linarith)
        linarith
      have hBC : 1 ≤ (1 + τ * (1 - y) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * y)) :=
        one_le_mul_of_one_le_of_one_le hB hC
      have hABC : 1 ≤ (1 + τ * (1 - x) * (1 - y)) *
          ((1 + τ * (1 - y) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * y))) :=
        one_le_mul_of_one_le_of_one_le hA hBC
      linarith
    · have hB : 1 ≤ 1 + τ * (1 - y) * (1 - 2 * x) := by
        have : 0 ≤ τ * (1 - y) * (1 - 2 * x) :=
          mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hy1)) (by linarith)
        linarith
      have hC : 1 - τ ≤ 1 + τ * (1 - x) * (1 - 2 * y) := by
        have h1 : (1 - x) * (2 * y - 1) ≤ 1 :=
          mul_le_one₀ (by linarith) (by linarith) (by linarith)
        have h2 : τ * ((1 - x) * (2 * y - 1)) ≤ τ := mul_le_of_le_one_right hτ0 h1
        linarith
      have hAB : 1 ≤ (1 + τ * (1 - x) * (1 - y)) * (1 + τ * (1 - y) * (1 - 2 * x)) :=
        one_le_mul_of_one_le_of_one_le hA hB
      have h1mt : τ ≤ 1 - τ := by linarith
      have hC_nn : 0 ≤ 1 + τ * (1 - x) * (1 - 2 * y) := by linarith
      have hmul := le_mul_of_one_le_left hC_nn hAB
      linarith
  · rcases le_or_gt y (1 / 2) with hyl | hyh
    · have hB : 1 - τ ≤ 1 + τ * (1 - y) * (1 - 2 * x) := by
        have h1 : (1 - y) * (2 * x - 1) ≤ 1 :=
          mul_le_one₀ (by linarith) (by linarith) (by linarith)
        have h2 : τ * ((1 - y) * (2 * x - 1)) ≤ τ := mul_le_of_le_one_right hτ0 h1
        linarith
      have hC : 1 ≤ 1 + τ * (1 - x) * (1 - 2 * y) := by
        have : 0 ≤ τ * (1 - x) * (1 - 2 * y) :=
          mul_nonneg (mul_nonneg hτ0 (sub_nonneg.mpr hx1)) (by linarith)
        linarith
      have hB_nn : 0 ≤ 1 + τ * (1 - y) * (1 - 2 * x) := by linarith
      have hAB : 1 - τ ≤ (1 + τ * (1 - x) * (1 - y)) * (1 + τ * (1 - y) * (1 - 2 * x)) :=
        le_trans hB (le_mul_of_one_le_left hB_nn hA)
      have hABC : 1 - τ ≤ (1 + τ * (1 - x) * (1 - y)) * (1 + τ * (1 - y) * (1 - 2 * x)) *
          (1 + τ * (1 - x) * (1 - 2 * y)) :=
        le_trans hAB (le_mul_of_one_le_right (by linarith) hC)
      linarith
    · have hB : 3 / 4 ≤ 1 + τ * (1 - y) * (1 - 2 * x) := by
        have h1 : (1 - y) * (2 * x - 1) ≤ 1 / 2 := by nlinarith
        have h2 : τ * ((1 - y) * (2 * x - 1)) ≤ (1 / 2) * (1 / 2) :=
          mul_le_mul hτhalf h1 (by nlinarith) (by norm_num)
        linarith
      have hC : 3 / 4 ≤ 1 + τ * (1 - x) * (1 - 2 * y) := by
        have h1 : (1 - x) * (2 * y - 1) ≤ 1 / 2 := by nlinarith
        have h2 : τ * ((1 - x) * (2 * y - 1)) ≤ (1 / 2) * (1 / 2) :=
          mul_le_mul hτhalf h1 (by nlinarith) (by norm_num)
        linarith
      have hBC : (9 : ℝ) / 16 ≤
          (1 + τ * (1 - y) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * y)) := by
        nlinarith
      have hABC : (9 : ℝ) / 16 ≤
          (1 + τ * (1 - x) * (1 - y)) *
            ((1 + τ * (1 - y) * (1 - 2 * x)) * (1 + τ * (1 - x) * (1 - 2 * y))) :=
        le_trans hBC (le_mul_of_one_le_left (by linarith) hA)
      linarith

/-- Global log-supermodularity of `binEntropy (exampleFiveProb τ x y)` across `[0, 1]^2` for every
`0 ≤ τ ≤ 1 / 2` (covering both `τ = 0` and the exact ceiling-tangency parameter `liuTangencyTau`). -/
theorem binEntropy_exampleFiveProb_sq_ge {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    binEntropy (exampleFiveProb τ x x) * binEntropy (exampleFiveProb τ y y) ≤
      (binEntropy (exampleFiveProb τ x y)) ^ 2 := by
  have hτ1 : τ ≤ 1 := by linarith
  -- Boundary cases `x = 0`, `x = 1`, `y = 0`, `y = 1` hold immediately because one diagonal vanishes:
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hz : exampleFiveProb τ 0 0 = 0 := by simp [exampleFiveProb]
    rw [hz, binEntropy_zero, zero_mul]
    exact sq_nonneg _
  rcases eq_or_lt_of_le hx.2 with hx1' | hx1
  · subst hx1'
    have h1 : exampleFiveProb τ 1 1 = 1 := by simp [exampleFiveProb]
    rw [h1, binEntropy_one, zero_mul]
    exact sq_nonneg _
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hz : exampleFiveProb τ 0 0 = 0 := by simp [exampleFiveProb]
    rw [hz, binEntropy_zero, mul_zero]
    exact sq_nonneg _
  rcases eq_or_lt_of_le hy.2 with hy1' | hy1
  · subst hy1'
    have h1 : exampleFiveProb τ 1 1 = 1 := by simp [exampleFiveProb]
    rw [h1, binEntropy_one, mul_zero]
    exact sq_nonneg _
  -- Now `x, y ∈ Ioo 0 1`. Reduce by symmetry to `a ≤ b` in `Ioo 0 1`:
  suffices hord : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
      binEntropy (exampleFiveProb τ a a) * binEntropy (exampleFiveProb τ b b) ≤
        (binEntropy (exampleFiveProb τ a b)) ^ 2 by
    rcases le_total x y with hxy | hyx
    · exact hord hx0 hxy hy1
    · rw [mul_comm, exampleFiveProb_symm τ x y]
      exact hord hy0 hyx hx1
  intro a b ha0 hab hb1
  -- Define `L u v = ln (binEntropy (exampleFiveProb τ u v))` and its second partial `L₂ u v`:
  let L : ℝ → ℝ → ℝ := fun u v => Real.log (binEntropy (exampleFiveProb τ u v))
  let Iv : ℝ → ℝ → ℝ := fun u v => u * (1 + τ * (1 - u) * (1 - 2 * v))
  let L₂ : ℝ → ℝ → ℝ := fun u v =>
    let z := exampleFiveProb τ u v
    ((Real.log (1 - z) - Real.log z) / binEntropy z) * Iv u v
  have hd_Iv_wrt_v : ∀ u v : ℝ, HasDerivAt (fun t => exampleFiveProb τ u t) (Iv u v) v := by
    intro u v
    unfold exampleFiveProb Iv
    have d1 := hasDerivAt_id' v
    have d2 : HasDerivAt (fun t => 1 + τ * (1 - u) * (1 - t)) (-τ * (1 - u)) v := by
      have ds : HasDerivAt (fun t => 1 - t) (-1) v := by
        have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)
        convert h using 1; ring
      have dm := (hasDerivAt_const v (1 : ℝ)).add (ds.const_mul (τ * (1 - u)))
      convert dm using 1; ring
    have dmul := (d1.const_mul u).mul d2
    convert dmul using 1
    ring
  have hd_Iu_wrt_u : ∀ u v : ℝ, HasDerivAt (fun s => exampleFiveProb τ s v) (Iv v u) u := by
    intro u v
    have hfun : (fun s => exampleFiveProb τ s v) = (fun s => exampleFiveProb τ v s) := by
      ext s; exact exampleFiveProb_symm τ s v
    rw [hfun]
    exact hd_Iv_wrt_v v u
  have hd_L_v : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => L u t) (L₂ u v) v := by
    intro u hu v hv
    have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 hu hv
    have hH_pos : 0 < binEntropy (exampleFiveProb τ u v) := binEntropy_pos hz.1 hz.2
    have hdH := HasDerivAt.comp (f := fun t : ℝ => exampleFiveProb τ u t) v
      (hasDerivAt_binEntropy hz.1 hz.2) (hd_Iv_wrt_v u v)
    have hdL := hdH.log (ne_of_gt hH_pos)
    convert hdL using 1
    dsimp [L₂]
    ring
  have hd_L_diag : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => L t t) (2 * L₂ v v) v := by
    intro v hv
    have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 hv hv
    have hH_pos : 0 < binEntropy (exampleFiveProb τ v v) := binEntropy_pos hz.1 hz.2
    have hd_diag_prob : HasDerivAt (fun t => exampleFiveProb τ t t) (2 * Iv v v) v := by
      have hfun : (fun t => exampleFiveProb τ t t) =
          (fun t => t ^ 2 * (1 + τ * (1 - t) ^ 2)) := by
        ext t; unfold exampleFiveProb; ring
      rw [hfun]
      have d1 := hasDerivAt_pow 2 v
      have d2 : HasDerivAt (fun t => 1 + τ * (1 - t) ^ 2) (-2 * τ * (1 - v)) v := by
        have ds : HasDerivAt (fun t => 1 - t) (-1) v := by
          have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)
          convert h using 1; ring
        have dp := (HasDerivAt.comp (f := fun t : ℝ => 1 - t) v
          (hasDerivAt_pow 2 (1 - v)) ds).const_mul τ
        have da := (hasDerivAt_const v (1 : ℝ)).add dp
        convert da using 1; ring
      have dm := d1.mul d2
      convert dm using 1
      dsimp [Iv]
      ring
    have hdH := HasDerivAt.comp (f := fun t : ℝ => exampleFiveProb τ t t) v
      (hasDerivAt_binEntropy hz.1 hz.2) hd_diag_prob
    have hdL := hdH.log (ne_of_gt hH_pos)
    convert hdL using 1
    dsimp [L₂]
    ring
  -- Key antitone lemma: for fixed `v ∈ Ioo 0 1`, `u ↦ L₂ u v` has derivative `≤ 0` on `Ioo 0 1`!
  have hanti_L₂ : ∀ v ∈ Ioo (0 : ℝ) 1, AntitoneOn (fun u => L₂ u v) (Icc a v) := by
    intro v hv
    by_cases hav : a ≤ v
    · have hderiv_L₂ : ∀ u ∈ Ioo (0 : ℝ) 1,
          ∃ d ≤ 0, HasDerivAt (fun s => L₂ s v) d u := by
        intro u hu
        let z := exampleFiveProb τ u v
        have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 hu hv
        have hH_pos : 0 < binEntropy z := binEntropy_pos hz.1 hz.2
        let ω := Real.log (1 - z) - Real.log z
        let Hpp := -(1 / (z * (1 - z)))
        let Iuv : ℝ := 1 + τ * (1 - 2 * u) * (1 - 2 * v)
        have hd_omega_z : HasDerivAt (fun w => Real.log (1 - w) - Real.log w) Hpp z := by
          have dsub : HasDerivAt (fun w => 1 - w) (-1) z := by
            have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
            convert h using 1; ring
          have d1 := dsub.log (ne_of_gt (sub_pos.mpr hz.2))
          have d2 := Real.hasDerivAt_log (ne_of_gt hz.1)
          convert d1.sub d2 using 1
          dsimp [Hpp]
          have hz_ne : z ≠ 0 := ne_of_gt hz.1
          have h1mz_ne : 1 - z ≠ 0 := ne_of_gt (sub_pos.mpr hz.2)
          field_simp [hz_ne, h1mz_ne]
          ring
        have hd_quot_z : HasDerivAt
            (fun w => (Real.log (1 - w) - Real.log w) / binEntropy w)
            ((Hpp * binEntropy z - ω ^ 2) / (binEntropy z) ^ 2) z := by
          have hdq := hd_omega_z.div (hasDerivAt_binEntropy hz.1 hz.2) (ne_of_gt hH_pos)
          convert hdq using 1
          dsimp [ω]
          ring
        have hd_quot_u := HasDerivAt.comp (f := fun s : ℝ => exampleFiveProb τ s v) u
          hd_quot_z (hd_Iu_wrt_u u v)
        have hd_Iv_u : HasDerivAt (fun s => Iv s v) Iuv u := by
          have hfun : (fun s => Iv s v) =
              (fun s => (1 + τ * (1 - 2 * v)) * s - τ * (1 - 2 * v) * s ^ 2) := by
            ext s; dsimp [Iv]; ring
          rw [hfun]
          have d1 := (hasDerivAt_id' u).const_mul (1 + τ * (1 - 2 * v))
          have d2 := (hasDerivAt_pow 2 u).const_mul (τ * (1 - 2 * v))
          convert d1.sub d2 using 1
          dsimp [Iuv]
          ring
        have hd_prod := hd_quot_u.mul hd_Iv_u
        refine ⟨_, ?_, hd_prod⟩
        -- Prove the derivative `≤ 0`!
        have hIu_pos : 0 < Iv v u := by
          dsimp [Iv]
          have h1 : -(1 / 2 : ℝ) < τ * (1 - v) * (1 - 2 * u) := by
            have habs : (1 - v) * (2 * u - 1) < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
            nlinarith
          exact mul_pos hv.1 (by linarith)
        have hIv_pos : 0 < Iv u v := by
          dsimp [Iv]
          have h1 : -(1 / 2 : ℝ) < τ * (1 - u) * (1 - 2 * v) := by
            have habs : (1 - u) * (2 * v - 1) < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
            nlinarith
          exact mul_pos hu.1 (by linarith)
        have hIuv_pos : 0 < Iuv := by
          dsimp [Iuv]
          have h1 : -(1 : ℝ) < (1 - 2 * u) * (1 - 2 * v) := by nlinarith [hu.1, hu.2, hv.1, hv.2]
          nlinarith
        have hrew_d :
            (Hpp * binEntropy z - ω ^ 2) / binEntropy z ^ 2 * Iv v u * Iv u v +
                ω / binEntropy z * Iuv =
              ((Hpp * binEntropy z - ω ^ 2) * (Iv v u * Iv u v) +
                ω * binEntropy z * Iuv) / (binEntropy z) ^ 2 := by
          field_simp [ne_of_gt hH_pos]
          ring
        rw [hrew_d]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        rcases lt_or_ge z (1 / 2) with hz_low | hz_high
        · -- Case `0 < z < 1 / 2`: combine `exampleFive_abc_ge_tau` with `log_binEntropy_curvature_nonpos`!
          have hω_pos : 0 < ω := by
            dsimp [ω]; rw [sub_pos]; exact Real.log_lt_log hz.1 (by linarith)
          have habc := exampleFive_abc_ge_tau hτ0 hτhalf
            (le_of_lt hu.1) (le_of_lt hu.2) (le_of_lt hv.1) (le_of_lt hv.2)
          have hpoly_id : z * Iuv - Iv v u * Iv u v = τ * u ^ 2 * v ^ 2 := by
            dsimp [z, exampleFiveProb, Iuv, Iv]
            ring
          have hprod_abc :
              (1 + τ * (1 - u) * (1 - v)) *
                (1 + τ * (1 - v) * (1 - 2 * u)) *
                (1 + τ * (1 - u) * (1 - 2 * v)) * (u ^ 2 * v ^ 2) =
              z * (Iv v u * Iv u v) := by
            dsimp [z, exampleFiveProb, Iv]
            ring
          have hIz_le : z * Iuv ≤ (1 + z) * (Iv v u * Iv u v) := by
            have hm := mul_le_mul_of_nonneg_right habc (by positivity : 0 ≤ u ^ 2 * v ^ 2)
            rw [hprod_abc] at hm
            linarith
          have hcurv := log_binEntropy_curvature_nonpos hz.1 hz_low
          dsimp only at hcurv
          have hcurv_eq :
              z * (Hpp * binEntropy z - ω ^ 2) + (1 + z) * ω * binEntropy z =
                -(binEntropy z / (1 - z)) - z * ω ^ 2 + (1 + z) * ω * binEntropy z := by
            dsimp [Hpp]
            have hz_ne : z ≠ 0 := ne_of_gt hz.1
            have h1mz_ne : 1 - z ≠ 0 := ne_of_gt (sub_pos.mpr hz.2)
            field_simp [hz_ne, h1mz_ne]
            ring
          have hmul_z :
              z * ((Hpp * binEntropy z - ω ^ 2) * (Iv v u * Iv u v) + ω * binEntropy z * Iuv) ≤
                (Iv v u * Iv u v) *
                  (z * (Hpp * binEntropy z - ω ^ 2) + (1 + z) * ω * binEntropy z) := by
            have hωH_pos : 0 < ω * binEntropy z := mul_pos hω_pos hH_pos
            nlinarith
          rw [hcurv_eq] at hmul_z
          have hrhs_np :
              (Iv v u * Iv u v) *
                (-(binEntropy z / (1 - z)) - z * ω ^ 2 + (1 + z) * ω * binEntropy z) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hIu_pos hIv_pos)) hcurv
          have hprod_np :
              z * ((Hpp * binEntropy z - ω ^ 2) * (Iv v u * Iv u v) +
                ω * binEntropy z * Iuv) ≤ 0 := le_trans hmul_z hrhs_np
          exact nonpos_of_mul_nonpos_right hprod_np hz.1
        · -- Case `1 / 2 ≤ z < 1`: `ω ≤ 0` and `Hpp < 0`!
          have hω_np : ω ≤ 0 := by
            dsimp [ω]
            rw [sub_nonpos]
            exact Real.log_le_log (sub_pos.mpr hz.2) (by linarith)
          have hHpp_neg : Hpp < 0 := by
            dsimp [Hpp]
            have hden : 0 < z * (1 - z) := mul_pos hz.1 (sub_pos.mpr hz.2)
            linarith [div_pos one_pos hden]
          have hterm1 : (Hpp * binEntropy z - ω ^ 2) * (Iv v u * Iv u v) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ω])
              (le_of_lt (mul_pos hIu_pos hIv_pos))
          have hterm2 : ω * binEntropy z * Iuv ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hω_np (le_of_lt hH_pos))
              (le_of_lt hIuv_pos)
          linarith
      refine antitoneOn_of_deriv_nonpos (convex_Icc a v) ?_ ?_ ?_
      · intro u hu
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 hu.1, lt_of_le_of_lt hu.2 hv.2⟩
        rcases hderiv_L₂ u hu_oo with ⟨_, _, hd⟩
        exact hd.continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hu.1, lt_trans hu.2 hv.2⟩
        rcases hderiv_L₂ u hu_oo with ⟨_, _, hd⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_oo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hu.1, lt_trans hu.2 hv.2⟩
        rcases hderiv_L₂ u hu_oo with ⟨d, hd_np, hd⟩
        rw [hd.deriv]
        exact hd_np
    · push Not at hav
      intro u hu
      exfalso
      linarith [hu.1, hu.2]
  -- Now `Δ v = 2 * L a v - L a a - L v v` is monotone on `[a, b]` with `Δ a = 0`!
  let Δ : ℝ → ℝ := fun v => 2 * L a v - L a a - L v v
  have hd_Δ : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt Δ (2 * (L₂ a v - L₂ v v)) v := by
    intro v hv
    have d1 := ((hd_L_v a ⟨ha0, lt_of_le_of_lt hab hb1⟩ v hv).const_mul 2).sub
      (hasDerivAt_const v (L a a))
    have d2 := d1.sub (hd_L_diag v hv)
    convert d2 using 1
    ring
  have hmono_Δ : MonotoneOn Δ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro v hv
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 hv.1, lt_of_le_of_lt hv.2 hb1⟩
      exact (hd_Δ v hv_oo).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hv.1, lt_trans hv.2 hb1⟩
      exact (hd_Δ v hv_oo).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hv.1, lt_trans hv.2 hb1⟩
      rw [(hd_Δ v hv_oo).deriv]
      have hle := hanti_L₂ v hv_oo ⟨le_refl a, le_of_lt hv.1⟩ ⟨le_of_lt hv.1, le_refl v⟩
        (le_of_lt hv.1)
      dsimp only at hle
      linarith
  have hΔa : Δ a = 0 := by dsimp [Δ]; ring
  have hΔb : Δ a ≤ Δ b := hmono_Δ ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  rw [hΔa] at hΔb
  dsimp [Δ, L] at hΔb
  have hHa : 0 < binEntropy (exampleFiveProb τ a a) := by
    have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 ⟨ha0, lt_of_le_of_lt hab hb1⟩ ⟨ha0, lt_of_le_of_lt hab hb1⟩
    exact binEntropy_pos hz.1 hz.2
  have hHb : 0 < binEntropy (exampleFiveProb τ b b) := by
    have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 ⟨lt_of_lt_of_le ha0 hab, hb1⟩ ⟨lt_of_lt_of_le ha0 hab, hb1⟩
    exact binEntropy_pos hz.1 hz.2
  have hHab : 0 < binEntropy (exampleFiveProb τ a b) := by
    have hz := exampleFiveProb_mem_Ioo hτ0 hτ1 ⟨ha0, lt_of_le_of_lt hab hb1⟩ ⟨lt_of_lt_of_le ha0 hab, hb1⟩
    exact binEntropy_pos hz.1 hz.2
  have hlog_le :
      Real.log (binEntropy (exampleFiveProb τ a a) * binEntropy (exampleFiveProb τ b b)) ≤
        Real.log ((binEntropy (exampleFiveProb τ a b)) ^ 2) := by
    rw [Real.log_mul (ne_of_gt hHa) (ne_of_gt hHb), Real.log_pow]
    push_cast
    linarith
  exact (Real.log_le_log_iff (mul_pos hHa hHb) (sq_pos_of_pos hHab)).mp hlog_le

/-- Square-root product minorant corollary of `binEntropy_exampleFiveProb_sq_ge`. -/
lemma sqrt_binEntropy_exampleFiveProb_le {τ x y : ℝ} (hτ0 : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (binEntropy (exampleFiveProb τ x x)) *
        Real.sqrt (binEntropy (exampleFiveProb τ y y)) ≤
      binEntropy (exampleFiveProb τ x y) := by
  have hsq := binEntropy_exampleFiveProb_sq_ge hτ0 hτhalf hx hy
  have hxy := exampleFiveProb_mem_Icc hτ0 (by linarith) hx hy
  have hnn := binEntropy_nonneg hxy.1 hxy.2
  rw [← Real.sqrt_mul (binEntropy_nonneg
    (exampleFiveProb_mem_Icc hτ0 (by linarith) hx hx).1
    (exampleFiveProb_mem_Icc hτ0 (by linarith) hx hx).2)]
  calc
    Real.sqrt (binEntropy (exampleFiveProb τ x x) * binEntropy (exampleFiveProb τ y y))
        ≤ Real.sqrt ((binEntropy (exampleFiveProb τ x y)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = binEntropy (exampleFiveProb τ x y) := Real.sqrt_sq hnn


/-! ### Section 2: Finitary fair-sign `C_3` sequential coupling and zero-penalty finite-family reduction -/

/-- Element frequency `|{A ∈ ℱ | a ∈ A}| / |ℱ|` in a finite set family `ℱ`. -/
noncomputable def elemFreq {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (a : α) : ℝ :=
  ((ℱ.filter (fun A => a ∈ A)).card : ℝ) / (ℱ.card : ℝ)

/-- A finite set family `ℱ` is union-closed if `A ∪ B ∈ ℱ` for all `A, B ∈ ℱ`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ

lemma biUnion_nonempty_of_two_le_card {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hcard : 2 ≤ ℱ.card) :
    (ℱ.biUnion id).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : ℱ ⊆ {∅} := by
    intro A hA
    rw [Finset.mem_singleton]
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have hmem : a ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty a hmem
  have hle : ℱ.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
  omega

private lemma card_filter_add_not {γ : Type*} (s : Finset γ) (p : γ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma negMulLog_split_binEntropy {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.negMulLog (p * r) + Real.negMulLog (p * (1 - r)) - Real.negMulLog p =
      p * binEntropy r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp
  · rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · simp
    · simp only [Real.negMulLog, binEntropy]
      rw [Real.log_mul (ne_of_gt hp) (ne_of_gt hr0'),
        Real.log_mul (ne_of_gt hp) (ne_of_gt (sub_pos.mpr hr1'))]
      ring

private lemma powerset_insert_eq_union {α : Type*} [DecidableEq α]
    {S' : Finset α} {e : α} (he : e ∉ S') :
    (insert e S').powerset = S'.powerset ∪ S'.powerset.image (insert e) ∧
      Disjoint S'.powerset (S'.powerset.image (insert e)) ∧
      Set.InjOn (insert e) (S'.powerset : Set (Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext R
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hR
      by_cases heR : e ∈ R
      · refine Or.inr ⟨R.erase e, ?_, Finset.insert_erase heR⟩
        intro a ha
        have hne : a ≠ e := (Finset.mem_erase.mp ha).1
        have ha_mem : a ∈ insert e S' := hR (Finset.mem_erase.mp ha).2
        exact (Finset.mem_insert.mp ha_mem).resolve_left hne
      · refine Or.inl (fun a ha => ?_)
        rcases Finset.mem_insert.mp (hR ha) with rfl | haS
        · exact absurd ha heR
        · exact haS
    · rintro (hR | ⟨P, hP, rfl⟩)
      · exact Finset.Subset.trans hR (Finset.subset_insert e S')
      · exact Finset.insert_subset_insert e hP
  · rw [Finset.disjoint_left]
    intro R hR1 hR2
    rcases Finset.mem_image.mp hR2 with ⟨P, _, rfl⟩
    exact he (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self e P))
  · intro P₁ hP₁ P₂ hP₂ heq
    have he1 : e ∉ P₁ := fun h => he (Finset.mem_powerset.mp hP₁ h)
    have he2 : e ∉ P₂ := fun h => he (Finset.mem_powerset.mp hP₂ h)
    rw [← Finset.erase_insert he1, ← Finset.erase_insert he2, heq]

private lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {S' : Finset α} {e : α} (he : e ∉ S') (f : Finset α → β) :
    ∑ R ∈ (insert e S').powerset, f R = ∑ P ∈ S'.powerset, (f P + f (insert e P)) := by
  rcases powerset_insert_eq_union he with ⟨heq, hdisj, hinj⟩
  rw [heq, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

/-- Uniform probability `|{A ∈ ℱ | A ∩ S = P}| / |ℱ|` of prefix `P` on `S`. -/
private noncomputable def prefixMass {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S P : Finset α) : ℝ :=
  ((ℱ.filter (fun A => A ∩ S = P)).card : ℝ) / (ℱ.card : ℝ)

/-- Conditional probability `Pr[e ∉ A | A ∩ S' = P]` for uniform `A ∈ ℱ`. -/
private noncomputable def condAbsent {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S' : Finset α) (e : α) (P : Finset α) : ℝ :=
  if (ℱ.filter (fun A => A ∩ S' = P)).card = 0 then 0
  else
    ((ℱ.filter (fun A => A ∩ S' = P ∧ e ∉ A)).card : ℝ) /
      ((ℱ.filter (fun A => A ∩ S' = P)).card : ℝ)

private lemma prefixMass_nonneg {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S P : Finset α) : 0 ≤ prefixMass ℱ S P := by
  unfold prefixMass
  positivity

private lemma condAbsent_mem_Icc {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S' : Finset α) (e : α) (P : Finset α) :
    condAbsent ℱ S' e P ∈ Icc (0 : ℝ) 1 := by
  unfold condAbsent
  split_ifs with h0
  · exact ⟨le_refl 0, zero_le_one⟩
  · have hpos : (0 : ℝ) < ((ℱ.filter (fun A => A ∩ S' = P)).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
    have hsub :
        ℱ.filter (fun A => A ∩ S' = P ∧ e ∉ A) ⊆ ℱ.filter (fun A => A ∩ S' = P) :=
      fun A hA => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.1⟩
    exact_mod_cast Finset.card_le_card hsub

private lemma sum_prefixMass {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (S : Finset α) :
    ∑ P ∈ S.powerset, prefixMass ℱ S P = 1 := by
  unfold prefixMass
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hpart : ℱ = S.powerset.biUnion (fun P => ℱ.filter (fun A => A ∩ S = P)) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hA => ⟨A ∩ S, Finset.inter_subset_right, hA, rfl⟩, fun ⟨_, _, hA, _⟩ => hA⟩
  have hdisj :
      (S.powerset : Set (Finset α)).PairwiseDisjoint
        (fun P => ℱ.filter (fun A => A ∩ S = P)) := by
    intro P₁ _ P₂ _ hneP
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    exact hneP ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2)
  have hcard : ℱ.card = ∑ P ∈ S.powerset, (ℱ.filter (fun A => A ∩ S = P)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← hcard]
  exact mul_inv_cancel₀ hF_ne

private lemma prefixMass_insert_split {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) {S' : Finset α} {e : α} (he : e ∉ S')
    {P : Finset α} (hP : P ∈ S'.powerset) :
    prefixMass ℱ (insert e S') P = prefixMass ℱ S' P * condAbsent ℱ S' e P ∧
      prefixMass ℱ (insert e S') (insert e P) =
        prefixMass ℱ S' P * (1 - condAbsent ℱ S' e P) := by
  have heP : e ∉ P := fun hm => he (Finset.mem_powerset.mp hP hm)
  have hfilt_abs :
      ℱ.filter (fun A => A ∩ insert e S' = P) =
        ℱ.filter (fun A => A ∩ S' = P ∧ e ∉ A) := by
    ext A
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hA, heq⟩
      have heA : e ∉ A := by
        intro hm
        have : e ∈ A ∩ insert e S' := Finset.mem_inter.mpr ⟨hm, Finset.mem_insert_self e S'⟩
        rw [heq] at this
        exact heP this
      refine ⟨hA, ?_, heA⟩
      ext a
      by_cases hae : a = e
      · subst hae; simp [heA, heP]
      · have : a ∈ A ∩ S' ↔ a ∈ A ∩ insert e S' := by simp [Finset.mem_insert, hae]
        rw [this, heq]
    · rintro ⟨hA, heq, heA⟩
      refine ⟨hA, ?_⟩
      ext a
      by_cases hae : a = e
      · subst hae; simp [heA, heP]
      · have : a ∈ A ∩ insert e S' ↔ a ∈ A ∩ S' := by simp [Finset.mem_insert, hae]
        rw [this, heq]
  have hfilt_pres :
      ℱ.filter (fun A => A ∩ insert e S' = insert e P) =
        ℱ.filter (fun A => A ∩ S' = P ∧ e ∈ A) := by
    ext A
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hA, heq⟩
      have heA : e ∈ A := by
        have : e ∈ A ∩ insert e S' := by rw [heq]; exact Finset.mem_insert_self e P
        exact (Finset.mem_inter.mp this).1
      refine ⟨hA, ?_, heA⟩
      ext a
      by_cases hae : a = e
      · subst hae; simp [he, heP]
      · have h1 : a ∈ A ∩ S' ↔ a ∈ A ∩ insert e S' := by simp [Finset.mem_insert, hae]
        rw [h1, heq, Finset.mem_insert, or_iff_right hae]
    · rintro ⟨hA, heq, heA⟩
      refine ⟨hA, ?_⟩
      ext a
      by_cases hae : a = e
      · subst hae; simp [heA]
      · have h1 : a ∈ A ∩ insert e S' ↔ a ∈ A ∩ S' := by simp [Finset.mem_insert, hae]
        rw [h1, heq, Finset.mem_insert, or_iff_right hae]
  unfold prefixMass condAbsent
  rw [hfilt_abs, hfilt_pres]
  let FP := ℱ.filter (fun A => A ∩ S' = P)
  let FP0 := ℱ.filter (fun A => A ∩ S' = P ∧ e ∉ A)
  let FP1 := ℱ.filter (fun A => A ∩ S' = P ∧ e ∈ A)
  have hpart : FP0.card + FP1.card = FP.card := by
    have h0 : FP0 = FP.filter (fun A => e ∉ A) := by ext A; simp [FP0, FP, and_assoc]
    have h1 : FP1 = FP.filter (fun A => e ∈ A) := by ext A; simp [FP1, FP, and_assoc]
    rw [h0, h1, add_comm]
    exact card_filter_add_not FP (fun A => e ∈ A)
  split_ifs with h0
  · have h0' : FP0.card = 0 := by omega
    have h1' : FP1.card = 0 := by omega
    change ((FP0.card : ℝ) / (ℱ.card : ℝ) = ((FP.card : ℝ) / (ℱ.card : ℝ)) * 0) ∧
      ((FP1.card : ℝ) / (ℱ.card : ℝ) = ((FP.card : ℝ) / (ℱ.card : ℝ)) * (1 - 0))
    simp [h0, h0', h1']
  · have hFP_ne : (FP.card : ℝ) ≠ 0 := by exact_mod_cast h0
    have h1cast : (FP1.card : ℝ) = (FP.card : ℝ) - (FP0.card : ℝ) := by
      have : (FP0.card : ℝ) + (FP1.card : ℝ) = (FP.card : ℝ) := by exact_mod_cast hpart
      linarith
    change ((FP0.card : ℝ) / (ℱ.card : ℝ) =
        ((FP.card : ℝ) / (ℱ.card : ℝ)) * ((FP0.card : ℝ) / (FP.card : ℝ))) ∧
      ((FP1.card : ℝ) / (ℱ.card : ℝ) =
        ((FP.card : ℝ) / (ℱ.card : ℝ)) * (1 - (FP0.card : ℝ) / (FP.card : ℝ)))
    constructor
    · rw [div_mul_div_cancel₀' hFP_ne]
    · rw [h1cast]
      have hsub : 1 - (FP0.card : ℝ) / (FP.card : ℝ) =
          ((FP.card : ℝ) - (FP0.card : ℝ)) / (FP.card : ℝ) := by
        field_simp [hFP_ne]
      rw [hsub, div_mul_div_cancel₀' hFP_ne]

private lemma sum_prefixMass_mul_condAbsent {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    {S' : Finset α} {e : α} (he : e ∉ S') :
    ∑ P ∈ S'.powerset, prefixMass ℱ S' P * condAbsent ℱ S' e P = 1 - elemFreq ℱ e := by
  have hcongr :
      ∑ P ∈ S'.powerset, prefixMass ℱ S' P * condAbsent ℱ S' e P =
        ∑ P ∈ S'.powerset, prefixMass ℱ (insert e S') P :=
    Finset.sum_congr rfl (fun P hP => (prefixMass_insert_split ℱ he hP).1.symm)
  rw [hcongr]
  unfold prefixMass elemFreq
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hpart_abs :
      ℱ.filter (fun A => e ∉ A) =
        S'.powerset.biUnion (fun P => ℱ.filter (fun A => A ∩ insert e S' = P)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨hA, heA⟩
      refine ⟨A ∩ S', Finset.inter_subset_right, hA, ?_⟩
      ext a
      by_cases hae : a = e
      · subst hae; simp [heA, he]
      · simp [Finset.mem_insert, hae]
    · rintro ⟨P, hPS, hA, heq⟩
      refine ⟨hA, fun heA => he (hPS ?_)⟩
      rw [← heq]
      exact Finset.mem_inter.mpr ⟨heA, Finset.mem_insert_self e S'⟩
  have hdisj :
      (S'.powerset : Set (Finset α)).PairwiseDisjoint
        (fun P => ℱ.filter (fun A => A ∩ insert e S' = P)) := by
    intro P₁ _ P₂ _ hneP
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    exact hneP ((Finset.mem_filter.mp hA1).2.symm.trans (Finset.mem_filter.mp hA2).2)
  have hcard_abs :
      (ℱ.filter (fun A => e ∉ A)).card =
        ∑ P ∈ S'.powerset, (ℱ.filter (fun A => A ∩ insert e S' = P)).card := by
    conv_lhs => rw [hpart_abs]
    exact Finset.card_biUnion hdisj
  have htot := card_filter_add_not ℱ (fun A => e ∈ A)
  have hcast : ((ℱ.filter (fun A => e ∉ A)).card : ℝ) =
      (ℱ.card : ℝ) - ((ℱ.filter (fun A => e ∈ A)).card : ℝ) := by
    have : ((ℱ.filter (fun A => e ∈ A)).card : ℝ) +
        ((ℱ.filter (fun A => e ∉ A)).card : ℝ) = (ℱ.card : ℝ) := by exact_mod_cast htot
    linarith
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ← hcard_abs, hcast]
  field_simp [hF_ne]

/-- Packaging `(S'.powerset, prefixMass ℱ S', condAbsent ℱ S' e)` as a `FiniteProbLaw`. -/
private noncomputable def stepProbLaw {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (S' : Finset α) (e : α) :
    FiniteProbLaw (Fintype.card ↥(S'.powerset)) where
  w := fun i => prefixMass ℱ S' ((Fintype.equivFin ↥(S'.powerset)).symm i).1
  val := fun i => condAbsent ℱ S' e ((Fintype.equivFin ↥(S'.powerset)).symm i).1
  w_nonneg := fun i => prefixMass_nonneg ℱ S' _
  sum_w := by
    let ev := (Fintype.equivFin ↥(S'.powerset)).symm
    rw [Fintype.sum_equiv ev _ (fun x : ↥(S'.powerset) => prefixMass ℱ S' x.1) (fun _ => rfl)]
    rw [Finset.univ_eq_attach, Finset.sum_attach S'.powerset (prefixMass ℱ S')]
    exact sum_prefixMass hne S'
  val_mem := fun i => condAbsent_mem_Icc ℱ S' e _

private lemma sum_stepProbLaw_eq {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (S' : Finset α) (e : α)
    (g : Finset α → ℝ) :
    ∑ i : Fin (Fintype.card ↥(S'.powerset)),
        g ((Fintype.equivFin ↥(S'.powerset)).symm i).1 =
      ∑ P ∈ S'.powerset, g P := by
  let ev := (Fintype.equivFin ↥(S'.powerset)).symm
  rw [Fintype.sum_equiv ev _ (fun x : ↥(S'.powerset) => g x.1) (fun _ => rfl)]
  rw [Finset.univ_eq_attach, Finset.sum_attach S'.powerset g]

private lemma stepProbLaw_mean {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    {S' : Finset α} {e : α} (he : e ∉ S') :
    (stepProbLaw hne S' e).mean = 1 - elemFreq ℱ e := by
  unfold FiniteProbLaw.mean stepProbLaw
  dsimp only
  rw [sum_stepProbLaw_eq hne S' e (fun P => prefixMass ℱ S' P * condAbsent ℱ S' e P)]
  exact sum_prefixMass_mul_condAbsent hne he

private lemma stepProbLaw_expectedEntropy {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (S' : Finset α) (e : α) :
    (stepProbLaw hne S' e).expectedEntropy =
      ∑ P ∈ S'.powerset, prefixMass ℱ S' P * binEntropy (condAbsent ℱ S' e P) := by
  unfold FiniteProbLaw.expectedEntropy stepProbLaw
  dsimp only
  exact sum_stepProbLaw_eq hne S' e (fun P => prefixMass ℱ S' P * binEntropy (condAbsent ℱ S' e P))

/-- Single-set prefix Shannon entropy `H(A ∩ S)` for uniform `A ∈ ℱ`. -/
private noncomputable def singlePrefixEntropy {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S : Finset α) : ℝ :=
  ∑ P ∈ S.powerset, Real.negMulLog (prefixMass ℱ S P)

private lemma singlePrefixEntropy_empty {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) :
    singlePrefixEntropy ℱ ∅ = 0 := by
  unfold singlePrefixEntropy prefixMass
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  simp [Finset.filter_true_of_mem, div_self hF_ne]

private lemma singlePrefixEntropy_biUnion {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) :
    singlePrefixEntropy ℱ (ℱ.biUnion id) = Real.log (ℱ.card : ℝ) := by
  let U := ℱ.biUnion id
  have hinter : ∀ A ∈ ℱ, A ∩ U = A := by
    intro A hA
    exact Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem id hA)
  have hsub : ℱ ⊆ U.powerset := fun A hA =>
    Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hA)
  unfold singlePrefixEntropy
  change ∑ P ∈ U.powerset, Real.negMulLog (prefixMass ℱ U P) = _
  rw [← Finset.sum_subset hsub]
  · have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
    have hF_ne : (ℱ.card : ℝ) ≠ 0 := ne_of_gt hF_pos
    have hterm : ∀ P ∈ ℱ,
        Real.negMulLog (prefixMass ℱ U P) = Real.log (ℱ.card : ℝ) / (ℱ.card : ℝ) := by
      intro P hP
      have hfilt : ℱ.filter (fun A => A ∩ U = P) = {P} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hA, heq⟩ => by rwa [hinter A hA] at heq,
          fun rfl => ⟨hP, hinter A hP⟩⟩
      unfold prefixMass
      rw [hfilt, Finset.card_singleton, Nat.cast_one, Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp [hF_ne]
  · intro P _ hP_not
    have hfilt : ℱ.filter (fun A => A ∩ U = P) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA heq
      rw [hinter A hA] at heq
      exact hP_not (heq ▸ hA)
    unfold prefixMass
    simp [hfilt]

private lemma singlePrefixEntropy_insert_sub {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    {S' : Finset α} {e : α} (he : e ∉ S') :
    singlePrefixEntropy ℱ (insert e S') - singlePrefixEntropy ℱ S' =
      (stepProbLaw hne S' e).expectedEntropy := by
  rw [stepProbLaw_expectedEntropy]
  unfold singlePrefixEntropy
  rw [sum_powerset_insert he, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rcases prefixMass_insert_split ℱ he hP with ⟨h1, h2⟩
  rw [h1, h2]
  rcases eq_or_lt_of_le (prefixMass_nonneg ℱ S' P) with hp0 | hp_pos
  · simp [← hp0]
  · have hrc := condAbsent_mem_Icc ℱ S' e P
    exact negMulLog_split_binEntropy hp_pos hrc.1 hrc.2

/-- Uniform-weight finite symmetric product decomposition (`C_3`) on the prefix distribution of `ℱ`
restricted to `S`. -/
private structure PrefixCThree {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (S : Finset α) where
  ι : Type
  instFintype : Fintype ι
  hcard_pos : 0 < @Fintype.card ι instFintype
  Q : ι → Finset α → ℝ
  Q_nonneg : ∀ c : ι, ∀ P : Finset α, 0 ≤ Q c P
  sum_Q : ∀ c : ι, ∑ P ∈ S.powerset, Q c P = 1
  marginal : ∀ P ∈ S.powerset,
    (@Finset.sum ι ℝ _ (@Finset.univ ι instFintype) (fun c => Q c P)) /
      ((@Fintype.card ι instFintype : ℕ) : ℝ) = prefixMass ℱ S P

attribute [instance] PrefixCThree.instFintype

namespace PrefixCThree

/-- Joint prefix probability `W(P₁, P₂) = (1 / |ι|) ∑_c Q_c(P₁) Q_c(P₂)`. -/
private noncomputable def W {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) (P₁ P₂ : Finset α) : ℝ :=
  (∑ c : C.ι, C.Q c P₁ * C.Q c P₂) / (Fintype.card C.ι : ℝ)

/-- Induced probability of union prefix `R = (A ∪ B) ∩ S`. -/
private noncomputable def uMass {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) (R : Finset α) : ℝ :=
  ∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset, if P₁ ∪ P₂ = R then C.W P₁ P₂ else 0

/-- Shannon entropy of the induced union prefix `(A ∪ B) ∩ S`. -/
private noncomputable def unionEntropy {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S : Finset α} (C : PrefixCThree ℱ S) : ℝ :=
  ∑ R ∈ S.powerset, Real.negMulLog (C.uMass R)

private lemma W_nonneg {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) (P₁ P₂ : Finset α) : 0 ≤ C.W P₁ P₂ := by
  unfold W
  refine div_nonneg (Finset.sum_nonneg (fun c _ => mul_nonneg (C.Q_nonneg c P₁) (C.Q_nonneg c P₂))) ?_
  positivity

private lemma sum_W {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) :
    ∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset, C.W P₁ P₂ = 1 := by
  unfold W
  have hcard_ne : (Fintype.card C.ι : ℝ) ≠ 0 := by exact_mod_cast C.hcard_pos.ne'
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hswap :
      (∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset, ∑ c : C.ι, C.Q c P₁ * C.Q c P₂) =
        ∑ c : C.ι, (∑ P₁ ∈ S.powerset, C.Q c P₁) * (∑ P₂ ∈ S.powerset, C.Q c P₂) := by
    calc
      (∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset, ∑ c : C.ι, C.Q c P₁ * C.Q c P₂)
          = ∑ P₁ ∈ S.powerset, ∑ c : C.ι, ∑ P₂ ∈ S.powerset, C.Q c P₁ * C.Q c P₂ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ c : C.ι, ∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset, C.Q c P₁ * C.Q c P₂ := Finset.sum_comm
      _ = ∑ c : C.ι, (∑ P₁ ∈ S.powerset, C.Q c P₁) * (∑ P₂ ∈ S.powerset, C.Q c P₂) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun P₁ _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  simp only [C.sum_Q, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard_ne

private lemma uMass_nonneg {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) (R : Finset α) : 0 ≤ C.uMass R := by
  unfold uMass
  refine Finset.sum_nonneg (fun P₁ _ => Finset.sum_nonneg (fun P₂ _ => ?_))
  split_ifs
  · exact C.W_nonneg P₁ P₂
  · exact le_refl 0

private lemma sum_uMass {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) :
    ∑ R ∈ S.powerset, C.uMass R = 1 := by
  unfold uMass
  have h1 :
      (∑ R ∈ S.powerset, ∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset,
          if P₁ ∪ P₂ = R then C.W P₁ P₂ else 0) =
        ∑ P₁ ∈ S.powerset, ∑ P₂ ∈ S.powerset,
          ∑ R ∈ S.powerset, if P₁ ∪ P₂ = R then C.W P₁ P₂ else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [h1]
  have hinner : ∀ P₁ ∈ S.powerset, ∀ P₂ ∈ S.powerset,
      (∑ R ∈ S.powerset, if P₁ ∪ P₂ = R then C.W P₁ P₂ else 0) = C.W P₁ P₂ := by
    intro P₁ hP₁ P₂ hP₂
    have hmem : P₁ ∪ P₂ ∈ S.powerset :=
      Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hP₁) (Finset.mem_powerset.mp hP₂))
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [Finset.sum_congr rfl (fun P₁ hP₁ => Finset.sum_congr rfl (fun P₂ hP₂ => hinner P₁ hP₁ P₂ hP₂))]
  exact C.sum_W

/-- Base `PrefixCThree` at `S = ∅`. -/
private noncomputable def base {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) : PrefixCThree ℱ ∅ where
  ι := Fin 1
  instFintype := inferInstance
  hcard_pos := by simp
  Q := fun _ _ => 1
  Q_nonneg := fun _ _ => zero_le_one
  sum_Q := fun _ => by simp
  marginal := fun P hP => by
    have hP0 : P = ∅ := Finset.mem_singleton.mp (by simpa using hP)
    subst hP0
    have hF_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    simp [prefixMass, Finset.filter_true_of_mem, div_self hF_ne]

private lemma unionEntropy_base {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) :
    (base hne).unionEntropy = 0 := by
  unfold unionEntropy uMass W base
  simp

/-- Positive-correlation bound on `PrefixCThree` via `FiniteCThreeDecomposition.sq_expectation_le_integral`. -/
private lemma sq_expectation_le_step {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) {S' : Finset α} (e : α)
    (C : PrefixCThree ℱ S') {K : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hminor : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ψ x * ψ y ≤ K x y) :
    (∑ i : Fin (Fintype.card ↥(S'.powerset)),
        (stepProbLaw hne S' e).w i * ψ ((stepProbLaw hne S' e).val i)) ^ 2 ≤
      ∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
        C.W P₁ P₂ * K (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂) := by
  let evP := (Fintype.equivFin ↥(S'.powerset)).symm
  let evC := (Fintype.equivFin C.ι).symm
  have hcard_pos : (0 : ℝ) < (Fintype.card C.ι : ℝ) := by exact_mod_cast C.hcard_pos
  have hcard_ne : (Fintype.card C.ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let ρ : FiniteCThreeDecomposition (stepProbLaw hne S' e) :=
    { numComp := Fintype.card C.ι
      lam := fun _ => 1 / (Fintype.card C.ι : ℝ)
      comp := fun c i => C.Q (evC c) (evP i).1
      lam_nonneg := fun _ => by positivity
      sum_lam := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hcard_ne]
      comp_nonneg := fun c i => C.Q_nonneg _ _
      sum_comp := fun c => by
        rw [sum_stepProbLaw_eq hne S' e (fun P => C.Q (evC c) P)]
        exact C.sum_Q (evC c)
      marginal_eq := fun i => by
        simp only [← Finset.mul_sum]
        have hsum_c : (∑ c : Fin (Fintype.card C.ι), C.Q (evC c) (evP i).1) =
            ∑ c : C.ι, C.Q c (evP i).1 :=
          Fintype.sum_equiv evC _ (fun c => C.Q c (evP i).1) (fun _ => rfl)
        rw [hsum_c, one_div_mul_eq_div]
        exact C.marginal (evP i).1 (evP i).2 }
  refine le_trans (FiniteCThreeDecomposition.sq_expectation_le_integral ρ hminor) (le_of_eq ?_)
  unfold FiniteCThreeDecomposition.integral W
  dsimp [ρ, stepProbLaw]
  have h1 :
      (∑ c : Fin (Fintype.card C.ι),
          1 / (Fintype.card C.ι : ℝ) *
            ∑ i : Fin (Fintype.card ↥(S'.powerset)),
              ∑ j : Fin (Fintype.card ↥(S'.powerset)),
                C.Q (evC c) (evP i).1 * C.Q (evC c) (evP j).1 *
                  K (condAbsent ℱ S' e (evP i).1) (condAbsent ℱ S' e (evP j).1)) =
        ∑ c : C.ι,
          1 / (Fintype.card C.ι : ℝ) *
            ∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
              C.Q c P₁ * C.Q c P₂ * K (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂) := by
    rw [Fintype.sum_equiv evC _
      (fun c : C.ι => 1 / (Fintype.card C.ι : ℝ) *
        ∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
          C.Q c P₁ * C.Q c P₂ * K (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂))]
    intro c
    congr 1
    rw [sum_stepProbLaw_eq hne S' e
      (fun P₁ => ∑ j : Fin (Fintype.card ↥(S'.powerset)),
        C.Q (evC c) P₁ * C.Q (evC c) (evP j).1 *
          K (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e (evP j).1))]
    refine Finset.sum_congr rfl (fun P₁ _ => ?_)
    exact sum_stepProbLaw_eq hne S' e
      (fun P₂ => C.Q (evC c) P₁ * C.Q (evC c) P₂ *
        K (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂))
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P₂ _ => ?_)
  simp only [div_eq_inv_mul, one_div, Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- One-element fair-sign sequential coupling step `S' ↦ insert e S'` with correlation amplitude
`ℓ ∈ [0, 1]` (`τ = ℓ^2`). -/
private noncomputable def step {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S' : Finset α} {e : α} (he : e ∉ S')
    (ℓ : ℝ) (_hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (C : PrefixCThree ℱ S') : PrefixCThree ℱ (insert e S') where
  ι := Fin 2 × C.ι
  instFintype := inferInstance
  hcard_pos := by simp [Fintype.card_prod, C.hcard_pos]
  Q := fun p R =>
    let x := condAbsent ℱ S' e
    if p.1 = 0 then
      if e ∈ R then
        C.Q p.2 (R.erase e) * ((1 - x (R.erase e)) * (1 - ℓ * x (R.erase e)))
      else
        C.Q p.2 R * (x R * (1 + ℓ * (1 - x R)))
    else
      if e ∈ R then
        C.Q p.2 (R.erase e) * ((1 - x (R.erase e)) * (1 + ℓ * x (R.erase e)))
      else
        C.Q p.2 R * (x R * (1 - ℓ * (1 - x R)))
  Q_nonneg := fun p R => by
    have hxR := condAbsent_mem_Icc ℱ S' e R
    have hxE := condAbsent_mem_Icc ℱ S' e (R.erase e)
    have h1 : ℓ * condAbsent ℱ S' e (R.erase e) ≤ 1 := mul_le_one₀ hℓ1 hxE.1 hxE.2
    have h2 : ℓ * (1 - condAbsent ℱ S' e R) ≤ 1 :=
      mul_le_one₀ hℓ1 (sub_nonneg.mpr hxR.2) (by linarith [hxR.1])
    dsimp only
    split_ifs <;>
      exact mul_nonneg (C.Q_nonneg _ _)
        (mul_nonneg (by linarith) (by nlinarith [hxR.1, hxR.2, hxE.1, hxE.2]))
  sum_Q := fun p => by
    rw [sum_powerset_insert he]
    rcases p with ⟨s, c⟩
    fin_cases s
    · have hcongr :
          ∑ P ∈ S'.powerset,
            ((if (0 : Fin 2) = 0 then
                if e ∈ P then
                  C.Q c (P.erase e) * ((1 - condAbsent ℱ S' e (P.erase e)) *
                    (1 - ℓ * condAbsent ℱ S' e (P.erase e)))
                else
                  C.Q c P * (condAbsent ℱ S' e P * (1 + ℓ * (1 - condAbsent ℱ S' e P)))
              else
                if e ∈ P then
                  C.Q c (P.erase e) * ((1 - condAbsent ℱ S' e (P.erase e)) *
                    (1 + ℓ * condAbsent ℱ S' e (P.erase e)))
                else
                  C.Q c P * (condAbsent ℱ S' e P * (1 - ℓ * (1 - condAbsent ℱ S' e P)))) +
            (if (0 : Fin 2) = 0 then
                if e ∈ insert e P then
                  C.Q c ((insert e P).erase e) *
                    ((1 - condAbsent ℱ S' e ((insert e P).erase e)) *
                      (1 - ℓ * condAbsent ℱ S' e ((insert e P).erase e)))
                else
                  C.Q c (insert e P) * (condAbsent ℱ S' e (insert e P) *
                    (1 + ℓ * (1 - condAbsent ℱ S' e (insert e P))))
              else
                if e ∈ insert e P then
                  C.Q c ((insert e P).erase e) *
                    ((1 - condAbsent ℱ S' e ((insert e P).erase e)) *
                      (1 + ℓ * condAbsent ℱ S' e ((insert e P).erase e)))
                else
                  C.Q c (insert e P) * (condAbsent ℱ S' e (insert e P) *
                    (1 - ℓ * (1 - condAbsent ℱ S' e (insert e P)))))) =
          ∑ P ∈ S'.powerset, C.Q c P := by
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have heP : e ∉ P := fun hm => he (Finset.mem_powerset.mp hP hm)
        simp only [↓reduceIte, heP, Finset.mem_insert_self, Finset.erase_insert heP]
        ring
      dsimp only
      rw [hcongr]
      exact C.sum_Q c
    · dsimp only
      have hcongr :
          ∑ P ∈ S'.powerset,
            ((if (1 : Fin 2) = 0 then
                if e ∈ P then
                  C.Q c (P.erase e) * ((1 - condAbsent ℱ S' e (P.erase e)) *
                    (1 - ℓ * condAbsent ℱ S' e (P.erase e)))
                else
                  C.Q c P * (condAbsent ℱ S' e P * (1 + ℓ * (1 - condAbsent ℱ S' e P)))
              else
                if e ∈ P then
                  C.Q c (P.erase e) * ((1 - condAbsent ℱ S' e (P.erase e)) *
                    (1 + ℓ * condAbsent ℱ S' e (P.erase e)))
                else
                  C.Q c P * (condAbsent ℱ S' e P * (1 - ℓ * (1 - condAbsent ℱ S' e P)))) +
            (if (1 : Fin 2) = 0 then
                if e ∈ insert e P then
                  C.Q c ((insert e P).erase e) *
                    ((1 - condAbsent ℱ S' e ((insert e P).erase e)) *
                      (1 - ℓ * condAbsent ℱ S' e ((insert e P).erase e)))
                else
                  C.Q c (insert e P) * (condAbsent ℱ S' e (insert e P) *
                    (1 + ℓ * (1 - condAbsent ℱ S' e (insert e P))))
              else
                if e ∈ insert e P then
                  C.Q c ((insert e P).erase e) *
                    ((1 - condAbsent ℱ S' e ((insert e P).erase e)) *
                      (1 + ℓ * condAbsent ℱ S' e ((insert e P).erase e)))
                else
                  C.Q c (insert e P) * (condAbsent ℱ S' e (insert e P) *
                    (1 - ℓ * (1 - condAbsent ℱ S' e (insert e P)))))) =
          ∑ P ∈ S'.powerset, C.Q c P := by
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have heP : e ∉ P := fun hm => he (Finset.mem_powerset.mp hP hm)
        simp only [one_ne_zero, ↓reduceIte, heP, Finset.mem_insert_self, Finset.erase_insert heP]
        ring
      rw [hcongr]
      exact C.sum_Q c
  marginal := fun R hR => by
    have hcard_ne : (Fintype.card C.ι : ℝ) ≠ 0 := by exact_mod_cast C.hcard_pos.ne'
    have hcard_prod : ((Fintype.card (Fin 2 × C.ι) : ℕ) : ℝ) = 2 * (Fintype.card C.ι : ℝ) := by
      simp [Fintype.card_prod]
    rw [hcard_prod, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases (Finset.mem_union.mp ((powerset_insert_eq_union he).1 ▸ hR)) with hRS | hRimg
    · have heR : e ∉ R := fun hm => he (Finset.mem_powerset.mp hRS hm)
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, heR]
      rw [← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ x : C.ι,
            (C.Q x R * (condAbsent ℱ S' e R * (1 + ℓ * (1 - condAbsent ℱ S' e R))) +
              C.Q x R * (condAbsent ℱ S' e R * (1 - ℓ * (1 - condAbsent ℱ S' e R))))) =
            2 * (∑ x : C.ι, C.Q x R) * condAbsent ℱ S' e R := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsum_eq]
      have hdiv :
          2 * (∑ x : C.ι, C.Q x R) * condAbsent ℱ S' e R / (2 * (Fintype.card C.ι : ℝ)) =
            ((∑ x : C.ι, C.Q x R) / (Fintype.card C.ι : ℝ)) * condAbsent ℱ S' e R := by
        field_simp [hcard_ne]
      rw [hdiv, C.marginal R hRS, (prefixMass_insert_split ℱ he hRS).1]
    · rcases Finset.mem_image.mp hRimg with ⟨P, hPS, rfl⟩
      have heP : e ∉ P := fun hm => he (Finset.mem_powerset.mp hPS hm)
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Finset.mem_insert_self,
        Finset.erase_insert heP]
      rw [← Finset.sum_add_distrib]
      have hsum_eq :
          (∑ x : C.ι,
            (C.Q x P * ((1 - condAbsent ℱ S' e P) * (1 - ℓ * condAbsent ℱ S' e P)) +
              C.Q x P * ((1 - condAbsent ℱ S' e P) * (1 + ℓ * condAbsent ℱ S' e P)))) =
            2 * (∑ x : C.ι, C.Q x P) * (1 - condAbsent ℱ S' e P) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsum_eq]
      have hdiv :
          2 * (∑ x : C.ι, C.Q x P) * (1 - condAbsent ℱ S' e P) / (2 * (Fintype.card C.ι : ℝ)) =
            ((∑ x : C.ι, C.Q x P) / (Fintype.card C.ι : ℝ)) * (1 - condAbsent ℱ S' e P) := by
        field_simp [hcard_ne]
      rw [hdiv, C.marginal P hPS, (prefixMass_insert_split ℱ he hPS).2]

private lemma step_W_identities {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S' : Finset α} {e : α} (he : e ∉ S')
    (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (C : PrefixCThree ℱ S') {P₁ P₂ : Finset α}
    (hP₁ : P₁ ∈ S'.powerset) (hP₂ : P₂ ∈ S'.powerset) :
    let C' := C.step he ℓ hℓ0 hℓ1
    C'.W P₁ P₂ =
        C.W P₁ P₂ * exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂) ∧
      (C'.W P₁ P₂ + C'.W P₁ (insert e P₂)) +
        (C'.W (insert e P₁) P₂ + C'.W (insert e P₁) (insert e P₂)) = C.W P₁ P₂ := by
  intro C'
  have he1 : e ∉ P₁ := fun hm => he (Finset.mem_powerset.mp hP₁ hm)
  have he2 : e ∉ P₂ := fun hm => he (Finset.mem_powerset.mp hP₂ hm)
  have hcard_ne : (Fintype.card C.ι : ℝ) ≠ 0 := by exact_mod_cast C.hcard_pos.ne'
  have hcard_prod : ((Fintype.card (Fin 2 × C.ι) : ℕ) : ℝ) = 2 * (Fintype.card C.ι : ℝ) := by
    simp [Fintype.card_prod]
  constructor
  · dsimp [C', W, step]
    rw [hcard_prod, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, he1, he2]
    rw [← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ x : C.ι,
          (C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 + ℓ * (1 - condAbsent ℱ S' e P₁))) *
              (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 + ℓ * (1 - condAbsent ℱ S' e P₂)))) +
            C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 - ℓ * (1 - condAbsent ℱ S' e P₁))) *
              (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 - ℓ * (1 - condAbsent ℱ S' e P₂)))))) =
          2 * (∑ x : C.ι, C.Q x P₁ * C.Q x P₂) *
            exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂) := by
      unfold exampleFiveProb
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsum_eq]
    field_simp [hcard_ne]
  · dsimp [C', W, step]
    rw [hcard_prod]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      he1, he2, Finset.mem_insert_self, Finset.erase_insert he1, Finset.erase_insert he2]
    have hrew :
        (((∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 + ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 + ℓ * (1 - condAbsent ℱ S' e P₂))))) +
            ∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 - ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 - ℓ * (1 - condAbsent ℱ S' e P₂))))) /
              (2 * (Fintype.card C.ι : ℝ)) +
          ((∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 + ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 - ℓ * condAbsent ℱ S' e P₂)))) +
            ∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 - ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 + ℓ * condAbsent ℱ S' e P₂)))) /
              (2 * (Fintype.card C.ι : ℝ))) +
        (((∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 - ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 + ℓ * (1 - condAbsent ℱ S' e P₂))))) +
            ∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 + ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 - ℓ * (1 - condAbsent ℱ S' e P₂))))) /
              (2 * (Fintype.card C.ι : ℝ)) +
          ((∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 - ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 - ℓ * condAbsent ℱ S' e P₂)))) +
            ∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 + ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 + ℓ * condAbsent ℱ S' e P₂)))) /
              (2 * (Fintype.card C.ι : ℝ))) =
        (2 * ∑ x : C.ι, C.Q x P₁ * C.Q x P₂) / (2 * (Fintype.card C.ι : ℝ)) := by
      have hnum :
          ((∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 + ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 + ℓ * (1 - condAbsent ℱ S' e P₂))))) +
            ∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 - ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 - ℓ * (1 - condAbsent ℱ S' e P₂))))) +
          ((∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 + ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 - ℓ * condAbsent ℱ S' e P₂)))) +
            ∑ x : C.ι,
              C.Q x P₁ * (condAbsent ℱ S' e P₁ * (1 - ℓ * (1 - condAbsent ℱ S' e P₁))) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 + ℓ * condAbsent ℱ S' e P₂)))) +
          (((∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 - ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 + ℓ * (1 - condAbsent ℱ S' e P₂))))) +
            ∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 + ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * (condAbsent ℱ S' e P₂ * (1 - ℓ * (1 - condAbsent ℱ S' e P₂))))) +
          ((∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 - ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 - ℓ * condAbsent ℱ S' e P₂)))) +
            ∑ x : C.ι,
              C.Q x P₁ * ((1 - condAbsent ℱ S' e P₁) * (1 + ℓ * condAbsent ℱ S' e P₁)) *
                (C.Q x P₂ * ((1 - condAbsent ℱ S' e P₂) * (1 + ℓ * condAbsent ℱ S' e P₂))))) =
          2 * ∑ x : C.ι, C.Q x P₁ * C.Q x P₂ := by
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      field_simp [hcard_ne]
      linarith
    rw [hrew]
    field_simp [hcard_ne]

private lemma step_uMass_identities {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S' : Finset α} {e : α} (he : e ∉ S')
    (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (C : PrefixCThree ℱ S') {R₀ : Finset α} (hR₀ : R₀ ∈ S'.powerset) :
    let C' := C.step he ℓ hℓ0 hℓ1
    C'.uMass R₀ =
        (∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
          if P₁ ∪ P₂ = R₀ then
            C.W P₁ P₂ * exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂)
          else 0) ∧
      C'.uMass R₀ + C'.uMass (insert e R₀) = C.uMass R₀ := by
  intro C'
  have heR₀ : e ∉ R₀ := fun hm => he (Finset.mem_powerset.mp hR₀ hm)
  have hne_01 : ∀ P₁ P₂ : Finset α, P₁ ∪ insert e P₂ ≠ R₀ := by
    intro P₁ P₂ heq
    exact heR₀ (heq ▸ Finset.mem_union_right P₁ (Finset.mem_insert_self e P₂))
  have hne_10 : ∀ P₁ P₂ : Finset α, insert e P₁ ∪ P₂ ≠ R₀ := by
    intro P₁ P₂ heq
    exact heR₀ (heq ▸ Finset.mem_union_left P₂ (Finset.mem_insert_self e P₁))
  have hne_11 : ∀ P₁ P₂ : Finset α, insert e P₁ ∪ insert e P₂ ≠ R₀ := by
    intro P₁ P₂ heq
    exact heR₀ (heq ▸ Finset.mem_union_left _ (Finset.mem_insert_self e P₁))
  constructor
  · unfold uMass
    rw [sum_powerset_insert he]
    refine Finset.sum_congr rfl (fun P₁ hP₁ => ?_)
    rw [sum_powerset_insert he, sum_powerset_insert he, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P₂ hP₂ => ?_)
    simp only [hne_01, hne_10, hne_11, ↓reduceIte, add_zero]
    rw [(step_W_identities he ℓ hℓ0 hℓ1 C hP₁ hP₂).1]
  · unfold uMass
    rw [sum_powerset_insert he, sum_powerset_insert he, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P₁ hP₁ => ?_)
    rw [sum_powerset_insert he, sum_powerset_insert he, sum_powerset_insert he,
      sum_powerset_insert he, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P₂ hP₂ => ?_)
    have he1 : e ∉ P₁ := fun hm => he (Finset.mem_powerset.mp hP₁ hm)
    have he2 : e ∉ P₂ := fun hm => he (Finset.mem_powerset.mp hP₂ hm)
    have he12 : e ∉ P₁ ∪ P₂ := by simp [Finset.mem_union, he1, he2]
    have hne_00_ins : P₁ ∪ P₂ ≠ insert e R₀ := by
      intro heq
      exact he12 (heq ▸ Finset.mem_insert_self e R₀)
    have hiff_01 : P₁ ∪ insert e P₂ = insert e R₀ ↔ P₁ ∪ P₂ = R₀ := by
      rw [Finset.union_insert]
      exact ⟨fun h => by rw [← Finset.erase_insert he12, ← Finset.erase_insert heR₀, h],
        fun h => by rw [h]⟩
    have hiff_10 : insert e P₁ ∪ P₂ = insert e R₀ ↔ P₁ ∪ P₂ = R₀ := by
      rw [Finset.insert_union]
      exact ⟨fun h => by rw [← Finset.erase_insert he12, ← Finset.erase_insert heR₀, h],
        fun h => by rw [h]⟩
    have hiff_11 : insert e P₁ ∪ insert e P₂ = insert e R₀ ↔ P₁ ∪ P₂ = R₀ := by
      have hun : insert e P₁ ∪ insert e P₂ = insert e (P₁ ∪ P₂) := by
        ext a; simp [Finset.mem_insert, Finset.mem_union]; tauto
      rw [hun]
      exact ⟨fun h => by rw [← Finset.erase_insert he12, ← Finset.erase_insert heR₀, h],
        fun h => by rw [h]⟩
    simp only [hne_01, hne_10, hne_11, hne_00_ins, hiff_01, hiff_10, hiff_11, ↓reduceIte,
      add_zero, zero_add]
    by_cases heq : P₁ ∪ P₂ = R₀
    · simp only [heq, ↓reduceIte]
      have htot := (step_W_identities he ℓ hℓ0 hℓ1 C hP₁ hP₂).2
      dsimp only at htot
      linarith
    · simp [heq]

/-- One-step entropy increment lower bound for `PrefixCThree.step`. -/
private lemma unionEntropy_step_sub_ge {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S' : Finset α} {e : α} (he : e ∉ S')
    (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (C : PrefixCThree ℱ S') :
    ∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
        C.W P₁ P₂ * binEntropy
          (exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂)) ≤
      (C.step he ℓ hℓ0 hℓ1).unionEntropy - C.unionEntropy := by
  let C' := C.step he ℓ hℓ0 hℓ1
  let fib : Finset α → Finset (Finset α × Finset α) := fun R₀ =>
    (S'.powerset ×ˢ S'.powerset).filter (fun p => p.1 ∪ p.2 = R₀)
  have hτ0 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hτ1 : ℓ ^ 2 ≤ 1 := sq_le_one_iff₀ hℓ0 |>.mpr hℓ1
  -- Group the LHS double sum fiberwise over `R₀ = P₁ ∪ P₂ ∈ S'.powerset`:
  have hlhs_fib :
      (∑ P₁ ∈ S'.powerset, ∑ P₂ ∈ S'.powerset,
          C.W P₁ P₂ * binEntropy
            (exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e P₁) (condAbsent ℱ S' e P₂))) =
        ∑ R₀ ∈ S'.powerset, ∑ p ∈ fib R₀,
          C.W p.1 p.2 * binEntropy
            (exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e p.1) (condAbsent ℱ S' e p.2)) := by
    simp only [fib, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P₁ hP₁ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P₂ hP₂ => ?_)
    have hmem : P₁ ∪ P₂ ∈ S'.powerset :=
      Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hP₁) (Finset.mem_powerset.mp hP₂))
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [hlhs_fib]
  change _ ≤ C'.unionEntropy - C.unionEntropy
  unfold unionEntropy
  rw [sum_powerset_insert he, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun R₀ hR₀ => ?_)
  rcases step_uMass_identities he ℓ hℓ0 hℓ1 C hR₀ with ⟨huC'_eq, hu_sum⟩
  dsimp only at huC'_eq hu_sum
  have huC_fib : C.uMass R₀ = ∑ p ∈ fib R₀, C.W p.1 p.2 := by
    unfold uMass
    simp [fib, Finset.sum_filter, Finset.sum_product]
  have huC'_fib :
      C'.uMass R₀ = ∑ p ∈ fib R₀,
        C.W p.1 p.2 * exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e p.1) (condAbsent ℱ S' e p.2) := by
    rw [huC'_eq]
    simp [fib, Finset.sum_filter, Finset.sum_product]
  rcases eq_or_lt_of_le (C.uMass_nonneg R₀) with hu0 | hu_pos
  · have hall0 : ∀ p ∈ fib R₀, C.W p.1 p.2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => C.W_nonneg p.1 p.2)).mp
        (huC_fib.symm.trans hu0.symm)
    have huC'0 : C'.uMass R₀ = 0 := by
      rw [huC'_fib]
      exact Finset.sum_eq_zero (fun p hp => by simp [hall0 p hp])
    have huC'_ins0 : C'.uMass (insert e R₀) = 0 := by linarith
    have hlhs0 :
        ∑ p ∈ fib R₀,
          C.W p.1 p.2 * binEntropy
            (exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e p.1) (condAbsent ℱ S' e p.2)) = 0 :=
      Finset.sum_eq_zero (fun p hp => by simp [hall0 p hp])
    rw [hlhs0, ← hu0, huC'0, huC'_ins0]
    simp
  · have hu_ne : C.uMass R₀ ≠ 0 := ne_of_gt hu_pos
    let r : ℝ := C'.uMass R₀ / C.uMass R₀
    have hr0 : 0 ≤ r := div_nonneg (C'.uMass_nonneg R₀) (le_of_lt hu_pos)
    have hr1 : r ≤ 1 := by
      dsimp [r]
      rw [div_le_one hu_pos]
      linarith [C'.uMass_nonneg (insert e R₀)]
    have hsplit_nml :
        Real.negMulLog (C'.uMass R₀) + Real.negMulLog (C'.uMass (insert e R₀)) -
            Real.negMulLog (C.uMass R₀) =
          C.uMass R₀ * binEntropy r := by
      have h1 : C'.uMass R₀ = C.uMass R₀ * r := by
        dsimp [r]; exact (mul_div_cancel₀ _ hu_ne).symm
      have h2 : C'.uMass (insert e R₀) = C.uMass R₀ * (1 - r) := by
        dsimp [r]
        have : C'.uMass (insert e R₀) = C.uMass R₀ - C'.uMass R₀ := by linarith
        rw [this]
        field_simp [hu_ne]
      rw [h1, h2]
      exact negMulLog_split_binEntropy hu_pos hr0 hr1
    rw [hsplit_nml]
    let w : (Finset α × Finset α) → ℝ := fun p => C.W p.1 p.2 / C.uMass R₀
    let z : (Finset α × Finset α) → ℝ := fun p =>
      exampleFiveProb (ℓ ^ 2) (condAbsent ℱ S' e p.1) (condAbsent ℱ S' e p.2)
    have hw_nn : ∀ p ∈ fib R₀, 0 ≤ w p :=
      fun p _ => div_nonneg (C.W_nonneg p.1 p.2) (le_of_lt hu_pos)
    have hw_sum : ∑ p ∈ fib R₀, w p = 1 := by
      dsimp [w]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← huC_fib]
      exact mul_inv_cancel₀ hu_ne
    have hz_mem : ∀ p ∈ fib R₀, z p ∈ Icc (0 : ℝ) 1 :=
      fun p _ => exampleFiveProb_mem_Icc hτ0 hτ1
        (condAbsent_mem_Icc ℱ S' e p.1) (condAbsent_mem_Icc ℱ S' e p.2)
    have hjensen := strictConcaveOn_binEntropy.concaveOn.le_map_sum hw_nn hw_sum hz_mem
    have hr_eq : ∑ p ∈ fib R₀, w p • z p = r := by
      dsimp [w, z, r]
      rw [huC'_fib]
      simp only [smul_eq_mul, div_eq_mul_inv]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hr_eq] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hu_pos)
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp [w, z]
    simp only [smul_eq_mul]
    field_simp [hu_ne]

/-- Invariant satisfied by `PrefixCThree` built with `ℓ = 0` (independent sampling). -/
private def IsIndep {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)} {S : Finset α}
    (C : PrefixCThree ℱ S) : Prop :=
  ∀ c : C.ι, ∀ P ∈ S.powerset, C.Q c P = prefixMass ℱ S P

private lemma base_isIndep {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) : (base hne).IsIndep := by
  intro _ P hP
  have hP0 : P = ∅ := Finset.mem_singleton.mp (by simpa using hP)
  subst hP0
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  simp [base, prefixMass, Finset.filter_true_of_mem, div_self hF_ne]

private lemma step_zero_isIndep {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {S' : Finset α} {e : α} (he : e ∉ S')
    {C : PrefixCThree ℱ S'} (hind : C.IsIndep) :
    (C.step he 0 (le_refl 0) zero_le_one).IsIndep := by
  intro p R hR
  rcases p with ⟨s, c⟩
  rcases (Finset.mem_union.mp ((powerset_insert_eq_union he).1 ▸ hR)) with hRS | hRimg
  · have heR : e ∉ R := fun hm => he (Finset.mem_powerset.mp hRS hm)
    have hc_eq := hind c R hRS
    fin_cases s <;>
      simp [step, heR, hc_eq, (prefixMass_insert_split ℱ he hRS).1]
  · rcases Finset.mem_image.mp hRimg with ⟨P, hPS, rfl⟩
    have heP : e ∉ P := fun hm => he (Finset.mem_powerset.mp hPS hm)
    have hc_eq := hind c P hPS
    fin_cases s <;>
      simp [step, heP, hc_eq, (prefixMass_insert_split ℱ he hPS).2]

private lemma indepTupleEntropy_le_step_zero {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty)
    {S' : Finset α} {e : α} (he : e ∉ S')
    {C : PrefixCThree ℱ S'} (hind : C.IsIndep) :
    (stepProbLaw hne S' e).indepTupleEntropy 2 ≤
      (C.step he 0 (le_refl 0) zero_le_one).unionEntropy - C.unionEntropy := by
  refine le_trans (le_of_eq ?_) (unionEntropy_step_sub_ge he 0 (le_refl 0) zero_le_one C)
  rw [FiniteProbLaw.indepTupleEntropy_two]
  dsimp [stepProbLaw]
  rw [sum_stepProbLaw_eq hne S' e
    (fun P₁ => ∑ j : Fin (Fintype.card ↥(S'.powerset)),
      prefixMass ℱ S' P₁ * prefixMass ℱ S' ((Fintype.equivFin ↥(S'.powerset)).symm j).1 *
        binEntropy (condAbsent ℱ S' e P₁ *
          condAbsent ℱ S' e ((Fintype.equivFin ↥(S'.powerset)).symm j).1))]
  refine Finset.sum_congr rfl (fun P₁ hP₁ => ?_)
  rw [sum_stepProbLaw_eq hne S' e
    (fun P₂ => prefixMass ℱ S' P₁ * prefixMass ℱ S' P₂ *
      binEntropy (condAbsent ℱ S' e P₁ * condAbsent ℱ S' e P₂))]
  refine Finset.sum_congr rfl (fun P₂ hP₂ => ?_)
  have hcard_ne : (Fintype.card C.ι : ℝ) ≠ 0 := by exact_mod_cast C.hcard_pos.ne'
  have hW : C.W P₁ P₂ = prefixMass ℱ S' P₁ * prefixMass ℱ S' P₂ := by
    unfold W
    have hcongr : (∑ c : C.ι, C.Q c P₁ * C.Q c P₂) =
        ∑ _c : C.ι, prefixMass ℱ S' P₁ * prefixMass ℱ S' P₂ :=
      Finset.sum_congr rfl (fun c _ => by rw [hind c P₁ hP₁, hind c P₂ hP₂])
    rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hW, h0, exampleFiveProb_zero_tau]

/-- Terminal union-closedness entropy bound at `S = ℱ.biUnion id`: every `PrefixCThree` coupling
has union entropy at most `ln |ℱ|`. -/
private lemma unionEntropy_biUnion_le {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (huc : IsUnionClosed ℱ)
    (C : PrefixCThree ℱ (ℱ.biUnion id)) :
    C.unionEntropy ≤ Real.log (ℱ.card : ℝ) := by
  let U := ℱ.biUnion id
  have hinter : ∀ A ∈ ℱ, A ∩ U = A :=
    fun A hA => Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem id hA)
  have hsub : ℱ ⊆ U.powerset :=
    fun A hA => Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hA)
  have hcardC_pos : (0 : ℝ) < (Fintype.card C.ι : ℝ) := by exact_mod_cast C.hcard_pos
  -- Any `P ∈ U.powerset` outside `ℱ` has `prefixMass ℱ U P = 0`, hence `C.Q c P = 0`:
  have hQ_zero_out : ∀ P ∈ U.powerset, P ∉ ℱ → ∀ c : C.ι, C.Q c P = 0 := by
    intro P hPU hP_not
    have hfilt : ℱ.filter (fun A => A ∩ U = P) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA heq
      rw [hinter A hA] at heq
      exact hP_not (heq ▸ hA)
    have hpm : prefixMass ℱ U P = 0 := by simp [prefixMass, hfilt]
    have hmarg := C.marginal P hPU
    rw [hpm, div_eq_zero_iff] at hmarg
    have hsum0 : ∑ c : C.ι, C.Q c P = 0 := hmarg.resolve_right (ne_of_gt hcardC_pos)
    exact fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => C.Q_nonneg c' P)).mp hsum0 c (Finset.mem_univ c)
  have huMass_zero_out : ∀ R ∈ U.powerset, R ∉ ℱ → C.uMass R = 0 := by
    intro R _ hR_not
    unfold uMass
    refine Finset.sum_eq_zero (fun P₁ hP₁ => Finset.sum_eq_zero (fun P₂ hP₂ => ?_))
    split_ifs with hun
    · by_cases h1 : P₁ ∈ ℱ
      · by_cases h2 : P₂ ∈ ℱ
        · exact absurd (hun ▸ huc P₁ h1 P₂ h2) hR_not
        · unfold W
          simp [hQ_zero_out P₂ hP₂ h2]
      · unfold W
        simp [hQ_zero_out P₁ hP₁ h1]
    · rfl
  have hent_eq : C.unionEntropy = ∑ R ∈ ℱ, Real.negMulLog (C.uMass R) := by
    unfold unionEntropy
    refine (Finset.sum_subset hsub ?_).symm
    intro R hRU hR_not
    simp [huMass_zero_out R hRU hR_not]
  have hsum_F : ∑ R ∈ ℱ, C.uMass R = 1 := by
    rw [← C.sum_uMass]
    exact Finset.sum_subset hsub huMass_zero_out
  have hF_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hne.card_pos
  have hF_ne : (ℱ.card : ℝ) ≠ 0 := ne_of_gt hF_pos
  let w : Finset α → ℝ := fun _ => 1 / (ℱ.card : ℝ)
  have hw_nn : ∀ R ∈ ℱ, 0 ≤ w R := fun _ _ => by dsimp [w]; positivity
  have hw_sum : ∑ R ∈ ℱ, w R = 1 := by
    dsimp [w]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp [hF_ne]
  have hp_mem : ∀ R ∈ ℱ, C.uMass R ∈ Ici (0 : ℝ) := fun R _ => C.uMass_nonneg R
  have hjensen := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum hw_nn hw_sum hp_mem
  have havg : ∑ R ∈ ℱ, w R • C.uMass R = 1 / (ℱ.card : ℝ) := by
    dsimp [w]
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_F, mul_one]
  rw [havg] at hjensen
  have hnml_inv : Real.negMulLog (1 / (ℱ.card : ℝ)) = Real.log (ℱ.card : ℝ) / (ℱ.card : ℝ) := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hnml_inv] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hF_pos)
  rw [Finset.mul_sum] at hmul
  have hlhs_simp :
      ∑ x ∈ ℱ, (ℱ.card : ℝ) * (w x • Real.negMulLog (C.uMass x)) =
        ∑ x ∈ ℱ, Real.negMulLog (C.uMass x) := by
    refine Finset.sum_congr rfl (fun R _ => ?_)
    dsimp [w]
    simp only [smul_eq_mul]
    field_simp [hF_ne]
  have hrhs_simp : (ℱ.card : ℝ) * (Real.log (ℱ.card : ℝ) / (ℱ.card : ℝ)) =
      Real.log (ℱ.card : ℝ) := mul_div_cancel₀ _ hF_ne
  rw [hlhs_simp, hrhs_simp] at hmul
  rwa [hent_eq]

end PrefixCThree

/-- **Master Zero-Penalty Finite-Family Reduction for Mixtures of Independent and Parameterized
Example-Five Protocols.**

Let `wZero + ∑_{j < N} wProt j = 1` (`wZero ≥ 0`, `wProt j ≥ 0`) be a convex combination of
independent pair sampling and `N` parameterized Example-Five protocols with correlation parameters
`0 ≤ τ j ≤ 1 / 2`. If `m ∈ (0, 1)` satisfies the strict mean-constrained product inequality on
every finitely supported probability law `P` with `m < P.mean` and `0 < P.expectedEntropy`, then
**every** finite union-closed set family `ℱ` with `2 ≤ ℱ.card` contains an element
`a ∈ ℱ.biUnion id` of exact frequency `1 - m ≤ elemFreq ℱ a` (with zero finite-size penalty). -/
theorem exists_freq_ge_of_protocol_product_criterion
    (wZero : ℝ) (hwZero : 0 ≤ wZero)
    (N : ℕ) (wProt : Fin N → ℝ) (hwProt : ∀ j : Fin N, 0 ≤ wProt j)
    (hsum_weights : wZero + (∑ j : Fin N, wProt j) = 1)
    (τ : Fin N → ℝ) (hτ0 : ∀ j : Fin N, 0 ≤ τ j) (hτhalf : ∀ j : Fin N, τ j ≤ 1 / 2)
    {m : ℝ} (_hm0 : 0 < m) (_hm1 : m < 1)
    (hcrit : ∀ {n : ℕ} (P : FiniteProbLaw n), m < P.mean → 0 < P.expectedEntropy →
      P.expectedEntropy <
        wZero * P.indepTupleEntropy 2 +
          ∑ j : Fin N, wProt j *
            (∑ i : Fin n, P.w i *
              Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2)
    {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hcard : 2 ≤ ℱ.card) (huc : IsUnionClosed ℱ) :
    ∃ a ∈ ℱ.biUnion id, 1 - m ≤ elemFreq ℱ a := by
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hnone
  push Not at hnone
  -- Inductive construction of the `1 + N` sequential `PrefixCThree` couplings on any `S`:
  have hind_S : ∀ (S : Finset α), (∀ a ∈ S, elemFreq ℱ a < 1 - m) →
      ∃ (C₀ : PrefixCThree ℱ S) (Cprot : Fin N → PrefixCThree ℱ S),
        C₀.IsIndep ∧
        singlePrefixEntropy ℱ S ≤
          wZero * C₀.unionEntropy + ∑ j : Fin N, wProt j * (Cprot j).unionEntropy ∧
        (0 < singlePrefixEntropy ℱ S →
          singlePrefixEntropy ℱ S <
            wZero * C₀.unionEntropy + ∑ j : Fin N, wProt j * (Cprot j).unionEntropy) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨PrefixCThree.base hne, fun _ => PrefixCThree.base hne,
          PrefixCThree.base_isIndep hne, ?_, ?_⟩
        · simp [singlePrefixEntropy_empty hne, PrefixCThree.unionEntropy_base hne]
        · rw [singlePrefixEntropy_empty hne]
          intro hlt
          exact absurd hlt (lt_irrefl 0)
    | @insert e S' he ih =>
        intro hall
        have hall' : ∀ a ∈ S', elemFreq ℱ a < 1 - m :=
          fun a ha => hall a (Finset.mem_insert_of_mem ha)
        have he_lt : elemFreq ℱ e < 1 - m := hall e (Finset.mem_insert_self e S')
        rcases ih hall' with ⟨C₀, Cprot, hC₀_ind, hle_prev, hlt_prev⟩
        let C₀' := C₀.step he 0 (le_refl 0) zero_le_one
        have hℓ0 : ∀ j : Fin N, 0 ≤ Real.sqrt (τ j) := fun j => Real.sqrt_nonneg (τ j)
        have hℓ1 : ∀ j : Fin N, Real.sqrt (τ j) ≤ 1 := fun j => by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [hτhalf j])
        let Cprot' : Fin N → PrefixCThree ℱ (insert e S') :=
          fun j => (Cprot j).step he (Real.sqrt (τ j)) (hℓ0 j) (hℓ1 j)
        refine ⟨C₀', Cprot', PrefixCThree.step_zero_isIndep he hC₀_ind, ?_⟩
        let Pstep := stepProbLaw hne S' e
        have hmean_gt : m < Pstep.mean := by
          dsimp [Pstep]
          rw [stepProbLaw_mean hne he]
          linarith
        have hstep_single :
            singlePrefixEntropy ℱ (insert e S') =
              singlePrefixEntropy ℱ S' + Pstep.expectedEntropy := by
          linarith [singlePrefixEntropy_insert_sub hne he]
        have hstep_zero :
            Pstep.indepTupleEntropy 2 ≤ C₀'.unionEntropy - C₀.unionEntropy :=
          PrefixCThree.indepTupleEntropy_le_step_zero hne he hC₀_ind
        have hstep_prot : ∀ j : Fin N,
            (∑ i : Fin (Fintype.card ↥(S'.powerset)),
                Pstep.w i *
                  Real.sqrt (binEntropy (exampleFiveProb (τ j) (Pstep.val i) (Pstep.val i)))) ^ 2 ≤
              (Cprot' j).unionEntropy - (Cprot j).unionEntropy := by
          intro j
          have hsq_ℓ : (Real.sqrt (τ j)) ^ 2 = τ j := Real.sq_sqrt (hτ0 j)
          have h1 := PrefixCThree.sq_expectation_le_step hne e (Cprot j)
            (K := fun x y => binEntropy (exampleFiveProb (τ j) x y))
            (ψ := fun x => Real.sqrt (binEntropy (exampleFiveProb (τ j) x x)))
            (fun x hx y hy => sqrt_binEntropy_exampleFiveProb_le (hτ0 j) (hτhalf j) hx hy)
          have h2 := PrefixCThree.unionEntropy_step_sub_ge he (Real.sqrt (τ j)) (hℓ0 j) (hℓ1 j)
            (Cprot j)
          rw [hsq_ℓ] at h2
          exact le_trans h1 h2
        let RHS_step : ℝ :=
          wZero * Pstep.indepTupleEntropy 2 +
            ∑ j : Fin N, wProt j *
              (∑ i : Fin (Fintype.card ↥(S'.powerset)),
                Pstep.w i *
                  Real.sqrt (binEntropy (exampleFiveProb (τ j) (Pstep.val i) (Pstep.val i)))) ^ 2
        have hRHS_le_inc :
            RHS_step ≤
              (wZero * C₀'.unionEntropy + ∑ j : Fin N, wProt j * (Cprot' j).unionEntropy) -
                (wZero * C₀.unionEntropy + ∑ j : Fin N, wProt j * (Cprot j).unionEntropy) := by
          dsimp [RHS_step]
          have hm0 := mul_le_mul_of_nonneg_left hstep_zero hwZero
          have hmP :
              ∑ j : Fin N, wProt j *
                  (∑ i : Fin (Fintype.card ↥(S'.powerset)),
                    Pstep.w i *
                      Real.sqrt (binEntropy (exampleFiveProb (τ j) (Pstep.val i) (Pstep.val i)))) ^ 2 ≤
                ∑ j : Fin N, wProt j * ((Cprot' j).unionEntropy - (Cprot j).unionEntropy) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hstep_prot j) (hwProt j))
          have hsub_sum :
              ∑ j : Fin N, wProt j * ((Cprot' j).unionEntropy - (Cprot j).unionEntropy) =
                (∑ j : Fin N, wProt j * (Cprot' j).unionEntropy) -
                  (∑ j : Fin N, wProt j * (Cprot j).unionEntropy) := by
            simp_rw [mul_sub]
            exact Finset.sum_sub_distrib _ _
          linarith
        have hP_ent_nn : 0 ≤ Pstep.expectedEntropy := by
          unfold FiniteProbLaw.expectedEntropy
          refine Finset.sum_nonneg (fun i _ => mul_nonneg (Pstep.w_nonneg i) ?_)
          exact binEntropy_nonneg (Pstep.val_mem i).1 (Pstep.val_mem i).2
        have hRHS_nn : 0 ≤ RHS_step := by
          dsimp [RHS_step]
          refine add_nonneg (mul_nonneg hwZero ?_)
            (Finset.sum_nonneg (fun j _ => mul_nonneg (hwProt j) (sq_nonneg _)))
          unfold FiniteProbLaw.indepTupleEntropy
          refine Finset.sum_nonneg (fun v _ => mul_nonneg
            (Finset.prod_nonneg (fun r _ => Pstep.w_nonneg (v r))) ?_)
          exact binEntropy_nonneg
            (Finset.prod_nonneg (fun r _ => (Pstep.val_mem (v r)).1))
            (Finset.prod_le_one (fun r _ => (Pstep.val_mem (v r)).1)
              (fun r _ => (Pstep.val_mem (v r)).2))
        rcases eq_or_lt_of_le hP_ent_nn with hent0 | hent_pos
        · constructor
          · linarith
          · intro hpos_new
            have hpos_old : 0 < singlePrefixEntropy ℱ S' := by linarith
            have hstrict := hlt_prev hpos_old
            linarith
        · have hstrict_step : Pstep.expectedEntropy < RHS_step :=
            hcrit Pstep hmean_gt hent_pos
          have hstrict_tot :
              singlePrefixEntropy ℱ (insert e S') <
                wZero * C₀'.unionEntropy + ∑ j : Fin N, wProt j * (Cprot' j).unionEntropy := by
            linarith
          exact ⟨le_of_lt hstrict_tot, fun _ => hstrict_tot⟩
  -- Apply `hind_S` at `S = ℱ.biUnion id`:
  rcases hind_S (ℱ.biUnion id) hnone with ⟨C₀, Cprot, _, _, hlt_U⟩
  have hlog_pos : 0 < Real.log (ℱ.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ℱ.card by omega))
  rw [singlePrefixEntropy_biUnion hne] at hlt_U
  have hstrict_U := hlt_U hlog_pos
  have hub₀ : C₀.unionEntropy ≤ Real.log (ℱ.card : ℝ) :=
    PrefixCThree.unionEntropy_biUnion_le hne huc C₀
  have hub_prot : ∀ j : Fin N, (Cprot j).unionEntropy ≤ Real.log (ℱ.card : ℝ) :=
    fun j => PrefixCThree.unionEntropy_biUnion_le hne huc (Cprot j)
  have hcomb_ub :
      wZero * C₀.unionEntropy + ∑ j : Fin N, wProt j * (Cprot j).unionEntropy ≤
        Real.log (ℱ.card : ℝ) := by
    have h1 : wZero * C₀.unionEntropy ≤ wZero * Real.log (ℱ.card : ℝ) :=
      mul_le_mul_of_nonneg_left hub₀ hwZero
    have h2 : ∑ j : Fin N, wProt j * (Cprot j).unionEntropy ≤
        (∑ j : Fin N, wProt j) * Real.log (ℱ.card : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hub_prot j) (hwProt j))
    calc
      wZero * C₀.unionEntropy + ∑ j : Fin N, wProt j * (Cprot j).unionEntropy
          ≤ wZero * Real.log (ℱ.card : ℝ) +
              (∑ j : Fin N, wProt j) * Real.log (ℱ.card : ℝ) := add_le_add h1 h2
      _ = (wZero + ∑ j : Fin N, wProt j) * Real.log (ℱ.card : ℝ) := by ring
      _ = Real.log (ℱ.card : ℝ) := by rw [hsum_weights, one_mul]
  linarith

/-- **Exact Converse Partner to `costa_sadhu_mean_constrained_product_sharp` (`arXiv:2610.02295v1`,
eq. 61).**

Under the exact mean-constrained product criterion with factor `γ > 1` for Example-Five protocols
`0 ≤ τ j ≤ 1 / 2`, every finite union-closed set family `ℱ` with `2 ≤ ℱ.card` contains an element
of frequency at least `1 - m`, while `costa_sadhu_mean_constrained_product_sharp` simultaneously
forces `1 - m < liuCeilingConst < 38288526 / 100000000`. -/
theorem exists_freq_ge_of_mean_constrained_criterion
    (wZero : ℝ) (hwZero : 0 ≤ wZero)
    (N : ℕ) (wProt : Fin N → ℝ) (hwProt : ∀ j : Fin N, 0 ≤ wProt j)
    (hsum_weights : wZero + (∑ j : Fin N, wProt j) = 1)
    (τ : Fin N → ℝ) (hτ0 : ∀ j : Fin N, 0 ≤ τ j) (hτhalf : ∀ j : Fin N, τ j ≤ 1 / 2)
    {m γ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hγ_gt : 1 < γ)
    (hprod_crit : ∀ {n : ℕ} (P : FiniteProbLaw n), m ≤ P.mean →
      γ * P.expectedEntropy ≤
        wZero * (∑ i : Fin n, ∑ i' : Fin n,
          P.w i * P.w i' * binEntropy (P.val i * P.val i')) +
        ∑ j : Fin N, wProt j *
          (∑ i : Fin n, P.w i *
            Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2)
    {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hcard : 2 ≤ ℱ.card) (huc : IsUnionClosed ℱ) :
    (∃ a ∈ ℱ.biUnion id, 1 - m ≤ elemFreq ℱ a) ∧
      1 - m < liuCeilingConst ∧ 1 - m < (38288526 : ℝ) / 100000000 := by
  refine ⟨?_, ?_⟩
  · refine exists_freq_ge_of_protocol_product_criterion wZero hwZero N wProt hwProt hsum_weights
      τ hτ0 hτhalf hm0 hm1 (fun P hmean hent_pos => ?_) hcard huc
    have hp := hprod_crit P (le_of_lt hmean)
    rw [← FiniteProbLaw.indepTupleEntropy_two] at hp
    have hlt : 1 * P.expectedEntropy < γ * P.expectedEntropy :=
      mul_lt_mul_of_pos_right hγ_gt hent_pos
    linarith
  · exact costa_sadhu_mean_constrained_product_sharp wZero hwZero N wProt hwProt hsum_weights
      (fun j => exampleFiveProtocol (τ j) (hτ0 j) (by linarith [hτhalf j]))
      (fun j x => Real.sqrt (binEntropy (exampleFiveProb (τ j) x x)))
      (fun j x hx y hy => by
        rw [exampleFiveProtocol_kernel]
        exact sqrt_binEntropy_exampleFiveProb_le (hτ0 j) (hτhalf j) hx hy)
      hm0 hm1 hγ_gt hprod_crit

/-- **Zero-Penalty Bivariate Criterion for Finite Union-Closed Families.**

If a pointwise symmetrized bivariate inequality
`x * binEntropy y + y * binEntropy x ≤ 2 * m * (wZero * binEntropy (x * y) + ∑_j wProt j * √h(I_{τ j}(x, x)) * √h(I_{τ j}(y, y)))`
holds on `[0, 1]^2` for `0 ≤ τ j ≤ 1 / 2` and `m ∈ (0, 1)`, then every finite union-closed family
`ℱ` with `2 ≤ ℱ.card` contains an element `a ∈ ℱ.biUnion id` with `1 - m ≤ elemFreq ℱ a`. -/
theorem exists_freq_ge_of_bivariate_exampleFive
    (wZero : ℝ) (hwZero : 0 ≤ wZero)
    (N : ℕ) (wProt : Fin N → ℝ) (hwProt : ∀ j : Fin N, 0 ≤ wProt j)
    (hsum_weights : wZero + (∑ j : Fin N, wProt j) = 1)
    (τ : Fin N → ℝ) (hτ0 : ∀ j : Fin N, 0 ≤ τ j) (hτhalf : ∀ j : Fin N, τ j ≤ 1 / 2)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hbiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      x * binEntropy y + y * binEntropy x ≤
        2 * m *
          (wZero * binEntropy (x * y) +
            ∑ j : Fin N, wProt j *
              (Real.sqrt (binEntropy (exampleFiveProb (τ j) x x)) *
                Real.sqrt (binEntropy (exampleFiveProb (τ j) y y)))))
    {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hcard : 2 ≤ ℱ.card) (huc : IsUnionClosed ℱ) :
    ∃ a ∈ ℱ.biUnion id, 1 - m ≤ elemFreq ℱ a := by
  refine exists_freq_ge_of_protocol_product_criterion wZero hwZero N wProt hwProt hsum_weights
    τ hτ0 hτhalf hm0 hm1 (fun {n} P hmean hent_pos => ?_) hcard huc
  -- Integrate `hbiv` against `P ⊗ P`:
  have hint :
      ∑ i : Fin n, ∑ i' : Fin n,
        P.w i * P.w i' * (P.val i * binEntropy (P.val i') + P.val i' * binEntropy (P.val i)) ≤
      ∑ i : Fin n, ∑ i' : Fin n,
        P.w i * P.w i' *
          (2 * m *
            (wZero * binEntropy (P.val i * P.val i') +
              ∑ j : Fin N, wProt j *
                (Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i))) *
                  Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i')))))) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun i' _ =>
      mul_le_mul_of_nonneg_left (hbiv (P.val i) (P.val_mem i) (P.val i') (P.val_mem i'))
        (mul_nonneg (P.w_nonneg i) (P.w_nonneg i'))))
  have hlhs :
      (∑ i : Fin n, ∑ i' : Fin n,
        P.w i * P.w i' * (P.val i * binEntropy (P.val i') + P.val i' * binEntropy (P.val i))) =
      2 * P.mean * P.expectedEntropy := by
    unfold FiniteProbLaw.mean FiniteProbLaw.expectedEntropy
    calc
      (∑ i : Fin n, ∑ i' : Fin n,
          P.w i * P.w i' * (P.val i * binEntropy (P.val i') + P.val i' * binEntropy (P.val i)))
          = (∑ i : Fin n, ∑ i' : Fin n, (P.w i * P.val i) * (P.w i' * binEntropy (P.val i'))) +
              (∑ i : Fin n, ∑ i' : Fin n, (P.w i * binEntropy (P.val i)) * (P.w i' * P.val i')) := by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      _ = (∑ i : Fin n, P.w i * P.val i) * (∑ i' : Fin n, P.w i' * binEntropy (P.val i')) +
            (∑ i : Fin n, P.w i * binEntropy (P.val i)) * (∑ i' : Fin n, P.w i' * P.val i') := by
            congr 1 <;>
              (rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm))
      _ = 2 * (∑ i : Fin n, P.w i * P.val i) * (∑ i : Fin n, P.w i * binEntropy (P.val i)) := by
            ring
  have hrhs :
      (∑ i : Fin n, ∑ i' : Fin n,
        P.w i * P.w i' *
          (2 * m *
            (wZero * binEntropy (P.val i * P.val i') +
              ∑ j : Fin N, wProt j *
                (Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i))) *
                  Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))))) =
      2 * m *
        (wZero * P.indepTupleEntropy 2 +
          ∑ j : Fin N, wProt j *
            (∑ i : Fin n, P.w i *
              Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2) := by
    rw [FiniteProbLaw.indepTupleEntropy_two]
    have hsplit :
        (∑ i : Fin n, ∑ i' : Fin n,
          P.w i * P.w i' *
            (2 * m *
              (wZero * binEntropy (P.val i * P.val i') +
                ∑ j : Fin N, wProt j *
                  (Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i))) *
                    Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))))) =
        2 * m * (wZero * ∑ i : Fin n, ∑ i' : Fin n, P.w i * P.w i' * binEntropy (P.val i * P.val i')) +
          2 * m * ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin N,
            wProt j * ((P.w i * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) *
              (P.w i' * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsplit]
    have hswap :
        (∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin N,
          wProt j * ((P.w i * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) *
            (P.w i' * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i')))))) =
        ∑ j : Fin N, wProt j *
          (∑ i : Fin n, P.w i *
            Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2 := by
      calc
        (∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin N,
            wProt j * ((P.w i * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) *
              (P.w i' * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))))
            = ∑ i : Fin n, ∑ j : Fin N, ∑ i' : Fin n,
                wProt j * ((P.w i * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) *
                  (P.w i' * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j : Fin N, ∑ i : Fin n, ∑ i' : Fin n,
              wProt j * ((P.w i * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) *
                (P.w i' * Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i') (P.val i'))))) :=
              Finset.sum_comm
        _ = ∑ j : Fin N, wProt j *
              (∑ i : Fin n, P.w i *
                Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2 := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hswap]
    ring
  rw [hlhs, hrhs] at hint
  have hstrict_lhs : 2 * m * P.expectedEntropy < 2 * P.mean * P.expectedEntropy := by
    nlinarith [mul_lt_mul_of_pos_right hmean hent_pos]
  have hlt_tot := lt_of_lt_of_le hstrict_lhs hint
  have h2m_pos : 0 < 2 * m := by positivity
  exact lt_of_mul_lt_mul_left (by linarith) (le_of_lt h2m_pos)

end TruthMines.UnionClosedProtocolCeiling
