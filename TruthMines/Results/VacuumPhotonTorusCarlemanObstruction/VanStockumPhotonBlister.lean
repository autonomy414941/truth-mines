/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.BrinkmannAndAxisymVacuum

/-!
# Non-Constant Weyl Area Element (`∇ρ_W ≠ 0`) van Stockum Pure-Vacuum Photon-Blister Theorem

Proves:
1. General 2D `laplacian2` calculus (`laplacian2_eventuallyEq`, `laplacian2_const_mul`,
   `laplacian2_add_on`, `laplacian2_sub_on`, and the universal logarithmic Laplacian formula
   `laplacian2_log_pos`).
2. **`Claim.van_stockum_nonconstant_area_photon_torus`**:
   - Every smooth positive cylindrical-harmonic function `Ω(ρ, z)` on `W ⊆ {ρ > 0}` defines an
     exact 4D Lorentzian pure-vacuum spacetime `vanStockumMetric4 Ω` on `planarCylinder4 W` with
     non-constant Weyl area element `ρ_W = ρ` (`∂₂ ρ_W = 1 ≠ 0`), commuting Killing fields `T = ∂₀`
     and `Z = ∂₁`, global temporal function `t`, and no `2π`-quotient closed causal curves.
   - The explicit degree-4 cylindrical-harmonic polynomial `vanStockumBlisterPoly2` produces a
     strict interior positively curved optical blister centered at `(1, 0)` with
     `conformalGaussianCurvature2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (1, 0) = 9 / 32`
     and strictly inward radial optical gradient across `0 < (ρ - 1)² + z² ≤ (1 / 20)²`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Reusable Two-Dimensional Laplacian and Logarithmic Laplacian Identities -/

lemma differentiableAt_pderiv2_of_contDiffAt2 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hc2 : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (pderiv2_1 F) p ∧ DifferentiableAt ℝ (pderiv2_2 F) p := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) p := hc2.fderiv_right (m := 1) (by norm_num)
  exact ⟨(((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p hfd)).differentiableAt
      one_ne_zero,
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p hfd)).differentiableAt
      one_ne_zero⟩

lemma laplacian2_eventuallyEq {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[nhds p] G) :
    laplacian2 F p = laplacian2 G p := by
  have h1 : pderiv2_1 F =ᶠ[nhds p] pderiv2_1 G :=
    h.eventually_nhds.mono fun q hq => by
      unfold pderiv2_1; rw [Filter.EventuallyEq.fderiv_eq hq]
  have h2 : pderiv2_2 F =ᶠ[nhds p] pderiv2_2 G :=
    h.eventually_nhds.mono fun q hq => by
      unfold pderiv2_2; rw [Filter.EventuallyEq.fderiv_eq hq]
  unfold laplacian2
  have h11 : pderiv2_1 (pderiv2_1 F) p = pderiv2_1 (pderiv2_1 G) p := by
    change fderiv ℝ (pderiv2_1 F) p (1, 0) = fderiv ℝ (pderiv2_1 G) p (1, 0)
    rw [h1.fderiv_eq]
  have h22 : pderiv2_2 (pderiv2_2 F) p = pderiv2_2 (pderiv2_2 G) p := by
    change fderiv ℝ (pderiv2_2 F) p (0, 1) = fderiv ℝ (pderiv2_2 G) p (0, 1)
    rw [h2.fderiv_eq]
  rw [h11, h22]

lemma laplacian2_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2 (fun q => c * F q) p = c * laplacian2 F p := by
  unfold laplacian2
  have h1 : pderiv2_1 (fun q => c * F q) = fun q => c * pderiv2_1 F q := by
    funext q; exact (pderiv2_const_mul c F q).1
  have h2 : pderiv2_2 (fun q => c * F q) = fun q => c * pderiv2_2 F q := by
    funext q; exact (pderiv2_const_mul c F q).2
  rw [h1, h2, (pderiv2_const_mul c (pderiv2_1 F) p).1,
    (pderiv2_const_mul c (pderiv2_2 F) p).2]
  ring

lemma laplacian2_add_on {F G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) (hG : ContDiffOn ℝ 2 G W)
    {p : ℝ × ℝ} (hp : p ∈ W) :
    laplacian2 (fun q => F q + G q) p = laplacian2 F p + laplacian2 G p := by
  have h1 : pderiv2_1 (fun q => F q + G q) =ᶠ[nhds p]
      fun q => pderiv2_1 F q + pderiv2_1 G q :=
    Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
      have hdF := ((hF.contDiffAt (hW.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
      have hdG := ((hG.contDiffAt (hW.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
      unfold pderiv2_1
      rw [(hdF.hasFDerivAt.fun_add hdG.hasFDerivAt).fderiv]
      rfl
  have h2 : pderiv2_2 (fun q => F q + G q) =ᶠ[nhds p]
      fun q => pderiv2_2 F q + pderiv2_2 G q :=
    Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
      have hdF := ((hF.contDiffAt (hW.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
      have hdG := ((hG.contDiffAt (hW.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
      unfold pderiv2_2
      rw [(hdF.hasFDerivAt.fun_add hdG.hasFDerivAt).fderiv]
      rfl
  have hdFp := differentiableAt_pderiv2_of_contDiffAt2 (hF.contDiffAt (hW.mem_nhds hp))
  have hdGp := differentiableAt_pderiv2_of_contDiffAt2 (hG.contDiffAt (hW.mem_nhds hp))
  unfold laplacian2
  have h11 : pderiv2_1 (pderiv2_1 (fun q => F q + G q)) p =
      pderiv2_1 (pderiv2_1 F) p + pderiv2_1 (pderiv2_1 G) p := by
    change fderiv ℝ (pderiv2_1 (fun q => F q + G q)) p (1, 0) = _
    rw [h1.fderiv_eq, (hdFp.1.hasFDerivAt.fun_add hdGp.1.hasFDerivAt).fderiv]
    rfl
  have h22 : pderiv2_2 (pderiv2_2 (fun q => F q + G q)) p =
      pderiv2_2 (pderiv2_2 F) p + pderiv2_2 (pderiv2_2 G) p := by
    change fderiv ℝ (pderiv2_2 (fun q => F q + G q)) p (0, 1) = _
    rw [h2.fderiv_eq, (hdFp.2.hasFDerivAt.fun_add hdGp.2.hasFDerivAt).fderiv]
    rfl
  rw [h11, h22]
  ring

lemma laplacian2_log_pos {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) (hpos : ∀ q ∈ W, 0 < F q)
    {p : ℝ × ℝ} (hp : p ∈ W) :
    laplacian2 (fun q => Real.log (F q)) p =
      (F p * laplacian2 F p - gradSq2 F p) / (F p) ^ 2 := by
  have hlog_fd : ∀ q ∈ W,
      HasFDerivAt (fun r => Real.log (F r)) ((F q)⁻¹ • fderiv ℝ F q) q := by
    intro q hq
    have hdF := ((hF.contDiffAt (hW.mem_nhds hq)).of_le (by norm_num)).differentiableAt one_ne_zero
    exact (Real.hasDerivAt_log (hpos q hq).ne').comp_hasFDerivAt q hdF.hasFDerivAt
  have h1 : pderiv2_1 (fun r => Real.log (F r)) =ᶠ[nhds p] fun q => pderiv2_1 F q / F q :=
    Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
      unfold pderiv2_1
      rw [(hlog_fd q hq).fderiv]
      simp [div_eq_inv_mul]
  have h2 : pderiv2_2 (fun r => Real.log (F r)) =ᶠ[nhds p] fun q => pderiv2_2 F q / F q :=
    Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
      unfold pderiv2_2
      rw [(hlog_fd q hq).fderiv]
      simp [div_eq_inv_mul]
  have hdF_p := ((hF.contDiffAt (hW.mem_nhds hp)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hdFp := differentiableAt_pderiv2_of_contDiffAt2 (hF.contDiffAt (hW.mem_nhds hp))
  have hFp_ne : F p ≠ 0 := (hpos p hp).ne'
  have h11 : pderiv2_1 (pderiv2_1 (fun r => Real.log (F r))) p =
      (pderiv2_1 (pderiv2_1 F) p * F p - pderiv2_1 F p * pderiv2_1 F p) / (F p) ^ 2 := by
    change fderiv ℝ (pderiv2_1 (fun r => Real.log (F r))) p (1, 0) = _
    rw [h1.fderiv_eq, fderiv_div_real_apply hdFp.1 hdF_p hFp_ne (1, 0)]
    rfl
  have h22 : pderiv2_2 (pderiv2_2 (fun r => Real.log (F r))) p =
      (pderiv2_2 (pderiv2_2 F) p * F p - pderiv2_2 F p * pderiv2_2 F p) / (F p) ^ 2 := by
    change fderiv ℝ (pderiv2_2 (fun r => Real.log (F r))) p (0, 1) = _
    rw [h2.fderiv_eq, fderiv_div_real_apply hdFp.2 hdF_p hFp_ne (0, 1)]
    rfl
  unfold laplacian2 gradSq2
  rw [h11, h22]
  ring

/-! ### 2. Polynomial Calculus of `vanStockumBlisterPoly2` -/

private lemma hasFDerivAt_fst_pow (k : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ k)
      (((k : ℝ) * p.1 ^ (k - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hd := (hasDerivAt_pow k p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext <;> simp

private lemma hasFDerivAt_snd_pow (k : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ k)
      (((k : ℝ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hd := (hasDerivAt_pow k p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext <;> simp

lemma contDiff_vanStockumBlisterPoly2 :
    ContDiff ℝ (⊤ : ℕ∞) vanStockumBlisterPoly2 := by
  unfold vanStockumBlisterPoly2
  exact (contDiff_const.sub
    (contDiff_const.mul ((contDiff_const.mul (contDiff_snd.pow 2)).sub (contDiff_fst.pow 2)))).sub
    (contDiff_const.mul
      (((contDiff_const.mul (contDiff_snd.pow 4)).sub
        ((contDiff_const.mul (contDiff_snd.pow 2)).mul (contDiff_fst.pow 2))).add
        (contDiff_const.mul (contDiff_fst.pow 4))))

lemma hasFDerivAt_vanStockumBlisterPoly2 (p : ℝ × ℝ) :
    HasFDerivAt vanStockumBlisterPoly2
      (((39 / 4 : ℝ) * p.1 + 15 * p.2 ^ 2 * p.1 - (15 / 4 : ℝ) * p.1 ^ 3) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(39 / 2 : ℝ) * p.2 - 10 * p.2 ^ 3 + 15 * p.2 * p.1 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  unfold vanStockumBlisterPoly2
  have hf2 := hasFDerivAt_fst_pow 2 p
  have hf4 := hasFDerivAt_fst_pow 4 p
  have hs2 := hasFDerivAt_snd_pow 2 p
  have hs4 := hasFDerivAt_snd_pow 4 p
  have hfd := ((hasFDerivAt_const (1 / 16 : ℝ) p).fun_sub
    (((hs2.const_mul 2).fun_sub hf2).const_mul (39 / 8 : ℝ))).fun_sub
    ((((hs4.const_mul 8).fun_sub ((hs2.const_mul 24).fun_mul hf2)).fun_add
      (hf4.const_mul 3)).const_mul (5 / 16 : ℝ))
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  norm_num
  ring

lemma pderiv2_1_vanStockumBlisterPoly2 (p : ℝ × ℝ) :
    pderiv2_1 vanStockumBlisterPoly2 p =
      (39 / 4 : ℝ) * p.1 + 15 * p.2 ^ 2 * p.1 - (15 / 4 : ℝ) * p.1 ^ 3 := by
  unfold pderiv2_1
  rw [(hasFDerivAt_vanStockumBlisterPoly2 p).fderiv]
  simp

lemma pderiv2_2_vanStockumBlisterPoly2 (p : ℝ × ℝ) :
    pderiv2_2 vanStockumBlisterPoly2 p =
      -(39 / 2 : ℝ) * p.2 - 10 * p.2 ^ 3 + 15 * p.2 * p.1 ^ 2 := by
  unfold pderiv2_2
  rw [(hasFDerivAt_vanStockumBlisterPoly2 p).fderiv]
  simp

lemma pderiv2_11_vanStockumBlisterPoly2 (p : ℝ × ℝ) :
    pderiv2_1 (pderiv2_1 vanStockumBlisterPoly2) p =
      (39 / 4 : ℝ) + 15 * p.2 ^ 2 - (45 / 4 : ℝ) * p.1 ^ 2 := by
  have hfn : pderiv2_1 vanStockumBlisterPoly2 =
      fun q : ℝ × ℝ => (39 / 4 : ℝ) * q.1 + 15 * q.2 ^ 2 * q.1 - (15 / 4 : ℝ) * q.1 ^ 3 :=
    funext pderiv2_1_vanStockumBlisterPoly2
  rw [hfn]
  unfold pderiv2_1
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hf3 := hasFDerivAt_fst_pow 3 p
  have hs2 := hasFDerivAt_snd_pow 2 p
  have hfd := ((hf1.const_mul (39 / 4 : ℝ)).fun_add ((hs2.const_mul 15).fun_mul hf1)).fun_sub
    (hf3.const_mul (15 / 4 : ℝ))
  change fderiv ℝ (fun q : ℝ × ℝ =>
    (39 / 4 : ℝ) * (ContinuousLinearMap.fst ℝ ℝ ℝ) q +
      15 * q.2 ^ 2 * (ContinuousLinearMap.fst ℝ ℝ ℝ) q - (15 / 4 : ℝ) * q.1 ^ 3) p (1, 0) = _
  rw [hfd.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  norm_num
  ring

lemma pderiv2_22_vanStockumBlisterPoly2 (p : ℝ × ℝ) :
    pderiv2_2 (pderiv2_2 vanStockumBlisterPoly2) p =
      -(39 / 2 : ℝ) - 30 * p.2 ^ 2 + 15 * p.1 ^ 2 := by
  have hfn : pderiv2_2 vanStockumBlisterPoly2 =
      fun q : ℝ × ℝ => -(39 / 2 : ℝ) * q.2 - 10 * q.2 ^ 3 + 15 * q.2 * q.1 ^ 2 :=
    funext pderiv2_2_vanStockumBlisterPoly2
  rw [hfn]
  unfold pderiv2_2
  have hs1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hs3 := hasFDerivAt_snd_pow 3 p
  have hf2 := hasFDerivAt_fst_pow 2 p
  have hfd := ((hs1.const_mul (-(39 / 2 : ℝ))).fun_sub (hs3.const_mul 10)).fun_add
    ((hs1.const_mul 15).fun_mul hf2)
  change fderiv ℝ (fun q : ℝ × ℝ =>
    -(39 / 2 : ℝ) * (ContinuousLinearMap.snd ℝ ℝ ℝ) q - 10 * q.2 ^ 3 +
      15 * (ContinuousLinearMap.snd ℝ ℝ ℝ) q * q.1 ^ 2) p (0, 1) = _
  rw [hfd.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  norm_num
  ring

/-! ### 3. Pure-Vacuum Positivity Domain `vanStockumBlisterDomain2` and Collar Estimates -/

/-- Explicit open half-plane positivity domain `{1/2 < ρ ∧ 0 < Ω_*(ρ, z)}` around `(1, 0)`. -/
def vanStockumBlisterDomain2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (1 / 2 : ℝ) < p.1 ∧ 0 < vanStockumBlisterPoly2 p}

lemma isOpen_vanStockumBlisterDomain2 : IsOpen vanStockumBlisterDomain2 :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const contDiff_vanStockumBlisterPoly2.continuous)

lemma isCylindricalHarmonicPosOn2_vanStockumBlisterPoly2 :
    IsCylindricalHarmonicPosOn2 vanStockumBlisterPoly2 vanStockumBlisterDomain2 := by
  refine ⟨isOpen_vanStockumBlisterDomain2, fun _ hp => by linarith [hp.1], fun _ hp => hp.2,
    contDiff_vanStockumBlisterPoly2.contDiffOn, ?_⟩
  intro p hp
  have hρ_ne : p.1 ≠ 0 := by linarith [hp.1]
  rw [pderiv2_11_vanStockumBlisterPoly2, pderiv2_1_vanStockumBlisterPoly2,
    pderiv2_22_vanStockumBlisterPoly2]
  field_simp [hρ_ne]
  ring

lemma collar_mem_vanStockumBlisterDomain2 {p : ℝ × ℝ}
    (hr : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2) :
    p ∈ vanStockumBlisterDomain2 := by
  let u : ℝ := p.1 - 1
  let z : ℝ := p.2
  have hu_sq : u ^ 2 ≤ 1 / 400 := by dsimp [u, z] at hr ⊢; nlinarith [sq_nonneg z]
  have hz_sq : z ^ 2 ≤ 1 / 400 := by dsimp [u, z] at hr ⊢; nlinarith [sq_nonneg u]
  have hu_abs : |u| ≤ 1 / 20 := by
    have hsq : u ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at habs
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu_abs
  have hp1 : p.1 = 1 + u := by dsimp [u]; ring
  refine ⟨by linarith, ?_⟩
  have hpoly : vanStockumBlisterPoly2 p =
      (1477 / 400 : ℝ) - (243 / 1280 : ℝ) * u ^ 2 - (121 / 160 : ℝ) * z ^ 2 +
        6 * (1 / 20 + u) +
        (3 / 4 : ℝ) * (1 / 400 - u ^ 2) +
        (9 / 4 : ℝ) * (1 / 400 - z ^ 2) +
        (15 / 4 : ℝ) * u ^ 2 * (1 / 20 - u) +
        15 * z ^ 2 * (1 / 20 + u) +
        (15 / 16 : ℝ) * u ^ 2 * (1 / 400 - u ^ 2) +
        (15 / 2 : ℝ) * u ^ 2 * z ^ 2 +
        (5 / 2 : ℝ) * z ^ 2 * (1 / 400 - z ^ 2) := by
    unfold vanStockumBlisterPoly2
    dsimp [z]
    rw [hp1]
    ring
  rw [hpoly]
  have h1 : 0 ≤ 6 * (1 / 20 + u) := by linarith
  have h2 : 0 ≤ (3 / 4 : ℝ) * (1 / 400 - u ^ 2) := by linarith
  have h3 : 0 ≤ (9 / 4 : ℝ) * (1 / 400 - z ^ 2) := by linarith
  have h4 : 0 ≤ (15 / 4 : ℝ) * u ^ 2 * (1 / 20 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith)
  have h5 : 0 ≤ 15 * z ^ 2 * (1 / 20 + u) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
  have h6 : 0 ≤ (15 / 16 : ℝ) * u ^ 2 * (1 / 400 - u ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith)
  have h7 : 0 ≤ (15 / 2 : ℝ) * u ^ 2 * z ^ 2 := by positivity
  have h8 : 0 ≤ (5 / 2 : ℝ) * z ^ 2 * (1 / 400 - z ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
  linarith

lemma hasFDerivAt_vanStockumOpticalFactor2_blister {p : ℝ × ℝ} (hρ : 0 < p.1) :
    HasFDerivAt (vanStockumOpticalFactor2 vanStockumBlisterPoly2)
      ((p.1 ^ (-(5 / 2 : ℝ)) *
          (p.1 * pderiv2_1 vanStockumBlisterPoly2 p -
            (3 / 2 : ℝ) * vanStockumBlisterPoly2 p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (p.1 ^ (-(3 / 2 : ℝ)) * pderiv2_2 vanStockumBlisterPoly2 p) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  unfold vanStockumOpticalFactor2
  have h1 := pderiv2_fst_rpow (r := -(3 / 2 : ℝ)) hρ
  have h2 := hasFDerivAt_vanStockumBlisterPoly2 p
  have hmul := h1.fun_mul h2
  have hrp1 : (-(3 / 2 : ℝ) - 1 : ℝ) = -(5 / 2 : ℝ) := by norm_num
  have hrp2 : p.1 ^ (-(3 / 2 : ℝ)) = p.1 ^ (-(5 / 2 : ℝ)) * p.1 := by
    have h := Real.rpow_add_one hρ.ne' (-(5 / 2 : ℝ))
    have hexp : (-(5 / 2 : ℝ) + 1 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp] at h
    exact h
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, pderiv2_1_vanStockumBlisterPoly2,
    pderiv2_2_vanStockumBlisterPoly2, hrp1]
  rw [hrp2]
  ring

lemma vanStockumBlister_radial_grad_neg {p : ℝ × ℝ}
    (hpos : 0 < (p.1 - 1) ^ 2 + p.2 ^ 2)
    (hr : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2) :
    pderiv2_1 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * (p.1 - 1) +
      pderiv2_2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * p.2 < 0 := by
  have hp_mem := collar_mem_vanStockumBlisterDomain2 hr
  have hρ : 0 < p.1 := by linarith [hp_mem.1]
  have hfd := hasFDerivAt_vanStockumOpticalFactor2_blister hρ
  have hd1 : pderiv2_1 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p =
      p.1 ^ (-(5 / 2 : ℝ)) *
        (p.1 * pderiv2_1 vanStockumBlisterPoly2 p - (3 / 2 : ℝ) * vanStockumBlisterPoly2 p) := by
    change fderiv ℝ (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p (1, 0) = _
    rw [hfd.fderiv]; simp
  have hd2 : pderiv2_2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p =
      p.1 ^ (-(5 / 2 : ℝ)) * (p.1 * pderiv2_2 vanStockumBlisterPoly2 p) := by
    change fderiv ℝ (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p (0, 1) = _
    rw [hfd.fderiv]; simp
    have hrp2 : p.1 ^ (-(3 / 2 : ℝ)) = p.1 ^ (-(5 / 2 : ℝ)) * p.1 := by
      have h := Real.rpow_add_one hρ.ne' (-(5 / 2 : ℝ))
      have hexp : (-(5 / 2 : ℝ) + 1 : ℝ) = -(3 / 2 : ℝ) := by norm_num
      rw [hexp] at h; exact h
    rw [hrp2]; ring
  let u : ℝ := p.1 - 1
  let z : ℝ := p.2
  have hu_sq : u ^ 2 ≤ 1 / 400 := by dsimp [u, z] at hr ⊢; nlinarith [sq_nonneg z]
  have hz_sq : z ^ 2 ≤ 1 / 400 := by dsimp [u, z] at hr ⊢; nlinarith [sq_nonneg u]
  have hu_abs : |u| ≤ 1 / 20 := by
    have hsq : u ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at habs
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu_abs
  have hp1 : p.1 = 1 + u := by dsimp [u]; ring
  let Prad : ℝ :=
    (p.1 * pderiv2_1 vanStockumBlisterPoly2 p - (3 / 2 : ℝ) * vanStockumBlisterPoly2 p) * u +
      (p.1 * pderiv2_2 vanStockumBlisterPoly2 p) * z
  have hrad_eq :
      pderiv2_1 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * (p.1 - 1) +
        pderiv2_2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) p * p.2 =
        p.1 ^ (-(5 / 2 : ℝ)) * Prad := by
    rw [hd1, hd2]; dsimp [Prad, u, z]; ring
  have hPrad_sos :
      -Prad =
        (627 / 160 : ℝ) * u ^ 2 + (2781 / 1280 : ℝ) * z ^ 2 +
          (93 / 8 : ℝ) * u ^ 2 * (1 / 20 + u) +
          (351 / 8 : ℝ) * z ^ 2 * (1 / 20 - u) +
          (1185 / 128 : ℝ) * u ^ 4 +
          (855 / 16 : ℝ) * z ^ 2 * (1 / 400 - u ^ 2) +
          (155 / 16 : ℝ) * z ^ 4 +
          (75 / 32 : ℝ) * u ^ 4 * (1 / 20 + u) +
          (75 / 4 : ℝ) * u ^ 2 * z ^ 2 * (1 / 20 - u) +
          (25 / 4 : ℝ) * z ^ 4 * (1 / 20 + u) := by
    dsimp [Prad]
    rw [pderiv2_1_vanStockumBlisterPoly2, pderiv2_2_vanStockumBlisterPoly2]
    unfold vanStockumBlisterPoly2
    dsimp [z]
    rw [hp1]
    ring
  have hPrad_neg : Prad < 0 := by
    have ht0 : 0 < (627 / 160 : ℝ) * u ^ 2 + (2781 / 1280 : ℝ) * z ^ 2 := by
      dsimp [u, z] at hpos ⊢
      nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]
    have ht1 : 0 ≤ (93 / 8 : ℝ) * u ^ 2 * (1 / 20 + u) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith)
    have ht2 : 0 ≤ (351 / 8 : ℝ) * z ^ 2 * (1 / 20 - u) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
    have ht3 : 0 ≤ (1185 / 128 : ℝ) * u ^ 4 := by positivity
    have ht4 : 0 ≤ (855 / 16 : ℝ) * z ^ 2 * (1 / 400 - u ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
    have ht5 : 0 ≤ (155 / 16 : ℝ) * z ^ 4 := by positivity
    have ht6 : 0 ≤ (75 / 32 : ℝ) * u ^ 4 * (1 / 20 + u) :=
      mul_nonneg (by positivity) (by linarith)
    have ht7 : 0 ≤ (75 / 4 : ℝ) * u ^ 2 * z ^ 2 * (1 / 20 - u) :=
      mul_nonneg (by positivity) (by linarith)
    have ht8 : 0 ≤ (25 / 4 : ℝ) * z ^ 4 * (1 / 20 + u) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  rw [hrad_eq]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hρ _) hPrad_neg

lemma vanStockumBlister_strict_max {p : ℝ × ℝ}
    (hpos : 0 < (p.1 - 1) ^ 2 + p.2 ^ 2)
    (hr : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2) :
    vanStockumOpticalFactor2 vanStockumBlisterPoly2 p <
      vanStockumOpticalFactor2 vanStockumBlisterPoly2 (1, 0) := by
  let E := vanStockumOpticalFactor2 vanStockumBlisterPoly2
  let u : ℝ := p.1 - 1
  let z : ℝ := p.2
  let ray : ℝ → ℝ × ℝ := fun t => (1 + t * u, t * z)
  have hray_r : ∀ t ∈ Icc (0 : ℝ) 1,
      ((ray t).1 - 1) ^ 2 + (ray t).2 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    intro t ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have heq : ((ray t).1 - 1) ^ 2 + (ray t).2 ^ 2 = t ^ 2 * (u ^ 2 + z ^ 2) := by
      dsimp [ray]; ring
    rw [heq]
    nlinarith [ht.1]
  have hray_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => E (ray s))
        (pderiv2_1 E (ray t) * u + pderiv2_2 E (ray t) * z) t := by
    intro t ht
    have hmem := collar_mem_vanStockumBlisterDomain2 (hray_r t ht)
    have hρt : 0 < (ray t).1 := by linarith [hmem.1]
    have hfdE := hasFDerivAt_vanStockumOpticalFactor2_blister hρt
    have hd_ray : HasDerivAt ray (u, z) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s * u) u t := by
        simpa using ((hasDerivAt_id t).mul_const u).const_add 1
      have h2 : HasDerivAt (fun s : ℝ => s * z) z t := by
        simpa using (hasDerivAt_id t).mul_const z
      exact h1.prodMk h2
    have hcomp := hfdE.comp_hasDerivAt t hd_ray
    have hd1 : pderiv2_1 E (ray t) =
        (ray t).1 ^ (-(5 / 2 : ℝ)) *
          ((ray t).1 * pderiv2_1 vanStockumBlisterPoly2 (ray t) -
            (3 / 2 : ℝ) * vanStockumBlisterPoly2 (ray t)) := by
      change fderiv ℝ (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (ray t) (1, 0) = _
      rw [hfdE.fderiv]; simp
    have hd2 : pderiv2_2 E (ray t) =
        (ray t).1 ^ (-(3 / 2 : ℝ)) * pderiv2_2 vanStockumBlisterPoly2 (ray t) := by
      change fderiv ℝ (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (ray t) (0, 1) = _
      rw [hfdE.fderiv]; simp
    refine hcomp.congr_deriv ?_
    rw [hd1, hd2]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hcont : ContinuousOn (fun s => E (ray s)) (Icc (0 : ℝ) 1) :=
    fun t ht => (hray_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => E (ray s))
    (fun t => pderiv2_1 E (ray t) * u + pderiv2_2 E (ray t) * z) zero_lt_one hcont
    (fun t ht => hray_deriv t (Ioo_subset_Icc_self ht))
  have hξ_pos : 0 < ((ray ξ).1 - 1) ^ 2 + (ray ξ).2 ^ 2 := by
    have heq : ((ray ξ).1 - 1) ^ 2 + (ray ξ).2 ^ 2 = ξ ^ 2 * ((p.1 - 1) ^ 2 + p.2 ^ 2) := by
      dsimp [ray, u, z]; ring
    rw [heq]
    exact mul_pos (sq_pos_of_pos hξ.1) hpos
  have hrad_ξ := vanStockumBlister_radial_grad_neg hξ_pos (hray_r ξ (Ioo_subset_Icc_self hξ))
  have hξ_mul :
      ξ * (pderiv2_1 E (ray ξ) * u + pderiv2_2 E (ray ξ) * z) =
        pderiv2_1 E (ray ξ) * ((ray ξ).1 - 1) + pderiv2_2 E (ray ξ) * (ray ξ).2 := by
    dsimp [ray]; ring
  have hderiv_neg : pderiv2_1 E (ray ξ) * u + pderiv2_2 E (ray ξ) * z < 0 := by
    rcases lt_or_ge (pderiv2_1 E (ray ξ) * u + pderiv2_2 E (ray ξ) * z) 0 with hlt | hge
    · exact hlt
    · exfalso
      have : 0 ≤ ξ * (pderiv2_1 E (ray ξ) * u + pderiv2_2 E (ray ξ) * z) :=
        mul_nonneg hξ.1.le hge
      linarith
  have hray1 : ray 1 = p := by
    ext <;> dsimp [ray, u, z] <;> ring
  have hray0 : ray 0 = (1, 0) := by
    ext <;> dsimp [ray] <;> ring
  rw [hray1, hray0, sub_zero, div_one] at hslope
  linarith

lemma vanStockumBlister_gaussianCurvature_center :
    conformalGaussianCurvature2 (vanStockumOpticalFactor2 vanStockumBlisterPoly2) (1, 0) =
      (9 / 32 : ℝ) := by
  have hc_mem : ((1 : ℝ), (0 : ℝ)) ∈ vanStockumBlisterDomain2 :=
    collar_mem_vanStockumBlisterDomain2 (by norm_num)
  have hlog_eq :
      (fun q => Real.log (vanStockumOpticalFactor2 vanStockumBlisterPoly2 q)) =ᶠ[nhds (1, 0)]
        fun q => -(3 / 2 : ℝ) * Real.log q.1 + Real.log (vanStockumBlisterPoly2 q) :=
    Filter.eventually_of_mem (isOpen_vanStockumBlisterDomain2.mem_nhds hc_mem) fun q hq => by
      dsimp only
      have hqρ : 0 < q.1 := by linarith [hq.1]
      unfold vanStockumOpticalFactor2
      rw [Real.log_mul (Real.rpow_pos_of_pos hqρ _).ne' hq.2.ne', Real.log_rpow hqρ]
  have hcd_log1 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => -(3 / 2 : ℝ) * Real.log q.1)
      vanStockumBlisterDomain2 :=
    contDiffOn_const.mul (contDiff_fst.contDiffOn.log fun q hq => by linarith [hq.1])
  have hcd_log2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => Real.log (vanStockumBlisterPoly2 q))
      vanStockumBlisterDomain2 :=
    (contDiff_vanStockumBlisterPoly2.contDiffOn.of_le (by simp)).log fun q hq => hq.2.ne'
  have hlap_split :
      laplacian2 (fun q => Real.log (vanStockumOpticalFactor2 vanStockumBlisterPoly2 q)) (1, 0) =
        -(3 / 2 : ℝ) * laplacian2 (fun q : ℝ × ℝ => Real.log q.1) (1, 0) +
          laplacian2 (fun q : ℝ × ℝ => Real.log (vanStockumBlisterPoly2 q)) (1, 0) := by
    rw [laplacian2_eventuallyEq hlog_eq,
      laplacian2_add_on isOpen_vanStockumBlisterDomain2 hcd_log1 hcd_log2 hc_mem,
      laplacian2_const_mul]
  have hlap_rho : laplacian2 (fun q : ℝ × ℝ => Real.log q.1) (1, 0) = -1 := by
    rw [laplacian2_log_pos isOpen_vanStockumBlisterDomain2
      (contDiff_fst.contDiffOn (n := 2)) (fun q hq => by linarith [hq.1]) hc_mem]
    have hp1 : pderiv2_1 (Prod.fst : ℝ × ℝ → ℝ) = fun _ => 1 := by
      funext q; unfold pderiv2_1
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) q (1, 0) = 1
      rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl
    have hp2 : pderiv2_2 (Prod.fst : ℝ × ℝ → ℝ) = fun _ => 0 := by
      funext q; unfold pderiv2_2
      change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) q (0, 1) = 0
      rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]; rfl
    unfold laplacian2 gradSq2
    rw [hp1, hp2]
    have hz1 : pderiv2_1 (fun _ : ℝ × ℝ => (1 : ℝ)) (1, 0) = 0 := by unfold pderiv2_1; simp
    have hz2 : pderiv2_2 (fun _ : ℝ × ℝ => (0 : ℝ)) (1, 0) = 0 := by unfold pderiv2_2; simp
    rw [hz1, hz2]
    norm_num
  have hlap_om :
      laplacian2 (fun q : ℝ × ℝ => Real.log (vanStockumBlisterPoly2 q)) (1, 0) =
        -(15 / 4 : ℝ) := by
    rw [laplacian2_log_pos isOpen_vanStockumBlisterDomain2
      (contDiff_vanStockumBlisterPoly2.contDiffOn.of_le (by simp)) (fun _ hq => hq.2) hc_mem]
    unfold laplacian2 gradSq2
    rw [pderiv2_11_vanStockumBlisterPoly2, pderiv2_22_vanStockumBlisterPoly2,
      pderiv2_1_vanStockumBlisterPoly2, pderiv2_2_vanStockumBlisterPoly2]
    unfold vanStockumBlisterPoly2
    norm_num
  unfold conformalGaussianCurvature2
  rw [hlap_split, hlap_rho, hlap_om]
  unfold vanStockumOpticalFactor2 vanStockumBlisterPoly2
  norm_num

/-! ### 4. Proof of `Claim.van_stockum_nonconstant_area_photon_torus` -/

theorem van_stockum_nonconstant_area_photon_torus_holds :
    Claim.van_stockum_nonconstant_area_photon_torus := by
  constructor
  · intro Ω W hΩ
    have hW := hΩ.isOpen_W
    have hX : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * Ω p) W :=
      (contDiff_fst.contDiffOn.mul hΩ.smooth).of_le (by simp)
    have hh : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * (Ω p + 1)) W :=
      (contDiff_fst.contDiffOn.mul (hΩ.smooth.add contDiffOn_const)).of_le (by simp)
    have hY : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 * (Ω p + 2)) W :=
      (contDiff_fst.contDiffOn.mul (hΩ.smooth.add contDiffOn_const)).of_le (by simp)
    have hC : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.1 ^ (-(1 / 2 : ℝ))) W :=
      (contDiff_fst.contDiffOn (n := 1)).rpow_const_of_ne fun p hp => (hΩ.rho_pos p hp).ne'
    obtain ⟨hkT, hkZ⟩ := isKillingField4_stationary_and_axial hW hX hh hY hC
    have hY_pos : ∀ p ∈ W, 0 < p.1 * (Ω p + 2) := fun p hp =>
      mul_pos (hΩ.rho_pos p hp) (by linarith [hΩ.omega_pos p hp])
    have hC_pos : ∀ p ∈ W, 0 < p.1 ^ (-(1 / 2 : ℝ)) := fun p hp =>
      Real.rpow_pos_of_pos (hΩ.rho_pos p hp) _
    refine ⟨satisfiesEinsteinVacuum4_vanStockum hΩ, hkT, hkZ, ?_,
      noQuotientClosedCausalCurve4_axisym (2 * Real.pi) hY_pos hC_pos⟩
    intro x hx
    have hp : (x 2, x 3) ∈ W := hx
    have hρ : 0 < x 2 := hΩ.rho_pos (x 2, x 3) hp
    have hω : 0 < Ω (x 2, x 3) := hΩ.omega_pos (x 2, x 3) hp
    have hdet2 : ∀ z : Vec4,
        (vanStockumMetric4 Ω z 0 1) ^ 2 -
          vanStockumMetric4 Ω z 0 0 * vanStockumMetric4 Ω z 1 1 = (z 2) ^ 2 := by
      intro z
      unfold vanStockumMetric4 stationaryAxisymMetric4
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨?_, hdet2 x, ?_, ?_⟩
    · unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4 vanStockumMetric4
        stationaryAxisymMetric4
      simp only [Fin.sum_univ_four, Fin.isValue, basisVec4_apply_ite, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    · have hev :
          (fun z : Vec4 =>
            Real.sqrt ((vanStockumMetric4 Ω z 0 1) ^ 2 -
              vanStockumMetric4 Ω z 0 0 * vanStockumMetric4 Ω z 1 1)) =ᶠ[nhds x]
            (EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ) :=
        Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz => by
          dsimp only
          rw [hdet2 z, Real.sqrt_sq (hΩ.rho_pos (z 2, z 3) hz).le]
          rfl
      unfold pderiv4
      rw [hev.fderiv_eq, (EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ).fderiv]
      change basisVec4 2 2 = 1
      simp [basisVec4_apply_ite]
    · have hD : 0 < (x 2 * (Ω (x 2, x 3) + 1)) ^ 2 -
          (x 2 * Ω (x 2, x 3)) * (x 2 * (Ω (x 2, x 3) + 2)) := by
        have hsq : (x 2 * (Ω (x 2, x 3) + 1)) ^ 2 -
            (x 2 * Ω (x 2, x 3)) * (x 2 * (Ω (x 2, x 3) + 2)) = (x 2) ^ 2 := by ring
        rw [hsq]; exact sq_pos_of_pos hρ
      unfold vanStockumMetric4
      rw [gradNormSq4_temporalCoord4_axisym hD (hC_pos (x 2, x 3) hp)]
      have hsq : (x 2 * (Ω (x 2, x 3) + 1)) ^ 2 -
          (x 2 * Ω (x 2, x 3)) * (x 2 * (Ω (x 2, x 3) + 2)) = (x 2) ^ 2 := by ring
      rw [hsq]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (hY_pos (x 2, x 3) hp)) (sq_pos_of_pos hρ)
  · refine ⟨vanStockumBlisterDomain2, (1 / 20 : ℝ),
      isCylindricalHarmonicPosOn2_vanStockumBlisterPoly2, by norm_num,
      fun _ hr => collar_mem_vanStockumBlisterDomain2 hr,
      vanStockumBlister_gaussianCurvature_center, ?_⟩
    intro p hpos hr
    exact ⟨vanStockumBlister_strict_max hpos hr, vanStockumBlister_radial_grad_neg hpos hr⟩

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
