module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TruthMines.Results.BlochAndLandauConstants.PrimalTree
public import TruthMines.Results.BlochAndLandauConstants.InnerStripCert
public import TruthMines.Results.BlochAndLandauConstants.LowMidStripCert
public import TruthMines.Results.BlochAndLandauConstants.HighMidStripCert
public import TruthMines.Results.BlochAndLandauConstants.OuterStripCert

/-!
# Certified Multi-Radius Lower Bounds for Bloch's and Landau's Constants

Combines the 3D rotational/conjugation symmetry reduction (`le_blochConstant_of_symm_normalized`),
the universal dual-LP third-coefficient bound `‖a₃‖ ≤ 33 / 10` (`thirdCoeffUpper_cert`),
Bonk's distortion inequality (`bonk_re_pos`), radial positivity slice chains, and the four-band
analytic/primal-tree certificate suite (`InnerStripCert`, `LowMidStripCert`, `HighMidStripCert`,
`OuterStripCert`) to prove:

* `(44841271 : ℝ) / 100000000 ≤ blochConstant` ($\mathcal{B} \ge 0.44841271$),
* `Real.sqrt 3 / 4 + 77 / 5000 ≤ blochConstant` ($\mathcal{B} \ge \frac{\sqrt{3}}{4} + 0.0154$),
* `Real.sqrt 3 / 4 + 153 / 10000 < blochConstant` ($\mathcal{B} > \frac{\sqrt{3}}{4} + 0.0153$,
  strictly exceeding Wikström's 2026 unformalized lower bound),
* `Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant` (settling the open
  Chen–Gauthier formalization target in `FormalConjectures/Wikipedia/Bloch.lean`),
* `blochConstant ≤ locallyUnivalentBlochConstant ≤ 1` and the induced lower bounds on
  `locallyUnivalentBlochConstant`, `univalentBlochConstant`, and `landauConstant`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set

/-! ## Inclusion `blochConstant ≤ locallyUnivalentBlochConstant ≤ 1` -/

lemma zero_mem_locallyUnivalentBlochSet :
    (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) →
      ∃ (w : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball w B) ∧
        MapsTo g (ball w B) (ball 0 1) ∧ ∀ ζ ∈ ball w B, f (g ζ) = ζ} := by
  intro _ _ _ _
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · simp [ball_zero]
  · intro ζ hζ; simp [ball_zero] at hζ
  · intro ζ hζ; simp [ball_zero] at hζ

lemma locallyUnivalentBlochSet_bddAbove :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) →
      ∃ (w : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball w B) ∧
        MapsTo g (ball w B) (ball 0 1) ∧ ∀ ζ ∈ ball w B, f (g ζ) = ζ} := by
  refine ⟨1, fun B hB => ?_⟩
  rcases hB id differentiableOn_id (by simp) (fun _ _ => by simp) with ⟨w, g, _, hmaps, hinv⟩
  by_cases hpos : 0 < B
  · refine radius_le_of_ball_subset_ball (x := w) (y := 0) hpos ?_
    intro ζ hζ
    have hgζ : g ζ ∈ ball (0 : ℂ) 1 := hmaps hζ
    have heq : g ζ = ζ := hinv ζ hζ
    rwa [← heq]
  · linarith

/-- `locallyUnivalentBlochConstant ≤ 1` ($\mathcal{B}_\infty \le 1$). -/
theorem locallyUnivalentBlochConstant_le_one : locallyUnivalentBlochConstant ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_locallyUnivalentBlochSet⟩ fun B hB => ?_
  rcases hB id differentiableOn_id (by simp) (fun _ _ => by simp) with ⟨w, g, _, hmaps, hinv⟩
  by_cases hpos : 0 < B
  · refine radius_le_of_ball_subset_ball (x := w) (y := 0) hpos ?_
    intro ζ hζ
    have hgζ : g ζ ∈ ball (0 : ℂ) 1 := hmaps hζ
    have heq : g ζ = ζ := hinv ζ hζ
    rwa [← heq]
  · linarith

/-- `blochConstant ≤ locallyUnivalentBlochConstant` ($\mathcal{B} \le \mathcal{B}_\infty$):
every injective holomorphic image `f '' S = ball w B` of an open domain `S ⊆ ball 0 1` under a
locally univalent map `f` admits a holomorphic right inverse `g : ball w B → S ⊆ ball 0 1`. -/
theorem blochConstant_le_locallyUnivalentBlochConstant :
    blochConstant ≤ locallyUnivalentBlochConstant := by
  refine csSup_le_csSup locallyUnivalentBlochSet_bddAbove ⟨0, zero_mem_blochSet⟩ ?_
  intro B hB f hf hd0 hnc
  by_cases hB0 : B ≤ 0
  · refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
    · simp [ball_eq_empty.mpr hB0]
    · intro ζ hζ; simp [ball_eq_empty.mpr hB0] at hζ
    · intro ζ hζ; simp [ball_eq_empty.mpr hB0] at hζ
  · push Not at hB0
    rcases hB f hf hd0 with ⟨S, hS_open, hS_sub, w, hball, hInj⟩
    have hmem_img : ∀ {ζ : ℂ}, ζ ∈ ball w B → ∃ z ∈ S, f z = ζ := by
      intro ζ hζ
      rw [← hball] at hζ
      exact hζ
    classical
    let g : ℂ → ℂ := fun ζ =>
      if hζ : ζ ∈ ball w B then Classical.choose (hmem_img hζ) else 0
    have hg_S : ∀ {ζ : ℂ}, ζ ∈ ball w B → g ζ ∈ S := by
      intro ζ hζ
      simp only [g, hζ, ↓reduceDIte]
      exact (Classical.choose_spec (hmem_img hζ)).1
    have hg_inv : ∀ ζ ∈ ball w B, f (g ζ) = ζ := by
      intro ζ hζ
      simp only [g, hζ, ↓reduceDIte]
      exact (Classical.choose_spec (hmem_img hζ)).2
    refine ⟨w, g, ?_, fun _ hζ => hS_sub (hg_S hζ), hg_inv⟩
    intro ζ₀ hζ₀
    let z₀ : ℂ := g ζ₀
    have hz₀_S : z₀ ∈ S := hg_S hζ₀
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := hS_sub hz₀_S
    have han_z₀ : AnalyticAt ℂ f z₀ := hf.analyticAt (isOpen_ball.mem_nhds hz₀_ball)
    have hstrict_d : HasStrictDerivAt f (deriv f z₀) z₀ := han_z₀.hasStrictDerivAt
    have hstrict_f := hstrict_d.hasStrictFDerivAt_equiv (hnc z₀ hz₀_ball)
    let φ := hstrict_f.toOpenPartialHomeomorph f
    have hφ_coe : (φ : ℂ → ℂ) = f := hstrict_f.toOpenPartialHomeomorph_coe
    have hz₀_src : z₀ ∈ φ.source := hstrict_f.mem_toOpenPartialHomeomorph_source
    have hU_open : IsOpen (S ∩ φ.source) := hS_open.inter φ.open_source
    have hV_open : IsOpen ((φ : ℂ → ℂ) '' (S ∩ φ.source)) :=
      φ.isOpen_image_of_subset_source hU_open inter_subset_right
    rw [hφ_coe] at hV_open
    have hW_open : IsOpen ((f '' (S ∩ φ.source)) ∩ ball w B) := hV_open.inter isOpen_ball
    have hζ₀_W : ζ₀ ∈ (f '' (S ∩ φ.source)) ∩ ball w B :=
      ⟨⟨z₀, ⟨hz₀_S, hz₀_src⟩, hg_inv ζ₀ hζ₀⟩, hζ₀⟩
    have hinv_diff : DifferentiableAt ℂ (hstrict_f.localInverse f _ z₀) ζ₀ := by
      have hd := hstrict_f.to_localInverse.differentiableAt
      rwa [hg_inv ζ₀ hζ₀] at hd
    have heq_nhds : g =ᶠ[nhds ζ₀] hstrict_f.localInverse f _ z₀ := by
      refine Filter.eventually_of_mem (hW_open.mem_nhds hζ₀_W) ?_
      rintro ζ ⟨⟨z₁, ⟨hz₁_S, hz₁_src⟩, rfl⟩, hζ_ball⟩
      have hgz : g (f z₁) = z₁ := hInj (hg_S hζ_ball) hz₁_S (hg_inv (f z₁) hζ_ball)
      have hloc : hstrict_f.localInverse f _ z₀ (f z₁) = z₁ := by
        change φ.symm (f z₁) = z₁
        rw [← hφ_coe]
        exact φ.left_inv hz₁_src
      rw [hgz, hloc]
    exact (hinv_diff.congr_of_eventuallyEq heq_nhds).differentiableWithinAt

/-! ## Strip Helpers for Positivity Chains and Minorant Lists -/

private lemma chain_two {P : ℝ → Prop} {D a b c : ℕ}
    (h₁ : ∀ {x : ℝ}, (a : ℝ) / (D : ℝ) ≤ x → x < (b : ℝ) / (D : ℝ) → P x)
    (h₂ : ∀ {x : ℝ}, (b : ℝ) / (D : ℝ) ≤ x → x < (c : ℝ) / (D : ℝ) → P x)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x < (c : ℝ) / (D : ℝ)) :
    P x := by
  by_cases hxb : x < (b : ℝ) / (D : ℝ)
  · exact h₁ hlo hxb
  · exact h₂ (not_lt.mp hxb) hhi

private lemma chain_three {P : ℝ → Prop} {D a b c d : ℕ}
    (h₁ : ∀ {x : ℝ}, (a : ℝ) / (D : ℝ) ≤ x → x < (b : ℝ) / (D : ℝ) → P x)
    (h₂ : ∀ {x : ℝ}, (b : ℝ) / (D : ℝ) ≤ x → x < (c : ℝ) / (D : ℝ) → P x)
    (h₃ : ∀ {x : ℝ}, (c : ℝ) / (D : ℝ) ≤ x → x < (d : ℝ) / (D : ℝ) → P x)
    {x : ℝ} (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x < (d : ℝ) / (D : ℝ)) :
    P x :=
  chain_two (chain_two h₁ h₂) h₃ hlo hhi

private lemma minorants_cert_highMidStrip :
    checkMinorantListCached 220 certSden certBTable 2904 5000
      rowsHighMidStrip valsHighMidStrip = true := by
  unfold rowsHighMidStrip valsHighMidStrip
  simp only [List.append_assoc]
  exact checkMinorantListCached_append minorants_cert_highMid_primary
    (checkMinorantListCached_append minorants_cert_highMid_boundary
      (checkMinorantListCached_append minorants_cert_highMid_nearSteep
        minorants_cert_highMid_midSteep))

private lemma minorants_cert_outerStrip :
    checkMinorantListCached 220 certSden certBTable 28867513 50000000
      rowsOuterStrip valsOuterStrip = true := by
  unfold rowsOuterStrip valsOuterStrip
  simp only [List.append_assoc]
  exact checkMinorantListCached_append minorants_cert_outer_primary
    (checkMinorantListCached_append minorants_cert_outer_boundary
      (checkMinorantListCached_append minorants_cert_outer_nearSteep
        (checkMinorantListCached_append minorants_cert_outer_midSteep
          (checkMinorantListCached_append minorants_cert_outer_farSteep
            (checkMinorantListCached_append minorants_cert_outer_moderate
              (checkMinorantListCached_append minorants_cert_outer_broad
                (checkMinorantListCached_append minorants_cert_outer_wide
                  (checkMinorantListCached_append minorants_cert_outer_positive
                    (checkMinorantListCached_append minorants_cert_outer_farPositive
                      (checkMinorantListCached_append minorants_cert_outer_extreme
                        minorants_cert_outer_outerTail))))))))))

private lemma norm_a3_sq_eq {a : ℂ} {u₃ v₃ : ℝ}
    (ha : a = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I) :
    ‖a‖ ^ 2 = u₃ ^ 2 + v₃ ^ 2 ∧ Real.sqrt (u₃ ^ 2 + v₃ ^ 2) = ‖a‖ := by
  have hsq : ‖a‖ ^ 2 = u₃ ^ 2 + v₃ ^ 2 := by
    rw [complex_norm_sq_eq, ha]
    simp
  refine ⟨hsq, ?_⟩
  rw [← hsq, Real.sqrt_sq (norm_nonneg a)]

/-! ## Four-Band Certified Lower Bound for Bloch's Constant -/

/-- **Main Certified Rational Lower Bound for Bloch's Constant**:
`(44841271 : ℝ) / 100000000 ≤ blochConstant` ($\mathcal{B} \ge 0.44841271$). -/
theorem blochConstant_ge_rational :
    (44841271 : ℝ) / 100000000 ≤ blochConstant := by
  refine le_blochConstant_of_symm_normalized (by norm_num) ?_
  intro G r₂ u₃ v₃ hG hG0 hf hr₂0 hr₂1 hu₃0 hv₃0 ha2 ha3
  have ha3_all : ‖taylorCoeff (deriv G) 3‖ ≤ (33 : ℝ) / 10 :=
    norm_taylorCoeff_three_le_of_cert certSden_eq certBTable_eq thirdCoeffUpper_cert hf
  rcases norm_a3_sq_eq ha3 with ⟨ha3_sq, hsqrt_eq⟩
  by_cases h1 : ‖taylorCoeff (deriv G) 3‖ ≤ (11 : ℝ) / 50
  · -- Band 1 (`InnerStripCert`): `‖a₃‖ ∈ [0, 11 / 50]`, `r = 1467 / 2500`, analytic center
    have hre_pos : ∀ z ∈ ball (0 : ℂ) ((1467 : ℝ) / (2500 : ℝ)), 0 < (deriv G z).re := by
      refine re_pos_on_ball_of_slice_range (x_den := 100000) (start_num := 57735)
        (target_num := 58680) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hf ?_
      intro u hu x hlo hhi
      exact chain_three
        (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
          hf (by simpa using h1) hu _ 57735 pos_cert_inner_innerOrigin ha hb)
        (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
          hf (by simpa using h1) hu _ 58412 pos_cert_inner_lowerMid ha hb)
        (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
          hf (by simpa using h1) hu _ 58618 pos_cert_inner_central ha hb)
        hlo hhi
    have hsqrt1 : Real.sqrt (u₃ ^ 2 + v₃ ^ 2) ≤ ((11 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by
      rw [hsqrt_eq]; simpa using h1
    simpa [rhoTargetNumNat, rhoTargetDenNat] using
      schlicht_disk_of_analytic_strip_cert certSden_eq certBTable_eq
        (by norm_num) (by norm_num) minorant_cert_innerStrip analytic_bound_cert_innerStrip
        hG hG0 hf ha3_all (by simpa using hre_pos) hr₂0 hr₂1 hsqrt1 ha2 ha3
  · push Not at h1
    by_cases h2 : ‖taylorCoeff (deriv G) 3‖ ≤ (9 : ℝ) / 20
    · -- Band 2 (`LowMidStripCert`): `‖a₃‖ ∈ (11 / 50, 9 / 20]`, `r = 5841 / 10000`, analytic center
      have hre_pos : ∀ z ∈ ball (0 : ℂ) ((5841 : ℝ) / (10000 : ℝ)), 0 < (deriv G z).re := by
        refine re_pos_on_ball_of_slice_range (x_den := 100000) (start_num := 57735)
          (target_num := 58410) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hf ?_
        intro u hu x hlo hhi
        exact chain_three
          (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
            hf (by simpa using h2) hu _ 57735 pos_cert_lowMid_innerOrigin ha hb)
          (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
            hf (by simpa using h2) hu _ 58234 pos_cert_lowMid_lowerMid ha hb)
          (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
            hf (by simpa using h2) hu _ 58381 pos_cert_lowMid_central ha hb)
          hlo hhi
      have hsqrt2 : Real.sqrt (u₃ ^ 2 + v₃ ^ 2) ≤ ((9 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by
        rw [hsqrt_eq]; simpa using h2
      simpa [rhoTargetNumNat, rhoTargetDenNat] using
        schlicht_disk_of_analytic_strip_cert certSden_eq certBTable_eq
          (by norm_num) (by norm_num) minorant_cert_lowMidStrip analytic_bound_cert_lowMidStrip
          hG hG0 hf ha3_all (by simpa using hre_pos) hr₂0 hr₂1 hsqrt2 ha2 ha3
    · push Not at h2
      by_cases h3 : ‖taylorCoeff (deriv G) 3‖ ≤ (39 : ℝ) / 50
      · -- Band 3 (`HighMidStripCert`): `‖a₃‖ ∈ (9 / 20, 39 / 50]`, `r = 2904 / 5000`, 3D tree
        have hre_pos : ∀ z ∈ ball (0 : ℂ) ((2904 : ℝ) / (5000 : ℝ)), 0 < (deriv G z).re := by
          refine re_pos_on_ball_of_slice_range (x_den := 100000) (start_num := 57735)
            (target_num := 58080) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) hf ?_
          intro u hu x hlo hhi
          exact chain_two
            (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
              hf (by simpa using h3) hu _ 57735 pos_cert_highMid_innerOrigin ha hb)
            (fun ha hb => checkSliceChainCached_sound certSden_eq certBTable_eq (by norm_num)
              hf (by simpa using h3) hu _ 58025 pos_cert_highMid_lowerMid ha hb)
            hlo hhi
        have hband_lo : (((9 : ℤ) : ℝ) / ((20 : ℤ) : ℝ)) ^ 2 ≤ u₃ ^ 2 + v₃ ^ 2 := by
          rw [← ha3_sq]
          simpa using (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr h2.le
        have hband_hi : u₃ ^ 2 + v₃ ^ 2 ≤ (((39 : ℤ) : ℝ) / ((50 : ℤ) : ℝ)) ^ 2 := by
          rw [← ha3_sq]
          simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h3
        have hu₃_hi : u₃ ≤ ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) := by
          have hu2 : u₃ ^ 2 ≤ 1 ^ 2 := by
            have hb : u₃ ^ 2 + v₃ ^ 2 ≤ ((39 : ℝ) / 50) ^ 2 := by simpa using hband_hi
            nlinarith [sq_nonneg v₃]
          have : u₃ ≤ 1 := (sq_le_sq₀ hu₃0 (by norm_num)).mp hu2
          norm_num; exact this
        have hv₃_hi : v₃ ≤ ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) := by
          have hv2 : v₃ ^ 2 ≤ 1 ^ 2 := by
            have hb : u₃ ^ 2 + v₃ ^ 2 ≤ ((39 : ℝ) / 50) ^ 2 := by simpa using hband_hi
            nlinarith [sq_nonneg u₃]
          have : v₃ ≤ 1 := (sq_le_sq₀ hv₃0 (by norm_num)).mp hv2
          norm_num; exact this
        simpa [rhoTargetNum, rhoTargetDen] using
          schlicht_disk_of_tree_strip_cert certSden_eq certBTable_eq
            (by norm_num) (by norm_num) minorants_cert_highMidStrip
            (by norm_num) (by norm_num) (by norm_num)
            (by decide) (by decide) tree_cert_highMidStrip
            hG hG0 hf ha3_all (by simpa using hre_pos) hr₂0 hr₂1 hu₃0 hv₃0 hu₃_hi hv₃_hi
            hband_lo hband_hi ha2 ha3
      · -- Band 4 (`OuterStripCert`): `‖a₃‖ ∈ (39 / 50, 33 / 10]`, `r = 28867513 / 50000000 < 1/√3`
        push Not at h3
        have hre_pos : ∀ z ∈ ball (0 : ℂ) ((28867513 : ℝ) / (50000000 : ℝ)),
            0 < (deriv G z).re := by
          intro z hz
          refine bonk_re_pos hf (ball_subset_ball ?_ hz)
          have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          rw [div_le_div_iff₀ (by norm_num) hs3_pos, one_mul]
          have hsq : ((28867513 : ℝ) * Real.sqrt 3) ^ 2 ≤ (50000000 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
        have hband_lo : (((39 : ℤ) : ℝ) / ((50 : ℤ) : ℝ)) ^ 2 ≤ u₃ ^ 2 + v₃ ^ 2 := by
          rw [← ha3_sq]
          simpa using (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr h3.le
        have hband_hi : u₃ ^ 2 + v₃ ^ 2 ≤ (((33 : ℤ) : ℝ) / ((10 : ℤ) : ℝ)) ^ 2 := by
          rw [← ha3_sq]
          simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr ha3_all
        have hu₃_hi : u₃ ≤ ((7 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by
          have hu2 : u₃ ^ 2 ≤ ((7 : ℝ) / 2) ^ 2 := by
            have hb : u₃ ^ 2 + v₃ ^ 2 ≤ ((33 : ℝ) / 10) ^ 2 := by simpa using hband_hi
            nlinarith [sq_nonneg v₃]
          simpa using (sq_le_sq₀ hu₃0 (by norm_num)).mp hu2
        have hv₃_hi : v₃ ≤ ((7 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by
          have hv2 : v₃ ^ 2 ≤ ((7 : ℝ) / 2) ^ 2 := by
            have hb : u₃ ^ 2 + v₃ ^ 2 ≤ ((33 : ℝ) / 10) ^ 2 := by simpa using hband_hi
            nlinarith [sq_nonneg u₃]
          simpa using (sq_le_sq₀ hv₃0 (by norm_num)).mp hv2
        simpa [rhoTargetNum, rhoTargetDen] using
          schlicht_disk_of_tree_strip_cert certSden_eq certBTable_eq
            (by norm_num) (by norm_num) minorants_cert_outerStrip
            (by norm_num) (by norm_num) (by norm_num)
            (by decide) (by decide) tree_cert_outerStrip
            hG hG0 hf ha3_all (by simpa using hre_pos) hr₂0 hr₂1 hu₃0 hv₃0 hu₃_hi hv₃_hi
            hband_lo hband_hi ha2 ha3

/-! ## Algebraic Consequences and Lower Bounds for $\mathcal{B}, \mathcal{B}_\infty, \mathcal{B}_u, \mathcal{L}$ -/

/-- `Real.sqrt 3 / 4 + 77 / 5000 < 44841271 / 100000000`
(`√3 / 4 + 0.0154 ≈ 0.44841270189 < 0.44841271`). -/
theorem sqrt_three_div_four_add_77_div_5000_lt_target :
    Real.sqrt 3 / 4 + (77 : ℝ) / 5000 < (44841271 : ℝ) / 100000000 := by
  suffices h : Real.sqrt 3 / 4 < (43301271 : ℝ) / 100000000 by linarith
  have hs3_nn : 0 ≤ Real.sqrt 3 / 4 := by positivity
  have hsq : (Real.sqrt 3 / 4) ^ 2 < ((43301271 : ℝ) / 100000000) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_lt_sq₀ hs3_nn (by norm_num)).mp hsq

/-- **Improved Radical Lower Bound for Bloch's Constant**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + \frac{77}{5000} = \frac{\sqrt{3}}{4} + 0.0154$. -/
theorem blochConstant_lower_bound_improved :
    Real.sqrt 3 / 4 + (77 : ℝ) / 5000 ≤ blochConstant :=
  sqrt_three_div_four_add_77_div_5000_lt_target.le.trans blochConstant_ge_rational

/-- **Strict Improvement over Wikström's 2026 Lower Bound**:
$\mathcal{B} > \frac{\sqrt{3}}{4} + \frac{153}{10000} = \frac{\sqrt{3}}{4} + 0.0153$. -/
theorem blochConstant_gt_wikstrom_2026 :
    Real.sqrt 3 / 4 + (153 : ℝ) / 10000 < blochConstant := by
  have hlt : Real.sqrt 3 / 4 + (153 : ℝ) / 10000 < Real.sqrt 3 / 4 + (77 : ℝ) / 5000 := by
    linarith
  exact lt_of_lt_of_le hlt blochConstant_lower_bound_improved

/-- **Chen–Gauthier Lower Bound (`FormalConjectures/Wikipedia/Bloch.lean`)**:
$\mathcal{B} \ge \frac{\sqrt{3}}{4} + 2 \times 10^{-4}$. -/
theorem blochConstant_lower_bound :
    Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤ blochConstant := by
  have hle : Real.sqrt 3 / 4 + 2 * (10 : ℝ) ^ (-4 : ℤ) ≤
      Real.sqrt 3 / 4 + (77 : ℝ) / 5000 := by
    norm_num
  exact hle.trans blochConstant_lower_bound_improved

/-- Certified rational lower bound for the locally univalent Bloch constant $\mathcal{B}_\infty$:
`(44841271 : ℝ) / 100000000 ≤ locallyUnivalentBlochConstant`. -/
theorem locallyUnivalentBlochConstant_ge_rational :
    (44841271 : ℝ) / 100000000 ≤ locallyUnivalentBlochConstant :=
  blochConstant_ge_rational.trans blochConstant_le_locallyUnivalentBlochConstant

/-- Certified rational lower bound for the univalent Bloch–Landau constant $\mathcal{B}_u$:
`(44841271 : ℝ) / 100000000 ≤ univalentBlochConstant`. -/
theorem univalentBlochConstant_ge_rational :
    (44841271 : ℝ) / 100000000 ≤ univalentBlochConstant :=
  blochConstant_ge_rational.trans blochConstant_le_univalentBlochConstant

/-- Certified rational lower bound for Landau's constant $\mathcal{L}$:
`(44841271 : ℝ) / 100000000 ≤ landauConstant`. -/
theorem landauConstant_ge_rational :
    (44841271 : ℝ) / 100000000 ≤ landauConstant :=
  blochConstant_ge_rational.trans blochConstant_le_landauConstant

end TruthMines.Results.BlochAndLandauConstants
