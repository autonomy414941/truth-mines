import TruthMines.LonelyRunnerCodimensionFive.FiveRunners

set_option autoImplicit false

/-!
# Dimension-`7` Sharpness Witness `g2SixExtSubtorus` (`ML = 3 / 19 < 1 / 6`, `D = 13 / 38 > 1 / 3`)

Defines the `2`-dimensional `6x`-extended `G_2` subtorus `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7` parametrized
by `(x, y, x + y, 2x + y, 3x + y, 3x + 2y, 6x)` (`n = 7, k = 2`, codimension `5`, equivalent under
the unimodular change of basis `(X, Y) = (2x + y, x)` and signed coordinate permutation to the
exceptional non-product plane `(Y, 6Y, X - 2Y, X - Y, X, X + Y, 2X - Y)` of Yi, Gill, Kim & Bu,
`arXiv:2610.40694v3`, Supplement A Theorem A3.1), and gives kernel-checked proofs of:

1. `isSubtorusOfDim_g2SixExtSubtorus` (`IsSubtorusOfDim 2 7 g2SixExtSubtorus`),
2. `isProperSubtorus_g2SixExtSubtorus` (`IsProperSubtorus g2SixExtSubtorus`),
3. `not_hasFreeCoordinate_g2SixExtSubtorus` (`¬ HasFreeCoordinate g2SixExtSubtorus`),
4. `subtorusMaxLoneliness_g2SixExtSubtorus`:
   `subtorusMaxLoneliness g2SixExtSubtorus = 3 / 19 ∧ subtorusCenterDist g2SixExtSubtorus = 13 / 38`
   (in particular `ML < 1 / 6` and `D > 1 / 3`, certifying that the `1 / 6` no-free-coordinate
   codimension-five bound for `n ≥ 8` fails at `n = 7`),
5. `subtorusCenterDist_g2SixExtSubtorus_mem_six_runner_spectrum`:
   `subtorusCenterDist g2SixExtSubtorus ∈ lonelyRunnerSpectrum 1 6` via a kernel-checked proof that
   the `6`-speed `1`-subtorus `T_{(1, 2, 3, 4, 5, 18)} ⊆ (ℝ/ℤ)^6` achieves exact maximum loneliness
   `3 / 19` (`D = 13 / 38`).
-/

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour

/-- Generator matrix `2 × 7` for `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7`:
row `0` is `(1, 0, 1, 2, 3, 3, 6)` and row `1` is `(0, 1, 1, 1, 1, 2, 0)`. -/
def g2SixExtGenerators : Fin 2 → Fin 7 → ℤ :=
  ![![1, 0, 1, 2, 3, 3, 6],
    ![0, 1, 1, 1, 1, 2, 0]]

/-- The `2`-dimensional `6x`-extended `G_2` subtorus `U_{G_2, 6} ⊆ (ℝ/ℤ)^7` (codimension `5`). -/
def g2SixExtSubtorus : Set (Fin 7 → ℝ) :=
  subtorusFromGenerators g2SixExtGenerators

lemma isSubtorusOfDim_g2SixExtSubtorus :
    IsSubtorusOfDim 2 7 g2SixExtSubtorus := by
  refine ⟨g2SixExtGenerators, ?_, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h0 := congrArg (fun f ↦ f 0) hc
  have h1 := congrArg (fun f ↦ f 1) hc
  simp [Fin.sum_univ_two, g2SixExtGenerators] at h0 h1
  fin_cases r
  · exact h0
  · exact h1

lemma isProperSubtorus_g2SixExtSubtorus :
    IsProperSubtorus g2SixExtSubtorus := by
  rw [g2SixExtSubtorus, isProperSubtorus_subtorusFromGenerators_iff]
  intro j
  fin_cases j
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma not_hasFreeCoordinate_g2SixExtSubtorus :
    ¬ HasFreeCoordinate g2SixExtSubtorus := by
  rintro ⟨j₀, hj₀⟩
  rcases hj₀ 0 (zero_mem_subtorusFromGenerators _) (1 / 7) with ⟨α, z, hαz⟩
  have hcoord : ∀ j : Fin 7,
      Function.update (0 : Fin 7 → ℝ) j₀ (1 / 7 : ℝ) j =
        α 0 * (g2SixExtGenerators 0 j : ℝ) + α 1 * (g2SixExtGenerators 1 j : ℝ) + (z j : ℝ) := by
    intro j; rw [hαz j, Fin.sum_univ_two]
  have hnot_int : ∀ (y : ℝ) (m : ℤ), 0 < y → y < 1 → y ≠ (m : ℝ) := by
    intro y m h0 h1 heq
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (heq ▸ h0 : (0 : ℝ) < (m : ℝ))
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (heq ▸ h1 : (m : ℝ) < (1 : ℝ))
    omega
  fin_cases j₀
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2SixExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 7) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h0 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2SixExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 7) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h1 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2SixExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 7) (z 2 - z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h2 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h3 := hcoord 3
    simp [g2SixExtGenerators] at h0 h1 h3
    exact hnot_int (1 / 7) (z 3 - 2 * z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h3 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h4 := hcoord 4
    simp [g2SixExtGenerators] at h0 h1 h4
    exact hnot_int (1 / 7) (z 4 - 3 * z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h4 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h5 := hcoord 5
    simp [g2SixExtGenerators] at h0 h1 h5
    exact hnot_int (1 / 7) (z 5 - 3 * z 0 - 2 * z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h5 ⊢; linarith)
  · have h0 := hcoord 0; have h6 := hcoord 6
    simp [g2SixExtGenerators] at h0 h6
    exact hnot_int (1 / 7) (z 6 - 6 * z 0) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h6 ⊢; linarith)

private lemma fract_bounds_of_distInt_gt_3_19 {w : ℝ} (hw : 3 / 19 < distInt w) :
    ∃ m : ℤ, (m : ℝ) + 3 / 19 < w ∧ w < (m : ℝ) + 16 / 19 := by
  have hfr := (distInt_gt_iff w (3 / 19)).mp hw
  refine ⟨⌊w⌋, ?_, ?_⟩
  · linarith [Int.floor_add_fract w, hfr.1]
  · linarith [Int.floor_add_fract w, hfr.2]

private lemma int_bounds_of_real' {m a b : ℤ} (hlo : (a : ℝ) < (m : ℝ)) (hhi : (m : ℝ) < (b : ℝ)) :
    a < m ∧ m < b :=
  ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma g2SixExt_chamber_contradiction {x y : ℝ}
    (hx_lo : 3 / 19 < x) (hx_hi : x < 16 / 19)
    (hy_lo : 3 / 19 < y) (hy_hi : y < 16 / 19)
    (hxy_hi : x + y < 16 / 19)
    (hd3 : 3 / 19 < distInt (2 * x + y))
    (hd4 : 3 / 19 < distInt (3 * x + y))
    (hd5 : 3 / 19 < distInt (3 * x + 2 * y))
    (hd6 : 3 / 19 < distInt (6 * x)) : False := by
  rcases fract_bounds_of_distInt_gt_3_19 hd3 with ⟨m3, h3lo, h3hi⟩
  rcases fract_bounds_of_distInt_gt_3_19 hd4 with ⟨m4, h4lo, h4hi⟩
  rcases fract_bounds_of_distInt_gt_3_19 hd5 with ⟨m5, h5lo, h5hi⟩
  rcases fract_bounds_of_distInt_gt_3_19 hd6 with ⟨m6, h6lo, h6hi⟩
  have hb3 := int_bounds_of_real' (m := m3) (a := -1) (b := 2) (by push_cast; linarith) (by push_cast; linarith)
  have hm3 : m3 = 0 ∨ m3 = 1 := by omega
  have hb4 := int_bounds_of_real' (m := m4) (a := -1) (b := 3) (by push_cast; linarith) (by push_cast; linarith)
  have hm4 : m4 = 0 ∨ m4 = 1 ∨ m4 = 2 := by omega
  have hb5 := int_bounds_of_real' (m := m5) (a := -1) (b := 3) (by push_cast; linarith) (by push_cast; linarith)
  have hm5 : m5 = 0 ∨ m5 = 1 ∨ m5 = 2 := by omega
  have hb6 := int_bounds_of_real' (m := m6) (a := 0) (b := 5) (by push_cast; linarith) (by push_cast; linarith)
  have hm6 : m6 = 1 ∨ m6 = 2 ∨ m6 = 3 ∨ m6 = 4 := by omega
  -- Note `m6 = 0` is already impossible since `6 * x > 18 / 19 > 16 / 19` (`a := 0` above!).
  rcases hm6 with rfl | rfl | rfl | rfl <;>
    rcases hm3 with rfl | rfl <;>
    rcases hm4 with rfl | rfl | rfl <;>
    rcases hm5 with rfl | rfl | rfl <;>
    (push_cast at h3lo h3hi h4lo h4hi h5lo h5hi h6lo h6hi; linarith)

/-- **Exact Maximum Loneliness of `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7`**:
`ML(g2SixExtSubtorus) = 3 / 19 < 1 / 6` and `D(g2SixExtSubtorus) = 13 / 38 > 1 / 3`. -/
theorem subtorusMaxLoneliness_g2SixExtSubtorus :
    subtorusMaxLoneliness g2SixExtSubtorus = 3 / 19 ∧
      subtorusCenterDist g2SixExtSubtorus = 13 / 38 := by
  have hdim := isSubtorusOfDim_g2SixExtSubtorus
  have hml : subtorusMaxLoneliness g2SixExtSubtorus = 3 / 19 := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist g2SixExtGenerators with
        ⟨zpt, hzpt, hml_z, _, _, _⟩
      change pointLoneliness zpt = subtorusMaxLoneliness g2SixExtSubtorus at hml_z
      rw [← hml_z]
      by_contra hgt
      have hgt' : 3 / 19 < pointLoneliness zpt := lt_of_not_ge hgt
      have hcoord : ∀ i : Fin 7, 3 / 19 < distInt (zpt i) := fun i ↦
        lt_of_lt_of_le hgt' (pointLoneliness_le zpt i)
      rcases hzpt with ⟨α, z, hαz⟩
      let x0 : ℝ := Int.fract (α 0)
      let y0 : ℝ := Int.fract (α 1)
      have hform : ∀ (i : Fin 7) (a b : ℤ),
          g2SixExtGenerators 0 i = a → g2SixExtGenerators 1 i = b →
          3 / 19 < distInt ((a : ℝ) * x0 + (b : ℝ) * y0) := by
        intro i a b ha hb
        have hi : zpt i = α 0 * (a : ℝ) + α 1 * (b : ℝ) + (z i : ℝ) := by
          rw [hαz i, Fin.sum_univ_two, ha, hb]
        have hfl0 := Int.floor_add_fract (α 0)
        have hfl1 := Int.floor_add_fract (α 1)
        have heq : zpt i = ((a : ℝ) * x0 + (b : ℝ) * y0) +
            ((a * ⌊α 0⌋ + b * ⌊α 1⌋ + z i : ℤ) : ℝ) := by
          rw [hi]; dsimp [x0, y0]; push_cast
          linear_combination -(a : ℝ) * hfl0 - (b : ℝ) * hfl1
        have hd := hcoord i
        rwa [heq, distInt_add_int] at hd
      have hdx0 : 3 / 19 < distInt x0 := by simpa using hform 0 1 0 rfl rfl
      have hdy0 : 3 / 19 < distInt y0 := by simpa using hform 1 0 1 rfl rfl
      have hdxy0 : 3 / 19 < distInt (x0 + y0) := by simpa using hform 2 1 1 rfl rfl
      have hd3_0 : 3 / 19 < distInt (2 * x0 + y0) := by simpa using hform 3 2 1 rfl rfl
      have hd4_0 : 3 / 19 < distInt (3 * x0 + y0) := by simpa using hform 4 3 1 rfl rfl
      have hd5_0 : 3 / 19 < distInt (3 * x0 + 2 * y0) := by simpa using hform 5 3 2 rfl rfl
      have hd6_0 : 3 / 19 < distInt (6 * x0) := by simpa using hform 6 6 0 rfl rfl
      have hx0_b : 3 / 19 < x0 ∧ x0 < 16 / 19 := by
        have h := (distInt_gt_iff x0 (3 / 19)).mp hdx0
        rw [Int.fract_fract] at h
        exact ⟨h.1, by linarith [h.2]⟩
      have hy0_b : 3 / 19 < y0 ∧ y0 < 16 / 19 := by
        have h := (distInt_gt_iff y0 (3 / 19)).mp hdy0
        rw [Int.fract_fract] at h
        exact ⟨h.1, by linarith [h.2]⟩
      rcases fract_bounds_of_distInt_gt_3_19 hdxy0 with ⟨m2, h2lo, h2hi⟩
      have hb2 := int_bounds_of_real' (m := m2) (a := -1) (b := 2) (by push_cast; linarith) (by push_cast; linarith)
      have hm2 : m2 = 0 ∨ m2 = 1 := by omega
      rcases hm2 with rfl | rfl
      · push_cast at h2hi
        exact g2SixExt_chamber_contradiction hx0_b.1 hx0_b.2 hy0_b.1 hy0_b.2 (by linarith)
          hd3_0 hd4_0 hd5_0 hd6_0
      · push_cast at h2lo
        have hflip3 : distInt (2 * (1 - x0) + (1 - y0)) = distInt (2 * x0 + y0) := by
          have : 2 * (1 - x0) + (1 - y0) = -(2 * x0 + y0) + ((3 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_add_int, distInt_neg]
        have hflip4 : distInt (3 * (1 - x0) + (1 - y0)) = distInt (3 * x0 + y0) := by
          have : 3 * (1 - x0) + (1 - y0) = -(3 * x0 + y0) + ((4 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_add_int, distInt_neg]
        have hflip5 : distInt (3 * (1 - x0) + 2 * (1 - y0)) = distInt (3 * x0 + 2 * y0) := by
          have : 3 * (1 - x0) + 2 * (1 - y0) = -(3 * x0 + 2 * y0) + ((5 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_add_int, distInt_neg]
        have hflip6 : distInt (6 * (1 - x0)) = distInt (6 * x0) := by
          have : 6 * (1 - x0) = -(6 * x0) + ((6 : ℤ) : ℝ) := by push_cast; ring
          rw [this, distInt_add_int, distInt_neg]
        exact g2SixExt_chamber_contradiction
          (by linarith : 3 / 19 < 1 - x0) (by linarith : 1 - x0 < 16 / 19)
          (by linarith : 3 / 19 < 1 - y0) (by linarith : 1 - y0 < 16 / 19)
          (by linarith : (1 - x0) + (1 - y0) < 16 / 19)
          (by rwa [hflip3]) (by rwa [hflip4]) (by rwa [hflip5]) (by rwa [hflip6])
    · rw [le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 7) hdim]
      let x : Fin 7 → ℝ := ![9 / 19, 4 / 19, 13 / 19, 22 / 19, 31 / 19, 35 / 19, 54 / 19]
      refine ⟨x, ⟨![9 / 19, 4 / 19], 0, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_two]
        fin_cases i <;> (dsimp [x, g2SixExtGenerators]; norm_num)
      · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by fin_cases i <;> simp) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [x]
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 1 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 2 (by norm_num) (by norm_num) (by norm_num)
  have hd : subtorusCenterDist g2SixExtSubtorus = 13 / 38 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim, hml]; norm_num
  exact ⟨hml, hd⟩

private def sixRunner18Generators : Fin 1 → Fin 6 → ℤ :=
  ![![1, 2, 3, 4, 5, 18]]

private lemma sixRunner18_half_contradiction {t : ℝ}
    (ht_lo : 3 / 19 < t) (ht_half : t ≤ 1 / 2)
    (hd2 : 3 / 19 < distInt (2 * t))
    (hd3 : 3 / 19 < distInt (3 * t))
    (hd4 : 3 / 19 < distInt (4 * t))
    (hd5 : 3 / 19 < distInt (5 * t))
    (hd18 : 3 / 19 < distInt (18 * t)) : False := by
  rcases fract_bounds_of_distInt_gt_3_19 hd2 with ⟨m2, h2lo, h2hi⟩
  have hb2 := int_bounds_of_real' (m := m2) (a := -1) (b := 1)
    (by push_cast; linarith) (by push_cast; linarith)
  have hm2 : m2 = 0 := by omega
  subst hm2; push_cast at h2hi
  rcases fract_bounds_of_distInt_gt_3_19 hd5 with ⟨m5, h5lo, h5hi⟩
  have hb5 := int_bounds_of_real' (m := m5) (a := -1) (b := 2)
    (by push_cast; linarith) (by push_cast; linarith)
  have hm5 : m5 = 0 ∨ m5 = 1 := by omega
  rcases hm5 with rfl | rfl
  · push_cast at h5hi
    rcases fract_bounds_of_distInt_gt_3_19 hd18 with ⟨m18, h18lo, h18hi⟩
    have hb18 := int_bounds_of_real' (m := m18) (a := 2) (b := 3)
      (by push_cast; linarith) (by push_cast; linarith)
    omega
  · push_cast at h5lo h5hi
    rcases fract_bounds_of_distInt_gt_3_19 hd4 with ⟨m4, h4lo, h4hi⟩
    have hb4 := int_bounds_of_real' (m := m4) (a := 0) (b := 2)
      (by push_cast; linarith) (by push_cast; linarith)
    have hm4 : m4 = 1 := by omega
    subst hm4; push_cast at h4lo
    rcases fract_bounds_of_distInt_gt_3_19 hd3 with ⟨m3, h3lo, h3hi⟩
    have hb3 := int_bounds_of_real' (m := m3) (a := 0) (b := 1)
      (by push_cast; linarith) (by push_cast; linarith)
    omega

/-- The center distance `D(g2SixExtSubtorus) = 13 / 38` belongs to the classical six-runner
spectrum `S_1(𝕋^6)`, attained by `T_{(1, 2, 3, 4, 5, 18)} ⊆ (ℝ/ℤ)^6` (`ML = 3 / 19`). -/
lemma subtorusCenterDist_g2SixExtSubtorus_mem_six_runner_spectrum :
    subtorusCenterDist g2SixExtSubtorus ∈ lonelyRunnerSpectrum 1 6 := by
  let W : Set (Fin 6 → ℝ) := subtorusFromGenerators sixRunner18Generators
  have hW_dim : IsSubtorusOfDim 1 6 W := by
    refine ⟨sixRunner18Generators, ?_, rfl⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have h0 := congrArg (fun f ↦ f 0) hc
    simp [sixRunner18Generators] at h0
    fin_cases r
    exact h0
  have hW_prop : IsProperSubtorus W := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    fin_cases j <;> exact ⟨0, by decide⟩
  have hW_ml : subtorusMaxLoneliness W = 3 / 19 := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist sixRunner18Generators with
        ⟨x₀, ⟨α, z, hxz⟩, hpt_eq, _, _, _⟩
      change pointLoneliness x₀ = subtorusMaxLoneliness W at hpt_eq
      rw [← hpt_eq]
      by_contra hlt_not
      have hlt' : 3 / 19 < pointLoneliness x₀ := lt_of_not_ge hlt_not
      let t0 : ℝ := Int.fract (α 0)
      have hform : ∀ (i : Fin 6) (c : ℤ), sixRunner18Generators 0 i = c →
          3 / 19 < distInt ((c : ℝ) * t0) := by
        intro i c hc
        have h1 : 3 / 19 < distInt (x₀ i) := lt_of_lt_of_le hlt' (pointLoneliness_le x₀ i)
        have h2 : x₀ i = (c : ℝ) * t0 + ((c * ⌊α 0⌋ + z i : ℤ) : ℝ) := by
          rw [hxz i, Fin.sum_univ_one, hc]; push_cast
          have hfl : (⌊α 0⌋ : ℝ) + t0 = α 0 := Int.floor_add_fract (α 0)
          linear_combination -(c : ℝ) * hfl
        rwa [h2, distInt_add_int] at h1
      have hd1 : 3 / 19 < distInt t0 := by simpa using hform 0 1 rfl
      have hd2 : 3 / 19 < distInt (2 * t0) := by simpa using hform 1 2 rfl
      have hd3 : 3 / 19 < distInt (3 * t0) := by simpa using hform 2 3 rfl
      have hd4 : 3 / 19 < distInt (4 * t0) := by simpa using hform 3 4 rfl
      have hd5 : 3 / 19 < distInt (5 * t0) := by simpa using hform 4 5 rfl
      have hd18 : 3 / 19 < distInt (18 * t0) := by simpa using hform 5 18 rfl
      have ht0_b : 3 / 19 < t0 ∧ t0 < 16 / 19 := by
        have h := (distInt_gt_iff t0 (3 / 19)).mp hd1
        rw [Int.fract_fract] at h
        exact ⟨h.1, by linarith [h.2]⟩
      by_cases hhalf : t0 ≤ 1 / 2
      · exact sixRunner18_half_contradiction ht0_b.1 hhalf hd2 hd3 hd4 hd5 hd18
      · have hhalf' : 1 / 2 < t0 := lt_of_not_ge hhalf
        have hflip : ∀ c : ℤ, distInt ((c : ℝ) * (1 - t0)) = distInt ((c : ℝ) * t0) := by
          intro c
          have : (c : ℝ) * (1 - t0) = -((c : ℝ) * t0) + (c : ℝ) := by ring
          rw [this, distInt_add_int, distInt_neg]
        exact sixRunner18_half_contradiction
          (by linarith : 3 / 19 < 1 - t0) (by linarith : 1 - t0 ≤ 1 / 2)
          (by simpa using (hflip 2).symm ▸ hd2)
          (by simpa using (hflip 3).symm ▸ hd3)
          (by simpa using (hflip 4).symm ▸ hd4)
          (by simpa using (hflip 5).symm ▸ hd5)
          (by simpa using (hflip 18).symm ▸ hd18)
    · rw [le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 6) hW_dim]
      let x : Fin 6 → ℝ := ![3 / 19, 6 / 19, 9 / 19, 12 / 19, 15 / 19, 54 / 19]
      refine ⟨x, ⟨![3 / 19], 0, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_one]
        fin_cases i <;> (dsimp [x, sixRunner18Generators]; norm_num)
      · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> simp) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [x]
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 0 (by norm_num) (by norm_num) (by norm_num)
        · exact distInt_ge_of_mem_Icc_shift _ 2 (by norm_num) (by norm_num) (by norm_num)
  have hW_d : subtorusCenterDist W = subtorusCenterDist g2SixExtSubtorus := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hW_dim, hW_ml,
      subtorusMaxLoneliness_g2SixExtSubtorus.2]
    norm_num
  exact ⟨W, hW_dim, hW_prop, hW_d.symm⟩

/-- Dimension-`7` sharpness witness for codimension `5` (`g2SixExtSubtorus`, re-verifying the
exceptional `n = 7` plane of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Supplement A Theorem A3.1):
there exists a proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^7` without a free coordinate
achieving `ML(U) = 3 / 19 < 1 / 6`, `D(U) = 13 / 38 > 1 / 3`, and `D(U) ∈ S_1(𝕋^6)`. -/
theorem no_free_coord_seven_subtorus_eq_three_nineteenths :
    ∃ U : Set (Fin 7 → ℝ),
      IsSubtorusOfDim 2 7 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 3 / 19 ∧
      subtorusCenterDist U = 13 / 38 ∧
      subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 6 :=
  ⟨g2SixExtSubtorus, isSubtorusOfDim_g2SixExtSubtorus, isProperSubtorus_g2SixExtSubtorus,
   not_hasFreeCoordinate_g2SixExtSubtorus, subtorusMaxLoneliness_g2SixExtSubtorus.1,
   subtorusMaxLoneliness_g2SixExtSubtorus.2,
   subtorusCenterDist_g2SixExtSubtorus_mem_six_runner_spectrum⟩

end TruthMines.LonelyRunnerCodimensionFive
