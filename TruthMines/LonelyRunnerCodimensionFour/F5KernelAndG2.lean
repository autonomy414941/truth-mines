import TruthMines.LonelyRunnerCodimensionThree.TopBandStabilization
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-!
# Codimension-Four `𝔽_5`-Kernel Non-Covering (`n ≥ 7`) and `G_2` Root-Torus Certificates (`n = 6`)

Foundational modules for codimension-`4` Lonely Runner subtorus spectra `S_{n - 4}(𝕋^n)` above
the first accumulation ceiling `3 / 10` (`ML(U) < 1 / 5`):

1. **`G_2` Root Subtorus `U_C ⊆ (ℝ/ℤ)^6` (Section 1)**:
   * `subtorusMaxLoneliness_g2Subtorus` & `no_free_coord_six_subtorus_eq_one_sixth`: the
     `2`-dimensional `G_2` root subtorus
     `U_C = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} ⊆ (ℝ/ℤ)^6` (`g2Subtorus`) is proper with no
     free coordinate and achieves `ML(U_C) = 1 / 6 < 1 / 5` and `D(U_C) = 1 / 3 > 3 / 10`,
     re-verifying the known `G_2` evaluation (Bonfioli 2026; Yi, Gill, Kim & Bu 2026) as the
     dimension-`6` sharpness witness showing that the codimension-`4` threshold dimension `n ≥ 7`
     cannot be lowered to `n = 6`.
2. **General `𝔽_5` Hyperplane Non-Covering and Nowhere-Zero Kernels for All `n ≥ 7`
   (Sections 2–3)**:
   * `exists_f5_nonzero_vec_of_no_zero_row_col`: for every `m ≥ 3` and every `4 × m` matrix
     `R : Fin 4 → Fin m → ZMod 5` with no zero row and no zero column, `(ZMod 5 \ {0})^m` contains
     a vector `u` on which all four row sums `∑ i, R k i * u i` are nonzero in `ZMod 5`.
   * `exists_f5_nowhere_zero_kernel_of_no_coloop`: for every `n ≥ 7` and every surjective `4 × n`
     matrix `M : Fin 4 → Fin n → ZMod 5` with no zero column and no coloop over `ZMod 5`, there
     exists a nowhere-zero right-kernel vector `w : Fin n → ZMod 5`.
   * `loneliness_ge_fifth_of_no_f5_coloop`: for every `n ≥ 7` and every `4 × n` integer character
     matrix `C : Fin 4 → Fin n → ℤ` that is surjective onto `ℤ^4`
     (`Function.Surjective (intMatVec C)`), has no zero column modulo `5`, and has no coloop over
     `ZMod 5`, `charSubtorus C` contains a point `x` with `1 / 5 ≤ distInt (x j)` for all
     `j : Fin n`.
-/

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open Module

/-! ### Section 1: The `G_2` Root Subtorus `U_C ⊆ (ℝ/ℤ)^6` -/

private lemma distInt_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distInt x = min x (1 - x) := by
  unfold distInt
  have hfr : Int.fract x = x := Int.fract_eq_iff.mpr ⟨h0, h1, ⟨0, by push_cast; ring⟩⟩
  rw [hfr]

private lemma int_bounds_of_real {m a b : ℤ} (hlo : (a : ℝ) < (m : ℝ)) (hhi : (m : ℝ) < (b : ℝ)) :
    a < m ∧ m < b :=
  ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma distInt_gt_sixth_bounds {x : ℝ} (h : 1 / 6 < distInt x) :
    1 / 6 < Int.fract x ∧ Int.fract x < 5 / 6 := by
  have h1 : 1 / 6 < Int.fract x := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : 1 / 6 < 1 - Int.fract x := lt_of_lt_of_le h (min_le_right _ _)
  exact ⟨h1, by linarith⟩

private lemma fract_bounds_of_distInt_gt_sixth {x : ℝ} (h : 1 / 6 < distInt x) :
    ∃ m : ℤ, (m : ℝ) + 1 / 6 < x ∧ x < (m : ℝ) + 5 / 6 := by
  rcases distInt_gt_sixth_bounds h with ⟨hlo, hhi⟩
  refine ⟨⌊x⌋, ?_, ?_⟩ <;> linarith [Int.floor_add_fract x]

/-- Generator matrix of the `2`-dimensional `G_2` root subtorus
`U_C = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} ⊆ (ℝ/ℤ)^6`. -/
def g2Generators : Fin 2 → Fin 6 → ℤ :=
  ![![1, 0, 1, 2, 3, 3], ![0, 1, 1, 1, 1, 2]]

/-- The `2`-dimensional `G_2` root subtorus
`U_C = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} ⊆ (ℝ/ℤ)^6`. -/
def g2Subtorus : Set (Fin 6 → ℝ) :=
  subtorusFromGenerators g2Generators

lemma isSubtorusOfDim_g2Subtorus :
    IsSubtorusOfDim 2 6 g2Subtorus := by
  refine ⟨g2Generators, ?_, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have h0 := congrArg (fun f ↦ f (0 : Fin 6)) hg
  have h1 := congrArg (fun f ↦ f (1 : Fin 6)) hg
  simp [Fin.sum_univ_two, g2Generators] at h0 h1
  fin_cases r
  · exact h0
  · exact h1

lemma isProperSubtorus_g2Subtorus :
    IsProperSubtorus g2Subtorus := by
  unfold g2Subtorus
  rw [isProperSubtorus_subtorusFromGenerators_iff]
  intro j
  fin_cases j
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

lemma not_hasFreeCoordinate_g2Subtorus :
    ¬ HasFreeCoordinate g2Subtorus := by
  rintro ⟨j₀, hj₀⟩
  have hmem : Function.update (0 : Fin 6 → ℝ) j₀ (1 / 5) ∈ g2Subtorus :=
    hj₀ 0 (zero_mem_subtorusFromGenerators _) (1 / 5)
  rcases hmem with ⟨α, z, hαz⟩
  have hcoord : ∀ j : Fin 6,
      Function.update (0 : Fin 6 → ℝ) j₀ (1 / 5) j =
        α 0 * ((g2Generators 0 j : ℤ) : ℝ) +
          α 1 * ((g2Generators 1 j : ℤ) : ℝ) + (z j : ℝ) := by
    intro j; rw [hαz j, Fin.sum_univ_two]
  have hnot_int : ∀ (y : ℝ) (m : ℤ), 0 < y → y < 1 → y ≠ (m : ℝ) := by
    intro y m h0 h1 heq
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (heq ▸ h0 : (0 : ℝ) < (m : ℝ))
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (heq ▸ h1 : (m : ℝ) < (1 : ℝ))
    omega
  fin_cases j₀
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2Generators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h0 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2Generators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h1 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [g2Generators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 2 - z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h2 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h3 := hcoord 3
    simp [g2Generators] at h0 h1 h3
    exact hnot_int (1 / 5) (z 3 - 2 * z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h3 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h4 := hcoord 4
    simp [g2Generators] at h0 h1 h4
    exact hnot_int (1 / 5) (z 4 - 3 * z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h4 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h5 := hcoord 5
    simp [g2Generators] at h0 h1 h5
    exact hnot_int (1 / 5) (z 5 - 3 * z 0 - 2 * z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h5 ⊢; linarith)

private lemma g2_chamber_contradiction {x y : ℝ}
    (hx_lo : 1 / 6 < x) (hx_hi : x < 5 / 6)
    (hy_lo : 1 / 6 < y) (hy_hi : y < 5 / 6)
    (hxy_hi : x + y < 5 / 6)
    (hd3 : 1 / 6 < distInt (2 * x + y))
    (hd4 : 1 / 6 < distInt (3 * x + y))
    (hd5 : 1 / 6 < distInt (3 * x + 2 * y)) : False := by
  rcases fract_bounds_of_distInt_gt_sixth hd3 with ⟨m3, h3lo, h3hi⟩
  rcases fract_bounds_of_distInt_gt_sixth hd4 with ⟨m4, h4lo, h4hi⟩
  rcases fract_bounds_of_distInt_gt_sixth hd5 with ⟨m5, h5lo, h5hi⟩
  have hb3 := int_bounds_of_real (m := m3) (a := -1) (b := 2) (by push_cast; linarith) (by push_cast; linarith)
  have hm3 : m3 = 0 ∨ m3 = 1 := by omega
  have hb5 := int_bounds_of_real (m := m5) (a := 0) (b := 3) (by push_cast; linarith) (by push_cast; linarith)
  have hm5 : m5 = 1 ∨ m5 = 2 := by omega
  rcases hm3 with rfl | rfl
  · push_cast at h3lo h3hi
    rcases hm5 with rfl | rfl
    · push_cast at h5lo h5hi
      have hb4 := int_bounds_of_real (m := m4) (a := -1) (b := 2) (by push_cast; linarith) (by push_cast; linarith)
      have hm4 : m4 = 0 ∨ m4 = 1 := by omega
      rcases hm4 with rfl | rfl <;> (push_cast at h4lo h4hi; linarith)
    · push_cast at h5lo; linarith
  · push_cast at h3lo h3hi
    have hb4 := int_bounds_of_real (m := m4) (a := 0) (b := 3) (by push_cast; linarith) (by push_cast; linarith)
    have hm4 : m4 = 1 ∨ m4 = 2 := by omega
    rcases hm4 with rfl | rfl <;> rcases hm5 with rfl | rfl <;>
      (push_cast at h4lo h4hi h5lo h5hi; linarith)

/-- **Exact Maximum Loneliness of the `G_2` Root Subtorus `U_C ⊆ (ℝ/ℤ)^6`**:
`ML(g2Subtorus) = 1 / 6` and `D(g2Subtorus) = 1 / 3`. -/
theorem subtorusMaxLoneliness_g2Subtorus :
    subtorusMaxLoneliness g2Subtorus = 1 / 6 ∧
      subtorusCenterDist g2Subtorus = 1 / 3 := by
  have hdim := isSubtorusOfDim_g2Subtorus
  have hml : subtorusMaxLoneliness g2Subtorus = 1 / 6 := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist g2Generators with
        ⟨zpt, hzpt, hml_z, _, _, _⟩
      change pointLoneliness zpt = subtorusMaxLoneliness g2Subtorus at hml_z
      rw [← hml_z]
      by_contra hgt
      have hgt' : 1 / 6 < pointLoneliness zpt := lt_of_not_ge hgt
      have hcoord : ∀ i : Fin 6, 1 / 6 < distInt (zpt i) := fun i ↦
        lt_of_lt_of_le hgt' (pointLoneliness_le zpt i)
      rcases hzpt with ⟨α, z, hαz⟩
      let x0 : ℝ := Int.fract (α 0)
      let y0 : ℝ := Int.fract (α 1)
      have hform : ∀ (i : Fin 6) (a b : ℤ),
          g2Generators 0 i = a → g2Generators 1 i = b →
          1 / 6 < distInt ((a : ℝ) * x0 + (b : ℝ) * y0) := by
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
      have hdx0 : 1 / 6 < distInt x0 := by simpa using hform 0 1 0 rfl rfl
      have hdy0 : 1 / 6 < distInt y0 := by simpa using hform 1 0 1 rfl rfl
      have hdxy0 : 1 / 6 < distInt (x0 + y0) := by simpa using hform 2 1 1 rfl rfl
      have hd3_0 : 1 / 6 < distInt (2 * x0 + y0) := by simpa using hform 3 2 1 rfl rfl
      have hd4_0 : 1 / 6 < distInt (3 * x0 + y0) := by simpa using hform 4 3 1 rfl rfl
      have hd5_0 : 1 / 6 < distInt (3 * x0 + 2 * y0) := by simpa using hform 5 3 2 rfl rfl
      have hx0_b : 1 / 6 < x0 ∧ x0 < 5 / 6 := by
        simpa [x0, Int.fract_fract] using distInt_gt_sixth_bounds hdx0
      have hy0_b : 1 / 6 < y0 ∧ y0 < 5 / 6 := by
        simpa [y0, Int.fract_fract] using distInt_gt_sixth_bounds hdy0
      rcases fract_bounds_of_distInt_gt_sixth hdxy0 with ⟨m2, h2lo, h2hi⟩
      have hb2 := int_bounds_of_real (m := m2) (a := -1) (b := 2) (by push_cast; linarith) (by push_cast; linarith)
      have hm2 : m2 = 0 ∨ m2 = 1 := by omega
      rcases hm2 with rfl | rfl
      · push_cast at h2hi
        exact g2_chamber_contradiction hx0_b.1 hx0_b.2 hy0_b.1 hy0_b.2 (by linarith) hd3_0 hd4_0 hd5_0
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
        exact g2_chamber_contradiction
          (by linarith : 1 / 6 < 1 - x0) (by linarith : 1 - x0 < 5 / 6)
          (by linarith : 1 / 6 < 1 - y0) (by linarith : 1 - y0 < 5 / 6)
          (by linarith : (1 - x0) + (1 - y0) < 5 / 6)
          (by rwa [hflip3])
          (by rwa [hflip4])
          (by rwa [hflip5])
    · rw [le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 6) hdim]
      let x : Fin 6 → ℝ := ![1 / 6, 1 / 6, 2 / 6, 3 / 6, 4 / 6, 5 / 6]
      refine ⟨x, ⟨![1 / 6, 1 / 6], 0, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_two]
        fin_cases i <;> (dsimp [x, g2Generators]; norm_num)
      · fin_cases i <;>
          (dsimp [x]
           rw [distInt_of_mem_Ico (by norm_num) (by norm_num)]
           norm_num)
  have hd : subtorusCenterDist g2Subtorus = 1 / 3 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim, hml]; norm_num
  exact ⟨hml, hd⟩

/-- Dimension-`6` sharpness witness for codimension `4`: there exists a proper `2`-dimensional
connected subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate achieving `ML(U) = 1 / 6 < 1 / 5` and
`D(U) = 1 / 3 > 3 / 10`. -/
theorem no_free_coord_six_subtorus_eq_one_sixth :
    ∃ U : Set (Fin 6 → ℝ),
      IsSubtorusOfDim 2 6 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 6 ∧
      subtorusCenterDist U = 1 / 3 :=
  ⟨g2Subtorus, isSubtorusOfDim_g2Subtorus, isProperSubtorus_g2Subtorus,
   not_hasFreeCoordinate_g2Subtorus, subtorusMaxLoneliness_g2Subtorus.1,
   subtorusMaxLoneliness_g2Subtorus.2⟩

/-! ### Section 2: General `𝔽_5` Hyperplane Non-Covering for All `m ≥ 3` -/

private def nzFinset5 : Finset (ZMod 5) := Finset.univ.erase 0

private lemma mem_nzFinset5 {x : ZMod 5} : x ∈ nzFinset5 ↔ x ≠ 0 := by
  simp [nzFinset5]

private lemma nzFinset5_card : nzFinset5.card = 4 := by decide

private lemma nzFinset5_ne_zero {x : ZMod 5} (hx : x ∈ nzFinset5) : x ≠ 0 :=
  mem_nzFinset5.mp hx

private lemma two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide

private def cubeNz5 : Finset (Fin 3 → ZMod 5) :=
  (nzFinset5 ×ˢ (nzFinset5 ×ˢ nzFinset5)).map
    ⟨fun p : ZMod 5 × ZMod 5 × ZMod 5 ↦ ![p.1, p.2.1, p.2.2], by
      intro p q hpq
      have h0 := congrArg (fun f ↦ f 0) hpq
      have h1 := congrArg (fun f ↦ f 1) hpq
      have h2 := congrArg (fun f ↦ f 2) hpq
      dsimp at h0 h1 h2
      rcases p with ⟨p0, p1, p2⟩
      rcases q with ⟨q0, q1, q2⟩
      subst h0 h1 h2; rfl⟩

private lemma cubeNz5_card : cubeNz5.card = 64 := by
  simp [cubeNz5, Finset.card_map, Finset.card_product, nzFinset5_card]

private lemma mem_cubeNz5 {u : Fin 3 → ZMod 5} :
    u ∈ cubeNz5 ↔ ∀ a : Fin 3, u a ≠ 0 := by
  constructor
  · intro hu a
    rcases Finset.mem_map.mp hu with ⟨⟨x, y, z⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hx, hyz⟩
    rcases Finset.mem_product.mp hyz with ⟨hy, hz⟩
    fin_cases a
    · exact nzFinset5_ne_zero hx
    · exact nzFinset5_ne_zero hy
    · exact nzFinset5_ne_zero hz
  · intro hall
    refine Finset.mem_map.mpr ⟨(u 0, u 1, u 2), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨mem_nzFinset5.mpr (hall 0),
        Finset.mem_product.mpr ⟨mem_nzFinset5.mpr (hall 1), mem_nzFinset5.mpr (hall 2)⟩⟩
    · ext a; fin_cases a <;> rfl

private def badSlice (v : Fin 3 → ZMod 5) (d : ZMod 5) : Finset (Fin 3 → ZMod 5) :=
  cubeNz5.filter fun u ↦ (∑ a : Fin 3, v a * u a) + d = 0

private lemma mem_badSlice {v : Fin 3 → ZMod 5} {d : ZMod 5} {u : Fin 3 → ZMod 5} :
    u ∈ badSlice v d ↔ (∀ a : Fin 3, u a ≠ 0) ∧ (∑ a : Fin 3, v a * u a) + d = 0 := by
  simp [badSlice, mem_cubeNz5]

private def IsTypeI (v : Fin 3 → ZMod 5) (d : ZMod 5) (i : Fin 3) : Prop :=
  v i = 0 ∧ (∀ j : Fin 3, j ≠ i → v j ≠ 0) ∧ d = 0

private def IsTypeII (v : Fin 3 → ZMod 5) (d : ZMod 5) (i : Fin 3) : Prop :=
  v i ≠ 0 ∧ (∀ j : Fin 3, j ≠ i → v j = 0) ∧ d ≠ 0

private lemma badSlice_card_perm (v : Fin 3 → ZMod 5) (d : ZMod 5) (σ : Equiv.Perm (Fin 3)) :
    (badSlice (v ∘ σ) d).card = (badSlice v d).card := by
  let f : (Fin 3 → ZMod 5) → (Fin 3 → ZMod 5) := fun u a ↦ u (σ a)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    ext b
    have hb := congrArg (fun g ↦ g (σ.symm b)) h
    dsimp [f] at hb
    simpa using hb
  have heq : badSlice (v ∘ σ) d = (badSlice v d).image f := by
    ext w
    simp only [Finset.mem_image, mem_badSlice]
    constructor
    · rintro ⟨hw_nz, hw_sum⟩
      refine ⟨fun b ↦ w (σ.symm b), ⟨fun b ↦ hw_nz (σ.symm b), ?_⟩, ?_⟩
      · have hcomp : (∑ b : Fin 3, v b * w (σ.symm b)) = ∑ a : Fin 3, v (σ a) * w a := by
          rw [← Equiv.sum_comp σ (fun b ↦ v b * w (σ.symm b))]
          simp
        rw [hcomp]
        simpa [Function.comp] using hw_sum
      · ext a; dsimp [f]; simp
    · rintro ⟨u, ⟨hu_nz, hu_sum⟩, rfl⟩
      refine ⟨fun a ↦ hu_nz (σ a), ?_⟩
      have hcomp : (∑ a : Fin 3, v (σ a) * u (σ a)) = ∑ b : Fin 3, v b * u b :=
        Equiv.sum_comp σ (fun b ↦ v b * u b)
      dsimp [f, Function.comp]
      rw [hcomp]; exact hu_sum
  rw [heq, Finset.card_image_of_injective _ hf_inj]

private lemma badSlice_bound_v0 {v : Fin 3 → ZMod 5} {d : ZMod 5} (hv0 : v 0 ≠ 0) :
    (badSlice v d).card ≤ 16 ∧
      ((badSlice v d).card = 16 → (∃ i, IsTypeI v d i) ∨ (∃ i, IsTypeII v d i)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S2 : Finset (ZMod 5 × ZMod 5) := nzFinset5 ×ˢ nzFinset5
  have hS2_card : S2.card = 16 := by
    simp [S2, Finset.card_product, nzFinset5_card]
  let π : (Fin 3 → ZMod 5) → ZMod 5 × ZMod 5 := fun u ↦ (u 1, u 2)
  have hmaps : ∀ u ∈ badSlice v d, π u ∈ S2 := by
    intro u hu
    rcases mem_badSlice.mp hu with ⟨hu_nz, _⟩
    exact Finset.mem_product.mpr ⟨mem_nzFinset5.mpr (hu_nz 1), mem_nzFinset5.mpr (hu_nz 2)⟩
  have hinj : Set.InjOn π (badSlice v d) := by
    intro u₁ hu₁ u₂ hu₂ hπ
    rcases Prod.mk.inj hπ with ⟨h1, h2⟩
    have hs₁ := (mem_badSlice.mp hu₁).2
    have hs₂ := (mem_badSlice.mp hu₂).2
    rw [Fin.sum_univ_three] at hs₁ hs₂
    have hmul : v 0 * u₁ 0 = v 0 * u₂ 0 := by
      have hdiff : (v 0 * u₁ 0 + v 1 * u₁ 1 + v 2 * u₁ 2 + d) -
          (v 0 * u₂ 0 + v 1 * u₂ 1 + v 2 * u₂ 2 + d) = 0 := by
        rw [hs₁, hs₂, sub_self]
      rw [h1, h2] at hdiff
      have hring : (v 0 * u₁ 0 + v 1 * u₂ 1 + v 2 * u₂ 2 + d) -
          (v 0 * u₂ 0 + v 1 * u₂ 1 + v 2 * u₂ 2 + d) = v 0 * u₁ 0 - v 0 * u₂ 0 := by ring
      rw [hring] at hdiff
      exact sub_eq_zero.mp hdiff
    have h0 : u₁ 0 = u₂ 0 := mul_left_cancel₀ hv0 hmul
    ext a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  have hle : (badSlice v d).card ≤ 16 := by
    rw [← hS2_card]
    exact Finset.card_le_card_of_injOn π hmaps hinj
  refine ⟨hle, fun h16 ↦ ?_⟩
  have himg_sub : (badSlice v d).image π ⊆ S2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
    exact hmaps u hu
  have himg_card : ((badSlice v d).image π).card = 16 := by
    rw [Finset.card_image_of_injOn hinj, h16]
  have himg_eq : (badSlice v d).image π = S2 :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [hS2_card, himg_card])
  have havoid : ∀ y : ZMod 5, y ≠ 0 → ∀ z : ZMod 5, z ≠ 0 → v 1 * y + v 2 * z + d ≠ 0 := by
    intro y hy z hz hzero
    have hmemS2 : (y, z) ∈ S2 :=
      Finset.mem_product.mpr ⟨mem_nzFinset5.mpr hy, mem_nzFinset5.mpr hz⟩
    rw [← himg_eq] at hmemS2
    rcases Finset.mem_image.mp hmemS2 with ⟨u, hu, hπu⟩
    rcases Prod.mk.inj hπu with ⟨hu1, hu2⟩
    rcases mem_badSlice.mp hu with ⟨hu_nz, hu_sum⟩
    rw [Fin.sum_univ_three, hu1, hu2] at hu_sum
    have hv0u0 : v 0 * u 0 = 0 := by
      have : v 0 * u 0 + (v 1 * y + v 2 * z + d) = 0 := by
        calc v 0 * u 0 + (v 1 * y + v 2 * z + d)
            = v 0 * u 0 + v 1 * y + v 2 * z + d := by ring
          _ = 0 := hu_sum
      rw [hzero, add_zero] at this
      exact this
    exact mul_ne_zero hv0 (hu_nz 0) hv0u0
  have h1_nz : (1 : ZMod 5) ≠ 0 := one_ne_zero
  have h2_nz : (2 : ZMod 5) ≠ 0 := two_ne_zero_zmod5
  by_cases hv1 : v 1 = 0
  · by_cases hv2 : v 2 = 0
    · have hd : d ≠ 0 := by
        have h := havoid 1 h1_nz 1 h1_nz
        simpa [hv1, hv2] using h
      refine Or.inr ⟨0, hv0, ?_, hd⟩
      intro j hj
      fin_cases j
      · exact False.elim (hj rfl)
      · exact hv1
      · exact hv2
    · have hd : d = 0 := by
        by_contra hd_nz
        let z : ZMod 5 := -(v 2)⁻¹ * d
        have hz : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv2)) hd_nz
        apply havoid 1 h1_nz z hz
        dsimp [z]
        rw [hv1, zero_mul, zero_add]
        calc v 2 * (-(v 2)⁻¹ * d) + d = (-(v 2 * (v 2)⁻¹) + 1) * d := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hv2]; ring
      refine Or.inl ⟨1, hv1, ?_, hd⟩
      intro j hj
      fin_cases j
      · exact hv0
      · exact False.elim (hj rfl)
      · exact hv2
  · by_cases hv2 : v 2 = 0
    · have hd : d = 0 := by
        by_contra hd_nz
        let y : ZMod 5 := -(v 1)⁻¹ * d
        have hy : y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv1)) hd_nz
        apply havoid y hy 1 h1_nz
        dsimp [y]
        rw [hv2, zero_mul, add_zero]
        calc v 1 * (-(v 1)⁻¹ * d) + d = (-(v 1 * (v 1)⁻¹) + 1) * d := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hv1]; ring
      refine Or.inl ⟨2, hv2, ?_, hd⟩
      intro j hj
      fin_cases j
      · exact hv0
      · exact hv1
      · exact False.elim (hj rfl)
    · exfalso
      have hor : v 2 * 1 + d ≠ 0 ∨ v 2 * 2 + d ≠ 0 := by
        by_cases hw1 : v 2 * 1 + d = 0
        · right
          intro hw2
          apply hv2
          calc v 2 = (v 2 * 2 + d) - (v 2 * 1 + d) := by ring
            _ = 0 - 0 := by rw [hw2, hw1]
            _ = 0 := sub_self 0
        · exact Or.inl hw1
      rcases hor with hw1 | hw2
      · let y : ZMod 5 := -(v 1)⁻¹ * (v 2 * 1 + d)
        have hy : y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv1)) hw1
        apply havoid y hy 1 h1_nz
        dsimp [y]
        calc v 1 * (-(v 1)⁻¹ * (v 2 * 1 + d)) + v 2 * 1 + d
            = (-(v 1 * (v 1)⁻¹) + 1) * (v 2 * 1 + d) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hv1]; ring
      · let y : ZMod 5 := -(v 1)⁻¹ * (v 2 * 2 + d)
        have hy : y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv1)) hw2
        apply havoid y hy 2 h2_nz
        dsimp [y]
        calc v 1 * (-(v 1)⁻¹ * (v 2 * 2 + d)) + v 2 * 2 + d
            = (-(v 1 * (v 1)⁻¹) + 1) * (v 2 * 2 + d) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hv1]; ring

private lemma badSlice_bound {v : Fin 3 → ZMod 5} {d : ZMod 5}
    (hnz : (∃ a : Fin 3, v a ≠ 0) ∨ d ≠ 0) :
    (badSlice v d).card ≤ 16 ∧
      ((badSlice v d).card = 16 → (∃ i, IsTypeI v d i) ∨ (∃ i, IsTypeII v d i)) := by
  by_cases hex : ∃ i₀ : Fin 3, v i₀ ≠ 0
  · rcases hex with ⟨i₀, hi₀⟩
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
    have hvσ0 : (v ∘ σ) 0 ≠ 0 := by
      dsimp [σ]; simpa using hi₀
    have h0 := badSlice_bound_v0 (d := d) hvσ0
    rw [badSlice_card_perm v d σ] at h0
    refine ⟨h0.1, fun h16 ↦ ?_⟩
    rcases h0.2 h16 with ⟨i, hi1, hi2, hd0⟩ | ⟨i, hi1, hi2, hdnz⟩
    · refine Or.inl ⟨σ i, hi1, ?_, hd0⟩
      intro j hj
      have hne : σ.symm j ≠ i := fun heq ↦ hj (by rw [← heq, σ.apply_symm_apply])
      simpa using hi2 (σ.symm j) hne
    · refine Or.inr ⟨σ i, hi1, ?_, hdnz⟩
      intro j hj
      have hne : σ.symm j ≠ i := fun heq ↦ hj (by rw [← heq, σ.apply_symm_apply])
      simpa using hi2 (σ.symm j) hne
  · have hall0 : ∀ a : Fin 3, v a = 0 := fun a ↦
      Classical.not_not.mp fun hne ↦ hex ⟨a, hne⟩
    have hd : d ≠ 0 := hnz.resolve_left hex
    have hemp : badSlice v d = ∅ := by
      ext u
      simp only [mem_badSlice, Finset.notMem_empty, iff_false, not_and]
      intro _
      simp [hall0, hd]
    rw [hemp, Finset.card_empty]
    exact ⟨by norm_num, fun h ↦ by norm_num at h⟩

private lemma fin3_sum_of_perm {i1 i2 i3 : Fin 3}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (f : Fin 3 → ZMod 5) :
    (∑ j : Fin 3, f j) = f i1 + f i2 + f i3 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i1, i2, i3} := by
    revert i1 i2 i3 h12 h13 h23; decide
  rw [huniv, Finset.sum_insert (by simp [h12, h13]),
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  ring

private lemma exists_third_fin3 :
    ∀ (i1 i2 : Fin 3), i1 ≠ i2 → ∃ i3 : Fin 3, i1 ≠ i3 ∧ i2 ≠ i3 := by decide

private lemma exists_other_two_fin3 :
    ∀ (i1 : Fin 3), ∃ i2 i3 : Fin 3, i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by decide

private lemma typeI_inter_typeI {v1 v2 : Fin 3 → ZMod 5} {d1 d2 : ZMod 5}
    {i1 i2 : Fin 3} (h1 : IsTypeI v1 d1 i1) (h2 : IsTypeI v2 d2 i2) (hne : i1 ≠ i2) :
    ∃ u : Fin 3 → ZMod 5, u ∈ badSlice v1 d1 ∧ u ∈ badSlice v2 d2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases exists_third_fin3 i1 i2 hne with ⟨i3, h13, h23⟩
  rcases h1 with ⟨hv1_0, hv1_nz, hd1⟩
  rcases h2 with ⟨hv2_0, hv2_nz, hd2⟩
  let u1 : ZMod 5 := -(v2 i1)⁻¹ * v2 i3
  let u2 : ZMod 5 := -(v1 i2)⁻¹ * v1 i3
  have hu1_nz : u1 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hv2_nz i1 hne))) (hv2_nz i3 h23.symm)
  have hu2_nz : u2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hv1_nz i2 hne.symm))) (hv1_nz i3 h13.symm)
  let u : Fin 3 → ZMod 5 := fun j ↦ if j = i1 then u1 else if j = i2 then u2 else 1
  have hu_nz : ∀ a : Fin 3, u a ≠ 0 := by
    intro a; dsimp [u]
    by_cases ha1 : a = i1
    · simp only [ha1, ↓reduceIte]; exact hu1_nz
    · simp only [ha1, ↓reduceIte]
      by_cases ha2 : a = i2
      · simp only [ha2, ↓reduceIte]; exact hu2_nz
      · simp only [ha2, ↓reduceIte]; exact one_ne_zero
  have hu_i1 : u i1 = u1 := by dsimp [u]; simp
  have hu_i2 : u i2 = u2 := by dsimp [u]; simp [hne.symm]
  have hu_i3 : u i3 = 1 := by dsimp [u]; simp [h13.symm, h23.symm]
  refine ⟨u, mem_badSlice.mpr ⟨hu_nz, ?_⟩, mem_badSlice.mpr ⟨hu_nz, ?_⟩⟩
  · rw [fin3_sum_of_perm hne h13 h23, hv1_0, hu_i2, hu_i3, hd1]
    dsimp [u2]
    have hinv : v1 i2 * (v1 i2)⁻¹ = 1 := mul_inv_cancel₀ (hv1_nz i2 hne.symm)
    calc 0 * u i1 + v1 i2 * (-(v1 i2)⁻¹ * v1 i3) + v1 i3 * 1 + 0
        = (-(v1 i2 * (v1 i2)⁻¹) + 1) * v1 i3 := by ring
      _ = 0 := by rw [hinv]; ring
  · rw [fin3_sum_of_perm hne h13 h23, hv2_0, hu_i1, hu_i3, hd2]
    dsimp [u1]
    have hinv : v2 i1 * (v2 i1)⁻¹ = 1 := mul_inv_cancel₀ (hv2_nz i1 hne)
    calc v2 i1 * (-(v2 i1)⁻¹ * v2 i3) + 0 * u i2 + v2 i3 * 1 + 0
        = (-(v2 i1 * (v2 i1)⁻¹) + 1) * v2 i3 := by ring
      _ = 0 := by rw [hinv]; ring

private lemma typeII_inter_typeII {v1 v2 : Fin 3 → ZMod 5} {d1 d2 : ZMod 5}
    {i1 i2 : Fin 3} (h1 : IsTypeII v1 d1 i1) (h2 : IsTypeII v2 d2 i2) (hne : i1 ≠ i2) :
    ∃ u : Fin 3 → ZMod 5, u ∈ badSlice v1 d1 ∧ u ∈ badSlice v2 d2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases exists_third_fin3 i1 i2 hne with ⟨i3, h13, h23⟩
  rcases h1 with ⟨hv1_nz, hv1_0, hd1⟩
  rcases h2 with ⟨hv2_nz, hv2_0, hd2⟩
  let u1 : ZMod 5 := -(v1 i1)⁻¹ * d1
  let u2 : ZMod 5 := -(v2 i2)⁻¹ * d2
  have hu1_nz : u1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv1_nz)) hd1
  have hu2_nz : u2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv2_nz)) hd2
  let u : Fin 3 → ZMod 5 := fun j ↦ if j = i1 then u1 else if j = i2 then u2 else 1
  have hu_nz : ∀ a : Fin 3, u a ≠ 0 := by
    intro a; dsimp [u]
    by_cases ha1 : a = i1
    · simp only [ha1, ↓reduceIte]; exact hu1_nz
    · simp only [ha1, ↓reduceIte]
      by_cases ha2 : a = i2
      · simp only [ha2, ↓reduceIte]; exact hu2_nz
      · simp only [ha2, ↓reduceIte]; exact one_ne_zero
  have hu_i1 : u i1 = u1 := by dsimp [u]; simp
  have hu_i2 : u i2 = u2 := by dsimp [u]; simp [hne.symm]
  refine ⟨u, mem_badSlice.mpr ⟨hu_nz, ?_⟩, mem_badSlice.mpr ⟨hu_nz, ?_⟩⟩
  · rw [fin3_sum_of_perm hne h13 h23, hv1_0 i2 hne.symm, hv1_0 i3 h13.symm, hu_i1]
    dsimp [u1]
    calc v1 i1 * (-(v1 i1)⁻¹ * d1) + 0 * u i2 + 0 * u i3 + d1
        = (-(v1 i1 * (v1 i1)⁻¹) + 1) * d1 := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hv1_nz]; ring
  · rw [fin3_sum_of_perm hne h13 h23, hv2_0 i1 hne, hv2_0 i3 h23.symm, hu_i2]
    dsimp [u2]
    calc 0 * u i1 + v2 i2 * (-(v2 i2)⁻¹ * d2) + 0 * u i3 + d2
        = (-(v2 i2 * (v2 i2)⁻¹) + 1) * d2 := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hv2_nz]; ring

private lemma typeI_inter_typeII {v1 v2 : Fin 3 → ZMod 5} {d1 d2 : ZMod 5}
    {i1 i2 : Fin 3} (h1 : IsTypeI v1 d1 i1) (h2 : IsTypeII v2 d2 i2) :
    ∃ u : Fin 3 → ZMod 5, u ∈ badSlice v1 d1 ∧ u ∈ badSlice v2 d2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases h1 with ⟨hv1_0, hv1_nz, hd1⟩
  rcases h2 with ⟨hv2_nz, hv2_0, hd2⟩
  by_cases h12 : i1 = i2
  · subst h12
    rcases exists_other_two_fin3 i1 with ⟨j2, j3, h12, h13, h23⟩
    let u1 : ZMod 5 := -(v2 i1)⁻¹ * d2
    let u2 : ZMod 5 := -(v1 j2)⁻¹ * v1 j3
    have hu1_nz : u1 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv2_nz)) hd2
    have hu2_nz : u2 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hv1_nz j2 h12.symm))) (hv1_nz j3 h13.symm)
    let u : Fin 3 → ZMod 5 := fun j ↦ if j = i1 then u1 else if j = j2 then u2 else 1
    have hu_nz : ∀ a : Fin 3, u a ≠ 0 := by
      intro a; dsimp [u]
      by_cases ha1 : a = i1
      · simp only [ha1, ↓reduceIte]; exact hu1_nz
      · simp only [ha1, ↓reduceIte]
        by_cases ha2 : a = j2
        · simp only [ha2, ↓reduceIte]; exact hu2_nz
        · simp only [ha2, ↓reduceIte]; exact one_ne_zero
    have hu_1 : u i1 = u1 := by dsimp [u]; simp
    have hu_2 : u j2 = u2 := by dsimp [u]; simp [h12.symm]
    have hu_3 : u j3 = 1 := by dsimp [u]; simp [h13.symm, h23.symm]
    refine ⟨u, mem_badSlice.mpr ⟨hu_nz, ?_⟩, mem_badSlice.mpr ⟨hu_nz, ?_⟩⟩
    · rw [fin3_sum_of_perm h12 h13 h23, hv1_0, hu_2, hu_3, hd1]
      dsimp [u2]
      have hinv : v1 j2 * (v1 j2)⁻¹ = 1 := mul_inv_cancel₀ (hv1_nz j2 h12.symm)
      calc 0 * u i1 + v1 j2 * (-(v1 j2)⁻¹ * v1 j3) + v1 j3 * 1 + 0
          = (-(v1 j2 * (v1 j2)⁻¹) + 1) * v1 j3 := by ring
        _ = 0 := by rw [hinv]; ring
    · rw [fin3_sum_of_perm h12 h13 h23, hv2_0 j2 h12.symm, hv2_0 j3 h13.symm, hu_1]
      dsimp [u1]
      calc v2 i1 * (-(v2 i1)⁻¹ * d2) + 0 * u j2 + 0 * u j3 + d2
          = (-(v2 i1 * (v2 i1)⁻¹) + 1) * d2 := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hv2_nz]; ring
  · have h12' : i1 ≠ i2 := h12
    rcases exists_third_fin3 i1 i2 h12' with ⟨i3, h13, h23⟩
    let u2 : ZMod 5 := -(v2 i2)⁻¹ * d2
    have hu2_nz : u2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hv2_nz)) hd2
    let u3 : ZMod 5 := -(v1 i3)⁻¹ * (v1 i2 * u2)
    have hu3_nz : u3 ≠ 0 := mul_ne_zero
      (neg_ne_zero.mpr (inv_ne_zero (hv1_nz i3 h13.symm)))
      (mul_ne_zero (hv1_nz i2 h12'.symm) hu2_nz)
    let u : Fin 3 → ZMod 5 := fun j ↦ if j = i1 then 1 else if j = i2 then u2 else u3
    have hu_nz : ∀ a : Fin 3, u a ≠ 0 := by
      intro a; dsimp [u]
      by_cases ha1 : a = i1
      · simp only [ha1, ↓reduceIte]; exact one_ne_zero
      · simp only [ha1, ↓reduceIte]
        by_cases ha2 : a = i2
        · simp only [ha2, ↓reduceIte]; exact hu2_nz
        · simp only [ha2, ↓reduceIte]; exact hu3_nz
    have hu_i1 : u i1 = 1 := by dsimp [u]; simp
    have hu_i2 : u i2 = u2 := by dsimp [u]; simp [h12'.symm]
    have hu_i3 : u i3 = u3 := by dsimp [u]; simp [h13.symm, h23.symm]
    refine ⟨u, mem_badSlice.mpr ⟨hu_nz, ?_⟩, mem_badSlice.mpr ⟨hu_nz, ?_⟩⟩
    · rw [fin3_sum_of_perm h12 h13 h23, hv1_0, hu_i1, hu_i2, hu_i3, hd1]
      dsimp [u3]
      have hinv : v1 i3 * (v1 i3)⁻¹ = 1 := mul_inv_cancel₀ (hv1_nz i3 h13.symm)
      calc 0 * 1 + v1 i2 * u2 + v1 i3 * (-(v1 i3)⁻¹ * (v1 i2 * u2)) + 0
          = (1 - v1 i3 * (v1 i3)⁻¹) * (v1 i2 * u2) := by ring
        _ = 0 := by rw [hinv]; ring
    · rw [fin3_sum_of_perm h12 h13 h23, hv2_0 i1 h12, hv2_0 i3 h23.symm, hu_i2]
      dsimp [u2]
      calc 0 * u i1 + v2 i2 * (-(v2 i2)⁻¹ * d2) + 0 * u i3 + d2
          = (-(v2 i2 * (v2 i2)⁻¹) + 1) * d2 := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hv2_nz]; ring

/-- **`m = 3` Affine Non-Covering Lemma over `ZMod 5`**:
for any `4 × 3` matrix `R3 : Fin 4 → Fin 3 → ZMod 5` with no zero column and any shift
`c : Fin 4 → ZMod 5` such that no row `(R3 k ·, c k)` is identically zero, there exists
`u : Fin 3 → ZMod 5` with `∀ a, u a ≠ 0` and `∀ k, (∑ a, R3 k a * u a) + c k ≠ 0`. -/
theorem exists_f5_nonzero_vec_three
    (R3 : Fin 4 → Fin 3 → ZMod 5) (c : Fin 4 → ZMod 5)
    (hnz_col : ∀ a : Fin 3, ∃ k : Fin 4, R3 k a ≠ 0)
    (hnz_row : ∀ k : Fin 4, (∃ a : Fin 3, R3 k a ≠ 0) ∨ c k ≠ 0) :
    ∃ u : Fin 3 → ZMod 5, (∀ a : Fin 3, u a ≠ 0) ∧
      (∀ k : Fin 4, (∑ a : Fin 3, R3 k a * u a) + c k ≠ 0) := by
  by_contra hno
  let B : Fin 4 → Finset (Fin 3 → ZMod 5) := fun k ↦ badSlice (R3 k) (c k)
  have hB_le : ∀ k : Fin 4, (B k).card ≤ 16 := fun k ↦ (badSlice_bound (hnz_row k)).1
  have hS_sub : cubeNz5 ⊆ Finset.univ.biUnion B := by
    intro u hu
    have hu_nz : ∀ a : Fin 3, u a ≠ 0 := mem_cubeNz5.mp hu
    have hnot_all : ¬ ∀ k : Fin 4, (∑ a : Fin 3, R3 k a * u a) + c k ≠ 0 := fun hall ↦
      hno ⟨u, hu_nz, hall⟩
    rcases Classical.not_forall.mp hnot_all with ⟨k, hk_not⟩
    have hk : (∑ a : Fin 3, R3 k a * u a) + c k = 0 := Classical.not_not.mp hk_not
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, mem_badSlice.mpr ⟨hu_nz, hk⟩⟩
  have h64_le' : 64 ≤ (Finset.univ.biUnion B).card := by
    rw [← cubeNz5_card]
    exact Finset.card_le_card hS_sub
  have h64_le : 64 ≤ ∑ k : Fin 4, (B k).card :=
    le_trans h64_le' Finset.card_biUnion_le
  have hb0 := hB_le 0; have hb1 := hB_le 1; have hb2 := hB_le 2; have hb3 := hB_le 3
  rw [Fin.sum_univ_four] at h64_le
  have hBc0 : (B 0).card = 16 := by omega
  have hBc1 : (B 1).card = 16 := by omega
  have hBc2 : (B 2).card = 16 := by omega
  have hBc3 : (B 3).card = 16 := by omega
  have hB_eq16 : ∀ k : Fin 4, (B k).card = 16 := by
    intro k; fin_cases k
    · exact hBc0
    · exact hBc1
    · exact hBc2
    · exact hBc3
  have hdisj0 : ∀ (k : Fin 4), 0 ≠ k → ∀ u, ¬ (u ∈ B 0 ∧ u ∈ B k) := by
    intro k h0k u ⟨hm1, hm2⟩
    fin_cases k
    · exact h0k rfl
    · have hpos : 0 < (B 0 ∩ B 1).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hm1, hm2⟩⟩
      have hinc := Finset.card_union_add_card_inter (B 0) (B 1)
      have hsub : Finset.univ.biUnion B ⊆ ((B 0 ∪ B 1) ∪ B 2) ∪ B 3 := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqj))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hqj))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hqj)
        · exact Finset.mem_union_right _ hqj
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ((B 0 ∪ B 1) ∪ B 2) (B 3)
      have hle3 := Finset.card_union_le (B 0 ∪ B 1) (B 2)
      omega
    · have hpos : 0 < (B 0 ∩ B 2).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hm1, hm2⟩⟩
      have hinc := Finset.card_union_add_card_inter (B 0) (B 2)
      have hsub : Finset.univ.biUnion B ⊆ ((B 0 ∪ B 2) ∪ B 1) ∪ B 3 := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqj))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hqj)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hqj))
        · exact Finset.mem_union_right _ hqj
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ((B 0 ∪ B 2) ∪ B 1) (B 3)
      have hle3 := Finset.card_union_le (B 0 ∪ B 2) (B 1)
      omega
    · have hpos : 0 < (B 0 ∩ B 3).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hm1, hm2⟩⟩
      have hinc := Finset.card_union_add_card_inter (B 0) (B 3)
      have hsub : Finset.univ.biUnion B ⊆ ((B 0 ∪ B 3) ∪ B 1) ∪ B 2 := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hqj))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hqj)
        · exact Finset.mem_union_right _ hqj
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hqj))
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le ((B 0 ∪ B 3) ∪ B 1) (B 2)
      have hle3 := Finset.card_union_le (B 0 ∪ B 3) (B 1)
      omega
  rcases (badSlice_bound (hnz_row 0)).2 (hB_eq16 0) with ⟨i₀, hI0⟩ | ⟨i₀, hII0⟩
  · rcases hnz_col i₀ with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; exact hk hI0.1
    · rcases (badSlice_bound (hnz_row k)).2 (hB_eq16 k) with ⟨ik, hIk⟩ | ⟨ik, hIIk⟩
      · by_cases hik : i₀ = ik
        · subst hik; exact hk hIk.1
        · rcases typeI_inter_typeI hI0 hIk hik with ⟨u, hu0, huk⟩
          exact hdisj0 k (Ne.symm hk0) u ⟨hu0, huk⟩
      · rcases typeI_inter_typeII hI0 hIIk with ⟨u, hu0, huk⟩
        exact hdisj0 k (Ne.symm hk0) u ⟨hu0, huk⟩
  · rcases exists_other_two_fin3 i₀ with ⟨j₀, _, hj₀_ne, _, _⟩
    rcases hnz_col j₀ with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0; exact hk (hII0.2.1 j₀ hj₀_ne.symm)
    · rcases (badSlice_bound (hnz_row k)).2 (hB_eq16 k) with ⟨ik, hIk⟩ | ⟨ik, hIIk⟩
      · rcases typeI_inter_typeII hIk hII0 with ⟨u, huk, hu0⟩
        exact hdisj0 k (Ne.symm hk0) u ⟨hu0, huk⟩
      · by_cases hik : i₀ = ik
        · subst hik; exact hk (hIIk.2.1 j₀ hj₀_ne.symm)
        · rcases typeII_inter_typeII hII0 hIIk hik with ⟨u, hu0, huk⟩
          exact hdisj0 k (Ne.symm hk0) u ⟨hu0, huk⟩

private lemma exists_tail_shift_activating_zero_rows
    (d : ℕ) (Z : Finset (Fin 4)) (hZ : Z.card ≤ 3)
    (T : Fin 4 → Fin d → ZMod 5) :
    ∃ v : Fin d → ZMod 5, (∀ j : Fin d, v j ≠ 0) ∧
      (∀ k ∈ Z, (∃ j : Fin d, T k j ≠ 0) → (∑ j : Fin d, T k j * v j) ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction d with
  | zero =>
    refine ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_⟩
    rintro k _ ⟨j, _⟩
    exact Fin.elim0 j
  | succ d ih =>
    rcases ih (fun k j ↦ T k j.castSucc) with ⟨v0, hv0_nz, hv0_ok⟩
    let s : Fin 4 → ZMod 5 := fun k ↦ ∑ j : Fin d, T k j.castSucc * v0 j
    let badX : Fin 4 → ZMod 5 := fun k ↦
      if T k (Fin.last d) = 0 then 0 else -(s k) * (T k (Fin.last d))⁻¹
    have hlt : (Z.image badX).card < nzFinset5.card := by
      calc (Z.image badX).card ≤ Z.card := Finset.card_image_le
        _ ≤ 3 := hZ
        _ < 4 := by norm_num
        _ = nzFinset5.card := nzFinset5_card.symm
    have hnot_sub : ¬ (nzFinset5 ⊆ Z.image badX) := fun hsub ↦
      not_le.mpr hlt (Finset.card_le_card hsub)
    rcases Finset.not_subset.mp hnot_sub with ⟨x, hxU, hx_not⟩
    let v : Fin (d + 1) → ZMod 5 := Fin.snoc v0 x
    refine ⟨v, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [v] using nzFinset5_ne_zero hxU
      · intro i; simpa [v] using hv0_nz i
    · intro k hkZ hex
      rw [Fin.sum_univ_castSucc]
      have hhead : (∑ i : Fin d, T k i.castSucc * v i.castSucc) = s k := by
        dsimp [s, v]; simp
      have hlast : T k (Fin.last d) * v (Fin.last d) = T k (Fin.last d) * x := by
        dsimp [v]; simp
      rw [hhead, hlast]
      by_cases hlast0 : T k (Fin.last d) = 0
      · rw [hlast0, zero_mul, add_zero]
        apply hv0_ok k hkZ
        rcases hex with ⟨j, hj⟩
        revert hj
        refine Fin.lastCases ?_ ?_ j
        · intro hj; exact False.elim (hj hlast0)
        · intro i hi; exact ⟨i, hi⟩
      · intro hsum0
        apply hx_not
        refine Finset.mem_image.mpr ⟨k, hkZ, ?_⟩
        dsimp [badX]
        split_ifs
        have hx_eq : T k (Fin.last d) * x = -(s k) := eq_neg_of_add_eq_zero_right hsum0
        calc -(s k) * (T k (Fin.last d))⁻¹
            = (T k (Fin.last d) * x) * (T k (Fin.last d))⁻¹ := by rw [hx_eq]
          _ = x * (T k (Fin.last d) * (T k (Fin.last d))⁻¹) := by ring
          _ = x := by rw [mul_inv_cancel₀ hlast0, mul_one]

/-- **General `𝔽_5` Hyperplane Non-Covering Theorem (`∀ m ≥ 3`)**:
for every `m ≥ 3` and every `4 × m` matrix `R : Fin 4 → Fin m → ZMod 5` having no zero row and no
zero column, there exists `u : Fin m → ZMod 5` with `∀ i, u i ≠ 0` and
`∀ k : Fin 4, (∑ i, R k i * u i) ≠ 0`. -/
theorem exists_f5_nonzero_vec_of_no_zero_row_col {m : ℕ} (hm : 3 ≤ m)
    (R : Fin 4 → Fin m → ZMod 5)
    (hnz_row : ∀ k : Fin 4, ∃ i : Fin m, R k i ≠ 0)
    (hnz_col : ∀ i : Fin m, ∃ k : Fin 4, R k i ≠ 0) :
    ∃ u : Fin m → ZMod 5, (∀ i : Fin m, u i ≠ 0) ∧
      (∀ k : Fin 4, (∑ i : Fin m, R k i * u i) ≠ 0) := by
  let d : ℕ := m - 3
  let headIdx : Fin 3 → Fin m := fun a ↦ ⟨a.val, by omega⟩
  let tailIdx : Fin d → Fin m := fun j ↦ ⟨j.val + 3, by omega⟩
  let R3 : Fin 4 → Fin 3 → ZMod 5 := fun k a ↦ R k (headIdx a)
  let T : Fin 4 → Fin d → ZMod 5 := fun k j ↦ R k (tailIdx j)
  let Z : Finset (Fin 4) := Finset.univ.filter fun k ↦ ∀ a : Fin 3, R3 k a = 0
  have hZ_card : Z.card ≤ 3 := by
    rcases hnz_col (headIdx 0) with ⟨k0, hk0⟩
    have hk0_not : k0 ∉ Z := by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact ⟨0, hk0⟩
    have hsub : Z ⊆ Finset.univ.erase k0 := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hk0_not (heq ▸ hk), Finset.mem_univ k⟩
    calc Z.card ≤ (Finset.univ.erase k0).card := Finset.card_le_card hsub
      _ = 3 := by simp
  rcases exists_tail_shift_activating_zero_rows d Z hZ_card T with ⟨v, hv_nz, hv_ok⟩
  let c : Fin 4 → ZMod 5 := fun k ↦ ∑ j : Fin d, T k j * v j
  have hnz_row3 : ∀ k : Fin 4, (∃ a : Fin 3, R3 k a ≠ 0) ∨ c k ≠ 0 := by
    intro k
    by_cases hex3 : ∃ a : Fin 3, R3 k a ≠ 0
    · exact Or.inl hex3
    · right
      have hall0 : ∀ a : Fin 3, R3 k a = 0 := fun a ↦
        Classical.not_not.mp fun hne ↦ hex3 ⟨a, hne⟩
      have hkZ : k ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall0⟩
      apply hv_ok k hkZ
      rcases hnz_row k with ⟨i, hi⟩
      by_cases hi3 : i.val < 3
      · exfalso
        have : i = headIdx ⟨i.val, hi3⟩ := by ext; rfl
        rw [this] at hi
        exact hi (hall0 ⟨i.val, hi3⟩)
      · refine ⟨⟨i.val - 3, by omega⟩, ?_⟩
        have : tailIdx ⟨i.val - 3, by omega⟩ = i := by ext; dsimp [tailIdx]; omega
        simpa [T, this] using hi
  rcases exists_f5_nonzero_vec_three R3 c (fun a ↦ hnz_col (headIdx a)) hnz_row3 with
    ⟨u3, hu3_nz, hu3_ok⟩
  let u : Fin m → ZMod 5 := fun i ↦
    if hi : i.val < 3 then u3 ⟨i.val, hi⟩ else v ⟨i.val - 3, by omega⟩
  refine ⟨u, ?_, ?_⟩
  · intro i
    dsimp [u]
    split_ifs with hi
    · exact hu3_nz ⟨i.val, hi⟩
    · exact hv_nz ⟨i.val - 3, by omega⟩
  · intro k
    have hsplit : (∑ i : Fin m, R k i * u i) =
        (∑ a : Fin 3, R3 k a * u3 a) + c k := by
      let e : Fin 3 ⊕ Fin d ≃ Fin m :=
        { toFun := Sum.elim headIdx tailIdx
          invFun := fun i ↦ if hi : i.val < 3 then Sum.inl ⟨i.val, hi⟩
            else Sum.inr ⟨i.val - 3, by omega⟩
          left_inv := by
            rintro (a | j)
            · dsimp [headIdx]
              simp only [a.isLt, ↓reduceDIte]
            · dsimp [tailIdx]
              congr 1
          right_inv := by
            intro i
            dsimp
            split_ifs with hi
            · ext; rfl
            · ext; dsimp [tailIdx]; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
    rw [hsplit]
    exact hu3_ok k

/-! ### Section 3: Nowhere-Zero `𝔽_5` Kernels and `5`-Torsion `1 / 5` Loneliness (`∀ n ≥ 7`) -/

/-- **Nowhere-Zero `𝔽_5` Right-Kernel Theorem (`∀ n ≥ 7`)**:
every surjective `4 × n` matrix `M : Fin 4 → Fin n → ZMod 5` (`7 ≤ n`) with no zero column and no
coloop over `ZMod 5` admits a nowhere-zero right-kernel vector `w : Fin n → ZMod 5`
(`∀ j, w j ≠ 0` and `∀ s, ∑ j, M s j * w j = 0`). -/
theorem exists_f5_nowhere_zero_kernel_of_no_coloop {n : ℕ} (hn7 : 7 ≤ n)
    (M : Fin 4 → Fin n → ZMod 5)
    (hsurj : Function.Surjective (fun w : Fin n → ZMod 5 ↦ fun s : Fin 4 ↦ ∑ j, M s j * w j))
    (hnz_col : ∀ j : Fin n, ∃ s : Fin 4, M s j ≠ 0)
    (hno_coloop : ∀ j₀ : Fin n, ¬ ∃ y : Fin 4 → ZMod 5,
      ∀ j : Fin n, (∑ s : Fin 4, y s * M s j) = if j = j₀ then 1 else 0) :
    ∃ w : Fin n → ZMod 5, (∀ j : Fin n, w j ≠ 0) ∧
      (∀ s : Fin 4, (∑ j : Fin n, M s j * w j) = 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let col : Fin n → (Fin 4 → ZMod 5) := fun j s ↦ M s j
  have hspan_top : Submodule.span (ZMod 5) (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rcases hsurj v with ⟨u, hu⟩
    have hv : v = ∑ j : Fin n, u j • col j := by
      ext s
      rw [← hu]
      simp [col, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rcases exists_linearIndependent (ZMod 5) (Set.range col) with ⟨b, hb_sub, hb_span, hb_lin⟩
  rw [hspan_top] at hb_span
  have : Finite b := Set.toFinite b
  cases nonempty_fintype b
  let bBasis0 : Basis b (ZMod 5) (Fin 4 → ZMod 5) :=
    Basis.mk hb_lin (by rw [Subtype.range_coe, hb_span])
  have hcard_b : Fintype.card b = 4 := by
    have hfr := Module.finrank_eq_card_basis bBasis0
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let eb : b ≃ Fin 4 := Fintype.equivFinOfCardEq hcard_b
  let bF : Basis (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) := bBasis0.reindex eb
  have hbF_mem : ∀ k : Fin 4, ∃ j : Fin n, col j = bF k := by
    intro k
    have hmem : ((eb.symm k) : Fin 4 → ZMod 5) ∈ Set.range col := hb_sub (eb.symm k).2
    simpa [bF, bBasis0] using hmem
  choose ιB hιB using hbF_mem
  have hιB_inj : Function.Injective ιB := by
    intro k1 k2 heq
    have hbeq : bF k1 = bF k2 := by rw [← hιB k1, ← hιB k2, heq]
    have hr := congrArg (fun v ↦ bF.repr v k1) hbeq
    rw [bF.repr_self] at hr
    by_contra hne
    rw [bF.repr_self] at hr
    simp [hne] at hr
  let SB : Finset (Fin n) := Finset.univ.image ιB
  have hSB_card : SB.card = 4 := by
    dsimp [SB]
    rw [Finset.card_image_of_injective _ hιB_inj, Finset.card_fin]
  let Srest : Finset (Fin n) := Finset.univ \ SB
  have hSrest_card : Fintype.card Srest = n - 4 := by
    rw [Fintype.card_coe]
    dsimp [Srest]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ SB),
      Finset.card_univ, Fintype.card_fin, hSB_card]
  let m : ℕ := n - 4
  have hm3 : 3 ≤ m := by omega
  let erest : Fin m ≃ Srest := (Fintype.equivFinOfCardEq hSrest_card).symm
  let ιR : Fin m → Fin n := fun i ↦ (erest i).1
  let R : Fin 4 → Fin m → ZMod 5 := fun k i ↦ bF.repr (col (ιR i)) k
  have hR_nz_col : ∀ i : Fin m, ∃ k : Fin 4, R k i ≠ 0 := by
    intro i
    by_contra hall_zero
    have hall0 : ∀ k : Fin 4, R k i = 0 := fun k ↦
      Classical.not_not.mp fun hne ↦ hall_zero ⟨k, hne⟩
    have hrepr0 : bF.repr (col (ιR i)) = 0 := by
      ext k; exact hall0 k
    have hcol0 : col (ιR i) = 0 := bF.repr.injective (by simpa using hrepr0)
    rcases hnz_col (ιR i) with ⟨s, hs⟩
    exact hs (congrArg (fun f ↦ f s) hcol0)
  have hR_nz_row : ∀ k : Fin 4, ∃ i : Fin m, R k i ≠ 0 := by
    intro k0
    by_contra hall_zero
    have hall0 : ∀ i : Fin m, R k0 i = 0 := fun i ↦
      Classical.not_not.mp fun hne ↦ hall_zero ⟨i, hne⟩
    apply hno_coloop (ιB k0)
    let fk : (Fin 4 → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      (Finsupp.lapply k0).comp bF.repr.toLinearMap
    let y : Fin 4 → ZMod 5 := fun s ↦ fk (Pi.single s 1)
    have hfk_eq : ∀ v : Fin 4 → ZMod 5, (∑ s : Fin 4, y s * v s) = bF.repr v k0 := by
      intro v
      have hv_sum : v = ∑ s : Fin 4, v s • Pi.single s (1 : ZMod 5) := by
        ext s; simp [Pi.single_apply]
      conv_rhs => rw [← show fk v = bF.repr v k0 from rfl, hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul]; dsimp [y]; ring
    refine ⟨y, fun j ↦ ?_⟩
    change (∑ s : Fin 4, y s * (col j) s) = if j = ιB k0 then 1 else 0
    rw [hfk_eq (col j)]
    by_cases hjSB : j ∈ SB
    · rcases Finset.mem_image.mp hjSB with ⟨k, _, rfl⟩
      rw [hιB k, bF.repr_self]
      by_cases hkk0 : k = k0
      · subst hkk0; simp
      · have hne : ιB k ≠ ιB k0 := fun heq ↦ hkk0 (hιB_inj heq)
        simp [hkk0, hne]
    · have hjR : j ∈ Srest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjSB⟩
      let i : Fin m := erest.symm ⟨j, hjR⟩
      have hi_eq : ιR i = j := by
        dsimp [ιR, i]; simp
      have hne : j ≠ ιB k0 := fun heq ↦ hjSB (heq ▸ Finset.mem_image_of_mem ιB (Finset.mem_univ k0))
      split_ifs with heq
      · exact False.elim (hne heq)
      · rw [← hi_eq]
        exact hall0 i
  rcases exists_f5_nonzero_vec_of_no_zero_row_col hm3 R hR_nz_row hR_nz_col with
    ⟨u, hu_nz, hu_ok⟩
  let wB : Fin 4 → ZMod 5 := fun k ↦ -(∑ i : Fin m, R k i * u i)
  have hwB_nz : ∀ k : Fin 4, wB k ≠ 0 := fun k ↦ neg_ne_zero.mpr (hu_ok k)
  let eAll : Fin 4 ⊕ Fin m ≃ Fin n :=
    { toFun := Sum.elim ιB ιR
      invFun := fun j ↦
        if hj : j ∈ SB then Sum.inl (Classical.choose (Finset.mem_image.mp hj))
        else Sum.inr (erest.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      left_inv := by
        rintro (k | i)
        · have hmem : ιB k ∈ SB := Finset.mem_image_of_mem ιB (Finset.mem_univ k)
          dsimp
          simp only [hmem, ↓reduceDIte]
          congr 1
          exact hιB_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        · have hnot : ιR i ∉ SB := (Finset.mem_sdiff.mp (erest i).2).2
          dsimp
          simp only [hnot, ↓reduceDIte]
          congr 1; dsimp [ιR]; simp
      right_inv := by
        intro j
        by_cases hj : j ∈ SB
        · dsimp; simp only [hj, ↓reduceDIte]; exact (Classical.choose_spec (Finset.mem_image.mp hj)).2
        · dsimp; simp only [hj, ↓reduceDIte]; dsimp [ιR]; simp }
  let w : Fin n → ZMod 5 := fun j ↦ Sum.elim wB u (eAll.symm j)
  refine ⟨w, ?_, ?_⟩
  · intro j
    dsimp [w]
    rcases h : eAll.symm j with k | i
    · exact hwB_nz k
    · exact hu_nz i
  · have hvec0 : (∑ j : Fin n, w j • col j) = 0 := by
      apply bF.repr.injective
      rw [map_zero, map_sum]
      ext k0
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      rw [← Equiv.sum_comp eAll, Fintype.sum_sum_type]
      have hleft : (∑ k : Fin 4, (bF.repr (w (eAll (Sum.inl k)) • col (eAll (Sum.inl k)))) k0) =
          wB k0 := by
        have hw_inl : ∀ k : Fin 4, w (eAll (Sum.inl k)) = wB k := fun k ↦ by
          dsimp [w]; simp
        have hcol_inl : ∀ k : Fin 4, col (eAll (Sum.inl k)) = bF k := fun k ↦ hιB k
        simp_rw [hw_inl, hcol_inl, LinearEquiv.map_smul, bF.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.single_apply]
        simp
      have hright : (∑ i : Fin m, (bF.repr (w (eAll (Sum.inr i)) • col (eAll (Sum.inr i)))) k0) =
          ∑ i : Fin m, R k0 i * u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hw_inr : w (eAll (Sum.inr i)) = u i := by dsimp [w]; simp
        have hcol_inr : col (eAll (Sum.inr i)) = col (ιR i) := rfl
        rw [hw_inr, hcol_inr, LinearEquiv.map_smul]
        dsimp [R]; ring
      rw [hleft, hright]
      dsimp [wB]; ring
    intro s
    have hs := congrArg (fun f ↦ f s) hvec0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma fifth_le_distInt_of_zmod5_ne_zero {z : ZMod 5} (hz : z ≠ 0) :
    (1 : ℝ) / 5 ≤ distInt ((z.val : ℝ) / 5) := by
  fin_cases z
  · exact False.elim (hz rfl)
  all_goals
    dsimp [ZMod.val]
    rw [distInt_of_mem_Ico (by norm_num) (by norm_num)]
    norm_num

/-- **Codimension-Four Loneliness Bound in the No-`𝔽_5`-Coloop Regime (`∀ n ≥ 7`)**:
for every `n ≥ 7` and every integer matrix `C : Fin 4 → Fin n → ℤ` that is surjective onto `ℤ^4`
(`Function.Surjective (intMatVec C)`), has no zero column modulo `5`, and has no coloop over
`ZMod 5`, there exists `x ∈ charSubtorus C` with `1 / 5 ≤ distInt (x j)` for all `j : Fin n`
(constructed in the proof by lifting a nowhere-zero `ZMod 5`-kernel vector `w` via
`x j = (w j).val / 5`). -/
theorem loneliness_ge_fifth_of_no_f5_coloop {n : ℕ} (hn7 : 7 ≤ n)
    (C : Fin 4 → Fin n → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnz_mod5 : ∀ j : Fin n, ∃ s : Fin 4, (C s j : ZMod 5) ≠ 0)
    (hno_coloop : ∀ j₀ : Fin n, ¬ ∃ y : Fin 4 → ZMod 5,
      ∀ j : Fin n, (∑ s : Fin 4, y s * (C s j : ZMod 5)) = if j = j₀ then 1 else 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 5 ≤ distInt (x j) := by
  let M : Fin 4 → Fin n → ZMod 5 := fun s j ↦ (C s j : ZMod 5)
  have hsurj5 : Function.Surjective (fun w : Fin n → ZMod 5 ↦ fun s : Fin 4 ↦ ∑ j, M s j * w j) := by
    intro v
    rcases hsurj (fun s ↦ ((v s).val : ℤ)) with ⟨z, hz⟩
    refine ⟨fun j ↦ (z j : ZMod 5), ?_⟩
    ext s
    have hs := congrArg (fun f ↦ (f s : ZMod 5)) hz
    dsimp [intMatVec] at hs
    push_cast at hs
    simpa [M] using hs
  rcases exists_f5_nowhere_zero_kernel_of_no_coloop hn7 M hsurj5 hnz_mod5 hno_coloop with
    ⟨w, hw_nz, hw_ker⟩
  let x : Fin n → ℝ := fun j ↦ ((w j).val : ℝ) / 5
  refine ⟨x, ?_, fun j ↦ fifth_le_distInt_of_zmod5_ne_zero (hw_nz j)⟩
  intro s
  let S : ℤ := ∑ j : Fin n, C s j * ((w j).val : ℤ)
  have hS_mod5 : (S : ZMod 5) = 0 := by
    dsimp [S]
    push_cast
    simpa [M] using hw_ker s
  have hdvd : (5 : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S 5).mp hS_mod5
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hsum : (∑ j : Fin n, (C s j : ℝ) * x j) = (S : ℝ) / 5 := by
    dsimp [x, S]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hq]
  push_cast; ring

end TruthMines.LonelyRunnerCodimensionFour
