module

public import TruthMines.Results.LonelyRunnerCodimensionFour.CodimensionFourCollapse
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusF5Structure
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusKZEngine
public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusCertAll

set_option autoImplicit false

/-!
# Classification of `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5` and Full `n ≥ 5` Stabilization

This module completes the classification of proper `2`-dimensional subtori of `(ℝ/ℤ)^6` with
maximum loneliness strictly below `1 / 5` (center distance strictly above `3 / 10`) and combines it
with the `n ≥ 7` codimension-four collapse theorem (`CodimensionFourCollapse.lean`):

1. **`sixTorus_kz_dag_main`**:
   Instantiates the modular `6 → 5 → 4 → 3 → 2` Korkine–Zolotarev ellipsoid DAG soundness theorem
   (`sixTorus_kz_dag_main_of_certs` in `SixTorusKZEngine.lean`) with the kernel-verified certificate
   tables (`sixTorus_all_D1_verified`, `sixTorus_all_D2_verified`, `sixTorus_all_D3_verified` in
   `SixTorusCertAll.lean`).
2. **`six_torus_no_free_coord_below_fifth_eq_g2` & `six_torus_below_fifth_dichotomy`** (settling the
   subtorus formulation of Vico Bonfioli's Conjecture 19, `doi:10.5281/zenodo.24357912`, Nov 2026,
   Section 8 Conjecture 19, at `n = 6`, and closing the `[2 / 11, 1 / 5)` loneliness gap
   `3 / 10 < D(U) ≤ 7 / 22` on `𝕋^6` left open by Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Dec
   2026, Supplement A Theorem A4.1):
   Every proper `2`-dimensional subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate satisfying
   `subtorusMaxLoneliness U < 1 / 5` (equivalently `3 / 10 < subtorusCenterDist U`) is a signed
   coordinate permutation of the `G_2` root subtorus `g2Subtorus`, and hence satisfies
   `subtorusMaxLoneliness U = 1 / 6` and `subtorusCenterDist U = 1 / 3 ∈ S_1(𝕋^5)`.
3. **`six_torus_spectrum_stabilizes_above_three_tenths` &
   `codim_four_spectrum_stabilizes_above_three_tenths_from_five`**:
   `S_2(𝕋^6) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`, and consequently for every `n ≥ 5`,
   `S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`, settling Giri & Kravitz's
   Problem 1.6 (*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361) and Trakulthongchai's
   Conjecture 1.1 (`arXiv:2611.38398v1`) at codimension `4` across the entire top band
   `(3 / 10, 1 / 2]` for all `n ≥ 5`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators Matrix
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree

/-! ### Section 1: Five-Runner Dirichlet Subtorus `T_{(1, 2, 3, 4, 5)} ⊆ (ℝ/ℤ)^5` (`D = 1 / 3`) -/

/-- Generator matrix `![![1, 2, 3, 4, 5]]` of the `1`-dimensional Dirichlet five-runner subtorus
`T_{(1, 2, 3, 4, 5)} ⊆ (ℝ/ℤ)^5`. -/
def dirichletFiveGenerators : Fin 1 → Fin 5 → ℤ :=
  ![![1, 2, 3, 4, 5]]

/-- The `1`-dimensional Dirichlet five-runner subtorus `T_{(1, 2, 3, 4, 5)} ⊆ (ℝ/ℤ)^5`. -/
def dirichletFiveSubtorus : Set (Fin 5 → ℝ) :=
  subtorusFromGenerators dirichletFiveGenerators

private lemma distInt_of_mem_Ico_six {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distInt x = min x (1 - x) := by
  unfold distInt
  have hfr : Int.fract x = x := Int.fract_eq_iff.mpr ⟨h0, h1, ⟨0, by push_cast; ring⟩⟩
  rw [hfr]

private lemma not_all_five_mul_gt_sixth_half {r : ℝ} (hlo : 1 / 6 < r) (hhi : r ≤ 1 / 2)
    (hd2 : 1 / 6 < distInt (2 * r))
    (hd3 : 1 / 6 < distInt (3 * r))
    (hd4 : 1 / 6 < distInt (4 * r))
    (hd5 : 1 / 6 < distInt (5 * r)) : False := by
  have hr_lt5_12 : r < 5 / 12 := by
    by_contra hge
    push Not at hge
    have hbd := distInt_le_abs_sub_int (2 * r) 1
    have habs : |2 * r - ((1 : ℤ) : ℝ)| ≤ 1 / 6 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact not_le_of_gt hd2 (hbd.trans habs)
  by_cases hr3 : r < 5 / 18
  · have hr4 : r < 5 / 24 := by
      by_contra hge
      push Not at hge
      have hbd := distInt_le_abs_sub_int (4 * r) 1
      have habs : |4 * r - ((1 : ℤ) : ℝ)| ≤ 1 / 6 := by
        push_cast; rw [abs_le]; constructor <;> linarith
      exact not_le_of_gt hd4 (hbd.trans habs)
    have hbd5 := distInt_le_abs_sub_int (5 * r) 1
    have habs5 : |5 * r - ((1 : ℤ) : ℝ)| ≤ 1 / 6 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact not_le_of_gt hd5 (hbd5.trans habs5)
  · push Not at hr3
    have hr3_gt : 7 / 18 < r := by
      by_contra hle
      push Not at hle
      have hbd3 := distInt_le_abs_sub_int (3 * r) 1
      have habs3 : |3 * r - ((1 : ℤ) : ℝ)| ≤ 1 / 6 := by
        push_cast; rw [abs_le]; constructor <;> linarith
      exact not_le_of_gt hd3 (hbd3.trans habs3)
    have hbd5 := distInt_le_abs_sub_int (5 * r) 2
    have habs5 : |5 * r - ((2 : ℤ) : ℝ)| ≤ 1 / 6 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact not_le_of_gt hd5 (hbd5.trans habs5)

private lemma not_all_five_mul_gt_sixth (t : ℝ)
    (hd1 : 1 / 6 < distInt t)
    (hd2 : 1 / 6 < distInt (2 * t))
    (hd3 : 1 / 6 < distInt (3 * t))
    (hd4 : 1 / 6 < distInt (4 * t))
    (hd5 : 1 / 6 < distInt (5 * t)) : False := by
  let r : ℝ := Int.fract t
  have hr_eq : t = r + (⌊t⌋ : ℝ) := by dsimp [r]; linarith [Int.floor_add_fract t]
  have hd_r : ∀ k : ℤ, distInt ((k : ℝ) * t) = distInt ((k : ℝ) * r) := by
    intro k
    have hkt : (k : ℝ) * t = (k : ℝ) * r + ((k * ⌊t⌋ : ℤ) : ℝ) := by
      conv_lhs => rw [hr_eq]
      push_cast; ring
    rw [hkt, distInt_add_int]
  have hr1 : 1 / 6 < distInt r := by
    have h1 := hd_r 1
    rw [Int.cast_one, one_mul, one_mul] at h1
    rwa [← h1]
  have hr2 : 1 / 6 < distInt (2 * r) := by
    have h2 := hd_r 2; push_cast at h2; simpa [h2] using hd2
  have hr3 : 1 / 6 < distInt (3 * r) := by
    have h3 := hd_r 3; push_cast at h3; simpa [h3] using hd3
  have hr4 : 1 / 6 < distInt (4 * r) := by
    have h4 := hd_r 4; push_cast at h4; simpa [h4] using hd4
  have hr5 : 1 / 6 < distInt (5 * r) := by
    have h5 := hd_r 5; push_cast at h5; simpa [h5] using hd5
  rw [distInt_of_mem_Ico_six (Int.fract_nonneg t) (Int.fract_lt_one t)] at hr1
  have hr_lo : 1 / 6 < r := lt_of_lt_of_le hr1 (min_le_left _ _)
  have hr_hi : r < 5 / 6 := by
    have h := lt_of_lt_of_le hr1 (min_le_right _ _)
    linarith
  by_cases hhalf : r ≤ 1 / 2
  · exact not_all_five_mul_gt_sixth_half hr_lo hhalf hr2 hr3 hr4 hr5
  · push Not at hhalf
    let s : ℝ := 1 - r
    have hd_s : ∀ k : ℤ, distInt ((k : ℝ) * r) = distInt ((k : ℝ) * s) := by
      intro k
      have hks : (k : ℝ) * s = -((k : ℝ) * r) + (k : ℝ) := by dsimp [s]; ring
      rw [hks, distInt_add_int, distInt_neg]
    have hs2 : 1 / 6 < distInt (2 * s) := by
      have h2 := hd_s 2; push_cast at h2; simpa [h2] using hr2
    have hs3 : 1 / 6 < distInt (3 * s) := by
      have h3 := hd_s 3; push_cast at h3; simpa [h3] using hr3
    have hs4 : 1 / 6 < distInt (4 * s) := by
      have h4 := hd_s 4; push_cast at h4; simpa [h4] using hr4
    have hs5 : 1 / 6 < distInt (5 * s) := by
      have h5 := hd_s 5; push_cast at h5; simpa [h5] using hr5
    exact not_all_five_mul_gt_sixth_half (r := s) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      hs2 hs3 hs4 hs5

lemma isSubtorusOfDim_dirichletFiveSubtorus :
    IsSubtorusOfDim 1 5 dirichletFiveSubtorus := by
  refine ⟨dirichletFiveGenerators, ?_, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have h0 := congrArg (fun f ↦ f (0 : Fin 5)) hg
  simp [dirichletFiveGenerators] at h0
  fin_cases r
  exact h0

lemma isProperSubtorus_dirichletFiveSubtorus :
    IsProperSubtorus dirichletFiveSubtorus := by
  unfold dirichletFiveSubtorus
  rw [isProperSubtorus_subtorusFromGenerators_iff]
  intro i
  fin_cases i <;> exact ⟨0, by decide⟩

/-- The `1`-dimensional Dirichlet subtorus `T_{(1, 2, 3, 4, 5)} ⊆ (ℝ/ℤ)^5` has maximum loneliness
`1 / 6` and center distance `1 / 3`. -/
lemma subtorusMaxLoneliness_dirichletFiveSubtorus :
    subtorusMaxLoneliness dirichletFiveSubtorus = 1 / 6 ∧
    subtorusCenterDist dirichletFiveSubtorus = 1 / 3 := by
  have hdim := isSubtorusOfDim_dirichletFiveSubtorus
  have hge : (1 : ℝ) / 6 ≤ subtorusMaxLoneliness dirichletFiveSubtorus := by
    rw [le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 5) hdim]
    refine ⟨![1 / 6, 2 / 6, 3 / 6, 4 / 6, 5 / 6], ⟨![1 / 6], 0, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [dirichletFiveGenerators]
    · fin_cases i <;>
        (dsimp; rw [distInt_of_mem_Ico_six (by norm_num) (by norm_num)]; norm_num)
  have hle : subtorusMaxLoneliness dirichletFiveSubtorus ≤ 1 / 6 := by
    rcases exists_mem_attains_loneliness_and_centerDist dirichletFiveGenerators with
      ⟨x₀, hx₀, hml_eq, _, _, _⟩
    unfold dirichletFiveSubtorus
    rw [← hml_eq]
    by_contra hgt
    have hlt : (1 : ℝ) / 6 < pointLoneliness x₀ := lt_of_not_ge hgt
    rcases hx₀ with ⟨α, z, hxz⟩
    have hd : ∀ (j : Fin 5), 1 / 6 < distInt (α 0 * (dirichletFiveGenerators 0 j : ℝ)) := by
      intro j
      have hj := lt_of_lt_of_le hlt (pointLoneliness_le x₀ j)
      have hxj : x₀ j = α 0 * (dirichletFiveGenerators 0 j : ℝ) + (z j : ℝ) := by
        simpa using hxz j
      rwa [hxj, distInt_add_int] at hj
    have hd1 : 1 / 6 < distInt (α 0) := by
      simpa [dirichletFiveGenerators] using hd 0
    have hd2 : 1 / 6 < distInt (2 * α 0) := by
      simpa [dirichletFiveGenerators, mul_comm] using hd 1
    have hd3 : 1 / 6 < distInt (3 * α 0) := by
      simpa [dirichletFiveGenerators, mul_comm] using hd 2
    have hd4 : 1 / 6 < distInt (4 * α 0) := by
      simpa [dirichletFiveGenerators, mul_comm] using hd 3
    have hd5 : 1 / 6 < distInt (5 * α 0) := by
      simpa [dirichletFiveGenerators, mul_comm] using hd 4
    exact not_all_five_mul_gt_sixth (α 0) hd1 hd2 hd3 hd4 hd5
  have hml : subtorusMaxLoneliness dirichletFiveSubtorus = 1 / 6 := le_antisymm hle hge
  refine ⟨hml, ?_⟩
  rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim, hml]
  norm_num

/-- `(1 : ℝ) / 3` belongs to the `1`-dimensional (`5`-runner) Lonely Runner spectrum `S_1(𝕋^5)`. -/
theorem one_third_mem_lonelyRunnerSpectrum_one_five :
    (1 : ℝ) / 3 ∈ lonelyRunnerSpectrum 1 5 :=
  ⟨dirichletFiveSubtorus, isSubtorusOfDim_dirichletFiveSubtorus,
   isProperSubtorus_dirichletFiveSubtorus,
   subtorusMaxLoneliness_dirichletFiveSubtorus.2.symm⟩

/-! ### Section 2: Unconditional Classification of `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5` -/

/-- Unconditional `6 → 5 → 4 → 3 → 2` Korkine–Zolotarev ellipsoid DAG classification theorem for
right-invertible `2 × 6` integer generator matrices with pairwise non-proportional mod-`5` columns
and no `1 / 5`-lonely point. -/
theorem sixTorus_kz_dag_main
    {u : Matrix (Fin 2) (Fin 6) ℤ} {R_u : Matrix (Fin 6) (Fin 2) ℤ}
    (hR_inv : u * R_u = 1)
    (hind : ColsPairwiseIndepMod5 (intMatToZMod5 u))
    (hno_pt : ¬ ∃ x ∈ subtorusFromGenerators u, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j)) :
    IsSignedCoordPerm (subtorusFromGenerators u) g2Subtorus :=
  sixTorus_kz_dag_main_of_certs
    sixTorus_all_D1_verified sixTorus_all_D2_verified sixTorus_all_D3_verified
    hR_inv hind hno_pt

/-- **Theorem (Classification of No-Free-Coordinate `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5`,
Settling the Corrected Subtorus Formulation of V. Bonfioli's Section 8 Conjecture at `n = 6` and
Closing the `[2 / 11, 1 / 5)` Gap on `𝕋^6` of Yi, Gill, Kim & Bu)**:
every proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate satisfying
`subtorusMaxLoneliness U < 1 / 5` is a signed coordinate permutation of the `G_2` root subtorus
`g2Subtorus`, and hence satisfies `subtorusMaxLoneliness U = 1 / 6` and
`subtorusCenterDist U = 1 / 3 ∈ S_1(𝕋^5)`. (Phrased on connected subtori—i.e., up to `GL_2(ℚ)`
reparametrization, or `GL_2(ℤ)` after saturation `u · R_u = I_2`—this corrects literal unsaturated
`GL_2(ℤ)` list-equivalence in Bonfioli's `conj:gap`, Section 8 Conjecture 19, where scaled lists
such as `2 · F_{G_2}` define the same subtorus.) -/
theorem six_torus_no_free_coord_below_fifth_eq_g2
    {U : Set (Fin 6 → ℝ)}
    (hdim : IsSubtorusOfDim 2 6 U)
    (hprop : IsProperSubtorus U)
    (hnofree : ¬ HasFreeCoordinate U)
    (hlt : subtorusMaxLoneliness U < 1 / 5) :
    IsSignedCoordPerm U g2Subtorus ∧
    subtorusMaxLoneliness U = 1 / 6 ∧
    subtorusCenterDist U = 1 / 3 ∧
    subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 5 := by
  rcases six_torus_below_fifth_generator_structure hdim hprop hnofree hlt with
    ⟨u, R_u, hU_eq, hR_inv, _, hdet5⟩
  let uM : Matrix (Fin 2) (Fin 6) ℤ := Matrix.of u
  let RM : Matrix (Fin 6) (Fin 2) ℤ := Matrix.of R_u
  have hRM_inv : uM * RM = 1 := by
    ext r s
    simp [uM, RM, Matrix.mul_apply, Matrix.one_apply, hR_inv r s]
  have hind : ColsPairwiseIndepMod5 (intMatToZMod5 uM) := fun j₁ j₂ hne ↦ hdet5 j₁ j₂ hne
  have hno_pt : ¬ ∃ x ∈ subtorusFromGenerators uM, ∀ j : Fin 6, (1 : ℝ) / 5 ≤ distInt (x j) := by
    intro hex
    have hge : (1 : ℝ) / 5 ≤ subtorusMaxLoneliness U := by
      rw [hU_eq]
      exact (le_subtorusMaxLoneliness_iff_exists (by norm_num : 0 < 6) (hU_eq ▸ hdim)).mpr hex
    linarith
  have hperm : IsSignedCoordPerm U g2Subtorus := by
    rw [hU_eq]
    exact sixTorus_kz_dag_main hRM_inv hind hno_pt
  have hmlU : subtorusMaxLoneliness U = 1 / 6 :=
    (subtorusMaxLoneliness_of_isSignedCoordPerm hperm).trans subtorusMaxLoneliness_g2Subtorus.1
  have hdU : subtorusCenterDist U = 1 / 3 :=
    (subtorusCenterDist_of_isSignedCoordPerm hperm isSubtorusOfDim_g2Subtorus).trans
      subtorusMaxLoneliness_g2Subtorus.2
  exact ⟨hperm, hmlU, hdU, hdU.symm ▸ one_third_mem_lonelyRunnerSpectrum_one_five⟩

/-- **Structural Dichotomy for `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5`**:
every proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` with `subtorusMaxLoneliness U < 1 / 5`
(equivalently `3 / 10 < subtorusCenterDist U`) either splits off a free coordinate
(`HasFreeCoordinate U`) or is a signed coordinate permutation of `g2Subtorus`. -/
theorem six_torus_below_fifth_dichotomy
    {U : Set (Fin 6 → ℝ)}
    (hdim : IsSubtorusOfDim 2 6 U)
    (hprop : IsProperSubtorus U)
    (hlt : subtorusMaxLoneliness U < 1 / 5) :
    HasFreeCoordinate U ∨ IsSignedCoordPerm U g2Subtorus := by
  by_cases hfree : HasFreeCoordinate U
  · exact Or.inl hfree
  · exact Or.inr (six_torus_no_free_coord_below_fifth_eq_g2 hdim hprop hfree hlt).1

/-! ### Section 3: Full Unconditional `n ≥ 5` Codimension-Four Top-Band Stabilization -/

/-- **Theorem (`n = 6 → n = 5` Top-Band Coincidence in Codimension `4`)**:
the `2`-dimensional subtorus Lonely Runner spectrum of `𝕋^6` above `3 / 10` coincides identically
with the `1`-dimensional (`5`-runner) Lonely Runner spectrum of `𝕋^5` above `3 / 10`:
`S_2(𝕋^6) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
theorem six_torus_spectrum_stabilizes_above_three_tenths :
    lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2) := by
  apply Set.Subset.antisymm
  · rintro d ⟨⟨U, hU, hprop, rfl⟩, hd_lo, hd_hi⟩
    have hlt : subtorusMaxLoneliness U < 1 / 5 := by
      have hrel := subtorusCenterDist_eq_half_sub_maxLoneliness hU
      linarith
    rcases six_torus_below_fifth_dichotomy hU hprop hlt with hfree | hperm
    · rcases drop_free_coordinate_of_hasFreeCoordinate (by norm_num : 0 < 5) hU hprop hfree with
        ⟨W, hW_dim, hW_prop, _, hW_d⟩
      exact ⟨⟨W, hW_dim, hW_prop, hW_d.symm⟩, ⟨hd_lo, hd_hi⟩⟩
    · have hdU : subtorusCenterDist U = 1 / 3 :=
        (subtorusCenterDist_of_isSignedCoordPerm hperm isSubtorusOfDim_g2Subtorus).trans
          subtorusMaxLoneliness_g2Subtorus.2
      exact ⟨hdU.symm ▸ one_third_mem_lonelyRunnerSpectrum_one_five, ⟨hd_lo, hd_hi⟩⟩
  · rintro d ⟨hd5, hd_Ioc⟩
    exact ⟨lonelyRunnerSpectrum_mono_succ 1 (by norm_num : 0 < 5) hd5, hd_Ioc⟩

/-- **Theorem (Full Unconditional `n ≥ 5` Top-Band Dimension-Stabilization in Codimension `4`,
Settling Giri & Kravitz Problem 1.6 and Trakulthongchai Conjecture 1.1 in Codimension `4` on
`(3 / 10, 1 / 2]`)**:
combining the `n = 6` theorem `six_torus_spectrum_stabilizes_above_three_tenths` with the `n ≥ 6`
reduction `codim_four_spectrum_stabilizes_above_three_tenths` (together with the tautological
`n = 5` base identity), for every `n ≥ 5` the codimension-`4` Lonely Runner spectrum
`S_{n - 4}(𝕋^n)` on `(3 / 10, 1 / 2]` coincides identically with `S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`:
`S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
theorem codim_four_spectrum_stabilizes_above_three_tenths_from_five (n : ℕ) (hn5 : 5 ≤ n) :
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2) := by
  by_cases hn6 : 6 ≤ n
  · exact (codim_four_spectrum_stabilizes_above_three_tenths n hn6).trans
      six_torus_spectrum_stabilizes_above_three_tenths
  · have hn_eq : n = 5 := by omega
    subst hn_eq
    rfl

end TruthMines.LonelyRunnerCodimensionFour
