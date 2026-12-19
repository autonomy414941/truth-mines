import TruthMines.LonelyRunnerCodimensionThree.FourRunnerRealization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pigeonhole

set_option autoImplicit false

/-!
# One-Dimensional Lonely Runner Spectrum Accumulation Inclusions (`S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)`)

Pure Lean 4 formalization of the two one-dimensional spectrum set inclusions from Giri & Kravitz
(*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3 & 1.4) needed to reduce
`acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})` to `S_2(𝕋^n) = S_1(𝕋^{n - 1})` (without formalizing the
one-sided direction of accumulation or the general `S_k` / multiset parts of Theorem 1.4):

1. **Lower accumulation inclusion (`lonelyRunnerSpectrum_one_pred_subset_accPt`)**:
   For every `n ≥ 2`, `S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n))` (constructed directly via universal
   maximizer-denominator avoidance `u_k = (v_0, …, v_{n - 2}, 2 k B)`).
2. **Upper accumulation inclusion (`accPt_lonelyRunnerSpectrum_one_subset_two`,
   `accPt_lonelyRunnerSpectrum_one_five_subset_two`)**:
   For every `n ≥ 2`, `acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)` via Cramer-pivot `L^∞` quantitative Kronecker
   reduction (and in particular `acc(S_1(𝕋^5)) ⊆ S_2(𝕋^5)` at `n = 5`).
-/

namespace TruthMines.LonelyRunnerCodimensionThree

open TruthMines.LonelyRunnerSpectralGap

/-! ### Section 1: `1`-Lipschitz Continuity of `distInt` and `S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n))` -/

lemma abs_distInt_sub_distInt_le (a b : ℝ) : |distInt a - distInt b| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · have h : distInt b ≤ distInt a + |a - b| := by
      let n_a : ℤ := ⌊a + 1 / 2⌋
      have ha_eq : distInt a = |a - (n_a : ℝ)| := by
        have hfl : (n_a : ℝ) ≤ a + 1 / 2 := Int.floor_le (a + 1 / 2)
        have hlt : a + 1 / 2 < (n_a : ℝ) + 1 := Int.lt_floor_add_one (a + 1 / 2)
        have hsh : distInt a = distInt (a - (n_a : ℝ)) := by
          rw [distInt_sub_int]
        rw [hsh]
        by_cases h0 : 0 ≤ a - (n_a : ℝ)
        · have hfr : Int.fract (a - (n_a : ℝ)) = a - (n_a : ℝ) :=
            Int.fract_eq_iff.mpr ⟨h0, by linarith, ⟨0, by push_cast; ring⟩⟩
          unfold distInt
          rw [hfr, abs_of_nonneg h0, min_eq_left (by linarith)]
        · push Not at h0
          rw [← distInt_neg]
          have hfr : Int.fract (-(a - (n_a : ℝ))) = -(a - (n_a : ℝ)) :=
            Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
          unfold distInt
          rw [hfr, abs_of_neg h0, min_eq_left (by linarith)]
      calc
        distInt b ≤ |b - (n_a : ℝ)| := distInt_le_abs_sub_int b n_a
        _ = |(a - (n_a : ℝ)) - (a - b)| := by ring_nf
        _ ≤ |a - (n_a : ℝ)| + |a - b| := abs_sub _ _
        _ = distInt a + |a - b| := by rw [ha_eq]
    linarith
  · have h : distInt a ≤ distInt b + |a - b| := by
      let n_b : ℤ := ⌊b + 1 / 2⌋
      have hb_eq : distInt b = |b - (n_b : ℝ)| := by
        have hfl : (n_b : ℝ) ≤ b + 1 / 2 := Int.floor_le (b + 1 / 2)
        have hlt : b + 1 / 2 < (n_b : ℝ) + 1 := Int.lt_floor_add_one (b + 1 / 2)
        rw [← distInt_sub_int b n_b]
        by_cases h0 : 0 ≤ b - (n_b : ℝ)
        · have hfr : Int.fract (b - (n_b : ℝ)) = b - (n_b : ℝ) :=
            Int.fract_eq_iff.mpr ⟨h0, by linarith, ⟨0, by push_cast; ring⟩⟩
          unfold distInt
          rw [hfr, abs_of_nonneg h0, min_eq_left (by linarith)]
        · push Not at h0
          rw [← distInt_neg]
          have hfr : Int.fract (-(b - (n_b : ℝ))) = -(b - (n_b : ℝ)) :=
            Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
          unfold distInt
          rw [hfr, abs_of_neg h0, min_eq_left (by linarith)]
      calc
        distInt a ≤ |a - (n_b : ℝ)| := distInt_le_abs_sub_int a n_b
        _ = |(b - (n_b : ℝ)) + (a - b)| := by ring_nf
        _ ≤ |b - (n_b : ℝ)| + |a - b| := abs_add_le _ _
        _ = distInt b + |a - b| := by rw [hb_eq]
    linarith

lemma accPt_principal_real_iff {S : Set ℝ} {d : ℝ} :
    AccPt d (Filter.principal S) ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ d ∧ |y - d| < ε := by
  rw [accPt_iff_nhds]
  constructor
  · intro h ε hε
    obtain ⟨y, ⟨hyB, hyS⟩, hne⟩ := h (Metric.ball d ε) (Metric.ball_mem_nhds d hε)
    rw [Metric.mem_ball, Real.dist_eq] at hyB
    exact ⟨y, hyS, hne, hyB⟩
  · intro h U hU
    rw [Metric.mem_nhds_iff] at hU
    rcases hU with ⟨ε, hε, hball⟩
    obtain ⟨y, hyS, hne, hyd⟩ := h ε hε
    refine ⟨y, ⟨hball ?_, hyS⟩, hne⟩
    rwa [Metric.mem_ball, Real.dist_eq]

/-- Universal positive denominator `B(v) = 2 |v_0| ∏_{i, j} (|v_i| + |v_j|)` clearing every
loneliness maximizer `τ` of a proper `1`-dimensional speed vector `v : Fin m → ℤ`. -/
def maximizerDenom {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) : ℤ :=
  (2 * |v ⟨0, hm⟩|) * ∏ i : Fin m, ∏ j : Fin m, (|v i| + |v j|)

lemma maximizerDenom_pos {m : ℕ} (hm : 0 < m) {v : Fin m → ℤ} (hv : ∀ i : Fin m, v i ≠ 0) :
    0 < maximizerDenom hm v := by
  unfold maximizerDenom
  apply mul_pos
  · have h0 : 0 < |v ⟨0, hm⟩| := abs_pos.mpr (hv ⟨0, hm⟩)
    omega
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    have hi : 0 < |v i| := abs_pos.mpr (hv i)
    have hj : 0 < |v j| := abs_pos.mpr (hv j)
    omega

/-- Every proper `1`-dimensional subtorus `T_v ⊆ 𝕋^m` (`0 < m`) has strictly positive maximum
loneliness (`subtorusMaxLoneliness T_v > 0`, equivalently `subtorusCenterDist T_v < 1 / 2`). -/
lemma subtorusMaxLoneliness_pos_of_one_dim_proper {m : ℕ} (hm : 0 < m)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, v i ≠ 0) :
    0 < subtorusMaxLoneliness (subtorusFromGenerators (fun _ : Fin 1 ↦ v)) := by
  let u : Fin 1 → Fin m → ℤ := fun _ ↦ v
  have hlin : LinearIndependent ℝ (fun r : Fin 1 ↦ fun i : Fin m ↦ (u r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    fin_cases r
    have h0 := congrArg (fun f : Fin m → ℝ ↦ f ⟨0, hm⟩) hg
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Int.cast_ne_zero.mpr (hv ⟨0, hm⟩))
  have hdim : IsSubtorusOfDim 1 m (subtorusFromGenerators u) := ⟨u, hlin, rfl⟩
  let M : ℝ := 1 + ∑ i : Fin m, |(v i : ℝ)|
  have hM_pos : 0 < M := by
    have hnonneg : 0 ≤ ∑ i : Fin m, |(v i : ℝ)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    dsimp [M]; linarith
  have hδ_pos : 0 < 1 / (4 * M) := by positivity
  refine lt_of_lt_of_le hδ_pos ?_
  rw [le_subtorusMaxLoneliness_iff_exists hm hdim]
  refine ⟨fun i ↦ (1 / (4 * M)) * (v i : ℝ), ⟨fun _ ↦ 1 / (4 * M), 0, fun i ↦ by simp [u]⟩, ?_⟩
  intro i
  have hvi_ge : (1 : ℝ) ≤ |(v i : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |v i| := Int.one_le_abs (hv i)
    exact_mod_cast h1
  have hvi_le : |(v i : ℝ)| < M := by
    have hle : |(v i : ℝ)| ≤ ∑ j : Fin m, |(v j : ℝ)| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j : ℝ)) (Finset.mem_univ i)
    dsimp [M]; linarith
  have habs_lt : |(1 / (4 * M)) * (v i : ℝ)| < 1 / 4 := by
    rw [abs_mul, abs_of_pos hδ_pos]
    calc
      1 / (4 * M) * |(v i : ℝ)| < 1 / (4 * M) * M :=
        mul_lt_mul_of_pos_left hvi_le hδ_pos
      _ = 1 / 4 := by field_simp [ne_of_gt hM_pos]
  have hd_eq : distInt ((1 / (4 * M)) * (v i : ℝ)) = |(1 / (4 * M)) * (v i : ℝ)| := by
    set w : ℝ := (1 / (4 * M)) * (v i : ℝ)
    by_cases hw0 : 0 ≤ w
    · have hw_lt : w < 1 / 4 := lt_of_le_of_lt (le_abs_self w) habs_lt
      have hfr : Int.fract w = w :=
        Int.fract_eq_iff.mpr ⟨hw0, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_nonneg hw0, min_eq_left (by linarith)]
    · push Not at hw0
      have hnw_lt : -w < 1 / 4 := by
        have : -w ≤ |w| := neg_le_abs w
        linarith
      rw [← distInt_neg]
      have hfr : Int.fract (-w) = -w :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_neg hw0, min_eq_left (by linarith)]
  rw [hd_eq, abs_mul, abs_of_pos hδ_pos]
  nlinarith

/-- If `0 < distInt y < 1 / 2`, then there exist `n_y : ℤ` and `σ ∈ {1, -1}` such that
`σ * (y - n_y) = distInt y`, and locally `distInt (y + η) = distInt y + σ * η`. -/
lemma distInt_local_linear {y μ : ℝ} (hμ0 : 0 < μ) (hμ_half : μ < 1 / 2)
    (hy : distInt y = μ) :
    ∃ (n_y σ : ℤ), (σ = 1 ∨ σ = -1) ∧
      (σ : ℝ) * (y - (n_y : ℝ)) = μ ∧
      ∀ η : ℝ, |η| < min μ (1 / 2 - μ) → distInt (y + η) = μ + (σ : ℝ) * η := by
  have hf_eq : (⌊y⌋ : ℝ) + Int.fract y = y := Int.floor_add_fract y
  have hf0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hf1 : Int.fract y < 1 := Int.fract_lt_one y
  have hmin : min (Int.fract y) (1 - Int.fract y) = μ := hy
  by_cases hle : Int.fract y ≤ 1 / 2
  · have hfy : Int.fract y = μ := by
      rw [min_eq_left (by linarith)] at hmin
      exact hmin
    refine ⟨⌊y⌋, 1, Or.inl rfl, by push_cast; linarith, fun η hη ↦ ?_⟩
    push_cast
    have hη1 : |η| < μ := lt_of_lt_of_le hη (min_le_left _ _)
    have hη2 : |η| < 1 / 2 - μ := lt_of_lt_of_le hη (min_le_right _ _)
    have hη_lo : -μ < η := (abs_lt.mp hη1).1
    have hη_hi : η < 1 / 2 - μ := (abs_lt.mp hη2).2
    have hsh : distInt (y + η) = distInt ((μ + η) + (⌊y⌋ : ℝ)) := by
      congr 1; linarith
    rw [hsh, distInt_add_int]
    have hfr : Int.fract (μ + η) = μ + η :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    unfold distInt
    rw [hfr, min_eq_left (by linarith)]
    ring
  · push Not at hle
    have hfy : 1 - Int.fract y = μ := by
      rw [min_eq_right (by linarith)] at hmin
      exact hmin
    refine ⟨⌊y⌋ + 1, -1, Or.inr rfl, by push_cast; linarith, fun η hη ↦ ?_⟩
    push_cast
    have hη1 : |η| < μ := lt_of_lt_of_le hη (min_le_left _ _)
    have hη2 : |η| < 1 / 2 - μ := lt_of_lt_of_le hη (min_le_right _ _)
    have hη_lo : -(1 / 2 - μ) < η := (abs_lt.mp hη2).1
    have hη_hi : η < μ := (abs_lt.mp hη1).2
    have hsh : distInt (y + η) = distInt (-(μ - η) + ((⌊y⌋ + 1 : ℤ) : ℝ)) := by
      congr 1; push_cast; linarith
    rw [hsh, distInt_add_int, distInt_neg]
    have hfr : Int.fract (μ - η) = μ - η :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    unfold distInt
    rw [hfr, min_eq_left (by linarith)]
    ring

/-- **Key Maximizer-Denominator Lemma**: for any proper `1`-dimensional speed vector
`v : Fin m → ℤ` (`0 < m`) and any `τ : ℝ` attaining `subtorusMaxLoneliness` on `T_v`,
`(maximizerDenom hm v : ℝ) * τ` is an integer. -/
lemma denom_mul_int_of_attains_maxLoneliness {m : ℕ} (hm : 0 < m)
    {v : Fin m → ℤ} (hv : ∀ i : Fin m, v i ≠ 0) {τ : ℝ}
    (hatt : pointLoneliness (fun i ↦ τ * (v i : ℝ)) =
      subtorusMaxLoneliness (subtorusFromGenerators (fun _ : Fin 1 ↦ v))) :
    ∃ N_int : ℤ, (maximizerDenom hm v : ℝ) * τ = (N_int : ℝ) := by
  let u : Fin 1 → Fin m → ℤ := fun _ ↦ v
  let μ : ℝ := subtorusMaxLoneliness (subtorusFromGenerators u)
  have hμ_pos : 0 < μ := subtorusMaxLoneliness_pos_of_one_dim_proper hm hv
  have hμ_le_half : μ ≤ 1 / 2 := by
    dsimp [μ]; rw [← hatt]
    exact (pointLoneliness_le _ ⟨0, hm⟩).trans (distInt_le_half _)
  have hupper : ∀ s : ℝ, pointLoneliness (fun i ↦ s * (v i : ℝ)) ≤ μ := by
    intro s
    have hmem : (fun i ↦ s * (v i : ℝ)) ∈ subtorusFromGenerators u :=
      ⟨fun _ ↦ s, 0, fun i ↦ by simp [u]⟩
    refine le_csSup ⟨1 / 2, ?_⟩ ⟨_, hmem, rfl⟩
    rintro _ ⟨z, _, rfl⟩
    exact (pointLoneliness_le z ⟨0, hm⟩).trans (distInt_le_half _)
  by_cases hhalf : μ = 1 / 2
  · have hd0 : distInt (τ * (v ⟨0, hm⟩ : ℝ)) = 1 / 2 := by
      apply le_antisymm (distInt_le_half _)
      have h1 := pointLoneliness_le (fun i ↦ τ * (v i : ℝ)) ⟨0, hm⟩
      linarith [hatt]
    have hfr0 : Int.fract (τ * (v ⟨0, hm⟩ : ℝ)) = 1 / 2 := by
      unfold distInt at hd0
      have hf0 := Int.fract_nonneg (τ * (v ⟨0, hm⟩ : ℝ))
      have hf1 := Int.fract_lt_one (τ * (v ⟨0, hm⟩ : ℝ))
      by_cases hle : Int.fract (τ * (v ⟨0, hm⟩ : ℝ)) ≤ 1 / 2
      · rw [min_eq_left (by linarith)] at hd0; exact hd0
      · push Not at hle
        rw [min_eq_right (by linarith)] at hd0; linarith
    have h2v : 2 * (v ⟨0, hm⟩ : ℝ) * τ = ((2 * ⌊τ * (v ⟨0, hm⟩ : ℝ)⌋ + 1 : ℤ) : ℝ) := by
      have hfl := Int.floor_add_fract (τ * (v ⟨0, hm⟩ : ℝ))
      push_cast; linarith
    let P_rest : ℤ := ∏ i : Fin m, ∏ j : Fin m, (|v i| + |v j|)
    have hdef_B : maximizerDenom hm v = (2 * |v ⟨0, hm⟩|) * P_rest := rfl
    rcases abs_choice (v ⟨0, hm⟩) with hpos | hneg
    · refine ⟨(2 * ⌊τ * (v ⟨0, hm⟩ : ℝ)⌋ + 1) * P_rest, ?_⟩
      rw [hdef_B, hpos]
      push_cast
      have h1 : 2 * (v ⟨0, hm⟩ : ℝ) * (P_rest : ℝ) * τ =
          (2 * (v ⟨0, hm⟩ : ℝ) * τ) * (P_rest : ℝ) := by ring
      rw [h1, h2v]
      push_cast; ring
    · refine ⟨-(2 * ⌊τ * (v ⟨0, hm⟩ : ℝ)⌋ + 1) * P_rest, ?_⟩
      rw [hdef_B, hneg]
      push_cast
      have h1 : 2 * -(v ⟨0, hm⟩ : ℝ) * (P_rest : ℝ) * τ =
          -(2 * (v ⟨0, hm⟩ : ℝ) * τ) * (P_rest : ℝ) := by ring
      rw [h1, h2v]
      push_cast; ring
  · have hμ_lt : μ < 1 / 2 := lt_of_le_of_ne hμ_le_half hhalf
    let A : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m ↦ distInt (τ * (v i : ℝ)) = μ)
    have hge_all : ∀ i : Fin m, μ ≤ distInt (τ * (v i : ℝ)) := by
      intro i
      have h := pointLoneliness_le (fun j ↦ τ * (v j : ℝ)) i
      linarith [hatt]
    have hgt_not_A : ∀ i : Fin m, i ∉ A → μ < distInt (τ * (v i : ℝ)) := by
      intro i hi
      have hne : distInt (τ * (v i : ℝ)) ≠ μ := by
        intro heq; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      exact lt_of_le_of_ne (hge_all i) (Ne.symm hne)
    -- Obtain local linear data for every `i : Fin m` (meaningful when `i ∈ A`).
    have hex_lin : ∀ i : Fin m, ∃ (n_i σ_i : ℤ),
        (i ∈ A → (σ_i = 1 ∨ σ_i = -1) ∧
          (σ_i : ℝ) * (τ * (v i : ℝ) - (n_i : ℝ)) = μ ∧
          ∀ η : ℝ, |η| < min μ (1 / 2 - μ) →
            distInt (τ * (v i : ℝ) + η) = μ + (σ_i : ℝ) * η) := by
      intro i
      by_cases hi : i ∈ A
      · have hdi : distInt (τ * (v i : ℝ)) = μ := (Finset.mem_filter.mp hi).2
        obtain ⟨n_i, σ_i, hσ, heq, hloc⟩ := distInt_local_linear hμ_pos hμ_lt hdi
        exact ⟨n_i, σ_i, fun _ ↦ ⟨hσ, heq, hloc⟩⟩
      · exact ⟨0, 1, fun h ↦ False.elim (hi h)⟩
    choose n_vec σ_vec hlin_A using hex_lin
    -- Show `A` contains both a positive-slope index and a negative-slope index.
    have hex_pos : ∃ i₁ ∈ A, 0 < σ_vec i₁ * v i₁ := by
      by_contra hno
      push Not at hno
      -- All `i ∈ A` have `σ_vec i * v i < 0`, so perturbing by `δ = -δ₀ < 0` strictly improves `μ`!
      let V : ℝ := 1 + ∑ i : Fin m, |(v i : ℝ)|
      have hV_pos : 0 < V := by
        have h0 : 0 ≤ ∑ i : Fin m, |(v i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [V]; linarith
      let gap : Fin m → ℝ := fun i ↦
        if i ∈ A then min μ (1 / 2 - μ) else distInt (τ * (v i : ℝ)) - μ
      have hgap_pos : ∀ i : Fin m, 0 < gap i := by
        intro i; dsimp [gap]
        split_ifs with hi
        · exact lt_min hμ_pos (by linarith)
        · linarith [hgt_not_A i hi]
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let g_min : ℝ := Finset.univ.inf' hne gap
      have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hgap_pos i
      let δ₀ : ℝ := g_min / (2 * V)
      have hδ₀_pos : 0 < δ₀ := by positivity
      have hstrict : ∀ i : Fin m, μ < distInt ((τ - δ₀) * (v i : ℝ)) := by
        intro i
        have hvi_lt : |(v i : ℝ)| < V := by
          have h1 : |(v i : ℝ)| ≤ ∑ j : Fin m, |(v j : ℝ)| :=
            Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j : ℝ)) (Finset.mem_univ i)
          dsimp [V]; linarith
        have hstep : |-(δ₀ * (v i : ℝ))| < gap i := by
          rw [abs_neg, abs_mul, abs_of_pos hδ₀_pos]
          have hg_le : g_min ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
          calc
            δ₀ * |(v i : ℝ)| < (g_min / (2 * V)) * V :=
              mul_lt_mul_of_pos_left hvi_lt hδ₀_pos
            _ = g_min / 2 := by field_simp [ne_of_gt hV_pos]
            _ < gap i := by linarith
        by_cases hiA : i ∈ A
        · obtain ⟨hσ, _, hloc⟩ := hlin_A i hiA
          have hη : |-(δ₀ * (v i : ℝ))| < min μ (1 / 2 - μ) := by
            simpa [gap, hiA] using hstep
          have hrw : (τ - δ₀) * (v i : ℝ) = τ * (v i : ℝ) + (-(δ₀ * (v i : ℝ))) := by ring
          rw [hrw, hloc _ hη]
          have hle0 : σ_vec i * v i ≤ 0 := hno i hiA
          have hnz : σ_vec i * v i ≠ 0 := by
            rcases hσ with h1 | hm1
            · simp [h1, hv i]
            · simp [hm1, hv i]
          have hneg_sv : ((σ_vec i * v i : ℤ) : ℝ) < 0 := by
            exact_mod_cast lt_of_le_of_ne hle0 hnz
          push_cast at hneg_sv
          nlinarith
        · have hgap_i : |-(δ₀ * (v i : ℝ))| < distInt (τ * (v i : ℝ)) - μ := by
            simpa [gap, hiA] using hstep
          have hlip := abs_distInt_sub_distInt_le ((τ - δ₀) * (v i : ℝ)) (τ * (v i : ℝ))
          have hdiff : |(τ - δ₀) * (v i : ℝ) - τ * (v i : ℝ)| = |-(δ₀ * (v i : ℝ))| := by
            ring_nf
          rw [hdiff] at hlip
          have hlo := (abs_le.mp hlip).1
          linarith
      have hpl_gt : μ < pointLoneliness (fun i ↦ (τ - δ₀) * (v i : ℝ)) := by
        have hlt_iff : μ < pointLoneliness (fun i ↦ (τ - δ₀) * (v i : ℝ)) := by
          obtain ⟨j, _, hj_eq⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)),
              Finset.univ.inf' hne (fun i ↦ distInt ((τ - δ₀) * (v i : ℝ))) =
                distInt ((τ - δ₀) * (v j : ℝ)) :=
            Finset.exists_mem_eq_inf' hne _
          unfold pointLoneliness
          simp only [hne, ↓reduceDIte, hj_eq]
          exact hstrict j
        exact hlt_iff
      linarith [hupper (τ - δ₀)]
    have hex_neg : ∃ i₂ ∈ A, σ_vec i₂ * v i₂ < 0 := by
      by_contra hno
      push Not at hno
      let V : ℝ := 1 + ∑ i : Fin m, |(v i : ℝ)|
      have hV_pos : 0 < V := by
        have h0 : 0 ≤ ∑ i : Fin m, |(v i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [V]; linarith
      let gap : Fin m → ℝ := fun i ↦
        if i ∈ A then min μ (1 / 2 - μ) else distInt (τ * (v i : ℝ)) - μ
      have hgap_pos : ∀ i : Fin m, 0 < gap i := by
        intro i; dsimp [gap]
        split_ifs with hi
        · exact lt_min hμ_pos (by linarith)
        · linarith [hgt_not_A i hi]
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let g_min : ℝ := Finset.univ.inf' hne gap
      have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hgap_pos i
      let δ₀ : ℝ := g_min / (2 * V)
      have hδ₀_pos : 0 < δ₀ := by positivity
      have hstrict : ∀ i : Fin m, μ < distInt ((τ + δ₀) * (v i : ℝ)) := by
        intro i
        have hvi_lt : |(v i : ℝ)| < V := by
          have h1 : |(v i : ℝ)| ≤ ∑ j : Fin m, |(v j : ℝ)| :=
            Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j : ℝ)) (Finset.mem_univ i)
          dsimp [V]; linarith
        have hstep : |δ₀ * (v i : ℝ)| < gap i := by
          rw [abs_mul, abs_of_pos hδ₀_pos]
          have hg_le : g_min ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
          calc
            δ₀ * |(v i : ℝ)| < (g_min / (2 * V)) * V :=
              mul_lt_mul_of_pos_left hvi_lt hδ₀_pos
            _ = g_min / 2 := by field_simp [ne_of_gt hV_pos]
            _ < gap i := by linarith
        by_cases hiA : i ∈ A
        · obtain ⟨hσ, _, hloc⟩ := hlin_A i hiA
          have hη : |δ₀ * (v i : ℝ)| < min μ (1 / 2 - μ) := by
            simpa [gap, hiA] using hstep
          have hrw : (τ + δ₀) * (v i : ℝ) = τ * (v i : ℝ) + (δ₀ * (v i : ℝ)) := by ring
          rw [hrw, hloc _ hη]
          have hge0 : 0 ≤ σ_vec i * v i := hno i hiA
          have hnz : σ_vec i * v i ≠ 0 := by
            rcases hσ with h1 | hm1
            · simp [h1, hv i]
            · simp [hm1, hv i]
          have hpos_sv : 0 < ((σ_vec i * v i : ℤ) : ℝ) := by
            exact_mod_cast lt_of_le_of_ne hge0 (Ne.symm hnz)
          push_cast at hpos_sv
          nlinarith
        · have hgap_i : |δ₀ * (v i : ℝ)| < distInt (τ * (v i : ℝ)) - μ := by
            simpa [gap, hiA] using hstep
          have hlip := abs_distInt_sub_distInt_le ((τ + δ₀) * (v i : ℝ)) (τ * (v i : ℝ))
          have hdiff : |(τ + δ₀) * (v i : ℝ) - τ * (v i : ℝ)| = |δ₀ * (v i : ℝ)| := by
            ring_nf
          rw [hdiff] at hlip
          have hlo := (abs_le.mp hlip).1
          linarith
      have hpl_gt : μ < pointLoneliness (fun i ↦ (τ + δ₀) * (v i : ℝ)) := by
        obtain ⟨j, _, hj_eq⟩ :=
          Finset.exists_mem_eq_inf' hne (fun i ↦ distInt ((τ + δ₀) * (v i : ℝ)))
        unfold pointLoneliness
        simp only [hne, ↓reduceDIte, hj_eq]
        exact hstrict j
      linarith [hupper (τ + δ₀)]
    rcases hex_pos with ⟨i₁, hi₁A, hpos₁⟩
    rcases hex_neg with ⟨i₂, hi₂A, hneg₂⟩
    obtain ⟨hσ₁, heq₁, _⟩ := hlin_A i₁ hi₁A
    obtain ⟨hσ₂, heq₂, _⟩ := hlin_A i₂ hi₂A
    have habs₁ : σ_vec i₁ * v i₁ = |v i₁| := by
      have h1 : |σ_vec i₁ * v i₁| = |v i₁| := by
        rcases hσ₁ with h | h <;> simp [h]
      rw [← h1, abs_of_pos hpos₁]
    have habs₂ : -(σ_vec i₂ * v i₂) = |v i₂| := by
      have h1 : |σ_vec i₂ * v i₂| = |v i₂| := by
        rcases hσ₂ with h | h <;> simp [h]
      rw [← h1, abs_of_neg hneg₂]
    have hsum_int : ((|v i₁| + |v i₂| : ℤ) : ℝ) * τ =
        ((σ_vec i₁ * n_vec i₁ - σ_vec i₂ * n_vec i₂ : ℤ) : ℝ) := by
      rw [← habs₁, ← habs₂]
      push_cast
      linarith
    have hdiv_B : (|v i₁| + |v i₂|) ∣ maximizerDenom hm v := by
      unfold maximizerDenom
      refine dvd_mul_of_dvd_right ?_ _
      have hd₁ : (|v i₁| + |v i₂|) ∣ ∏ j : Fin m, (|v i₁| + |v j|) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i₂)
      exact dvd_trans hd₁ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₁))
    rcases hdiv_B with ⟨Q_rem, hBQ⟩
    refine ⟨Q_rem * (σ_vec i₁ * n_vec i₁ - σ_vec i₂ * n_vec i₂), ?_⟩
    rw [hBQ]
    have h1 : (((|v i₁| + |v i₂|) * Q_rem : ℤ) : ℝ) * τ =
        (Q_rem : ℝ) * (((|v i₁| + |v i₂| : ℤ) : ℝ) * τ) := by
      push_cast; ring
    rw [h1, hsum_int]
    push_cast; ring


/-- **Producing accumulation points (`S_1(𝕋^m) ⊆ acc(S_1(𝕋^{m + 1}))`)**: every `d ∈ S_1(𝕋^m)`
(`0 < m`) is an upper accumulation point of `S_1(𝕋^{m + 1})`, witnessed explicitly by the
`1`-dimensional subtori `u_k = Fin.snoc v (2 k B)`. -/
theorem lonelyRunnerSpectrum_one_subset_accPt_succ {m : ℕ} (hm : 0 < m) :
    lonelyRunnerSpectrum 1 m ⊆
      {d : ℝ | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 (m + 1)))} := by
  intro d hd
  rcases hd with ⟨U, ⟨u, hli_u, rfl⟩, hprop, rfl⟩
  let v : Fin m → ℤ := u 0
  have hu_eq : u = (fun _ : Fin 1 ↦ v) := by
    ext r i; fin_cases r; rfl
  rw [hu_eq] at hprop ⊢
  have hv_nz : ∀ i : Fin m, v i ≠ 0 := by
    intro i
    rcases (isProperSubtorus_subtorusFromGenerators_iff (fun _ : Fin 1 ↦ v)).mp hprop i with
      ⟨r, hr⟩
    fin_cases r; exact hr
  have hdim_v : IsSubtorusOfDim 1 m (subtorusFromGenerators (fun _ : Fin 1 ↦ v)) :=
    ⟨fun _ ↦ v, by simpa [hu_eq] using hli_u, rfl⟩
  let μ : ℝ := subtorusMaxLoneliness (subtorusFromGenerators (fun _ : Fin 1 ↦ v))
  have hμ_pos : 0 < μ := subtorusMaxLoneliness_pos_of_one_dim_proper hm hv_nz
  have hd_eq : subtorusCenterDist (subtorusFromGenerators (fun _ : Fin 1 ↦ v)) = 1 / 2 - μ :=
    subtorusCenterDist_eq_half_sub_maxLoneliness hdim_v
  let B : ℤ := maximizerDenom hm v
  have hB_pos : 0 < B := maximizerDenom_pos hm hv_nz
  have hBR_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  -- Obtain a real maximizer `τ₀` of `T_v` and clear its denominator via `B`.
  obtain ⟨x₀, ⟨α₀, z₀, hx₀⟩, hml₀, _, _, _⟩ :=
    exists_mem_attains_loneliness_and_centerDist (fun _ : Fin 1 ↦ v)
  let τ₀ : ℝ := α₀ 0
  have hpl_τ₀ : pointLoneliness (fun i ↦ τ₀ * (v i : ℝ)) = μ := by
    have hpt_eq : pointLoneliness x₀ = pointLoneliness (fun i ↦ τ₀ * (v i : ℝ)) := by
      have hdist : ∀ i : Fin m, distInt (x₀ i) = distInt (τ₀ * (v i : ℝ)) := by
        intro i
        have hi := hx₀ i
        simp only [Fin.sum_univ_one] at hi
        rw [hi, distInt_add_int]
      apply le_antisymm
      · rw [le_pointLoneliness_iff hm]
        intro i; rw [← hdist i]; exact pointLoneliness_le x₀ i
      · rw [le_pointLoneliness_iff hm]
        intro i; rw [hdist i]; exact pointLoneliness_le _ i
    dsimp [μ]; rw [← hml₀, hpt_eq]
  obtain ⟨N₀, hBN₀⟩ := denom_mul_int_of_attains_maxLoneliness hm hv_nz hpl_τ₀
  rw [Set.mem_ofPred_eq, accPt_principal_real_iff]
  intro ε hε
  let V : ℝ := 1 + ∑ i : Fin m, |(v i : ℝ)|
  have hV_pos : 0 < V := by
    have h0 : 0 ≤ ∑ i : Fin m, |(v i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [V]; linarith
  -- Pick `k : ℕ` (`k ≥ 1`) with `V / (4 * k * B) < ε`.
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (V / (4 * (B : ℝ) * ε))
  let k : ℕ := k₀ + 1
  have hk_pos : 0 < k := Nat.succ_pos k₀
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_gt : V / (4 * (B : ℝ) * ε) < (k : ℝ) := by
    have hle : (k₀ : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
    exact lt_trans hk₀ hle
  have hstep_lt_ε : V / (4 * (k : ℝ) * (B : ℝ)) < ε := by
    have h4kB_pos : 0 < 4 * (k : ℝ) * (B : ℝ) := by positivity
    have h4Bε_pos : 0 < 4 * (B : ℝ) * ε := by positivity
    rw [div_lt_iff₀ h4kB_pos]
    have h1 := (div_lt_iff₀ h4Bε_pos).mp hk_gt
    linarith
  let w_k : Fin (m + 1) → ℤ := Fin.snoc v (2 * (k : ℤ) * B)
  let u_k : Fin 1 → Fin (m + 1) → ℤ := fun _ ↦ w_k
  have hw_nz : ∀ j : Fin (m + 1), w_k j ≠ 0 := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · dsimp [w_k]; rw [Fin.snoc_last]
      have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk_pos
      nlinarith
    · dsimp [w_k]; rw [Fin.snoc_castSucc]; exact hv_nz i
  have hli_k : LinearIndependent ℝ (fun r : Fin 1 ↦ fun j : Fin (m + 1) ↦ (u_k r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    fin_cases r
    have hlast := congrArg (fun f : Fin (m + 1) → ℝ ↦ f (Fin.last m)) hg
    simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hlast
    exact (mul_eq_zero.mp hlast).resolve_right (Int.cast_ne_zero.mpr (hw_nz (Fin.last m)))
  have hdim_k : IsSubtorusOfDim 1 (m + 1) (subtorusFromGenerators u_k) := ⟨u_k, hli_k, rfl⟩
  have hprop_k : IsProperSubtorus (subtorusFromGenerators u_k) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j; exact ⟨0, hw_nz j⟩
  let d_k : ℝ := subtorusCenterDist (subtorusFromGenerators u_k)
  let μ_k : ℝ := subtorusMaxLoneliness (subtorusFromGenerators u_k)
  have hd_k_mem : d_k ∈ lonelyRunnerSpectrum 1 (m + 1) := ⟨_, hdim_k, hprop_k, rfl⟩
  have hd_k_eq : d_k = 1 / 2 - μ_k := subtorusCenterDist_eq_half_sub_maxLoneliness hdim_k
  -- 1. Strict inequality `μ_k < μ` (so `d < d_k`, in particular `d_k ≠ d`).
  have hμ_k_lt : μ_k < μ := by
    obtain ⟨x_k, ⟨α_k, z_k, hx_k⟩, hml_k, _, _, _⟩ :=
      exists_mem_attains_loneliness_and_centerDist u_k
    let τ_k : ℝ := α_k 0
    have hdist_k : ∀ j : Fin (m + 1), distInt (x_k j) = distInt (τ_k * (w_k j : ℝ)) := by
      intro j
      have hj := hx_k j
      simp only [Fin.sum_univ_one] at hj
      dsimp [u_k] at hj
      rw [hj, distInt_add_int]
    have hge_v : μ_k ≤ pointLoneliness (fun i : Fin m ↦ τ_k * (v i : ℝ)) := by
      rw [le_pointLoneliness_iff hm]
      intro i
      have h1 : μ_k ≤ distInt (x_k i.castSucc) := by
        dsimp [μ_k]; rw [← hml_k]; exact pointLoneliness_le x_k i.castSucc
      rw [hdist_k i.castSucc] at h1
      simpa [w_k, Fin.snoc_castSucc] using h1
    have hpl_le_μ : pointLoneliness (fun i : Fin m ↦ τ_k * (v i : ℝ)) ≤ μ := by
      have hmem : (fun i : Fin m ↦ τ_k * (v i : ℝ)) ∈
          subtorusFromGenerators (fun _ : Fin 1 ↦ v) :=
        ⟨fun _ ↦ τ_k, 0, fun i ↦ by simp⟩
      refine le_csSup ⟨1 / 2, ?_⟩ ⟨_, hmem, rfl⟩
      rintro _ ⟨z, _, rfl⟩
      exact (pointLoneliness_le z ⟨0, hm⟩).trans (distInt_le_half _)
    have hμ_k_le : μ_k ≤ μ := le_trans hge_v hpl_le_μ
    refine lt_of_le_of_ne hμ_k_le ?_
    intro heq
    have hatt_k : pointLoneliness (fun i : Fin m ↦ τ_k * (v i : ℝ)) = μ :=
      le_antisymm hpl_le_μ (by linarith)
    obtain ⟨N_k, hBN_k⟩ := denom_mul_int_of_attains_maxLoneliness hm hv_nz hatt_k
    have hlast_ge : μ_k ≤ distInt (τ_k * (w_k (Fin.last m) : ℝ)) := by
      rw [← hdist_k (Fin.last m)]
      dsimp [μ_k]; rw [← hml_k]
      exact pointLoneliness_le x_k (Fin.last m)
    have hlast_int : τ_k * (w_k (Fin.last m) : ℝ) = ((2 * (k : ℤ) * N_k : ℤ) : ℝ) := by
      dsimp [w_k]; rw [Fin.snoc_last]
      push_cast
      calc
        τ_k * (2 * (k : ℝ) * (B : ℝ)) = 2 * (k : ℝ) * ((B : ℝ) * τ_k) := by ring
        _ = 2 * (k : ℝ) * (N_k : ℝ) := by rw [hBN_k]
        _ = _ := by ring
    rw [hlast_int, distInt_int_cast, heq] at hlast_ge
    linarith
  -- 2. Lower bound `μ - V / (4 k B) ≤ μ_k` via `τ' = τ₀ + 1 / (4 k B)`.
  have hμ_k_ge : μ - V / (4 * (k : ℝ) * (B : ℝ)) ≤ μ_k := by
    rw [le_subtorusMaxLoneliness_iff_exists (Nat.succ_pos m) hdim_k]
    let η : ℝ := 1 / (4 * (k : ℝ) * (B : ℝ))
    have hη_pos : 0 < η := by positivity
    let τ' : ℝ := τ₀ + η
    refine ⟨fun j ↦ τ' * (w_k j : ℝ), ⟨fun _ ↦ τ', 0, fun j ↦ by simp [u_k]⟩, ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · dsimp [w_k]; rw [Fin.snoc_last]
      have hval : τ' * ((2 * (k : ℤ) * B : ℤ) : ℝ) = 1 / 2 + ((2 * (k : ℤ) * N₀ : ℤ) : ℝ) := by
        dsimp [τ', η]
        push_cast
        have h1 : (τ₀ + 1 / (4 * (k : ℝ) * (B : ℝ))) * (2 * (k : ℝ) * (B : ℝ)) =
            2 * (k : ℝ) * ((B : ℝ) * τ₀) + 1 / 2 := by
          field_simp [ne_of_gt hkR_pos, ne_of_gt hBR_pos]
          ring
        rw [h1, hBN₀]
        ring
      rw [hval, distInt_add_int]
      have hhalf : distInt (1 / 2 : ℝ) = 1 / 2 := by
        have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
          Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
        unfold distInt
        rw [hfr]; norm_num
      rw [hhalf]
      have hμ_le_half : μ ≤ 1 / 2 := by
        rw [← hpl_τ₀]
        exact (pointLoneliness_le _ ⟨0, hm⟩).trans (distInt_le_half _)
      have hVη_pos : 0 < V / (4 * (k : ℝ) * (B : ℝ)) := by positivity
      linarith
    · dsimp [w_k]; rw [Fin.snoc_castSucc]
      have hvi_ge : μ ≤ distInt (τ₀ * (v i : ℝ)) := by
        rw [← hpl_τ₀]; exact pointLoneliness_le _ i
      have hlip := abs_distInt_sub_distInt_le (τ' * (v i : ℝ)) (τ₀ * (v i : ℝ))
      have hdiff : |τ' * (v i : ℝ) - τ₀ * (v i : ℝ)| = η * |(v i : ℝ)| := by
        have h1 : τ' * (v i : ℝ) - τ₀ * (v i : ℝ) = η * (v i : ℝ) := by dsimp [τ']; ring
        rw [h1, abs_mul, abs_of_pos hη_pos]
      rw [hdiff] at hlip
      have hvi_le : |(v i : ℝ)| ≤ V := by
        have h1 : |(v i : ℝ)| ≤ ∑ j : Fin m, |(v j : ℝ)| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j : ℝ)) (Finset.mem_univ i)
        dsimp [V]; linarith
      have hηv_le : η * |(v i : ℝ)| ≤ V / (4 * (k : ℝ) * (B : ℝ)) := by
        dsimp [η]
        calc
          1 / (4 * (k : ℝ) * (B : ℝ)) * |(v i : ℝ)| ≤
              1 / (4 * (k : ℝ) * (B : ℝ)) * V :=
            mul_le_mul_of_nonneg_left hvi_le (le_of_lt hη_pos)
          _ = V / (4 * (k : ℝ) * (B : ℝ)) := by ring
      have hlo := (abs_le.mp hlip).1
      linarith
  refine ⟨d_k, hd_k_mem, ?_, ?_⟩
  · rw [hd_k_eq, hd_eq]; linarith
  · rw [hd_k_eq, hd_eq]
    have hdiff_eq : (1 / 2 - μ_k) - (1 / 2 - μ) = μ - μ_k := by ring
    rw [hdiff_eq, abs_of_pos (by linarith)]
    linarith

/-- **Giri & Kravitz Theorem 1.4 (Lower Inclusion)**: for every `n ≥ 2`,
`S_1(𝕋^{n - 1}) ⊆ acc(S_1(𝕋^n))`. -/
theorem lonelyRunnerSpectrum_one_pred_subset_accPt {n : ℕ} (hn : 2 ≤ n) :
    lonelyRunnerSpectrum 1 (n - 1) ⊆
      {d : ℝ | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 n))} := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using lonelyRunnerSpectrum_one_subset_accPt_succ (m := m) (by omega)

/-! ### Section 2: Purely Algebraic Quantitative Kronecker Reduction & `acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)` -/

/-- Complex unit-circle character `e(y) = exp(2 π i y)`. -/
noncomputable def expTurn (y : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I)

private lemma expTurn_zero : expTurn 0 = 1 := by
  simp [expTurn]

private lemma expTurn_add (x y : ℝ) : expTurn (x + y) = expTurn x * expTurn y := by
  unfold expTurn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma expTurn_int (k : ℤ) : expTurn (k : ℝ) = 1 := by
  unfold expTurn
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma norm_expTurn (y : ℝ) : ‖expTurn y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

private lemma conj_expTurn (y : ℝ) : (starRingEnd ℂ) (expTurn y) = expTurn (-y) := by
  unfold expTurn
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  push_cast; ring

private lemma expTurn_geom_sum (y : ℝ) (m : ℕ) :
    (expTurn y - 1) * (∑ u ∈ Finset.range m, expTurn ((u : ℝ) * y)) =
      expTurn ((m : ℝ) * y) - 1 := by
  induction m with
  | zero => simp [expTurn_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : expTurn ((↑(m + 1) : ℝ) * y) = expTurn y * expTurn ((m : ℝ) * y) := by
      rw [← expTurn_add]; congr 1; push_cast; ring
    rw [h1]
    ring

private lemma four_mul_distInt_le_norm_expTurn_sub_one (y : ℝ) :
    4 * distInt y ≤ ‖expTurn y - 1‖ := by
  let n : ℤ := ⌊y + 1 / 2⌋
  let u : ℝ := y - (n : ℝ)
  have hu_lo : -(1 / 2) ≤ u := by
    have h : (n : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
    have hring : u = (y + 1 / 2) - (n : ℝ) - 1 / 2 := by dsimp [u]; ring
    linarith
  have hu_hi : u ≤ 1 / 2 := by
    have h : y + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
    have hring : u = (y + 1 / 2) - ((n : ℝ) + 1) + 1 / 2 := by dsimp [u]; ring
    linarith
  have hdist_u : distInt y = |u| := by
    have hsh : distInt y = distInt u := by dsimp [u]; rw [distInt_sub_int]
    rw [hsh]
    by_cases h0 : 0 ≤ u
    · have hfr : Int.fract u = u :=
        Int.fract_eq_iff.mpr ⟨h0, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_nonneg h0, min_eq_left (by linarith)]
    · push Not at h0
      rw [← distInt_neg]
      have hfr : Int.fract (-u) = -u :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
      unfold distInt
      rw [hfr, abs_of_neg h0, min_eq_left (by linarith)]
  have hexp_eq : expTurn y = expTurn u := by
    have hy : y = u + (n : ℝ) := by dsimp [u]; ring
    rw [hy, expTurn_add, expTurn_int, mul_one]
  rw [hexp_eq, hdist_u]
  have hhalf : expTurn u - 1 = expTurn (u / 2) * (expTurn (u / 2) - expTurn (-(u / 2))) := by
    rw [mul_sub, ← expTurn_add, ← expTurn_add]
    have h1 : u / 2 + u / 2 = u := by ring
    have h2 : u / 2 + -(u / 2) = 0 := by ring
    rw [h1, h2, expTurn_zero]
  have hsin_diff : expTurn (u / 2) - expTurn (-(u / 2)) =
      2 * (Real.sin (Real.pi * u) : ℂ) * Complex.I := by
    unfold expTurn
    have ha : ((2 * Real.pi * (u / 2) : ℝ) : ℂ) = ((Real.pi * u : ℝ) : ℂ) := by
      push_cast; ring
    have hb : ((2 * Real.pi * -(u / 2) : ℝ) : ℂ) = ((-(Real.pi * u) : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    have hneg_arg : (((-(Real.pi * u) : ℝ)) : ℂ) = -(((Real.pi * u : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hneg_arg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  rw [hhalf, hsin_diff, norm_mul, norm_expTurn, one_mul, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg h0)
          (by nlinarith [Real.pi_pos])
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_nonpos h0]
      have h1 : Real.pi * u = -(Real.pi * (-u)) := by ring
      rw [h1, Real.sin_neg, abs_neg]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg (by linarith))
          (by nlinarith [Real.pi_pos])
      exact abs_of_nonneg hsin_nn
  rw [habs_sin]
  have hpi_u0 : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_nonneg (abs_nonneg u)
  have hpi_uhi : Real.pi * |u| ≤ Real.pi / 2 := by
    have habs_le : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hu_hi⟩
    nlinarith [Real.pi_pos]
  have hbound := Real.mul_le_sin hpi_u0 hpi_uhi
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [ne_of_gt Real.pi_pos]
  rw [hsimp] at hbound
  linarith

private lemma roots_of_unity_sum_eq {Q : ℕ} (hQ : 0 < Q) {k : ℤ} (hk : |k| < (Q : ℤ)) :
    (∑ s ∈ Finset.range Q, expTurn (((k : ℝ) * (s : ℝ)) / (Q : ℝ))) =
      if k = 0 then (Q : ℂ) else 0 := by
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  split_ifs with hk0
  · subst hk0
    simp [expTurn_zero]
  · have hgeom := expTurn_geom_sum ((k : ℝ) / (Q : ℝ)) Q
    have hsum_eq : (∑ u ∈ Finset.range Q, expTurn ((u : ℝ) * ((k : ℝ) / (Q : ℝ)))) =
        ∑ s ∈ Finset.range Q, expTurn (((k : ℝ) * (s : ℝ)) / (Q : ℝ)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1; ring
    rw [hsum_eq] at hgeom
    have hrhs : expTurn ((Q : ℝ) * ((k : ℝ) / (Q : ℝ))) - 1 = 0 := by
      have hmul : (Q : ℝ) * ((k : ℝ) / (Q : ℝ)) = (k : ℝ) := by
        field_simp [ne_of_gt hQR]
      rw [hmul, expTurn_int, sub_self]
    rw [hrhs] at hgeom
    have hdist_pos : 0 < distInt ((k : ℝ) / (Q : ℝ)) := by
      rw [distInt_pos_iff_not_int]
      rintro ⟨z, hz⟩
      have habs_lt : |(k : ℝ) / (Q : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hQR, div_lt_one hQR]
        exact_mod_cast hk
      rw [hz] at habs_lt
      have hz_abs : |z| < 1 := by exact_mod_cast habs_lt
      have hz0 : z = 0 := by
        rcases le_total 0 z with h0 | h0
        · rw [abs_of_nonneg h0] at hz_abs; omega
        · rw [abs_of_nonpos h0] at hz_abs; omega
      rw [hz0, Int.cast_zero] at hz
      have hkR0 : (k : ℝ) = 0 := by
        have h := congrArg (· * (Q : ℝ)) hz
        rw [div_mul_cancel₀ _ (ne_of_gt hQR), zero_mul] at h
        exact h
      exact hk0 (Int.cast_eq_zero.mp hkR0)
    have hnorm_pos : 0 < ‖expTurn ((k : ℝ) / (Q : ℝ)) - 1‖ :=
      lt_of_lt_of_le (by linarith) (four_mul_distInt_le_norm_expTurn_sub_one _)
    have hne : expTurn ((k : ℝ) / (Q : ℝ)) - 1 ≠ 0 := norm_pos_iff.mp hnorm_pos
    exact (mul_eq_zero.mp hgeom).resolve_left hne

private lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set S := ∑ x ∈ s, f x
    set T := ∑ x ∈ s, (f x) ^ 2
    set k := s.card
    -- Pass to `ℤ` so subtraction in `(k * f a - S) ^ 2 ≥ 0` is unobstructed.
    suffices hZ : ((f a + S : ℕ) : ℤ) ^ 2 ≤ ((k + 1 : ℕ) : ℤ) * (((f a) ^ 2 + T : ℕ) : ℤ) by
      exact_mod_cast hZ
    have hihZ : (S : ℤ) ^ 2 ≤ (k : ℤ) * (T : ℤ) := by exact_mod_cast ih
    by_cases hk0 : k = 0
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hk0
      have hS0 : S = 0 := by simp [S, hs_emp]
      have hT0 : T = 0 := by simp [T, hs_emp]
      rw [hk0, hS0, hT0]
      push_cast; nlinarith
    · have hk_pos : (0 : ℤ) < (k : ℤ) := by omega
      have hsq : 0 ≤ ((k : ℤ) * (f a : ℤ) - (S : ℤ)) ^ 2 := sq_nonneg _
      push_cast
      nlinarith

private lemma prod_expTurn {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∏ i ∈ s, expTurn (g i)) = expTurn (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expTurn_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expTurn_add]

/-- **Purely Algebraic Finite-Sum Jackson-Power Quantitative Kronecker Lemma**:
if `t ↦ t • a mod ℤ^ℓ` (`a : Fin ℓ → ℤ`, `1 ≤ ℓ`) misses the `L^∞` box of radius `δ > 0`
around some `α : Fin ℓ → ℝ`, then `a` satisfies a nontrivial orthogonal integer relation
`∑ r, c r * a r = 0` (`c ≠ 0`) of bounded height `∀ r, |c r| < ℓ * (⌊ℓ / (4 * δ ^ 2)⌋₊ + 1)`. -/
lemma jackson_power_kronecker {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ℤ)
    {δ : ℝ} (hδ : 0 < δ) (α : Fin ℓ → ℝ)
    (hmiss : ∀ t : ℝ, ∃ r : Fin ℓ, δ ≤ distInt (t * (a r : ℝ) - α r)) :
    ∃ c : Fin ℓ → ℤ, c ≠ 0 ∧
      (∀ r : Fin ℓ, |c r| < ((ℓ * (⌊(ℓ : ℝ) / (4 * δ ^ 2)⌋₊ + 1) : ℕ) : ℤ)) ∧
      (∑ r : Fin ℓ, c r * a r) = 0 := by
  classical
  let m : ℕ := ⌊(ℓ : ℝ) / (4 * δ ^ 2)⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : (ℓ : ℝ) / (4 * δ ^ 2) < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have h4δ2_pos : 0 < 4 * δ ^ 2 := by positivity
  have hm_strict : (ℓ : ℝ) < 4 * δ ^ 2 * (m : ℝ) := by
    have h1 := (div_lt_iff₀ h4δ2_pos).mp hm_gt
    linarith
  by_contra hno
  push Not at hno
  -- `A y = ∑_{u : Fin m} e(u * y)`.
  let A : ℝ → ℂ := fun y ↦ ∑ u : Fin m, expTurn ((u : ℝ) * y)
  have hA_norm_le : ∀ y : ℝ, ‖A y‖ ≤ (m : ℝ) := by
    intro y
    calc
      ‖∑ u : Fin m, expTurn ((u : ℝ) * y)‖ ≤ ∑ u : Fin m, ‖expTurn ((u : ℝ) * y)‖ :=
        norm_sum_le _ _
      _ = (m : ℝ) := by simp [norm_expTurn]
  have hA_norm_far : ∀ y : ℝ, δ ≤ distInt y → ‖A y‖ ^ 2 ≤ 1 / (4 * δ ^ 2) := by
    intro y hy
    have hgeom := expTurn_geom_sum y m
    have hsum_fin : (∑ u ∈ Finset.range m, expTurn ((u : ℝ) * y)) = A y := by
      dsimp [A]
      rw [← Fin.sum_univ_eq_sum_range (fun u : ℕ ↦ expTurn ((u : ℝ) * y)) m]
    rw [hsum_fin] at hgeom
    have hnorm_prod : ‖expTurn y - 1‖ * ‖A y‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc
        ‖expTurn ((m : ℝ) * y) - 1‖ ≤ ‖expTurn ((m : ℝ) * y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_expTurn, norm_one]; norm_num
    have hden_ge : 4 * δ ≤ ‖expTurn y - 1‖ :=
      le_trans (by linarith) (four_mul_distInt_le_norm_expTurn_sub_one y)
    have h4δ_pos : 0 < 4 * δ := by positivity
    have hAy_le : ‖A y‖ ≤ 1 / (2 * δ) := by
      have h1 : 4 * δ * ‖A y‖ ≤ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)) hnorm_prod
      rw [le_div_iff₀ (by positivity : 0 < 2 * δ)]
      linarith
    calc
      ‖A y‖ ^ 2 ≤ (1 / (2 * δ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAy_le 2
      _ = 1 / (4 * δ ^ 2) := by ring
  -- Expand `(A y * conj (A y)) ^ ℓ` over `P : (Fin ℓ → Fin m) × (Fin ℓ → Fin m)`.
  let freq1 : (Fin ℓ → Fin m) × (Fin ℓ → Fin m) → ℤ :=
    fun P ↦ (∑ i : Fin ℓ, ((P.1 i : ℕ) : ℤ)) - (∑ i : Fin ℓ, ((P.2 i : ℕ) : ℤ))
  have hfreq1_lt : ∀ P : (Fin ℓ → Fin m) × (Fin ℓ → Fin m), |freq1 P| < ((ℓ * m : ℕ) : ℤ) := by
    intro P
    have hU : (0 : ℤ) ≤ ∑ i : Fin ℓ, ((P.1 i : ℕ) : ℤ) ∧
        (∑ i : Fin ℓ, ((P.1 i : ℕ) : ℤ)) ≤ (ℓ : ℤ) * ((m : ℤ) - 1) := by
      constructor
      · exact Finset.sum_nonneg fun i _ ↦ by positivity
      · calc
          (∑ i : Fin ℓ, ((P.1 i : ℕ) : ℤ)) ≤ ∑ _i : Fin ℓ, ((m : ℤ) - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlt : (P.1 i : ℕ) < m := (P.1 i).isLt
            omega
          _ = (ℓ : ℤ) * ((m : ℤ) - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hV : (0 : ℤ) ≤ ∑ i : Fin ℓ, ((P.2 i : ℕ) : ℤ) ∧
        (∑ i : Fin ℓ, ((P.2 i : ℕ) : ℤ)) ≤ (ℓ : ℤ) * ((m : ℤ) - 1) := by
      constructor
      · exact Finset.sum_nonneg fun i _ ↦ by positivity
      · calc
          (∑ i : Fin ℓ, ((P.2 i : ℕ) : ℤ)) ≤ ∑ _i : Fin ℓ, ((m : ℤ) - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlt : (P.2 i : ℕ) < m := (P.2 i).isLt
            omega
          _ = (ℓ : ℤ) * ((m : ℤ) - 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_lt]
    dsimp [freq1]
    have hℓZ : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    constructor <;> nlinarith
  have h1D_expand : ∀ y : ℝ, (((‖A y‖ ^ 2) ^ ℓ : ℝ) : ℂ) =
      ∑ P : (Fin ℓ → Fin m) × (Fin ℓ → Fin m), expTurn ((freq1 P : ℝ) * y) := by
    intro y
    have hconjA : (starRingEnd ℂ) (A y) = ∑ v : Fin m, expTurn (-((v : ℝ) * y)) := by
      dsimp [A]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ conj_expTurn _
    have hnormSq : ((‖A y‖ : ℂ) ^ 2) = A y * (starRingEnd ℂ) (A y) :=
      (Complex.mul_conj' (A y)).symm
    push_cast
    rw [hnormSq, mul_pow]
    have hApow : (A y) ^ ℓ =
        ∑ U : Fin ℓ → Fin m, expTurn ((∑ i : Fin ℓ, ((U i : ℕ) : ℝ)) * y) := by
      have hp : (A y) ^ ℓ = ∏ _i : Fin ℓ, ∑ u : Fin m, expTurn ((u : ℝ) * y) := by
        simp [A]
      rw [hp, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [prod_expTurn]
      congr 1
      rw [Finset.sum_mul]
    have hBpow : ((starRingEnd ℂ) (A y)) ^ ℓ =
        ∑ V : Fin ℓ → Fin m, expTurn (-(∑ i : Fin ℓ, ((V i : ℕ) : ℝ)) * y) := by
      rw [hconjA]
      have hp : (∑ v : Fin m, expTurn (-((v : ℝ) * y))) ^ ℓ =
          ∏ _i : Fin ℓ, ∑ v : Fin m, expTurn (-((v : ℝ) * y)) := by
        simp
      rw [hp, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [prod_expTurn]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    rw [hApow, hBpow, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [← expTurn_add]
    congr 1
    dsimp [freq1]
    push_cast
    ring
  -- Multi-coordinate expansion over `Φ : Fin ℓ → (Fin ℓ → Fin m) × (Fin ℓ → Fin m)`.
  let Idx := (Fin ℓ → Fin m) × (Fin ℓ → Fin m)
  have hMD_expand : ∀ t : ℝ,
      (((∏ r : Fin ℓ, (‖A (t * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ : ℝ)) : ℂ) =
        ∑ Φ : Fin ℓ → Idx,
          expTurn (∑ r : Fin ℓ, (freq1 (Φ r) : ℝ) * (t * (a r : ℝ) - α r)) := by
    intro t
    rw [Complex.ofReal_prod]
    simp_rw [h1D_expand]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [prod_expTurn]
  -- Pick finite sampling modulus `Q` strictly exceeding `|∑ r, c r * a r|` for `‖c‖_∞ < ℓ * m`.
  let Q : ℕ := (ℓ * m) * (1 + ∑ r : Fin ℓ, (|a r|).toNat) + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  -- Zero-frequency count `w₀` in 1D and Cauchy–Schwarz lower bound `(m ^ ℓ) ^ 2 ≤ (ℓ * m) * w₀`.
  let w₀ : ℕ := (Finset.univ.filter (fun P : Idx ↦ freq1 P = 0)).card
  have hw₀_cs : (m ^ ℓ) ^ 2 ≤ (ℓ * m) * w₀ := by
    let S : (Fin ℓ → Fin m) → ℕ := fun U ↦ ∑ i : Fin ℓ, (U i : ℕ)
    let N : ℕ → ℕ := fun s ↦ (Finset.univ.filter (fun U : Fin ℓ → Fin m ↦ S U = s)).card
    have hS_lt : ∀ U : Fin ℓ → Fin m, S U ∈ Finset.range (ℓ * m) := by
      intro U
      rw [Finset.mem_range]
      have hle : S U ≤ ∑ _i : Fin ℓ, (m - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlt : (U i : ℕ) < m := (U i).isLt
        omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have h1 : ℓ * (m - 1) < ℓ * m := by
        have hm1 : m - 1 < m := Nat.pred_lt (ne_of_gt hm_pos)
        exact Nat.mul_lt_mul_of_pos_left hm1 hℓ
      omega
    have hsum_N : (∑ s ∈ Finset.range (ℓ * m), N s) = m ^ ℓ := by
      dsimp [N]
      rw [← Finset.card_biUnion]
      · have hbi : (Finset.range (ℓ * m)).biUnion
            (fun s ↦ Finset.univ.filter (fun U : Fin ℓ → Fin m ↦ S U = s)) = Finset.univ := by
          ext U
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨S U, hS_lt U, rfl⟩
        rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro U h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hsum_N_sq : (∑ s ∈ Finset.range (ℓ * m), (N s) ^ 2) = w₀ := by
      dsimp [w₀, N]
      have hcard_sq : ∀ s : ℕ,
          (Finset.univ.filter (fun U : Fin ℓ → Fin m ↦ S U = s)).card ^ 2 =
            (Finset.univ.filter (fun P : Idx ↦ S P.1 = s ∧ S P.2 = s)).card := by
        intro s
        rw [sq, ← Finset.card_product]
        congr 1
        ext ⟨U, V⟩
        simp [Finset.mem_product]
      simp_rw [hcard_sq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨U, V⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast_S : ∀ W : Fin ℓ → Fin m,
            (∑ i : Fin ℓ, ((W i : ℕ) : ℤ)) = ((S W : ℕ) : ℤ) := by
          intro W; dsimp [S]; push_cast; rfl
        constructor
        · rintro ⟨s, _, rfl, hVs⟩
          dsimp [freq1]
          rw [hcast_S U, hcast_S V, hVs, sub_self]
        · intro hf0
          refine ⟨S U, hS_lt U, rfl, ?_⟩
          dsimp [freq1] at hf0
          rw [hcast_S U, hcast_S V] at hf0
          omega
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
    have hcs := finset_sq_sum_le_card_mul_sum_sq (Finset.range (ℓ * m)) N
    rw [hsum_N, hsum_N_sq, Finset.card_range] at hcs
    exact hcs
  -- Evaluate the sum over `s ∈ Finset.range Q` at `t_s = s / Q`.
  have hsum_exact :
      (∑ s ∈ Finset.range Q,
        ∑ Φ : Fin ℓ → Idx,
          expTurn (∑ r : Fin ℓ, (freq1 (Φ r) : ℝ) * (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r))) =
        ((Q : ℂ) * ((w₀ ^ ℓ : ℕ) : ℂ)) := by
    rw [Finset.sum_comm]
    have hterm : ∀ Φ : Fin ℓ → Idx,
        (∑ s ∈ Finset.range Q,
          expTurn (∑ r : Fin ℓ, (freq1 (Φ r) : ℝ) * (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r))) =
          if (∀ r : Fin ℓ, freq1 (Φ r) = 0) then (Q : ℂ) else 0 := by
      intro Φ
      let c : Fin ℓ → ℤ := fun r ↦ freq1 (Φ r)
      let k : ℤ := ∑ r : Fin ℓ, c r * a r
      have hfactor : ∀ s : ℕ,
          expTurn (∑ r : Fin ℓ, (c r : ℝ) * (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r)) =
            expTurn (-(∑ r : Fin ℓ, (c r : ℝ) * α r)) *
              expTurn (((k : ℝ) * (s : ℝ)) / (Q : ℝ)) := by
        intro s
        rw [← expTurn_add]
        congr 1
        dsimp [k]
        push_cast
        have h1 : (∑ r : Fin ℓ, (c r : ℝ) * ((a r : ℝ) * (s : ℝ))) / (Q : ℝ) =
            ∑ r : Fin ℓ, (c r : ℝ) * (((s : ℝ) / (Q : ℝ)) * (a r : ℝ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        have h2 : ((∑ r : Fin ℓ, (c r : ℝ) * (a r : ℝ)) * (s : ℝ)) / (Q : ℝ) =
            (∑ r : Fin ℓ, (c r : ℝ) * ((a r : ℝ) * (s : ℝ))) / (Q : ℝ) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [h2, h1, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hfactor' : ∀ s : ℕ,
          expTurn (∑ r : Fin ℓ, (freq1 (Φ r) : ℝ) * (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r)) =
            expTurn (-(∑ r : Fin ℓ, (c r : ℝ) * α r)) *
              expTurn (((k : ℝ) * (s : ℝ)) / (Q : ℝ)) := hfactor
      simp_rw [hfactor', ← Finset.mul_sum]
      have hk_lt : |k| < (Q : ℤ) := by
        have h1 : |k| ≤ ∑ r : Fin ℓ, |c r * a r| := Finset.abs_sum_le_sum_abs _ _
        have h2 : (∑ r : Fin ℓ, |c r * a r|) ≤
            ((ℓ * m : ℕ) : ℤ) * (∑ r : Fin ℓ, |a r|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_of_lt (hfreq1_lt (Φ r))) (abs_nonneg _)
        have h3 : (∑ r : Fin ℓ, |a r|) = ((∑ r : Fin ℓ, (|a r|).toNat : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact (Int.toNat_of_nonneg (abs_nonneg _)).symm
        have hQ_eq : (Q : ℤ) = (ℓ : ℤ) * (m : ℤ) * (1 + ∑ r : Fin ℓ, |a r|) + 1 := by
          dsimp [Q]
          rw [← h3]
        push_cast at h2
        have hlm_nn : (0 : ℤ) ≤ (ℓ : ℤ) * (m : ℤ) := by positivity
        nlinarith
      rw [roots_of_unity_sum_eq hQ_pos hk_lt]
      by_cases hc0 : ∀ r : Fin ℓ, freq1 (Φ r) = 0
      · have hk0 : k = 0 := Finset.sum_eq_zero fun r _ ↦ by dsimp [c]; rw [hc0 r, zero_mul]
        have hph0 : -(∑ r : Fin ℓ, (c r : ℝ) * α r) = 0 := by
          have hs0 : (∑ r : Fin ℓ, (c r : ℝ) * α r) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by dsimp [c]; simp [hc0 r]
          rw [hs0, neg_zero]
        simp only [hc0, hk0, ↓reduceIte, hph0, expTurn_zero, one_mul, implies_true]
      · have hc_ne : c ≠ 0 := fun h ↦ hc0 (fun r ↦ congrFun h r)
        have hk_ne : k ≠ 0 := hno c hc_ne (fun r ↦ hfreq1_lt (Φ r))
        simp only [hc0, hk_ne, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_Φ : (Finset.univ.filter (fun Φ : Fin ℓ → Idx ↦ ∀ r : Fin ℓ, freq1 (Φ r) = 0)).card =
        w₀ ^ ℓ := by
      let S₀ : Finset Idx := Finset.univ.filter (fun P : Idx ↦ freq1 P = 0)
      have heq_set : Finset.univ.filter (fun Φ : Fin ℓ → Idx ↦ ∀ r : Fin ℓ, freq1 (Φ r) = 0) =
          Fintype.piFinset (fun _ : Fin ℓ ↦ S₀) := by
        ext Φ
        simp [S₀, Fintype.mem_piFinset]
      rw [heq_set, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_Φ, mul_comm]
  -- Pointwise upper bound at every `t_s = s / Q` from `hmiss`.
  have hpt_bound : ∀ t : ℝ,
      (∏ r : Fin ℓ, (‖A (t * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ) ≤
        ((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ) := by
    intro t
    obtain ⟨r₀, hr₀⟩ := hmiss t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hr₀_le : (‖A (t * (a r₀ : ℝ) - α r₀)‖ ^ 2) ^ ℓ ≤ (1 / (4 * δ ^ 2)) ^ ℓ :=
      pow_le_pow_left₀ (sq_nonneg _) (hA_norm_far _ hr₀) ℓ
    have hrest_all : ∀ S : Finset (Fin ℓ),
        (∏ r ∈ S, (‖A (t * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ) ≤
          ∏ _r ∈ S, ((m : ℝ) ^ 2) ^ ℓ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert r S hr ih =>
        rw [Finset.prod_insert hr, Finset.prod_insert hr]
        exact mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _)
            (pow_le_pow_left₀ (norm_nonneg _) (hA_norm_le _) 2) ℓ)
          ih (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have hrest_le := hrest_all (Finset.univ.erase r₀)
    have hcard_er : (Finset.univ.erase r₀).card = ℓ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
    have hrest_eq : (∏ _r ∈ Finset.univ.erase r₀, ((m : ℝ) ^ 2) ^ ℓ) =
        (m : ℝ) ^ (2 * ℓ * (ℓ - 1)) := by
      rw [Finset.prod_const, hcard_er, ← pow_mul, ← pow_mul, ← mul_assoc]
    rw [hrest_eq] at hrest_le
    calc
      (‖A (t * (a r₀ : ℝ) - α r₀)‖ ^ 2) ^ ℓ *
          (∏ r ∈ Finset.univ.erase r₀, (‖A (t * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ)
        ≤ (1 / (4 * δ ^ 2)) ^ ℓ * (m : ℝ) ^ (2 * ℓ * (ℓ - 1)) :=
          mul_le_mul hr₀_le hrest_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ) := by
          rw [one_div_pow]; ring
  -- Combine exact real value with pointwise upper bound across `s ∈ Finset.range Q`.
  have hreal_eq :
      (∑ s ∈ Finset.range Q,
        ∏ r : Fin ℓ, (‖A (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ) =
        (Q : ℝ) * ((w₀ ^ ℓ : ℕ) : ℝ) := by
    have hC : (((∑ s ∈ Finset.range Q,
        ∏ r : Fin ℓ, (‖A (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ : ℝ)) : ℂ) =
        (((Q : ℝ) * ((w₀ ^ ℓ : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [hMD_expand]
      rw [hsum_exact]
      push_cast; rfl
    exact Complex.ofReal_injective hC
  have hreal_le :
      (Q : ℝ) * ((w₀ ^ ℓ : ℕ) : ℝ) ≤
        (Q : ℝ) * (((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ)) := by
    rw [← hreal_eq]
    calc
      (∑ s ∈ Finset.range Q,
          ∏ r : Fin ℓ, (‖A (((s : ℝ) / (Q : ℝ)) * (a r : ℝ) - α r)‖ ^ 2) ^ ℓ)
        ≤ ∑ _s ∈ Finset.range Q, (((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ)) :=
          Finset.sum_le_sum fun s _ ↦ hpt_bound _
      _ = (Q : ℝ) * (((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ)) := by
          simp
  have hw₀_le : ((w₀ ^ ℓ : ℕ) : ℝ) ≤
      ((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ) :=
    le_of_mul_le_mul_left hreal_le hQR_pos
  -- Combine with `(m ^ ℓ) ^ 2 ≤ (ℓ * m) * w₀` raised to power `ℓ`.
  have hcs_pow : (m : ℝ) ^ (2 * ℓ * ℓ) ≤
      ((ℓ : ℝ) ^ ℓ * (m : ℝ) ^ ℓ) * ((w₀ ^ ℓ : ℕ) : ℝ) := by
    have hN : (m ^ (2 * ℓ)) ^ ℓ ≤ ((ℓ * m) * w₀) ^ ℓ := by
      have h1 : m ^ (2 * ℓ) = (m ^ ℓ) ^ 2 := by rw [← pow_mul]; ring_nf
      rw [h1]
      exact Nat.pow_le_pow_left hw₀_cs ℓ
    have hN2 : m ^ (2 * ℓ * ℓ) ≤ (ℓ ^ ℓ * m ^ ℓ) * (w₀ ^ ℓ) := by
      calc
        m ^ (2 * ℓ * ℓ) = (m ^ (2 * ℓ)) ^ ℓ := by rw [← pow_mul]
        _ ≤ ((ℓ * m) * w₀) ^ ℓ := hN
        _ = (ℓ ^ ℓ * m ^ ℓ) * (w₀ ^ ℓ) := by rw [mul_pow, mul_pow]
    exact_mod_cast hN2
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpow_split : (m : ℝ) ^ (2 * ℓ * ℓ) =
      (m : ℝ) ^ (2 * ℓ * (ℓ - 1) + ℓ) * (m : ℝ) ^ ℓ := by
    rw [← pow_add]
    congr 1
    have : 2 * ℓ * (ℓ - 1) + ℓ + ℓ = 2 * ℓ * ℓ := by
      rcases Nat.exists_eq_add_of_le hℓ with ⟨k, rfl⟩
      have hk1 : 1 + k - 1 = k := by omega
      rw [hk1]
      ring
    exact this.symm
  have hineq1 : (4 * δ ^ 2) ^ ℓ * (m : ℝ) ^ (2 * ℓ * ℓ) ≤
      (ℓ : ℝ) ^ ℓ * (m : ℝ) ^ (2 * ℓ * (ℓ - 1) + ℓ) := by
    have hden_pos : 0 < (4 * δ ^ 2) ^ ℓ := pow_pos h4δ2_pos ℓ
    have h1 : ((ℓ : ℝ) ^ ℓ * (m : ℝ) ^ ℓ) * ((w₀ ^ ℓ : ℕ) : ℝ) ≤
        ((ℓ : ℝ) ^ ℓ * (m : ℝ) ^ ℓ) *
          (((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ)) :=
      mul_le_mul_of_nonneg_left hw₀_le (by positivity)
    have h2 := le_trans hcs_pow h1
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hden_pos)
    have hrhs : (4 * δ ^ 2) ^ ℓ * (((ℓ : ℝ) ^ ℓ * (m : ℝ) ^ ℓ) *
        (((m : ℝ) ^ (2 * ℓ * (ℓ - 1))) / ((4 * δ ^ 2) ^ ℓ))) =
        (ℓ : ℝ) ^ ℓ * ((m : ℝ) ^ (2 * ℓ * (ℓ - 1)) * (m : ℝ) ^ ℓ) := by
      field_simp [ne_of_gt hden_pos]
    rw [hrhs, ← pow_add] at h3
    exact h3
  rw [hpow_split] at hineq1
  have hbase_pos : 0 < (m : ℝ) ^ (2 * ℓ * (ℓ - 1) + ℓ) := pow_pos hmR_pos _
  have hineq2 : (4 * δ ^ 2 * (m : ℝ)) ^ ℓ ≤ (ℓ : ℝ) ^ ℓ := by
    rw [mul_pow]
    exact le_of_mul_le_mul_right
      (by linarith : ((4 * δ ^ 2) ^ ℓ * (m : ℝ) ^ ℓ) * (m : ℝ) ^ (2 * ℓ * (ℓ - 1) + ℓ) ≤
        (ℓ : ℝ) ^ ℓ * (m : ℝ) ^ (2 * ℓ * (ℓ - 1) + ℓ))
      hbase_pos
  have hcontra_pow : (ℓ : ℝ) ^ ℓ < (4 * δ ^ 2 * (m : ℝ)) ^ ℓ :=
    pow_lt_pow_left₀ hm_strict (by positivity) (ne_of_gt hℓ)
  linarith

/-- Helper: extract a strictly dominating subsequence `ψ : ℕ → ℕ` (`m ≤ ψ m`) from an infinite
subset `S : Set ℕ`. -/
private lemma exists_ge_seq_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ ψ : ℕ → ℕ, ∀ m : ℕ, m ≤ ψ m ∧ ψ m ∈ S := by
  have hex : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k ∈ S := by
    intro m
    have hfin : (Finset.range m : Set ℕ).Finite := Finset.finite_toSet _
    obtain ⟨k, hkS, hk_not⟩ := (hS.sdiff hfin).nonempty
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hk_not
    exact ⟨k, hk_not, hkS⟩
  choose ψ hψ using hex
  exact ⟨ψ, hψ⟩

/-- **Downward Kronecker Subtorus Limit Lemma**: every accumulation point `d` of `S_1(𝕋^n)`
(`2 ≤ n`) equals `subtorusCenterDist W` for some `ℓ`-dimensional proper subtorus `W ⊆ (ℝ/ℤ)^n`
of dimension `2 ≤ ℓ ≤ n`. -/
lemma exists_higher_subtorus_of_accPt_one {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hd : AccPt d (Filter.principal (lonelyRunnerSpectrum 1 n))) :
    ∃ (ℓ : ℕ) (_ : 2 ≤ ℓ) (_ : ℓ ≤ n) (W : Set (Fin n → ℝ)),
      IsSubtorusOfDim ℓ n W ∧ IsProperSubtorus W ∧ subtorusCenterDist W = d := by
  classical
  have hn_pos : 0 < n := by omega
  rw [accPt_principal_real_iff] at hd
  have hex_seq : ∀ m : ℕ, ∃ v : Fin n → ℤ,
      (∀ i : Fin n, v i ≠ 0) ∧
      subtorusCenterDist (subtorusFromGenerators (fun _ : Fin 1 ↦ v)) ≠ d ∧
      |subtorusCenterDist (subtorusFromGenerators (fun _ : Fin 1 ↦ v)) - d| <
        1 / ((m : ℝ) + 1) := by
    intro m
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨U, ⟨u, _, rfl⟩, hprop, rfl⟩, hne, hlt⟩ := hd _ hε
    let v : Fin n → ℤ := u 0
    have hu_eq : u = (fun _ : Fin 1 ↦ v) := by ext r i; fin_cases r; rfl
    rw [hu_eq] at hprop hne hlt
    have hv_nz : ∀ i : Fin n, v i ≠ 0 := by
      intro i
      rcases (isProperSubtorus_subtorusFromGenerators_iff (fun _ : Fin 1 ↦ v)).mp hprop i with
        ⟨r, hr⟩
      fin_cases r; exact hr
    exact ⟨v, hv_nz, hne, hlt⟩
  choose v hv_nz hv_ne hv_lt using hex_seq
  let Tv : ℕ → Set (Fin n → ℝ) := fun m ↦ subtorusFromGenerators (fun _ : Fin 1 ↦ v m)
  have hTv_prop : ∀ m : ℕ, IsProperSubtorus (Tv m) := by
    intro m
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro i; exact ⟨0, hv_nz m i⟩
  -- Downward induction invariant on `ℓ` (`1 ≤ ℓ ≤ n`).
  have hstep_down : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n →
      ∀ (u : Fin ℓ → Fin n → ℤ),
        LinearIndependent ℝ (fun r : Fin ℓ ↦ fun i : Fin n ↦ (u r i : ℝ)) →
        ∀ (φ : ℕ → ℕ) (q : ℕ → ℤ) (a : ℕ → Fin ℓ → ℤ),
          (∀ m : ℕ, m ≤ φ m) →
          (∀ m : ℕ, q m ≠ 0) →
          (∀ m : ℕ, ∀ i : Fin n, q m * v (φ m) i = ∑ r : Fin ℓ, a m r * u r i) →
          ∃ (ℓ' : ℕ) (_ : 2 ≤ ℓ') (_ : ℓ' ≤ n) (W : Set (Fin n → ℝ)),
            IsSubtorusOfDim ℓ' n W ∧ IsProperSubtorus W ∧ subtorusCenterDist W = d := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro h1; omega
    | succ k ih =>
      intro hk1 hkn u hli_u φ q a hφ_ge hq_nz hrel
      have hTv_sub : ∀ m : ℕ, Tv (φ m) ⊆ subtorusFromGenerators u := by
        intro m x ⟨α, z, hx⟩
        have hqR : (q m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hq_nz m)
        refine ⟨fun r ↦ α 0 * (a m r : ℝ) / (q m : ℝ), z, fun i ↦ ?_⟩
        have hri : ((q m : ℝ) * (v (φ m) i : ℝ)) =
            ∑ r : Fin (k + 1), (a m r : ℝ) * (u r i : ℝ) := by
          exact_mod_cast hrel m i
        have h1 : (∑ r : Fin (k + 1), (α 0 * (a m r : ℝ) / (q m : ℝ)) * (u r i : ℝ)) =
            (α 0 / (q m : ℝ)) * (∑ r : Fin (k + 1), (a m r : ℝ) * (u r i : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hx i, Fin.sum_univ_one, h1, ← hri]
        have h2 : (α 0 / (q m : ℝ)) * ((q m : ℝ) * (v (φ m) i : ℝ)) =
            α 0 * (v (φ m) i : ℝ) := by
          field_simp [hqR]
        rw [h2]
      by_cases hk0 : k = 0
      · -- Base `ℓ = 1`: `Tv (φ m) = subtorusFromGenerators u` for all `m`, contradicting `≠ d` & `→ d`.
        subst hk0
        exfalso
        have hTv_eq : ∀ m : ℕ, Tv (φ m) = subtorusFromGenerators u := by
          intro m
          apply le_antisymm (hTv_sub m)
          intro x ⟨α, z, hx⟩
          have ha_nz : a m 0 ≠ 0 := by
            intro ha0
            have h0 := hrel m ⟨0, hn_pos⟩
            rw [Fin.sum_univ_one, ha0, zero_mul] at h0
            exact mul_ne_zero (hq_nz m) (hv_nz (φ m) ⟨0, hn_pos⟩) h0
          have haR : (a m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_nz
          refine ⟨fun _ ↦ α 0 * (q m : ℝ) / (a m 0 : ℝ), z, fun i ↦ ?_⟩
          have hri : (q m : ℝ) * (v (φ m) i : ℝ) = (a m 0 : ℝ) * (u 0 i : ℝ) := by
            have h := hrel m i
            rw [Fin.sum_univ_one] at h
            exact_mod_cast h
          rw [hx i, Fin.sum_univ_one, Fin.sum_univ_one]
          have h2 : (α 0 * (q m : ℝ) / (a m 0 : ℝ)) * (v (φ m) i : ℝ) =
              (α 0 / (a m 0 : ℝ)) * ((q m : ℝ) * (v (φ m) i : ℝ)) := by ring
          rw [h2, hri]
          have h3 : (α 0 / (a m 0 : ℝ)) * ((a m 0 : ℝ) * (u 0 i : ℝ)) =
              α 0 * (u 0 i : ℝ) := by
            field_simp [haR]
          rw [h3]
        let d_u : ℝ := subtorusCenterDist (subtorusFromGenerators u)
        have hne_u : d_u ≠ d := by
          dsimp [d_u]; rw [← hTv_eq 0]; exact hv_ne (φ 0)
        have hpos_gap : 0 < |d_u - d| := abs_pos.mpr (sub_ne_zero.mpr hne_u)
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / |d_u - d|)
        have hlt_M : |d_u - d| < 1 / ((φ M : ℝ) + 1) := by
          dsimp [d_u]; rw [← hTv_eq M]; exact hv_lt (φ M)
        have hφM_le : 1 / ((φ M : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          have hle : (M : ℝ) + 1 ≤ (φ M : ℝ) + 1 := by
            have : (M : ℝ) ≤ (φ M : ℝ) := by exact_mod_cast hφ_ge M
            linarith
          exact one_div_le_one_div_of_le (by positivity) hle
        have h1 : |d_u - d| < 1 / ((M : ℝ) + 1) := lt_of_lt_of_le hlt_M hφM_le
        have h2 : 1 / ((M : ℝ) + 1) < |d_u - d| := by
          have hM1 : 1 / |d_u - d| < (M : ℝ) + 1 := by linarith
          rw [one_div_lt (by positivity) hpos_gap]
          exact hM1
        linarith
      · -- Step `ℓ = k + 1 ≥ 2` (`k ≥ 1`).
        have hk_pos : 1 ≤ k := by omega
        let W : Set (Fin n → ℝ) := subtorusFromGenerators u
        have hdim_W : IsSubtorusOfDim (k + 1) n W := ⟨u, hli_u, rfl⟩
        have hprop_W : IsProperSubtorus W := by
          rcases hTv_prop (φ 0) with ⟨x, hx, hpos⟩
          exact ⟨x, hTv_sub 0 hx, hpos⟩
        by_cases hdense : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ m : ℕ, N₀ ≤ m ∧
            ∀ y ∈ W, ∃ x ∈ Tv (φ m), ∀ i : Fin n, |x i - y i| < ε
        · -- `Tv (φ m)` is `o(1)`-dense in `W` along a subsequence, so `subtorusCenterDist W = d`!
          refine ⟨k + 1, by omega, hkn, W, hdim_W, hprop_W, ?_⟩
          by_contra hne_W
          have hgap : 0 < |subtorusCenterDist W - d| :=
            abs_pos.mpr (sub_ne_zero.mpr hne_W)
          let ε : ℝ := |subtorusCenterDist W - d| / 3
          have hε_pos : 0 < ε := by positivity
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
          obtain ⟨m, hm_ge, hm_dense⟩ := hdense ε hε_pos N₀
          -- `subtorusCenterDist W ≤ subtorusCenterDist (Tv (φ m)) ≤ subtorusCenterDist W + ε`.
          obtain ⟨x_m, hx_m, _, hcd_m, _, _⟩ :=
            exists_mem_attains_loneliness_and_centerDist (fun _ : Fin 1 ↦ v (φ m))
          obtain ⟨y_W, hy_W, _, hcd_W, _, hmin_W⟩ :=
            exists_mem_attains_loneliness_and_centerDist u
          have hW_le_m : subtorusCenterDist W ≤ subtorusCenterDist (Tv (φ m)) := by
            dsimp [W] at hmin_W ⊢
            rw [← hcd_W, ← hcd_m]
            exact hmin_W x_m (hTv_sub m hx_m)
          obtain ⟨x_ap, hx_ap, hx_close⟩ := hm_dense y_W hy_W
          have hm_le_W : subtorusCenterDist (Tv (φ m)) ≤ subtorusCenterDist W + ε := by
            obtain ⟨_, _, _, hcd_m2, _, hmin_m⟩ :=
              exists_mem_attains_loneliness_and_centerDist (fun _ : Fin 1 ↦ v (φ m))
            have h1 : subtorusCenterDist (Tv (φ m)) ≤ pointCenterDist x_ap := by
              dsimp [Tv]; rw [← hcd_m2]; exact hmin_m x_ap hx_ap
            have h2 : pointCenterDist x_ap ≤ pointCenterDist y_W + ε := by
              rw [pointCenterDist_le_iff hn_pos]
              intro i
              have hlip := abs_distInt_sub_distInt_le (x_ap i - 1 / 2) (y_W i - 1 / 2)
              have hdiff : |(x_ap i - 1 / 2) - (y_W i - 1 / 2)| = |x_ap i - y_W i| := by
                ring_nf
              rw [hdiff] at hlip
              have hhi := (abs_le.mp hlip).2
              have hle_cd := le_pointCenterDist y_W i
              have hlt_i := hx_close i
              linarith
            dsimp [W]; rw [← hcd_W]; linarith
          have hm_close_d : |subtorusCenterDist (Tv (φ m)) - d| < ε := by
            have h1 : |subtorusCenterDist (Tv (φ m)) - d| < 1 / ((φ m : ℝ) + 1) := hv_lt (φ m)
            have h2 : (N₀ : ℝ) < (φ m : ℝ) + 1 := by
              have hN_m : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
              have hm_φ : (m : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hφ_ge m
              linarith
            have h3 : 1 / ((φ m : ℝ) + 1) < ε := by
              have h1ε : 1 / ε < (φ m : ℝ) + 1 := lt_trans hN₀ h2
              rwa [one_div_lt (by positivity) hε_pos]
            exact lt_trans h1 h3
          have habs_lt := abs_lt.mp hm_close_d
          have hW_abs : |subtorusCenterDist W - d| < 2 * ε := by
            rw [abs_lt]
            constructor <;> linarith
          dsimp [ε] at hW_abs
          linarith
        · -- Not `o(1)`-dense: obtain uniform `ε₀ > 0, N₀` and apply `jackson_power_kronecker` + pigeonhole!
          push Not at hdense
          rcases hdense with ⟨ε₀, hε₀_pos, N₀, hmiss_W⟩
          let B_u : ℝ := 1 + ∑ r : Fin (k + 1), ∑ i : Fin n, |(u r i : ℝ)|
          have hBu_pos : 0 < B_u := by
            have h0 : 0 ≤ ∑ r : Fin (k + 1), ∑ i : Fin n, |(u r i : ℝ)| :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            dsimp [B_u]; linarith
          let δ₀ : ℝ := ε₀ / (((k + 1 : ℕ) : ℝ) * B_u)
          have hδ₀_pos : 0 < δ₀ := by positivity
          let K₀ : ℕ := (k + 1) * (⌊((k + 1 : ℕ) : ℝ) / (4 * δ₀ ^ 2)⌋₊ + 1)
          have hK₀_pos : 0 < K₀ := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos _)
          -- For every `s : ℕ` (`m = N₀ + s`), `jackson_power_kronecker` yields a bounded nonzero `c_s`.
          have hex_c : ∀ s : ℕ, ∃ c : Fin (k + 1) → ℤ,
              c ≠ 0 ∧ (∀ r : Fin (k + 1), |c r| < (K₀ : ℤ)) ∧
              (∑ r : Fin (k + 1), c r * a (N₀ + s) r) = 0 := by
            intro s
            obtain ⟨y, ⟨α, z, hy⟩, hy_far⟩ := hmiss_W (N₀ + s) (Nat.le_add_right N₀ s)
            refine jackson_power_kronecker (Nat.succ_le_succ (Nat.zero_le k))
              (a (N₀ + s)) hδ₀_pos α ?_
            intro t
            by_contra hclose
            push Not at hclose
            let n_r : Fin (k + 1) → ℤ :=
              fun r ↦ ⌊t * (a (N₀ + s) r : ℝ) - α r + 1 / 2⌋
            have hnr_lt : ∀ r : Fin (k + 1),
                |(t * (a (N₀ + s) r : ℝ) - (n_r r : ℝ)) - α r| < δ₀ := by
              intro r
              set w : ℝ := t * (a (N₀ + s) r : ℝ) - α r
              have hr_lt : distInt w < δ₀ := hclose r
              have hfl : (⌊w + 1 / 2⌋ : ℝ) ≤ w + 1 / 2 := Int.floor_le (w + 1 / 2)
              have hhi : w + 1 / 2 < (⌊w + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (w + 1 / 2)
              have hdist_eq : distInt w = |w - (⌊w + 1 / 2⌋ : ℝ)| := by
                rw [← distInt_sub_int w ⌊w + 1 / 2⌋]
                by_cases hw0 : 0 ≤ w - (⌊w + 1 / 2⌋ : ℝ)
                · have hfr : Int.fract (w - (⌊w + 1 / 2⌋ : ℝ)) = w - (⌊w + 1 / 2⌋ : ℝ) :=
                    Int.fract_eq_iff.mpr ⟨hw0, by linarith, ⟨0, by push_cast; ring⟩⟩
                  unfold distInt
                  rw [hfr, abs_of_nonneg hw0, min_eq_left (by linarith)]
                · push Not at hw0
                  rw [← distInt_neg]
                  have hfr : Int.fract (-(w - (⌊w + 1 / 2⌋ : ℝ))) =
                      -(w - (⌊w + 1 / 2⌋ : ℝ)) :=
                    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
                  unfold distInt
                  rw [hfr, abs_of_neg hw0, min_eq_left (by linarith)]
              have heq_sub : (t * (a (N₀ + s) r : ℝ) - (n_r r : ℝ)) - α r =
                  w - (⌊w + 1 / 2⌋ : ℝ) := by
                dsimp [w, n_r]; ring
              rw [heq_sub, ← hdist_eq]
              exact hr_lt
            let x_w : Fin n → ℝ := fun i ↦
              (t * (q (N₀ + s) : ℝ)) * (v (φ (N₀ + s)) i : ℝ) +
                ((z i - ∑ r : Fin (k + 1), n_r r * u r i : ℤ) : ℝ)
            have hx_mem : x_w ∈ Tv (φ (N₀ + s)) :=
              ⟨fun _ ↦ t * (q (N₀ + s) : ℝ),
                fun i ↦ z i - ∑ r : Fin (k + 1), n_r r * u r i,
                fun i ↦ by simp [x_w]⟩
            obtain ⟨i₀, hi₀⟩ := hy_far x_w hx_mem
            have hrel_R : ((q (N₀ + s) : ℝ) * (v (φ (N₀ + s)) i₀ : ℝ)) =
                ∑ r : Fin (k + 1), (a (N₀ + s) r : ℝ) * (u r i₀ : ℝ) := by
              exact_mod_cast hrel (N₀ + s) i₀
            have hdiff_i₀ : x_w i₀ - y i₀ =
                ∑ r : Fin (k + 1),
                  ((t * (a (N₀ + s) r : ℝ) - (n_r r : ℝ)) - α r) * (u r i₀ : ℝ) := by
              dsimp [x_w]
              rw [hy i₀]
              have h1 : (t * (q (N₀ + s) : ℝ)) * (v (φ (N₀ + s)) i₀ : ℝ) =
                  t * ((q (N₀ + s) : ℝ) * (v (φ (N₀ + s)) i₀ : ℝ)) := by ring
              rw [h1, hrel_R, Finset.mul_sum]
              push_cast
              have hcancel : (∑ r : Fin (k + 1), t * ((a (N₀ + s) r : ℝ) * (u r i₀ : ℝ))) +
                  ((z i₀ : ℝ) - ∑ r : Fin (k + 1), (n_r r : ℝ) * (u r i₀ : ℝ)) -
                  ((∑ r : Fin (k + 1), α r * (u r i₀ : ℝ)) + (z i₀ : ℝ)) =
                  ((∑ r : Fin (k + 1), t * ((a (N₀ + s) r : ℝ) * (u r i₀ : ℝ))) -
                    (∑ r : Fin (k + 1), (n_r r : ℝ) * (u r i₀ : ℝ))) -
                  (∑ r : Fin (k + 1), α r * (u r i₀ : ℝ)) := by ring
              rw [hcancel, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            have habs_lt_ε₀ : |x_w i₀ - y i₀| < ε₀ := by
              rw [hdiff_i₀]
              calc
                |∑ r : Fin (k + 1),
                    ((t * (a (N₀ + s) r : ℝ) - (n_r r : ℝ)) - α r) * (u r i₀ : ℝ)|
                  ≤ ∑ r : Fin (k + 1),
                      |((t * (a (N₀ + s) r : ℝ) - (n_r r : ℝ)) - α r) * (u r i₀ : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ r : Fin (k + 1), δ₀ * |(u r i₀ : ℝ)| := by
                    refine Finset.sum_le_sum fun r _ ↦ ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (le_of_lt (hnr_lt r)) (abs_nonneg _)
                _ = δ₀ * (∑ r : Fin (k + 1), |(u r i₀ : ℝ)|) := by
                    rw [← Finset.mul_sum]
                _ < δ₀ * B_u := by
                    refine mul_lt_mul_of_pos_left ?_ hδ₀_pos
                    have hsum_le : (∑ r : Fin (k + 1), |(u r i₀ : ℝ)|) ≤
                        ∑ r : Fin (k + 1), ∑ i : Fin n, |(u r i : ℝ)| := by
                      refine Finset.sum_le_sum fun r _ ↦ ?_
                      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (u r i : ℝ))
                        (Finset.mem_univ i₀)
                    dsimp [B_u]; linarith
                _ ≤ ε₀ := by
                    dsimp [δ₀]
                    have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                      exact_mod_cast Nat.succ_pos k
                    have h1 : ε₀ / (((k + 1 : ℕ) : ℝ) * B_u) * B_u =
                        ε₀ / ((k + 1 : ℕ) : ℝ) := by
                      field_simp [ne_of_gt hBu_pos]
                    rw [h1]
                    exact div_le_self (le_of_lt hε₀_pos) hk1_ge
            linarith
          choose c_seq hc_ne hc_lt hc_orth using hex_c
          -- Map `s : ℕ` into the finite box `Fin (k + 1) → Finset.Ioo (-(K₀ : ℤ)) (K₀ : ℤ)`.
          let Box := Fin (k + 1) → Finset.Ioo (-(K₀ : ℤ)) (K₀ : ℤ)
          let f_box : ℕ → Box := fun s r ↦
            ⟨c_seq s r, Finset.mem_Ioo.mpr (abs_lt.mp (hc_lt s r))⟩
          obtain ⟨b_star, hb_inf⟩ := Finite.exists_infinite_fiber f_box
          have hS_inf : (f_box ⁻¹' {b_star}).Infinite := Set.infinite_coe_iff.mp hb_inf
          obtain ⟨ψ, hψ⟩ := exists_ge_seq_of_infinite hS_inf
          let c_star : Fin (k + 1) → ℤ := fun r ↦ (b_star r : ℤ)
          have hc_eq_ψ : ∀ m : ℕ, c_seq (ψ m) = c_star := by
            intro m
            have hm_mem : f_box (ψ m) = b_star := (hψ m).2
            ext r
            exact congrArg Subtype.val (congrFun hm_mem r)
          have hc_star_ne : c_star ≠ 0 := by
            rw [← hc_eq_ψ 0]; exact hc_ne (ψ 0)
          obtain ⟨r₀, hr₀_nz⟩ : ∃ r₀ : Fin (k + 1), c_star r₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hc_star_ne (funext hall)
          -- Construct `(k)`-dimensional subtorus generators `u'` eliminating `r₀`.
          let u' : Fin k → Fin n → ℤ := fun s i ↦
            c_star r₀ * u (r₀.succAbove s) i - c_star (r₀.succAbove s) * u r₀ i
          have hli_u' : LinearIndependent ℝ (fun s : Fin k ↦ fun i : Fin n ↦ (u' s i : ℝ)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg s₀
            -- Expand in `u : Fin (k + 1) → Fin n → ℝ`.
            let coeff : Fin (k + 1) → ℝ := fun r ↦
              if h : r = r₀ then -(∑ s : Fin k, g s * (c_star (r₀.succAbove s) : ℝ))
              else
                ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ r₀.succAbove s = r),
                  g s * (c_star r₀ : ℝ)
            have hsum_u : (∑ r : Fin (k + 1), coeff r • (fun i : Fin n ↦ (u r i : ℝ))) = 0 := by
              ext i
              have hgi := congrArg (fun f : Fin n → ℝ ↦ f i) hg
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi ⊢
              rw [Fin.sum_univ_succAbove _ r₀]
              have htop : coeff r₀ * (u r₀ i : ℝ) =
                  -(∑ s : Fin k, g s * (c_star (r₀.succAbove s) : ℝ) * (u r₀ i : ℝ)) := by
                dsimp [coeff]
                simp [Finset.sum_mul, mul_assoc]
              have hrest : ∀ s : Fin k, coeff (r₀.succAbove s) * (u (r₀.succAbove s) i : ℝ) =
                  g s * (c_star r₀ : ℝ) * (u (r₀.succAbove s) i : ℝ) := by
                intro s
                have hne_r₀ : r₀.succAbove s ≠ r₀ := Fin.succAbove_ne r₀ s
                dsimp [coeff]
                simp only [hne_r₀, ↓reduceIte]
                have hfilt : Finset.univ.filter (fun s' : Fin k ↦ r₀.succAbove s' = r₀.succAbove s) =
                    {s} := by
                  ext s'
                  simp [(Fin.succAbove_right_injective (p := r₀)).eq_iff]
                rw [hfilt, Finset.sum_singleton]
              simp_rw [htop, hrest]
              have hexp : ∀ s : Fin k, g s * (u' s i : ℝ) =
                  g s * (c_star r₀ : ℝ) * (u (r₀.succAbove s) i : ℝ) -
                    g s * (c_star (r₀.succAbove s) : ℝ) * (u r₀ i : ℝ) := by
                intro s; dsimp [u']; push_cast; ring
              simp_rw [hexp, Finset.sum_sub_distrib] at hgi
              linarith
            have hcoeff0 := Fintype.linearIndependent_iff.mp hli_u coeff hsum_u (r₀.succAbove s₀)
            have hne_r₀ : r₀.succAbove s₀ ≠ r₀ := Fin.succAbove_ne r₀ s₀
            dsimp [coeff] at hcoeff0
            simp only [hne_r₀, ↓reduceIte] at hcoeff0
            have hfilt : Finset.univ.filter (fun s' : Fin k ↦ r₀.succAbove s' = r₀.succAbove s₀) =
                {s₀} := by
              ext s'
              simp [(Fin.succAbove_right_injective (p := r₀)).eq_iff]
            rw [hfilt, Finset.sum_singleton] at hcoeff0
            exact (mul_eq_zero.mp hcoeff0).resolve_right (Int.cast_ne_zero.mpr hr₀_nz)
          let φ' : ℕ → ℕ := fun m ↦ φ (N₀ + ψ m)
          let q' : ℕ → ℤ := fun m ↦ c_star r₀ * q (N₀ + ψ m)
          let a' : ℕ → Fin k → ℤ := fun m s ↦ a (N₀ + ψ m) (r₀.succAbove s)
          refine ih hk_pos (by omega) u' hli_u' φ' q' a' ?_ ?_ ?_
          · intro m
            have h1 : m ≤ ψ m := (hψ m).1
            have h2 : N₀ + ψ m ≤ φ (N₀ + ψ m) := hφ_ge (N₀ + ψ m)
            dsimp [φ']; omega
          · intro m
            exact mul_ne_zero hr₀_nz (hq_nz (N₀ + ψ m))
          · intro m i
            have horth : (∑ r : Fin (k + 1), c_star r * a (N₀ + ψ m) r) = 0 := by
              rw [← hc_eq_ψ m]; exact hc_orth (ψ m)
            rw [Fin.sum_univ_succAbove _ r₀] at horth
            have hrel_m := hrel (N₀ + ψ m) i
            rw [Fin.sum_univ_succAbove _ r₀] at hrel_m
            dsimp [q', φ', a', u']
            have hsum_u' : (∑ s : Fin k, a (N₀ + ψ m) (r₀.succAbove s) *
                (c_star r₀ * u (r₀.succAbove s) i - c_star (r₀.succAbove s) * u r₀ i)) =
                c_star r₀ * (∑ s : Fin k, a (N₀ + ψ m) (r₀.succAbove s) * u (r₀.succAbove s) i) -
                  (∑ s : Fin k, c_star (r₀.succAbove s) * a (N₀ + ψ m) (r₀.succAbove s)) *
                    u r₀ i := by
              have h1 : ∀ s : Fin k, a (N₀ + ψ m) (r₀.succAbove s) *
                  (c_star r₀ * u (r₀.succAbove s) i - c_star (r₀.succAbove s) * u r₀ i) =
                  c_star r₀ * (a (N₀ + ψ m) (r₀.succAbove s) * u (r₀.succAbove s) i) -
                    (c_star (r₀.succAbove s) * a (N₀ + ψ m) (r₀.succAbove s)) * u r₀ i := by
                intro s; ring
              simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [hsum_u']
            have hsub_orth : (∑ s : Fin k, c_star (r₀.succAbove s) * a (N₀ + ψ m) (r₀.succAbove s)) =
                -(c_star r₀ * a (N₀ + ψ m) r₀) := by
              linarith
            rw [hsub_orth]
            have hmul_rel := congrArg (c_star r₀ * ·) hrel_m
            change c_star r₀ * (q (N₀ + ψ m) * v (φ (N₀ + ψ m)) i) = _ at hmul_rel
            linarith
  -- Start downward induction at `ℓ = n` with standard basis `u_id r i = if r = i then 1 else 0`.
  let u_id : Fin n → Fin n → ℤ := fun r i ↦ if r = i then 1 else 0
  have hli_id : LinearIndependent ℝ (fun r : Fin n ↦ fun i : Fin n ↦ (u_id r i : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hr := congrArg (fun f : Fin n → ℝ ↦ f r) hg
    simpa [u_id] using hr
  exact hstep_down n (by omega) le_rfl u_id hli_id id (fun _ ↦ 1) v
    (fun _ ↦ le_rfl) (fun _ ↦ one_ne_zero) (fun m i ↦ by simp [u_id])

/-! ### Section 3: Rational Maximizers (Giri & Kravitz Lemma 3.1) & `2`D Subtorus Slicing -/

@[simp]
private lemma distInt_zero : distInt (0 : ℝ) = 0 := by
  simpa using distInt_int_cast 0

/-- **Gauss–Jordan Rational Solution Density**: if an inhomogeneous rational linear system
`∑_j M_{i, j} x_j = b_i` (`M : Fin p → Fin q → ℚ`, `b : Fin p → ℚ`) has a real solution
`x_star : Fin q → ℝ`, then rational solutions `x_Q : Fin q → ℚ` exist arbitrarily close to
`x_star` in `L^∞`. -/
lemma rat_solutions_dense_of_real_solution :
    ∀ {p q : ℕ} (M : Fin p → Fin q → ℚ) (b : Fin p → ℚ) (x_star : Fin q → ℝ),
      (∀ i : Fin p, (∑ j : Fin q, (M i j : ℝ) * x_star j) = (b i : ℝ)) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ x_Q : Fin q → ℚ,
          (∀ i : Fin p, (∑ j : Fin q, M i j * x_Q j) = b i) ∧
          (∀ j : Fin q, |(x_Q j : ℝ) - x_star j| < ε)
  | p, 0, M, b, x_star, hreal, ε, _ => by
      refine ⟨Fin.elim0, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
      have hi := hreal i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hi ⊢
      exact_mod_cast hi
  | p, q + 1, M, b, x_star, hreal, ε, hε => by
      by_cases hcol0 : ∀ i : Fin p, M i (Fin.last q) = 0
      · let M' : Fin p → Fin q → ℚ := fun i j ↦ M i j.castSucc
        let y_star : Fin q → ℝ := fun j ↦ x_star j.castSucc
        have hy_real : ∀ i : Fin p, (∑ j : Fin q, (M' i j : ℝ) * y_star j) = (b i : ℝ) := by
          intro i
          have hi := hreal i
          rw [Fin.sum_univ_castSucc, hcol0 i] at hi
          simpa [M', y_star] using hi
        obtain ⟨y_Q, hy_eq, hy_close⟩ :=
          rat_solutions_dense_of_real_solution M' b y_star hy_real hε
        obtain ⟨q_last, hlo, hhi⟩ :=
          exists_rat_btwn (by linarith : x_star (Fin.last q) - ε < x_star (Fin.last q) + ε)
        refine ⟨Fin.snoc y_Q q_last, fun i ↦ ?_, Fin.lastCases ?_ (fun j ↦ ?_)⟩
        · rw [Fin.sum_univ_castSucc, hcol0 i, zero_mul, add_zero]
          simpa [M', Fin.snoc_castSucc] using hy_eq i
        · rw [Fin.snoc_last, abs_lt]
          constructor <;> linarith
        · rw [Fin.snoc_castSucc]
          exact hy_close j
      · push Not at hcol0
        rcases hcol0 with ⟨i₀, hi₀_nz⟩
        let p_val : ℚ := M i₀ (Fin.last q)
        have hp_nz : p_val ≠ 0 := hi₀_nz
        have hpR_nz : (p_val : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hp_nz
        let M' : Fin p → Fin q → ℚ := fun i j ↦
          M i j.castSucc - (M i (Fin.last q) / p_val) * M i₀ j.castSucc
        let b' : Fin p → ℚ := fun i ↦ b i - (M i (Fin.last q) / p_val) * b i₀
        let y_star : Fin q → ℝ := fun j ↦ x_star j.castSucc
        have hlast_star : x_star (Fin.last q) =
            (b i₀ : ℝ) / (p_val : ℝ) -
              ∑ j : Fin q, ((M i₀ j.castSucc / p_val : ℚ) : ℝ) * y_star j := by
          have hi₀ := hreal i₀
          rw [Fin.sum_univ_castSucc] at hi₀
          dsimp [p_val, y_star] at hi₀ ⊢
          push_cast
          have h1 : (M i₀ (Fin.last q) : ℝ) * x_star (Fin.last q) =
              (b i₀ : ℝ) - ∑ j : Fin q, (M i₀ j.castSucc : ℝ) * x_star j.castSucc := by
            linarith
          have h2 := congrArg (· / (M i₀ (Fin.last q) : ℝ)) h1
          rw [mul_div_cancel_left₀ _ hpR_nz, sub_div, Finset.sum_div] at h2
          rw [h2]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hy_real : ∀ i : Fin p, (∑ j : Fin q, (M' i j : ℝ) * y_star j) = (b' i : ℝ) := by
          intro i
          have hi := hreal i
          rw [Fin.sum_univ_castSucc, hlast_star] at hi
          dsimp [M', b', y_star] at hi ⊢
          push_cast at hi ⊢
          have hexp : (∑ j : Fin q, ((M i j.castSucc : ℝ) -
              (M i (Fin.last q) : ℝ) / (p_val : ℝ) * (M i₀ j.castSucc : ℝ)) *
                x_star j.castSucc) =
              (∑ j : Fin q, (M i j.castSucc : ℝ) * x_star j.castSucc) -
                (M i (Fin.last q) : ℝ) *
                  (∑ j : Fin q, (M i₀ j.castSucc : ℝ) / (p_val : ℝ) * x_star j.castSucc) := by
            have hterm : ∀ j : Fin q,
                ((M i j.castSucc : ℝ) -
                  (M i (Fin.last q) : ℝ) / (p_val : ℝ) * (M i₀ j.castSucc : ℝ)) *
                    x_star j.castSucc =
                (M i j.castSucc : ℝ) * x_star j.castSucc -
                  (M i (Fin.last q) : ℝ) *
                    ((M i₀ j.castSucc : ℝ) / (p_val : ℝ) * x_star j.castSucc) := by
              intro j; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp]
          have hmul_b : (M i (Fin.last q) : ℝ) * ((b i₀ : ℝ) / (p_val : ℝ) -
              ∑ j : Fin q, (M i₀ j.castSucc : ℝ) / (p_val : ℝ) * x_star j.castSucc) =
              (M i (Fin.last q) : ℝ) / (p_val : ℝ) * (b i₀ : ℝ) -
                (M i (Fin.last q) : ℝ) *
                  ∑ j : Fin q, (M i₀ j.castSucc : ℝ) / (p_val : ℝ) * x_star j.castSucc := by
            ring
          linarith
        let C_sum : ℝ := 1 + ∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ)|
        have hC_gt1 : 1 < C_sum ∨ C_sum = 1 := by
          have h0 : 0 ≤ ∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          by_cases hzero : (∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ)|) = 0
          · right; dsimp [C_sum]; linarith
          · left; dsimp [C_sum]; linarith [lt_of_le_of_ne h0 (Ne.symm hzero)]
        have hC_ge1 : 1 ≤ C_sum := by rcases hC_gt1 with h | h <;> linarith
        have hC_pos : 0 < C_sum := by linarith
        let δ : ℝ := ε / (C_sum + 1)
        have hδ_pos : 0 < δ := by positivity
        have hδ_lt_ε : δ < ε := div_lt_self hε (by linarith)
        obtain ⟨y_Q, hy_eq, hy_close⟩ :=
          rat_solutions_dense_of_real_solution M' b' y_star hy_real hδ_pos
        let q_last : ℚ :=
          b i₀ / p_val - ∑ j : Fin q, (M i₀ j.castSucc / p_val) * y_Q j
        refine ⟨Fin.snoc y_Q q_last, fun i ↦ ?_, Fin.lastCases ?_ (fun j ↦ ?_)⟩
        · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
          simp_rw [Fin.snoc_castSucc]
          have hi := hy_eq i
          dsimp [M', b', q_last] at hi ⊢
          have hexp : (∑ j : Fin q, (M i j.castSucc -
              M i (Fin.last q) / p_val * M i₀ j.castSucc) * y_Q j) =
              (∑ j : Fin q, M i j.castSucc * y_Q j) -
                M i (Fin.last q) * (∑ j : Fin q, (M i₀ j.castSucc / p_val) * y_Q j) := by
            have hterm : ∀ j : Fin q,
                (M i j.castSucc - M i (Fin.last q) / p_val * M i₀ j.castSucc) * y_Q j =
                M i j.castSucc * y_Q j -
                  M i (Fin.last q) * ((M i₀ j.castSucc / p_val) * y_Q j) := by
              intro j; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp] at hi
          have hmul_b : M i (Fin.last q) * (b i₀ / p_val -
              ∑ j : Fin q, M i₀ j.castSucc / p_val * y_Q j) =
              M i (Fin.last q) / p_val * b i₀ -
                M i (Fin.last q) * ∑ j : Fin q, M i₀ j.castSucc / p_val * y_Q j := by
            ring
          linarith
        · rw [Fin.snoc_last, hlast_star]
          dsimp [q_last]
          have hdiff : (((b i₀ / p_val -
              ∑ j : Fin q, (M i₀ j.castSucc / p_val) * y_Q j : ℚ) : ℝ)) -
              ((b i₀ : ℝ) / (p_val : ℝ) -
                ∑ j : Fin q, ((M i₀ j.castSucc / p_val : ℚ) : ℝ) * y_star j) =
              -(∑ j : Fin q, ((M i₀ j.castSucc / p_val : ℚ) : ℝ) *
                  ((y_Q j : ℝ) - y_star j)) := by
            push_cast
            rw [← Finset.sum_neg_distrib]
            have h1 : ∀ j : Fin q,
                -((M i₀ j.castSucc : ℝ) / (p_val : ℝ) * ((y_Q j : ℝ) - y_star j)) =
                (M i₀ j.castSucc : ℝ) / (p_val : ℝ) * y_star j -
                  (M i₀ j.castSucc : ℝ) / (p_val : ℝ) * (y_Q j : ℝ) := by
              intro j; ring
            simp_rw [h1, Finset.sum_sub_distrib]
            ring
          rw [hdiff, abs_neg]
          calc
            |∑ j : Fin q, ((M i₀ j.castSucc / p_val : ℚ) : ℝ) * ((y_Q j : ℝ) - y_star j)|
              ≤ ∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ) * ((y_Q j : ℝ) - y_star j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ)| * δ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (le_of_lt (hy_close j)) (abs_nonneg _)
            _ = (∑ j : Fin q, |((M i₀ j.castSucc / p_val : ℚ) : ℝ)|) * δ := by
                rw [← Finset.sum_mul]
            _ < (C_sum + 1) * δ := by
                refine mul_lt_mul_of_pos_right ?_ hδ_pos
                dsimp [C_sum]; linarith
            _ = ε := by
                dsimp [δ]; field_simp [show (C_sum + 1) ≠ 0 by linarith]
        · rw [Fin.snoc_castSucc]
          exact lt_trans (hy_close j) hδ_lt_ε

/-- **Giri & Kravitz Lemma 3.1 (`exists_rat_maximizer_subtorusFromGenerators`)**: on every
`subtorusFromGenerators u` (`u : Fin ℓ → Fin n → ℤ`, `0 < n`), `subtorusMaxLoneliness` is
attained at a rational parameter vector `α_Q : Fin ℓ → ℚ`. -/
lemma exists_rat_maximizer_subtorusFromGenerators {ℓ n : ℕ} (hn : 0 < n)
    (u : Fin ℓ → Fin n → ℤ) :
    ∃ α_Q : Fin ℓ → ℚ,
      pointLoneliness (fun i : Fin n ↦ ∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) =
        subtorusMaxLoneliness (subtorusFromGenerators u) := by
  classical
  let μ : ℝ := subtorusMaxLoneliness (subtorusFromGenerators u)
  obtain ⟨x₀, ⟨α₀, z₀, hx₀⟩, hml₀, _, hmax₀, _⟩ :=
    exists_mem_attains_loneliness_and_centerDist u
  let y₀ : Fin n → ℝ := fun i ↦ ∑ r : Fin ℓ, α₀ r * (u r i : ℝ)
  have hy₀_mem : y₀ ∈ subtorusFromGenerators u := ⟨α₀, 0, fun i ↦ by simp [y₀]⟩
  have hy₀_pl : pointLoneliness y₀ = μ := by
    have hdist : ∀ i : Fin n, distInt (x₀ i) = distInt (y₀ i) := by
      intro i; rw [hx₀ i]; dsimp [y₀]; rw [distInt_add_int]
    have heq : pointLoneliness x₀ = pointLoneliness y₀ := by
      apply le_antisymm
      · rw [le_pointLoneliness_iff hn]
        intro i; rw [← hdist i]; exact pointLoneliness_le x₀ i
      · rw [le_pointLoneliness_iff hn]
        intro i; rw [hdist i]; exact pointLoneliness_le y₀ i
    dsimp [μ]; rw [← hml₀, heq]
  have hμ_nn : 0 ≤ μ := by
    have h0 : (0 : Fin n → ℝ) ∈ subtorusFromGenerators u := zero_mem_subtorusFromGenerators u
    have hpl0 : pointLoneliness (0 : Fin n → ℝ) = 0 := by
      apply le_antisymm
      · have h := pointLoneliness_le (0 : Fin n → ℝ) ⟨0, hn⟩
        simpa [distInt_zero] using h
      · rw [le_pointLoneliness_iff hn]
        intro i; simp [distInt_zero]
    have hle := hmax₀ 0 h0
    dsimp [μ]
    linarith [hml₀, hpl0]
  have hμ_le_half : μ ≤ 1 / 2 := by
    rw [← hy₀_pl]
    exact (pointLoneliness_le y₀ ⟨0, hn⟩).trans (distInt_le_half _)
  by_cases hμ0 : μ = 0
  · refine ⟨0, ?_⟩
    change pointLoneliness (fun i : Fin n ↦ ∑ r : Fin ℓ, ((0 : ℚ) : ℝ) * (u r i : ℝ)) = μ
    rw [hμ0]
    apply le_antisymm
    · have h := pointLoneliness_le (fun i : Fin n ↦ ∑ r : Fin ℓ, ((0 : ℚ) : ℝ) * (u r i : ℝ)) ⟨0, hn⟩
      simpa [distInt_zero] using h
    · rw [le_pointLoneliness_iff hn]
      intro i; simp [distInt_zero]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    by_cases hμ_half : μ = 1 / 2
    · -- Every coordinate of `y₀` satisfies `distInt (y₀ i) = 1 / 2`, so `2 * y₀ i = 2 * ⌊y₀ i⌋ + 1`.
      have h2y₀ : ∀ i : Fin n,
          (∑ r : Fin ℓ, (((2 * u r i : ℤ) : ℚ) : ℝ) * α₀ r) =
            (((2 * ⌊y₀ i⌋ + 1 : ℤ) : ℚ) : ℝ) := by
        intro i
        have hdi : distInt (y₀ i) = 1 / 2 := by
          apply le_antisymm (distInt_le_half _)
          have h := pointLoneliness_le y₀ i
          linarith [hy₀_pl]
        have hfr : Int.fract (y₀ i) = 1 / 2 := by
          unfold distInt at hdi
          have hf1 := Int.fract_lt_one (y₀ i)
          by_cases hle : Int.fract (y₀ i) ≤ 1 / 2
          · rw [min_eq_left (by linarith)] at hdi; exact hdi
          · push Not at hle; rw [min_eq_right (by linarith)] at hdi; linarith
        have hfl := Int.floor_add_fract (y₀ i)
        have hy_eq : 2 * y₀ i = 2 * (⌊y₀ i⌋ : ℝ) + 1 := by linarith
        dsimp [y₀] at hy_eq
        push_cast
        rw [Finset.mul_sum] at hy_eq
        rw [← hy_eq]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      obtain ⟨α_Q, hα_eq, _⟩ :=
        rat_solutions_dense_of_real_solution
          (fun i r ↦ ((2 * u r i : ℤ) : ℚ))
          (fun i ↦ ((2 * ⌊y₀ i⌋ + 1 : ℤ) : ℚ))
          α₀ h2y₀ (by norm_num : (0 : ℝ) < 1)
      refine ⟨α_Q, ?_⟩
      change pointLoneliness (fun i : Fin n ↦ ∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) = μ
      rw [hμ_half]
      have hhalf_all : ∀ i : Fin n,
          distInt (∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) = 1 / 2 := by
        intro i
        have hi : ((∑ r : Fin ℓ, ((2 * u r i : ℤ) : ℚ) * α_Q r : ℚ) : ℝ) =
            (((2 * ⌊y₀ i⌋ + 1 : ℤ) : ℚ) : ℝ) := by exact_mod_cast hα_eq i
        push_cast at hi
        have hval : (∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) = 1 / 2 + (⌊y₀ i⌋ : ℝ) := by
          have h2 : 2 * (∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) =
              ∑ r : Fin ℓ, 2 * (u r i : ℝ) * (α_Q r : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          linarith
        rw [hval, distInt_add_int]
        have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
          Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
        unfold distInt; rw [hfr]; norm_num
      apply le_antisymm
      · have h := pointLoneliness_le (fun i : Fin n ↦ ∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) ⟨0, hn⟩
        rw [hhalf_all ⟨0, hn⟩] at h; exact h
      · rw [le_pointLoneliness_iff hn]
        intro i; rw [hhalf_all i]
    · -- Generic case `0 < μ < 1 / 2`: encode active & half-integer equalities on `(α, t) ∈ ℝ^{ℓ + 1}`.
      have hμ_lt : μ < 1 / 2 := lt_of_le_of_ne hμ_le_half hμ_half
      let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ distInt (y₀ i) = μ)
      let H : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ distInt (y₀ i) = 1 / 2)
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨i_min, _, hi_min_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ distInt (y₀ i))
      have hi_min_A : i_min ∈ A := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i_min, ?_⟩
        have hpl_def : pointLoneliness y₀ = Finset.univ.inf' hne (fun i ↦ distInt (y₀ i)) := by
          unfold pointLoneliness; simp [hne]
        linarith [hy₀_pl]
      have hex_A : ∀ i : Fin n, ∃ (n_i σ_i : ℤ),
          (i ∈ A → (σ_i = 1 ∨ σ_i = -1) ∧ (σ_i : ℝ) * (y₀ i - (n_i : ℝ)) = μ) := by
        intro i
        by_cases hi : i ∈ A
        · obtain ⟨n_i, σ_i, hσ, heq, _⟩ :=
            distInt_local_linear hμ_pos hμ_lt (Finset.mem_filter.mp hi).2
          exact ⟨n_i, σ_i, fun _ ↦ ⟨hσ, heq⟩⟩
        · exact ⟨0, 1, fun h ↦ False.elim (hi h)⟩
      choose n_vec σ_vec hA_data using hex_A
      let M : Fin n → Fin (ℓ + 1) → ℚ := fun i ↦
        if i ∈ A then Fin.snoc (fun r : Fin ℓ ↦ ((σ_vec i * u r i : ℤ) : ℚ)) (-1)
        else if i ∈ H then Fin.snoc (fun r : Fin ℓ ↦ ((2 * u r i : ℤ) : ℚ)) 0
        else 0
      let b : Fin n → ℚ := fun i ↦
        if i ∈ A then ((σ_vec i * n_vec i : ℤ) : ℚ)
        else if i ∈ H then ((2 * ⌊y₀ i⌋ + 1 : ℤ) : ℚ)
        else 0
      let x_star : Fin (ℓ + 1) → ℝ := Fin.snoc α₀ μ
      have hx_star_sol : ∀ i : Fin n,
          (∑ j : Fin (ℓ + 1), (M i j : ℝ) * x_star j) = (b i : ℝ) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        dsimp [M, b, x_star]
        by_cases hiA : i ∈ A
        · simp only [hiA, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last]
          obtain ⟨_, heq⟩ := hA_data i hiA
          dsimp [y₀] at heq
          push_cast
          have h1 : (∑ j : Fin ℓ, (σ_vec i : ℝ) * (u j i : ℝ) * α₀ j) =
              (σ_vec i : ℝ) * (∑ j : Fin ℓ, α₀ j * (u j i : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        · by_cases hiH : i ∈ H
          · simp only [hiA, hiH, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last]
            have hdi : distInt (y₀ i) = 1 / 2 := (Finset.mem_filter.mp hiH).2
            have hfr : Int.fract (y₀ i) = 1 / 2 := by
              unfold distInt at hdi
              have hf1 := Int.fract_lt_one (y₀ i)
              by_cases hle : Int.fract (y₀ i) ≤ 1 / 2
              · rw [min_eq_left (by linarith)] at hdi; exact hdi
              · push Not at hle; rw [min_eq_right (by linarith)] at hdi; linarith
            have hfl := Int.floor_add_fract (y₀ i)
            have hy_eq : 2 * y₀ i = 2 * (⌊y₀ i⌋ : ℝ) + 1 := by linarith
            dsimp [y₀] at hy_eq
            push_cast
            have h1 : (∑ j : Fin ℓ, 2 * (u j i : ℝ) * α₀ j) =
                2 * (∑ j : Fin ℓ, α₀ j * (u j i : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            linarith
          · simp [hiA, hiH]
      -- Neighborhood radius `η > 0` around `x_star = (α₀, μ)`.
      let U_sum : ℝ := 1 + ∑ r : Fin ℓ, ∑ i : Fin n, |(u r i : ℝ)|
      have hU_pos : 0 < U_sum := by
        have h0 : 0 ≤ ∑ r : Fin ℓ, ∑ i : Fin n, |(u r i : ℝ)| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp [U_sum]; linarith
      let gap : Fin n → ℝ := fun i ↦
        if i ∈ A ∨ i ∈ H then min μ (1 / 2 - μ) else distInt (y₀ i) - μ
      have hgap_pos : ∀ i : Fin n, 0 < gap i := by
        intro i; dsimp [gap]
        split_ifs with hAH
        · exact lt_min hμ_pos (by linarith)
        · push Not at hAH
          have hge : μ ≤ distInt (y₀ i) := by
            rw [← hy₀_pl]; exact pointLoneliness_le y₀ i
          have hne_μ : distInt (y₀ i) ≠ μ := fun h ↦
            hAH.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hgt := lt_of_le_of_ne hge (Ne.symm hne_μ)
          linarith
      let g_min : ℝ := Finset.univ.inf' hne gap
      have hg_pos : 0 < g_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hgap_pos i
      let η : ℝ := g_min / (4 * U_sum)
      have hη_pos : 0 < η := by positivity
      -- Key local-exactness property: any real solution `x` of `M x = b` within `η` of `x_star`
      -- satisfies `pointLoneliness (y_x) = x (Fin.last ℓ) ≤ μ`.
      have hlocal_pl : ∀ x : Fin (ℓ + 1) → ℝ,
          (∀ i : Fin n, (∑ j : Fin (ℓ + 1), (M i j : ℝ) * x j) = (b i : ℝ)) →
          (∀ j : Fin (ℓ + 1), |x j - x_star j| < η) →
          pointLoneliness (fun i : Fin n ↦ ∑ r : Fin ℓ, x r.castSucc * (u r i : ℝ)) =
            x (Fin.last ℓ) ∧ x (Fin.last ℓ) ≤ μ := by
        intro x hsol hclose
        let y_x : Fin n → ℝ := fun i ↦ ∑ r : Fin ℓ, x r.castSucc * (u r i : ℝ)
        let t_x : ℝ := x (Fin.last ℓ)
        have hU_ge1 : 1 ≤ U_sum := by
          have h0 : 0 ≤ ∑ r : Fin ℓ, ∑ i : Fin n, |(u r i : ℝ)| :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          dsimp [U_sum]; linarith
        have hη_le_g4 : η ≤ g_min / 4 := by
          dsimp [η]
          have h4U : 4 ≤ 4 * U_sum := by linarith
          exact div_le_div_of_nonneg_left (le_of_lt hg_pos) (by norm_num) h4U
        have ht_close : |t_x - μ| < g_min / 4 := by
          have h1 := hclose (Fin.last ℓ)
          dsimp [t_x, x_star] at h1
          rw [Fin.snoc_last] at h1
          exact lt_of_lt_of_le h1 hη_le_g4
        have hg_le_min : g_min ≤ min μ (1 / 2 - μ) := by
          have h : g_min ≤ gap i_min := Finset.inf'_le gap (Finset.mem_univ i_min)
          have hgap_eq : gap i_min = min μ (1 / 2 - μ) := by simp [gap, hi_min_A]
          rwa [hgap_eq] at h
        have hg_le_μ : g_min ≤ μ := le_trans hg_le_min (min_le_left _ _)
        have hg_le_half : g_min ≤ 1 / 2 - μ := le_trans hg_le_min (min_le_right _ _)
        have ht_pos : 0 < t_x := by
          have hlo := (abs_lt.mp ht_close).1; linarith
        have ht_lt_half : t_x < 1 / 2 := by
          have hhi := (abs_lt.mp ht_close).2; linarith
        have hy_diff : ∀ i : Fin n, |y_x i - y₀ i| < g_min / 4 := by
          intro i
          have hsub : y_x i - y₀ i = ∑ r : Fin ℓ, (x r.castSucc - α₀ r) * (u r i : ℝ) := by
            dsimp [y_x, y₀]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hsub]
          calc
            |∑ r : Fin ℓ, (x r.castSucc - α₀ r) * (u r i : ℝ)|
              ≤ ∑ r : Fin ℓ, |(x r.castSucc - α₀ r) * (u r i : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin ℓ, η * |(u r i : ℝ)| := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                rw [abs_mul]
                have hr := hclose r.castSucc
                dsimp [x_star] at hr; rw [Fin.snoc_castSucc] at hr
                exact mul_le_mul_of_nonneg_right (le_of_lt hr) (abs_nonneg _)
            _ = η * (∑ r : Fin ℓ, |(u r i : ℝ)|) := by rw [← Finset.mul_sum]
            _ < η * U_sum := by
                refine mul_lt_mul_of_pos_left ?_ hη_pos
                have hle : (∑ r : Fin ℓ, |(u r i : ℝ)|) ≤
                    ∑ r : Fin ℓ, ∑ i' : Fin n, |(u r i' : ℝ)| := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  exact Finset.single_le_sum (fun i' _ ↦ abs_nonneg (u r i' : ℝ))
                    (Finset.mem_univ i)
                dsimp [U_sum]; linarith
            _ = g_min / 4 := by
                dsimp [η]; field_simp [ne_of_gt hU_pos]
        have hdist_A : ∀ i ∈ A, distInt (y_x i) = t_x := by
          intro i hiA
          have hi := hsol i
          rw [Fin.sum_univ_castSucc] at hi
          simp only [M, b, hiA, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last] at hi
          push_cast at hi
          have hsum_σ : (∑ j : Fin ℓ, (σ_vec i : ℝ) * (u j i : ℝ) * x j.castSucc) =
              (σ_vec i : ℝ) * y_x i := by
            dsimp [y_x]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_σ] at hi
          obtain ⟨hσ, _⟩ := hA_data i hiA
          rcases hσ with h1 | hm1
          · rw [h1] at hi; push_cast at hi
            have hy_eq : y_x i = t_x + (n_vec i : ℝ) := by dsimp [t_x]; linarith
            rw [hy_eq, distInt_add_int]
            have hfr : Int.fract t_x = t_x :=
              Int.fract_eq_iff.mpr ⟨le_of_lt ht_pos, by linarith, ⟨0, by push_cast; ring⟩⟩
            unfold distInt; rw [hfr, min_eq_left (by linarith)]
          · rw [hm1] at hi; push_cast at hi
            have hy_eq : y_x i = -t_x + (n_vec i : ℝ) := by dsimp [t_x]; linarith
            rw [hy_eq, distInt_add_int, distInt_neg]
            have hfr : Int.fract t_x = t_x :=
              Int.fract_eq_iff.mpr ⟨le_of_lt ht_pos, by linarith, ⟨0, by push_cast; ring⟩⟩
            unfold distInt; rw [hfr, min_eq_left (by linarith)]
        have hdist_ge : ∀ i : Fin n, t_x ≤ distInt (y_x i) := by
          intro i
          by_cases hiA : i ∈ A
          · rw [hdist_A i hiA]
          · by_cases hiH : i ∈ H
            · have hi := hsol i
              rw [Fin.sum_univ_castSucc] at hi
              simp only [M, b, hiA, hiH, ↓reduceIte, Fin.snoc_castSucc, Fin.snoc_last] at hi
              push_cast at hi
              have h2y : (∑ j : Fin ℓ, 2 * (u j i : ℝ) * x j.castSucc) = 2 * y_x i := by
                dsimp [y_x]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h2y] at hi
              have hy_eq : y_x i = 1 / 2 + (⌊y₀ i⌋ : ℝ) := by linarith
              rw [hy_eq, distInt_add_int]
              have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
                Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
              have hd_half : distInt (1 / 2 : ℝ) = 1 / 2 := by
                unfold distInt; rw [hfr]; norm_num
              rw [hd_half]
              exact le_of_lt ht_lt_half
            · have hg_i : g_min ≤ distInt (y₀ i) - μ := by
                have h : g_min ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
                have hgap_eq : gap i = distInt (y₀ i) - μ := by simp [gap, hiA, hiH]
                rwa [hgap_eq] at h
              have hlip := abs_distInt_sub_distInt_le (y_x i) (y₀ i)
              have hlo := (abs_le.mp hlip).1
              have hyd := hy_diff i
              have htc := (abs_lt.mp ht_close).2
              linarith
        have hpl_eq : pointLoneliness y_x = t_x := by
          apply le_antisymm
          · have h := pointLoneliness_le y_x i_min
            rw [hdist_A i_min hi_min_A] at h; exact h
          · exact (le_pointLoneliness_iff hn).mpr hdist_ge
        refine ⟨hpl_eq, ?_⟩
        have hy_mem : y_x ∈ subtorusFromGenerators u :=
          ⟨fun r ↦ x r.castSucc, 0, fun i ↦ by simp [y_x]⟩
        have hle_max := hmax₀ y_x hy_mem
        dsimp [μ, t_x] at hpl_eq ⊢
        linarith [hml₀]
      -- Obtain a rational solution `x_Q` within `η` of `x_star`.
      obtain ⟨x_Q, hx_Q_sol, hx_Q_close⟩ :=
        rat_solutions_dense_of_real_solution M b x_star hx_star_sol hη_pos
      have hx_Q_real : ∀ i : Fin n,
          (∑ j : Fin (ℓ + 1), (M i j : ℝ) * (x_Q j : ℝ)) = (b i : ℝ) := by
        intro i; exact_mod_cast hx_Q_sol i
      obtain ⟨hpl_Q, hle_μ⟩ := hlocal_pl (fun j ↦ (x_Q j : ℝ)) hx_Q_real hx_Q_close
      -- Also `2 • x_star - x_Q` solves `M x = b` within `η` of `x_star`, forcing `x_Q (last) ≥ μ`!
      let x_refl : Fin (ℓ + 1) → ℝ := fun j ↦ 2 * x_star j - (x_Q j : ℝ)
      have hrefl_sol : ∀ i : Fin n,
          (∑ j : Fin (ℓ + 1), (M i j : ℝ) * x_refl j) = (b i : ℝ) := by
        intro i
        have h1 : ∀ j : Fin (ℓ + 1), (M i j : ℝ) * x_refl j =
            2 * ((M i j : ℝ) * x_star j) - (M i j : ℝ) * (x_Q j : ℝ) := by
          intro j; dsimp [x_refl]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hx_star_sol i, hx_Q_real i]
        ring
      have hrefl_close : ∀ j : Fin (ℓ + 1), |x_refl j - x_star j| < η := by
        intro j
        have hdiff : x_refl j - x_star j = -((x_Q j : ℝ) - x_star j) := by dsimp [x_refl]; ring
        rw [hdiff, abs_neg]
        exact hx_Q_close j
      obtain ⟨_, hrefl_le⟩ := hlocal_pl x_refl hrefl_sol hrefl_close
      have ht_eq_μ : (x_Q (Fin.last ℓ) : ℝ) = μ := by
        dsimp [x_refl, x_star] at hrefl_le
        rw [Fin.snoc_last] at hrefl_le
        linarith
      refine ⟨fun r ↦ x_Q r.castSucc, ?_⟩
      rw [hpl_Q, ht_eq_μ]

/-- **`2`-Dimensional Subtorus Slicing (`S_ℓ(𝕋^n) ⊆ S_2(𝕋^n)` for all `2 ≤ ℓ ≤ n`)**:
every proper `ℓ`-dimensional subtorus `W ⊆ (ℝ/ℤ)^n` (`2 ≤ ℓ`) contains a `2`-dimensional proper
subtorus `T' ⊆ W` passing through a rational loneliness maximizer of `W`, so `D(T') = D(W)`. -/
theorem lonelyRunnerSpectrum_ge_two_subset_two {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    lonelyRunnerSpectrum ℓ n ⊆ lonelyRunnerSpectrum 2 n := by
  rintro d ⟨W, ⟨u, hli_u, hW_eq⟩, hprop_W, hd_eq⟩
  subst hW_eq
  subst hd_eq
  have hn_pos : 0 < n := by omega
  have hdim_W : IsSubtorusOfDim ℓ n (subtorusFromGenerators u) := ⟨u, hli_u, rfl⟩
  obtain ⟨α_Q, hα_Q_att⟩ := exists_rat_maximizer_subtorusFromGenerators hn_pos u
  -- Clear common positive denominator `Q₀` of `α_Q : Fin ℓ → ℚ`.
  let Q₀ : ℕ := ∏ r : Fin ℓ, (α_Q r).den
  have hQ₀_pos : 0 < Q₀ := Finset.prod_pos fun r _ ↦ (α_Q r).pos
  have hQ₀R_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  let p_vec : Fin ℓ → ℤ := fun r ↦
    (α_Q r).num * ((∏ s ∈ Finset.univ.erase r, (α_Q s).den : ℕ) : ℤ)
  have hp_eq : ∀ r : Fin ℓ, (α_Q r : ℝ) = (p_vec r : ℝ) / (Q₀ : ℝ) := by
    intro r
    have hQ_split : Q₀ = (α_Q r).den * (∏ s ∈ Finset.univ.erase r, (α_Q s).den) := by
      dsimp [Q₀]
      exact (Finset.mul_prod_erase Finset.univ (fun s ↦ (α_Q s).den) (Finset.mem_univ r)).symm
    have hden_pos : (0 : ℝ) < ((α_Q r).den : ℝ) := by exact_mod_cast (α_Q r).pos
    dsimp [p_vec]
    rw [hQ_split, Rat.cast_def]
    push_cast
    field_simp [ne_of_gt hden_pos, ne_of_gt hQ₀R_pos]
  let w₀ : Fin n → ℤ := fun i ↦ ∑ r : Fin ℓ, p_vec r * u r i
  -- Since `W` is proper, `subtorusMaxLoneliness W > 0`, so every coordinate of `w₀` is nonzero!
  have hμ_pos : 0 < subtorusMaxLoneliness (subtorusFromGenerators u) := by
    rcases hprop_W with ⟨x, hx, hx_pos⟩
    obtain ⟨x_m, _, hml_eq, _, hmax, _⟩ := exists_mem_attains_loneliness_and_centerDist u
    have hpl_x_pos : 0 < pointLoneliness x := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ distInt (x j))
      unfold pointLoneliness
      simp only [hne, ↓reduceDIte, hi_eq]
      exact hx_pos i
    rw [← hml_eq]
    exact lt_of_lt_of_le hpl_x_pos (hmax x hx)
  have hw₀_nz : ∀ i : Fin n, w₀ i ≠ 0 := by
    intro i hw0
    have hcoord0 : (∑ r : Fin ℓ, (α_Q r : ℝ) * (u r i : ℝ)) = 0 := by
      simp_rw [hp_eq]
      have h1 : (∑ r : Fin ℓ, ((p_vec r : ℝ) / (Q₀ : ℝ)) * (u r i : ℝ)) =
          ((w₀ i : ℤ) : ℝ) / (Q₀ : ℝ) := by
        dsimp [w₀]; push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, hw0]; simp
    have hle := pointLoneliness_le (fun j : Fin n ↦ ∑ r : Fin ℓ, (α_Q r : ℝ) * (u r j : ℝ)) i
    rw [hα_Q_att, hcoord0, distInt_zero] at hle
    linarith
  -- Pick a row `u r₁` of `u` not `ℝ`-proportional to `w₀` (possible since `ℓ ≥ 2` and `u` is LI).
  have hex_r₁ : ∃ r₁ : Fin ℓ,
      LinearIndependent ℝ (![(fun i : Fin n ↦ (w₀ i : ℝ)), (fun i : Fin n ↦ (u r₁ i : ℝ))]) := by
    by_contra hno
    push Not at hno
    -- If no `u r` is LI with `w₀`, every `u r` is a scalar multiple of `w₀`, contradicting `ℓ ≥ 2`!
    have hprop_all : ∀ r : Fin ℓ, ∃ c : ℝ, ∀ i : Fin n, (u r i : ℝ) = c * (w₀ i : ℝ) := by
      intro r
      have hnot := hno r
      rw [Fintype.linearIndependent_iff] at hnot
      push Not at hnot
      rcases hnot with ⟨g, hg, k, hgk⟩
      have hg1_nz : g 1 ≠ 0 := by
        intro hg1
        fin_cases k
        · have hi0 := congrArg (fun f : Fin n → ℝ ↦ f ⟨0, hn_pos⟩) hg
          rw [Fin.sum_univ_two] at hi0
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hg1, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply] at hi0
          exact hgk ((mul_eq_zero.mp hi0).resolve_right
            (Int.cast_ne_zero.mpr (hw₀_nz ⟨0, hn_pos⟩)))
        · exact hgk hg1
      refine ⟨-(g 0 / g 1), fun i ↦ ?_⟩
      have hi := congrArg (fun f : Fin n → ℝ ↦ f i) hg
      rw [Fin.sum_univ_two] at hi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have h1 : g 1 * (u r i : ℝ) = -(g 0 * (w₀ i : ℝ)) := by linarith
      have h2 := congrArg (· / g 1) h1
      rw [mul_div_cancel_left₀ _ hg1_nz] at h2
      rw [h2]; ring
    choose c_vec hc_vec using hprop_all
    let r_a : Fin ℓ := ⟨0, by omega⟩
    let r_b : Fin ℓ := ⟨1, by omega⟩
    have hr_ne : r_a ≠ r_b := by simp [r_a, r_b]
    by_cases hcb0 : c_vec r_b = 0
    · have hu_b0 : (fun i : Fin n ↦ (u r_b i : ℝ)) = 0 := by
        ext i; rw [hc_vec r_b i, hcb0, zero_mul]; rfl
      exact hli_u.ne_zero r_b hu_b0
    · let g_dep : Fin ℓ → ℝ := fun r ↦
        if r = r_a then 1 else if r = r_b then -(c_vec r_a / c_vec r_b) else 0
      have hsum0 : (∑ r : Fin ℓ, g_dep r • (fun i : Fin n ↦ (u r i : ℝ))) = 0 := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsplit : (∑ r : Fin ℓ, g_dep r * (u r i : ℝ)) =
            g_dep r_a * (u r_a i : ℝ) + g_dep r_b * (u r_b i : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r_a)]
          have hmem_b : r_b ∈ Finset.univ.erase r_a :=
            Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r_b⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase r_a) _ hmem_b]
          have hrest0 : (∑ r ∈ (Finset.univ.erase r_a).erase r_b, g_dep r * (u r i : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hne_b : r ≠ r_b := (Finset.mem_erase.mp hr).1
            have hne_a : r ≠ r_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [g_dep, hne_a, hne_b]
          rw [hrest0, add_zero]
        rw [hsplit]
        dsimp [g_dep]
        simp only [↓reduceIte, hr_ne.symm]
        rw [hc_vec r_a i, hc_vec r_b i]
        field_simp [hcb0]
        ring
      have hga0 := Fintype.linearIndependent_iff.mp hli_u g_dep hsum0 r_a
      simp [g_dep] at hga0
  rcases hex_r₁ with ⟨r₁, hli_2⟩
  let u₂ : Fin 2 → Fin n → ℤ := ![w₀, u r₁]
  have hli_u₂ : LinearIndependent ℝ (fun s : Fin 2 ↦ fun i : Fin n ↦ (u₂ s i : ℝ)) := by
    convert hli_2 using 1
    ext s i; fin_cases s <;> rfl
  have hdim₂ : IsSubtorusOfDim 2 n (subtorusFromGenerators u₂) := ⟨u₂, hli_u₂, rfl⟩
  have hprop₂ : IsProperSubtorus (subtorusFromGenerators u₂) := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro i; exact ⟨0, hw₀_nz i⟩
  refine ⟨subtorusFromGenerators u₂, hdim₂, hprop₂, ?_⟩
  rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim_W,
    subtorusCenterDist_eq_half_sub_maxLoneliness hdim₂]
  suffices hml_eq :
      subtorusMaxLoneliness (subtorusFromGenerators u₂) =
        subtorusMaxLoneliness (subtorusFromGenerators u) by
    rw [hml_eq]
  have hsub : subtorusFromGenerators u₂ ⊆ subtorusFromGenerators u := by
    intro x ⟨β, z, hx⟩
    refine ⟨fun r ↦ β 0 * (p_vec r : ℝ) + (if r = r₁ then β 1 else 0), z, fun i ↦ ?_⟩
    rw [hx i, Fin.sum_univ_two]
    dsimp [u₂, w₀]
    push_cast
    have h1 : (∑ r : Fin ℓ, (β 0 * (p_vec r : ℝ) + (if r = r₁ then β 1 else 0)) * (u r i : ℝ)) =
        β 0 * (∑ r : Fin ℓ, (p_vec r : ℝ) * (u r i : ℝ)) +
          ∑ r : Fin ℓ, (if r = r₁ then β 1 else 0) * (u r i : ℝ) := by
      have hterm : ∀ r : Fin ℓ,
          (β 0 * (p_vec r : ℝ) + (if r = r₁ then β 1 else 0)) * (u r i : ℝ) =
          β 0 * ((p_vec r : ℝ) * (u r i : ℝ)) +
            (if r = r₁ then β 1 else 0) * (u r i : ℝ) := by
        intro r; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hite_sum : (∑ r : Fin ℓ, (if r = r₁ then β 1 else 0) * (u r i : ℝ)) =
        β 1 * (u r₁ i : ℝ) := by
      simp [ite_mul]
    rw [h1, hite_sum]
  apply le_antisymm
  · obtain ⟨x₂, hx₂, hml₂, _, _, _⟩ := exists_mem_attains_loneliness_and_centerDist u₂
    obtain ⟨x_W, _, hml_W, _, hmax_W, _⟩ := exists_mem_attains_loneliness_and_centerDist u
    rw [← hml₂, ← hml_W]
    exact hmax_W x₂ (hsub hx₂)
  · obtain ⟨x₂, _, hml₂, _, hmax₂, _⟩ := exists_mem_attains_loneliness_and_centerDist u₂
    rw [← hα_Q_att, ← hml₂]
    refine hmax₂ _ ?_
    refine ⟨![1 / (Q₀ : ℝ), 0], 0, fun i ↦ ?_⟩
    rw [Fin.sum_univ_two]
    dsimp [u₂, w₀]
    simp_rw [hp_eq]
    push_cast
    rw [Finset.mul_sum]
    simp only [zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Giri & Kravitz Theorem 1.4 (Upper Inclusion for General `n ≥ 2`)**:
`acc(S_1(𝕋^n)) ⊆ S_2(𝕋^n)`. -/
theorem accPt_lonelyRunnerSpectrum_one_subset_two {n : ℕ} (hn : 2 ≤ n) :
    {d : ℝ | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 n))} ⊆
      lonelyRunnerSpectrum 2 n := by
  intro d hd
  obtain ⟨ℓ, hℓ2, _, W, hdim, hprop, hd_eq⟩ := exists_higher_subtorus_of_accPt_one hn hd
  exact lonelyRunnerSpectrum_ge_two_subset_two hℓ2 hn ⟨W, hdim, hprop, hd_eq.symm⟩

/-- **Giri & Kravitz Theorem 1.4 at `n = 5`**:
`acc(S_1(𝕋^5)) ⊆ S_2(𝕋^5)`. -/
theorem accPt_lonelyRunnerSpectrum_one_five_subset_two :
    {d : ℝ | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 5))} ⊆
      lonelyRunnerSpectrum 2 5 :=
  accPt_lonelyRunnerSpectrum_one_subset_two (by decide : 2 ≤ 5)

end TruthMines.LonelyRunnerCodimensionThree
