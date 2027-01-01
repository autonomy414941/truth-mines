module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionThree.CodimensionThreeCollapse

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Closed-Form `B_2`-Extension Loneliness Formulas and the Sharp One-Shifted Three-Runner Theorem

Building blocks for the complete classification of proper no-free-coordinate `2`-dimensional
subtori of `(ℝ/ℤ)^5` with `ML(U) < 1 / 4` (`D(U) > 1 / 4`) and full dimension-stabilization of
codimension-`3` Lonely Runner spectra across all `n ≥ 4`:

1. **`subtorusMaxLoneliness_fourRunner_one_two_three_fourMul`**: for every integer `s ≥ 1`, the
   `1`-dimensional `4`-runner subtorus `T_{(1, 2, 3, 4s)} ⊆ (ℝ/ℤ)^4` satisfies
   `ML(T_{(1, 2, 3, 4s)}) = s / (4s + 1)` and `D(T_{(1, 2, 3, 4s)}) = (2s + 1) / (8s + 2) ∈ S_1(𝕋^4)`.
2. **`subtorusMaxLoneliness_b2ExtSubtorus`**: for every `(a, b) ∈ ℤ^2 \ {(0, 0)}`, the
   `2`-dimensional `B_2`-extension subtorus
   `U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(aX + bY))} ⊆ (ℝ/ℤ)^5` is proper with no free coordinate
   and satisfies the exact closed-form identity
   `ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1) = ML(T_{(1, 2, 3, 4 s(a, b))})`, where
   `s(a, b) = max(|3a - 2b|, |3a - b|, |a + b|, |2b - a|) ≥ 2`, hence
   `D(U_{a, b}) ∈ S_1(𝕋^4)`.
3. **`exists_b2ExtIndex_eq` & `subtorusMaxLoneliness_b2Ext_set_eq`**: surjectivity of `b2ExtIndex`
   onto `{k : ℤ | 2 ≤ k}`, showing that the set of maximum loneliness values across the
   `B_2`-extension family is `{k / (4k + 1) : k ≥ 2}`.
4. **`one_shifted_three_runner_quarter_iff` & `one_shifted_three_runner_rat_iff`**: for every
   coprime triple of positive integers `(v₀, v₁, v₂)` and every real shift `θ ∈ ℝ`, there exists
   `t ∈ ℝ` with `distInt(v₀ t) ≥ 1 / 4`, `distInt(v₁ t) ≥ 1 / 4`, and `distInt(v₂ t + θ) ≥ 1 / 4`
   **if and only if** `(v₀, v₁, v₂, θ)` avoids the exceptional window `v₂ = 1`,
   `{v₀, v₁} = {1, 4m}` (`m ≥ 1`), and `distInt(θ - 1 / 2) < 1 / (16m)`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

open scoped BigOperators
open Module

/-! ### Section 1: Exact Closed-Form Loneliness of `T_{(1, 2, 3, 4s)}` and `U_{a, b}` -/

/-- The `1`-dimensional `4`-runner subtorus `T_{(1, 2, 3, 4s)} ⊆ (ℝ/ℤ)^4`. -/
def fourRunnerOneTwoThreeFourMul (s : ℤ) : Set (Fin 4 → ℝ) :=
  subtorusFromGenerators ![![1, 2, 3, 4 * s]]

lemma isSubtorusOfDim_fourRunnerOneTwoThreeFourMul (s : ℤ) :
    IsSubtorusOfDim 1 4 (fourRunnerOneTwoThreeFourMul s) := by
  refine ⟨![![1, 2, 3, 4 * s]], ?_, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  fin_cases r
  have h0 := congrArg (fun f ↦ f (0 : Fin 4)) hg
  simp at h0
  exact h0

lemma isProperSubtorus_fourRunnerOneTwoThreeFourMul {s : ℤ} (hs : 1 ≤ s) :
    IsProperSubtorus (fourRunnerOneTwoThreeFourMul s) := by
  unfold fourRunnerOneTwoThreeFourMul
  rw [isProperSubtorus_subtorusFromGenerators_iff]
  intro j
  refine ⟨0, ?_⟩
  fin_cases j <;> (simp; try omega)

/-- At `δ = s / (4s + 1)` (`s ≥ 1`), `distInt (k * δ) ≥ δ` holds for every `k ∈ {±1, ±2, ±3, ±4s}`. -/
lemma le_distInt_mul_fourRunner_threshold {s : ℤ} (hs : 1 ≤ s) :
    let δ : ℝ := (s : ℝ) / (4 * (s : ℝ) + 1)
    δ ≤ distInt δ ∧ δ ≤ distInt (2 * δ) ∧ δ ≤ distInt (3 * δ) ∧
      δ ≤ distInt ((4 * (s : ℝ)) * δ) := by
  intro δ
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : (0 : ℝ) < 4 * (s : ℝ) + 1 := by linarith
  have hδ_pos : 0 < δ := div_pos (by linarith) hden
  have hδ_lt_q : δ < 1 / 4 := by
    dsimp [δ]; rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  have hδ_ge_fifth : 1 / 5 ≤ δ := by
    dsimp [δ]; rw [div_le_div_iff₀ (by norm_num) hden]; linarith
  have hd1 : distInt δ = δ := by
    simp only [distInt_eq_fract]
    have hfr : Int.fract δ = δ :=
      Int.fract_eq_iff.mpr ⟨le_of_lt hδ_pos, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr]; exact min_eq_left (by linarith)
  have hd2 : distInt (2 * δ) = 2 * δ := by
    simp only [distInt_eq_fract]
    have hfr : Int.fract (2 * δ) = 2 * δ :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr]; exact min_eq_left (by linarith)
  have hd3 : distInt (3 * δ) = 1 - 3 * δ := by
    simp only [distInt_eq_fract]
    have hfr : Int.fract (3 * δ) = 3 * δ :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr]; exact min_eq_right (by linarith)
  have hd4 : distInt ((4 * (s : ℝ)) * δ) = δ := by
    have heq : (4 * (s : ℝ)) * δ = -δ + (s : ℝ) := by
      dsimp [δ]; field_simp [ne_of_gt hden]; ring
    rw [heq, distInt_add_int, distInt_neg, hd1]
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  rw [hd3]
  have h4 : 4 * δ < 1 := by linarith
  linarith

/-- **Exact Maximum Loneliness and View-Obstruction Distance of `T_{(1, 2, 3, 4s)}` (`s ≥ 1`)**:
`ML(T_{(1, 2, 3, 4s)}) = s / (4s + 1)` and `D(T_{(1, 2, 3, 4s)}) = 1 / 2 - s / (4s + 1) ∈ S_1(𝕋^4)`. -/
theorem subtorusMaxLoneliness_fourRunner_one_two_three_fourMul {s : ℤ} (hs : 1 ≤ s) :
    let δ : ℝ := (s : ℝ) / (4 * (s : ℝ) + 1)
    subtorusMaxLoneliness (fourRunnerOneTwoThreeFourMul s) = δ ∧
      subtorusCenterDist (fourRunnerOneTwoThreeFourMul s) = 1 / 2 - δ ∧
      (1 / 2 - δ) ∈ lonelyRunnerSpectrum 1 4 := by
  intro δ
  have hdim := isSubtorusOfDim_fourRunnerOneTwoThreeFourMul s
  have hprop := isProperSubtorus_fourRunnerOneTwoThreeFourMul hs
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hden : (0 : ℝ) < 4 * (s : ℝ) + 1 := by linarith
  have hδ_pos : 0 < δ := div_pos (by linarith) hden
  have hδ_lt_q : δ < 1 / 4 := by
    dsimp [δ]; rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  have hδ_ge_fifth : 1 / 5 ≤ δ := by
    dsimp [δ]; rw [div_le_div_iff₀ (by norm_num) hden]; linarith
  have hml : subtorusMaxLoneliness (fourRunnerOneTwoThreeFourMul s) = δ := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist ![![1, 2, 3, 4 * s]] with
        ⟨x, hx, hml_x, _, _, _⟩
      change pointLoneliness x = subtorusMaxLoneliness (fourRunnerOneTwoThreeFourMul s) at hml_x
      rw [← hml_x]
      by_contra hgt
      replace hgt : δ < pointLoneliness x := not_le.mp hgt
      rcases hx with ⟨α, z, hxz⟩
      let t₀ : ℝ := Int.fract (α 0)
      let t : ℝ := if t₀ ≤ 1 / 2 then t₀ else 1 - t₀
      have ht0 : 0 ≤ t := by
        dsimp [t]; split_ifs with h
        · exact Int.fract_nonneg _
        · linarith [Int.fract_lt_one (α 0)]
      have ht_half : t ≤ 1 / 2 := by
        dsimp [t]; split_ifs with h <;> linarith
      have hdist_mul : ∀ k : ℤ, distInt ((k : ℝ) * t) = distInt (α 0 * (k : ℝ) + 0) := by
        intro k
        have h0 : distInt (α 0 * (k : ℝ) + 0) = distInt ((k : ℝ) * t₀) := by
          have heq : α 0 * (k : ℝ) + 0 = (k : ℝ) * t₀ + ((⌊α 0⌋ * k : ℤ) : ℝ) := by
            dsimp [t₀]; push_cast; linarith [congrArg (· * (k : ℝ)) (Int.floor_add_fract (α 0))]
          rw [heq, distInt_add_int]
        rw [h0]
        dsimp [t]
        split_ifs with h
        · rfl
        · have heq : (k : ℝ) * (1 - t₀) = -((k : ℝ) * t₀) + (k : ℝ) := by ring
          rw [heq, distInt_add_int, distInt_neg]
      have hx_dist : ∀ (i : Fin 4) (k : ℤ),
          ((![1, 2, 3, 4 * s] : Fin 4 → ℤ) i) = k → δ < distInt ((k : ℝ) * t) := by
        intro i k hik
        have hi := lt_of_lt_of_le hgt (pointLoneliness_le x i)
        have hxi : x i = α 0 * (k : ℝ) + (z i : ℝ) := by
          rw [hxz i, Fin.sum_univ_one]
          simp [hik]
        rw [hxi, distInt_add_int] at hi
        have h1 := hdist_mul k
        rw [add_zero] at h1
        rwa [h1]
      have hd1 : δ < distInt ((1 : ℤ) * t) := hx_dist 0 1 rfl
      have hd2 : δ < distInt ((2 : ℤ) * t) := hx_dist 1 2 rfl
      have hd3 : δ < distInt ((3 : ℤ) * t) := hx_dist 2 3 rfl
      have hd4 : δ < distInt (((4 * s : ℤ) : ℝ) * t) := hx_dist 3 (4 * s) rfl
      have ht_gt : δ < t := by
        have hle := distInt_le_abs_sub_int (((1 : ℤ) : ℝ) * t) 0
        have habs : |((1 : ℤ) : ℝ) * t - ((0 : ℤ) : ℝ)| = t := by
          push_cast; rw [sub_zero, one_mul, abs_of_nonneg ht0]
        linarith
      have h2t_lt : 2 * t < 1 - δ := by
        have hle := distInt_le_abs_sub_int (((2 : ℤ) : ℝ) * t) 1
        have habs : |((2 : ℤ) : ℝ) * t - ((1 : ℤ) : ℝ)| = 1 - 2 * t := by
          push_cast; rw [abs_of_nonpos (by linarith)]; ring
        linarith
      have h3t_lt : 3 * t < 1 - δ := by
        have h3_hi : 3 * t < 1 + δ := by linarith
        by_contra hge
        have hge' : 1 - δ ≤ 3 * t := not_lt.mp hge
        have hle := distInt_le_abs_sub_int (((3 : ℤ) : ℝ) * t) 1
        have habs : |((3 : ℤ) : ℝ) * t - ((1 : ℤ) : ℝ)| ≤ δ := by
          push_cast; rw [abs_le]; constructor <;> linarith
        linarith
      have h4t_abs : |4 * t - 1| < 1 - 4 * δ := by
        rw [abs_lt]
        constructor <;> linarith
      have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
      have h4st_abs : |(((4 * s : ℤ) : ℝ) * t) - (s : ℝ)| < δ := by
        have heq : |(((4 * s : ℤ) : ℝ) * t) - (s : ℝ)| = (s : ℝ) * |4 * t - 1| := by
          push_cast
          have : 4 * (s : ℝ) * t - (s : ℝ) = (s : ℝ) * (4 * t - 1) := by ring
          rw [this, abs_mul, abs_of_pos hs_pos]
        have hprod : (s : ℝ) * (1 - 4 * δ) = δ := by
          dsimp [δ]; field_simp [ne_of_gt hden]; ring
        calc
          |(((4 * s : ℤ) : ℝ) * t) - (s : ℝ)|
            = (s : ℝ) * |4 * t - 1| := heq
          _ < (s : ℝ) * (1 - 4 * δ) := mul_lt_mul_of_pos_left h4t_abs hs_pos
          _ = δ := hprod
      have hle4 := distInt_le_abs_sub_int (((4 * s : ℤ) : ℝ) * t) s
      linarith
    · rw [le_subtorusMaxLoneliness_iff_exists (by decide) hdim]
      rcases le_distInt_mul_fourRunner_threshold hs with ⟨h1, h2, h3, h4⟩
      refine ⟨fun i ↦ δ * ((![1, 2, 3, 4 * s] : Fin 4 → ℤ) i : ℝ), ?_, ?_⟩
      · refine ⟨fun _ ↦ δ, 0, fun i ↦ ?_⟩
        rw [Fin.sum_univ_one]; simp
      · intro i
        fin_cases i
        · change δ ≤ distInt (δ * ((1 : ℤ) : ℝ))
          simpa [δ] using h1
        · change δ ≤ distInt (δ * ((2 : ℤ) : ℝ))
          have : δ * ((2 : ℤ) : ℝ) = 2 * δ := by push_cast; ring
          rw [this]; exact h2
        · change δ ≤ distInt (δ * ((3 : ℤ) : ℝ))
          have : δ * ((3 : ℤ) : ℝ) = 3 * δ := by push_cast; ring
          rw [this]; exact h3
        · change δ ≤ distInt (δ * (((4 * s : ℤ) : ℝ)))
          have : δ * (((4 * s : ℤ) : ℝ)) = (4 * (s : ℝ)) * δ := by push_cast; ring
          rw [this]; exact h4
  have hd : subtorusCenterDist (fourRunnerOneTwoThreeFourMul s) = 1 / 2 - δ := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim, hml]
  exact ⟨hml, hd, ⟨fourRunnerOneTwoThreeFourMul s, hdim, hprop, hd.symm⟩⟩

/-- Generator matrix of the `2`-dimensional `B_2`-extension subtorus
`U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(aX + bY))} ⊆ (ℝ/ℤ)^5`. -/
def b2ExtGenerators (a b : ℤ) : Fin 2 → Fin 5 → ℤ :=
  ![![1, 0, 1, 1, 4 * a], ![0, 1, 1, 2, 4 * b]]

/-- The `2`-dimensional `B_2`-extension subtorus
`U_{a, b} = {(X, Y, X + Y, X + 2Y, 4(aX + bY))} ⊆ (ℝ/ℤ)^5`. -/
def b2ExtSubtorus (a b : ℤ) : Set (Fin 5 → ℝ) :=
  subtorusFromGenerators (b2ExtGenerators a b)

/-- Closed-form integer index `s(a, b) = max(|3a - 2b|, |3a - b|, |a + b|, |2b - a|)` governing
`ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1)`. -/
def b2ExtIndex (a b : ℤ) : ℤ :=
  max (max |3 * a - 2 * b| |3 * a - b|) (max |a + b| |2 * b - a|)

lemma two_le_b2ExtIndex {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) : 2 ≤ b2ExtIndex a b := by
  unfold b2ExtIndex
  simp only [abs_eq_max_neg]
  omega

lemma isSubtorusOfDim_b2ExtSubtorus (a b : ℤ) :
    IsSubtorusOfDim 2 5 (b2ExtSubtorus a b) := by
  refine ⟨b2ExtGenerators a b, ?_, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have h0 := congrArg (fun f ↦ f (0 : Fin 5)) hg
  have h1 := congrArg (fun f ↦ f (1 : Fin 5)) hg
  simp [Fin.sum_univ_two, b2ExtGenerators] at h0 h1
  fin_cases r
  · exact h0
  · exact h1

lemma isProperSubtorus_b2ExtSubtorus {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsProperSubtorus (b2ExtSubtorus a b) := by
  unfold b2ExtSubtorus
  rw [isProperSubtorus_subtorusFromGenerators_iff]
  intro j
  fin_cases j
  · exact ⟨0, by simp [b2ExtGenerators]⟩
  · exact ⟨1, by simp [b2ExtGenerators]⟩
  · exact ⟨0, by simp [b2ExtGenerators]⟩
  · exact ⟨0, by simp [b2ExtGenerators]⟩
  · rcases hab with ha | hb
    · exact ⟨0, by simp [b2ExtGenerators]; omega⟩
    · exact ⟨1, by simp [b2ExtGenerators]; omega⟩

lemma not_hasFreeCoordinate_b2ExtSubtorus {a b : ℤ} (_hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ HasFreeCoordinate (b2ExtSubtorus a b) := by
  rintro ⟨j₀, hj₀⟩
  have hmem : Function.update (0 : Fin 5 → ℝ) j₀ (1 / 5) ∈ b2ExtSubtorus a b :=
    hj₀ 0 (zero_mem_subtorusFromGenerators _) (1 / 5)
  rcases hmem with ⟨α, z, hαz⟩
  have hcoord : ∀ j : Fin 5,
      Function.update (0 : Fin 5 → ℝ) j₀ (1 / 5) j =
        α 0 * ((b2ExtGenerators a b 0 j : ℤ) : ℝ) +
          α 1 * ((b2ExtGenerators a b 1 j : ℤ) : ℝ) + (z j : ℝ) := by
    intro j; rw [hαz j, Fin.sum_univ_two]
  have hnot_int : ∀ (y : ℝ) (m : ℤ), 0 < y → y < 1 → y ≠ (m : ℝ) := by
    intro y m h0 h1 heq
    have hm0 : (0 : ℤ) < m := by exact_mod_cast (heq ▸ h0 : (0 : ℝ) < (m : ℝ))
    have hm1 : m < (1 : ℤ) := by exact_mod_cast (heq ▸ h1 : (m : ℝ) < (1 : ℝ))
    omega
  fin_cases j₀
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [b2ExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h0 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [b2ExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 0 + z 1 - z 2) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h1 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    simp [b2ExtGenerators] at h0 h1 h2
    exact hnot_int (1 / 5) (z 2 - z 0 - z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h2 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h3 := hcoord 3
    simp [b2ExtGenerators] at h0 h1 h3
    exact hnot_int (1 / 5) (z 3 - z 0 - 2 * z 1) (by norm_num) (by norm_num)
      (by push_cast; norm_num at h3 ⊢; linarith)
  · have h0 := hcoord 0; have h1 := hcoord 1; have h4 := hcoord 4
    simp [b2ExtGenerators] at h0 h1 h4
    exact hnot_int (1 / 5) (z 4 - 4 * a * z 0 - 4 * b * z 1) (by norm_num) (by norm_num)
      (by
        have h4' : (1 : ℝ) / 5 = α 0 * (4 * (a : ℝ)) + α 1 * (4 * (b : ℝ)) + (z 4 : ℝ) := by
          simpa using h4
        push_cast
        linear_combination h4' - 4 * (a : ℝ) * h0 - 4 * (b : ℝ) * h1)

/-- **Exact Closed-Form Maximum Loneliness of `U_{a, b}` (`(a, b) ≠ (0, 0)`)**:
`ML(U_{a, b}) = s(a, b) / (4 s(a, b) + 1) = ML(T_{(1, 2, 3, 4 s(a, b))})` and
`D(U_{a, b}) = 1 / 2 - s(a, b) / (4 s(a, b) + 1) ∈ S_1(𝕋^4)`. -/
theorem subtorusMaxLoneliness_b2ExtSubtorus {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    let s : ℤ := b2ExtIndex a b
    let δ : ℝ := (s : ℝ) / (4 * (s : ℝ) + 1)
    subtorusMaxLoneliness (b2ExtSubtorus a b) = δ ∧
      subtorusCenterDist (b2ExtSubtorus a b) = 1 / 2 - δ ∧
      subtorusCenterDist (b2ExtSubtorus a b) ∈ lonelyRunnerSpectrum 1 4 := by
  intro s δ
  have hs2 : 2 ≤ s := two_le_b2ExtIndex hab
  have hs1 : 1 ≤ s := by omega
  have hdim := isSubtorusOfDim_b2ExtSubtorus a b
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hden : (0 : ℝ) < 4 * (s : ℝ) + 1 := by linarith
  have hδ_pos : 0 < δ := div_pos (by linarith) hden
  have hδ_lt_q : δ < 1 / 4 := by
    dsimp [δ]; rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  have hprod_s : (s : ℝ) * (1 - 4 * δ) = δ := by
    dsimp [δ]; field_simp [ne_of_gt hden]; ring
  have hml : subtorusMaxLoneliness (b2ExtSubtorus a b) = δ := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist (b2ExtGenerators a b) with
        ⟨zpt, hzpt, hml_z, _, _, _⟩
      change pointLoneliness zpt = subtorusMaxLoneliness (b2ExtSubtorus a b) at hml_z
      rw [← hml_z]
      by_contra hgt
      replace hgt : δ < pointLoneliness zpt := not_le.mp hgt
      rcases hzpt with ⟨α, z, hαz⟩
      let x₀ : ℝ := Int.fract (α 0)
      let y₀ : ℝ := Int.fract (α 1)
      have hcoord_dist : ∀ (i : Fin 5) (c₀ c₁ : ℤ),
          b2ExtGenerators a b 0 i = c₀ → b2ExtGenerators a b 1 i = c₁ →
            δ < distInt ((c₀ : ℝ) * x₀ + (c₁ : ℝ) * y₀) := by
        intro i c₀ c₁ hc₀ hc₁
        have hi := lt_of_lt_of_le hgt (pointLoneliness_le zpt i)
        have hzi : zpt i = ((c₀ : ℝ) * x₀ + (c₁ : ℝ) * y₀) +
            (((c₀ * ⌊α 0⌋ + c₁ * ⌊α 1⌋ + z i : ℤ)) : ℝ) := by
          rw [hαz i, Fin.sum_univ_two, hc₀, hc₁]
          dsimp [x₀, y₀]
          push_cast
          have hf0 := Int.floor_add_fract (α 0)
          have hf1 := Int.floor_add_fract (α 1)
          linear_combination (c₀ : ℝ) * hf0.symm + (c₁ : ℝ) * hf1.symm
        rwa [hzi, distInt_add_int] at hi
      have hdx₀ : δ < distInt x₀ := by simpa using hcoord_dist 0 1 0 rfl rfl
      have hdy₀ : δ < distInt y₀ := by simpa using hcoord_dist 1 0 1 rfl rfl
      have hdxy₀ : δ < distInt (x₀ + y₀) := by simpa using hcoord_dist 2 1 1 rfl rfl
      have hdx2y₀ : δ < distInt (x₀ + 2 * y₀) := by
        simpa using hcoord_dist 3 1 2 rfl rfl
      have hd4₀ : δ < distInt ((4 * (a : ℝ)) * x₀ + (4 * (b : ℝ)) * y₀) := by
        have h4 := hcoord_dist 4 (4 * a) (4 * b) rfl rfl
        push_cast at h4
        exact h4
      have hx₀_lo : δ < x₀ := by
        have hle := distInt_le_abs_sub_int x₀ 0
        have : |x₀ - ((0 : ℤ) : ℝ)| = x₀ := by
          push_cast; rw [sub_zero, abs_of_nonneg (Int.fract_nonneg _)]
        linarith
      have hx₀_hi : x₀ < 1 - δ := by
        have hle := distInt_le_abs_sub_int x₀ 1
        have : |x₀ - ((1 : ℤ) : ℝ)| = 1 - x₀ := by
          push_cast; rw [abs_of_nonpos (by linarith [Int.fract_lt_one (α 0)])]; ring
        linarith
      have hy₀_lo : δ < y₀ := by
        have hle := distInt_le_abs_sub_int y₀ 0
        have : |y₀ - ((0 : ℤ) : ℝ)| = y₀ := by
          push_cast; rw [sub_zero, abs_of_nonneg (Int.fract_nonneg _)]
        linarith
      have hy₀_hi : y₀ < 1 - δ := by
        have hle := distInt_le_abs_sub_int y₀ 1
        have : |y₀ - ((1 : ℤ) : ℝ)| = 1 - y₀ := by
          push_cast; rw [abs_of_nonpos (by linarith [Int.fract_lt_one (α 1)])]; ring
        linarith
      -- Reduce `x + y > 1 + δ` to `x + y < 1 - δ` by `(x, y) ↦ (1 - x, 1 - y)`:
      have hex_xy : ∃ x y : ℝ,
          δ < x ∧ x < 1 - δ ∧ δ < y ∧ y < 1 - δ ∧ x + y < 1 - δ ∧
          δ < distInt (x + 2 * y) ∧
          δ < distInt (4 * ((a : ℝ) * x + (b : ℝ) * y)) := by
        by_cases hsum : x₀ + y₀ < 1 - δ
        · refine ⟨x₀, y₀, hx₀_lo, hx₀_hi, hy₀_lo, hy₀_hi, hsum, hdx2y₀, ?_⟩
          convert hd4₀ using 2; ring
        · have hsum_gt : 1 + δ < x₀ + y₀ := by
            by_contra hle
            have habs : |(x₀ + y₀) - ((1 : ℤ) : ℝ)| ≤ δ := by
              push_cast; rw [abs_le]; constructor <;> linarith
            linarith [distInt_le_abs_sub_int (x₀ + y₀) 1]
          refine ⟨1 - x₀, 1 - y₀, by linarith, by linarith, by linarith, by linarith,
            by linarith, ?_, ?_⟩
          · have heq : (1 - x₀) + 2 * (1 - y₀) = -(x₀ + 2 * y₀) + ((3 : ℤ) : ℝ) := by
              push_cast; ring
            rwa [heq, distInt_add_int, distInt_neg]
          · have heq : 4 * ((a : ℝ) * (1 - x₀) + (b : ℝ) * (1 - y₀)) =
                -((4 * (a : ℝ)) * x₀ + (4 * (b : ℝ)) * y₀) + (((4 * a + 4 * b : ℤ)) : ℝ) := by
              push_cast; ring
            rwa [heq, distInt_add_int, distInt_neg]
      rcases hex_xy with ⟨x, y, hx_lo, hx_hi, hy_lo, hy_hi, hxy_lt, hdx2y, hd4⟩
      have hba_bound : 2 * |b - a| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      have ha_bound : 2 * |a| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      have hs1_bound : |3 * a - 2 * b| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      have hs2_bound : |3 * a - b| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      have hs3_bound : |a + b| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      have hs4_bound : |2 * b - a| ≤ s := by
        dsimp [s, b2ExtIndex]; simp only [abs_eq_max_neg]; omega
      by_cases hx2y_lt : x + 2 * y < 1 - δ
      · -- Triangle 1: `x > δ, y > δ, x + 2y < 1 - δ`:
        let ξ : ℝ := x - δ
        let η : ℝ := y - δ
        let ζ : ℝ := 1 - δ - x - 2 * y
        have hξ : 0 < ξ := by dsimp [ξ]; linarith
        have hη : 0 < η := by dsimp [η]; linarith
        have hζ : 0 < ζ := by dsimp [ζ]; linarith
        have hsum_tri : ξ + 2 * η + ζ = 1 - 4 * δ := by dsimp [ξ, η, ζ]; ring
        have hid : 4 * ((a : ℝ) * x + (b : ℝ) * y) - ((a + b : ℤ) : ℝ) =
            ((3 * a - b : ℤ) : ℝ) * ξ + ((2 * (b - a) : ℤ) : ℝ) * η -
              ((a + b : ℤ) : ℝ) * ζ := by
          dsimp [ξ, η, ζ]; push_cast; ring
        have habs_le : |4 * ((a : ℝ) * x + (b : ℝ) * y) - ((a + b : ℤ) : ℝ)| ≤ δ := by
          rw [hid]
          have h1 : |((3 * a - b : ℤ) : ℝ) * ξ| ≤ (s : ℝ) * ξ := by
            rw [abs_mul, abs_of_pos hξ]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs2_bound) (le_of_lt hξ)
          have h2 : |((2 * (b - a) : ℤ) : ℝ) * η| ≤ (s : ℝ) * (2 * η) := by
            rw [abs_mul, abs_of_pos hη]
            have hbR : |((2 * (b - a) : ℤ) : ℝ)| ≤ 2 * (s : ℝ) := by
              have : |2 * (b - a)| ≤ 2 * s := by
                simp only [abs_eq_max_neg] at hba_bound ⊢; omega
              exact_mod_cast this
            nlinarith
          have h3 : |((a + b : ℤ) : ℝ) * ζ| ≤ (s : ℝ) * ζ := by
            rw [abs_mul, abs_of_pos hζ]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs3_bound) (le_of_lt hζ)
          have htri1 := abs_sub (((3 * a - b : ℤ) : ℝ) * ξ + ((2 * (b - a) : ℤ) : ℝ) * η)
            (((a + b : ℤ) : ℝ) * ζ)
          have htri2 := abs_add_le (((3 * a - b : ℤ) : ℝ) * ξ) (((2 * (b - a) : ℤ) : ℝ) * η)
          calc
            |((3 * a - b : ℤ) : ℝ) * ξ + ((2 * (b - a) : ℤ) : ℝ) * η - ((a + b : ℤ) : ℝ) * ζ|
              ≤ (s : ℝ) * (ξ + 2 * η + ζ) := by linarith
            _ = δ := by rw [hsum_tri, hprod_s]
        linarith [distInt_le_abs_sub_int (4 * ((a : ℝ) * x + (b : ℝ) * y)) (a + b)]
      · -- Triangle 2: `1 + δ < x + 2y`, `x > δ`, `x + y < 1 - δ`:
        have hx2y_gt : 1 + δ < x + 2 * y := by
          by_contra hle
          have habs : |(x + 2 * y) - ((1 : ℤ) : ℝ)| ≤ δ := by
            push_cast; rw [abs_le]; constructor <;> linarith
          linarith [distInt_le_abs_sub_int (x + 2 * y) 1]
        let ξ : ℝ := x - δ
        let η : ℝ := 1 - δ - x - y
        let ζ : ℝ := x + 2 * y - 1 - δ
        have hξ : 0 < ξ := by dsimp [ξ]; linarith
        have hη : 0 < η := by dsimp [η]; linarith
        have hζ : 0 < ζ := by dsimp [ζ]; linarith
        have hsum_tri : ξ + 2 * η + ζ = 1 - 4 * δ := by dsimp [ξ, η, ζ]; ring
        have hid : 4 * ((a : ℝ) * x + (b : ℝ) * y) - ((a + 2 * b : ℤ) : ℝ) =
            ((3 * a - 2 * b : ℤ) : ℝ) * ξ - ((2 * a : ℤ) : ℝ) * η +
              ((2 * b - a : ℤ) : ℝ) * ζ := by
          dsimp [ξ, η, ζ]; push_cast; ring
        have habs_le : |4 * ((a : ℝ) * x + (b : ℝ) * y) - ((a + 2 * b : ℤ) : ℝ)| ≤ δ := by
          rw [hid]
          have h1 : |((3 * a - 2 * b : ℤ) : ℝ) * ξ| ≤ (s : ℝ) * ξ := by
            rw [abs_mul, abs_of_pos hξ]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs1_bound) (le_of_lt hξ)
          have h2 : |((2 * a : ℤ) : ℝ) * η| ≤ (s : ℝ) * (2 * η) := by
            rw [abs_mul, abs_of_pos hη]
            have haR : |((2 * a : ℤ) : ℝ)| ≤ 2 * (s : ℝ) := by
              have : |2 * a| ≤ 2 * s := by
                simp only [abs_eq_max_neg] at ha_bound ⊢; omega
              exact_mod_cast this
            nlinarith
          have h3 : |((2 * b - a : ℤ) : ℝ) * ζ| ≤ (s : ℝ) * ζ := by
            rw [abs_mul, abs_of_pos hζ]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs4_bound) (le_of_lt hζ)
          have htri1 := abs_add_le (((3 * a - 2 * b : ℤ) : ℝ) * ξ - ((2 * a : ℤ) : ℝ) * η)
            (((2 * b - a : ℤ) : ℝ) * ζ)
          have htri2 := abs_sub (((3 * a - 2 * b : ℤ) : ℝ) * ξ) (((2 * a : ℤ) : ℝ) * η)
          calc
            |((3 * a - 2 * b : ℤ) : ℝ) * ξ - ((2 * a : ℤ) : ℝ) * η + ((2 * b - a : ℤ) : ℝ) * ζ|
              ≤ (s : ℝ) * (ξ + 2 * η + ζ) := by linarith
            _ = δ := by rw [hsum_tri, hprod_s]
        linarith [distInt_le_abs_sub_int (4 * ((a : ℝ) * x + (b : ℝ) * y)) (a + 2 * b)]
    · -- Lower bound `δ ≤ ML(U_{a, b})` at `(X, Y) = (p * δ, q * δ)` for the maximizing corner:
      rw [le_subtorusMaxLoneliness_iff_exists (by decide) hdim]
      rcases le_distInt_mul_fourRunner_threshold hs1 with ⟨hd1, hd2, hd3, hd4⟩
      have hsmall : ∀ k : ℤ, (k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 ∨ k = 3 ∨ k = -3) →
          δ ≤ distInt ((k : ℝ) * δ) := by
        rintro k (rfl | rfl | rfl | rfl | rfl | rfl)
        · simpa using hd1
        · have : ((-1 : ℤ) : ℝ) * δ = -δ := by push_cast; ring
          rwa [this, distInt_neg]
        · simpa using hd2
        · have : ((-2 : ℤ) : ℝ) * δ = -(2 * δ) := by push_cast; ring
          rwa [this, distInt_neg]
        · simpa using hd3
        · have : ((-3 : ℤ) : ℝ) * δ = -(3 * δ) := by push_cast; ring
          rwa [this, distInt_neg]
      have hex_pq : ∃ p q : ℤ,
          (p = 1 ∨ p = -1 ∨ p = 2 ∨ p = -2 ∨ p = 3 ∨ p = -3) ∧
          (q = 1 ∨ q = -1 ∨ q = 2 ∨ q = -2 ∨ q = 3 ∨ q = -3) ∧
          (p + q = 1 ∨ p + q = -1 ∨ p + q = 2 ∨ p + q = -2 ∨ p + q = 3 ∨ p + q = -3) ∧
          (p + 2 * q = 1 ∨ p + 2 * q = -1 ∨ p + 2 * q = 2 ∨ p + 2 * q = -2 ∨
            p + 2 * q = 3 ∨ p + 2 * q = -3) ∧
          (a * p + b * q = s ∨ a * p + b * q = -s) := by
        have hchoice : s = |3 * a - 2 * b| ∨ s = |3 * a - b| ∨ s = |a + b| ∨ s = |2 * b - a| := by
          dsimp [s, b2ExtIndex]; omega
        rcases hchoice with h | h | h | h
        · refine ⟨3, -2, by omega, by omega, by omega, by omega, ?_⟩
          simp only [abs_eq_max_neg] at h; omega
        · refine ⟨3, -1, by omega, by omega, by omega, by omega, ?_⟩
          simp only [abs_eq_max_neg] at h; omega
        · refine ⟨1, 1, by omega, by omega, by omega, by omega, ?_⟩
          simp only [abs_eq_max_neg] at h; omega
        · refine ⟨-1, 2, by omega, by omega, by omega, by omega, ?_⟩
          simp only [abs_eq_max_neg] at h; omega
      rcases hex_pq with ⟨p, q, hp, hq, hpq, hp2q, hlin⟩
      let α : Fin 2 → ℝ := ![(p : ℝ) * δ, (q : ℝ) * δ]
      refine ⟨fun j ↦ ∑ r : Fin 2, α r * ((b2ExtGenerators a b r j : ℤ) : ℝ), ?_, ?_⟩
      · exact ⟨α, 0, fun j ↦ by simp⟩
      · intro j
        fin_cases j
        · dsimp only; simpa [Fin.sum_univ_two, α, b2ExtGenerators] using hsmall p hp
        · dsimp only; simpa [Fin.sum_univ_two, α, b2ExtGenerators] using hsmall q hq
        · change δ ≤ distInt (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 2 : ℤ) : ℝ))
          have heq : (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 2 : ℤ) : ℝ)) =
              ((p + q : ℤ) : ℝ) * δ := by
            simp [Fin.sum_univ_two, α, b2ExtGenerators]; ring
          rw [heq]; exact hsmall (p + q) hpq
        · change δ ≤ distInt (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 3 : ℤ) : ℝ))
          have heq : (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 3 : ℤ) : ℝ)) =
              ((p + 2 * q : ℤ) : ℝ) * δ := by
            simp [Fin.sum_univ_two, α, b2ExtGenerators]; ring
          rw [heq]; exact hsmall (p + 2 * q) hp2q
        · change δ ≤ distInt (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 4 : ℤ) : ℝ))
          have heq : (∑ r : Fin 2, α r * ((b2ExtGenerators a b r 4 : ℤ) : ℝ)) =
              (4 * ((a * p + b * q : ℤ) : ℝ)) * δ := by
            simp [Fin.sum_univ_two, α, b2ExtGenerators]; ring
          rw [heq]
          rcases hlin with hpos | hneg
          · rw [hpos]; exact hd4
          · rw [hneg]
            have : (4 * ((-s : ℤ) : ℝ)) * δ = -((4 * (s : ℝ)) * δ) := by push_cast; ring
            rwa [this, distInt_neg]
  have hd : subtorusCenterDist (b2ExtSubtorus a b) = 1 / 2 - δ := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdim, hml]
  have hspec := (subtorusMaxLoneliness_fourRunner_one_two_three_fourMul hs1).2.2
  rw [← hd] at hspec
  exact ⟨hml, hd, hspec⟩

/-! ### Section 2: Elementary Interval, Two-Runner, Circle-Covering, and Progression Hit Lemmas -/

/-- Any closed interval `[a, b]` on which an affine function `θ + s * t` sweeps out length at least
`1 / 2` (`1 / 2 ≤ |s| * (b - a)`) contains a point `t ∈ [a, b]` with `1 / 4 ≤ distInt (θ + s * t)`. -/
lemma exists_mem_Icc_distInt_ge_quarter_of_half_le {a b s : ℝ} (hab : a ≤ b)
    (hlen : 1 / 2 ≤ |s| * (b - a)) (θ : ℝ) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ 1 / 4 ≤ distInt (θ + s * t) := by
  have hs_nz : s ≠ 0 := by
    intro h0; rw [h0, abs_zero, zero_mul] at hlen; linarith
  have habs_pos : 0 < |s| := abs_pos.mpr hs_nz
  let t₁ : ℝ := a + 1 / (2 * |s|)
  have ht₁_lo : a ≤ t₁ := by
    have : 0 ≤ 1 / (2 * |s|) := by positivity
    dsimp [t₁]; linarith
  have ht₁_hi : t₁ ≤ b := by
    dsimp [t₁]
    have hdiv : 1 / (2 * |s|) ≤ b - a := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hsum : distInt (θ + s * a) + distInt (θ + s * t₁) = 1 / 2 := by
    dsimp [t₁]
    by_cases hs_pos : 0 < s
    · have habs : |s| = s := abs_of_pos hs_pos
      have hlin : θ + s * (a + 1 / (2 * |s|)) = (θ + s * a) + 1 / 2 := by
        rw [habs]; field_simp [hs_nz]; ring
      rw [hlin, distInt_add_half]
      ring
    · have hs_neg : s < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_nz
      have habs : |s| = -s := abs_of_neg hs_neg
      have hlin : θ + s * (a + 1 / (2 * |s|)) = (θ + s * a) - 1 / 2 := by
        rw [habs]; field_simp [hs_nz]; ring
      rw [hlin, distInt_sub_half]
      ring
  by_cases h1 : 1 / 4 ≤ distInt (θ + s * a)
  · exact ⟨a, le_rfl, hab, h1⟩
  · refine ⟨t₁, ht₁_lo, ht₁_hi, by linarith⟩

/-- **Inhomogeneous Two-Runner Loneliness Lemma**: for any nonzero real slopes `s₁ ≠ 0, s₂ ≠ 0`
and any real shifts `θ₁, θ₂ ∈ ℝ`, there exists `t ∈ ℝ` such that
`1 / 4 ≤ distInt (θ₁ + s₁ * t)` and `1 / 4 ≤ distInt (θ₂ + s₂ * t)`. -/
lemma inhomogeneous_two_runner_quarter {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (θ₁ θ₂ : ℝ) :
    ∃ t : ℝ, 1 / 4 ≤ distInt (θ₁ + s₁ * t) ∧ 1 / 4 ≤ distInt (θ₂ + s₂ * t) := by
  have helper : ∀ (a₁ a₂ φ₁ φ₂ : ℝ), a₁ ≠ 0 → |a₁| ≤ |a₂| →
      ∃ t : ℝ, 1 / 4 ≤ distInt (φ₁ + a₁ * t) ∧ 1 / 4 ≤ distInt (φ₂ + a₂ * t) := by
    intro a₁ a₂ φ₁ φ₂ ha₁ hle
    have ha₁_abs : 0 < |a₁| := abs_pos.mpr ha₁
    rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := (0 : ℝ)) (b := 1)
        (s := a₂ / (2 * a₁)) zero_le_one
        (by
          rw [sub_zero, mul_one, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [le_div_iff₀ (by positivity)]
          linarith)
        (φ₂ + a₂ * ((1 / 4 - φ₁) / a₁)) with ⟨τ, hτ0, hτ1, hdist₂⟩
    let t : ℝ := (1 / 4 + τ / 2 - φ₁) / a₁
    refine ⟨t, ?_, ?_⟩
    · have heq : φ₁ + a₁ * t = 1 / 4 + τ / 2 := by
        dsimp [t]; field_simp [ha₁]; ring
      rw [heq]
      exact quarter_le_distInt_of_mem_Icc (by linarith) (by linarith)
    · have heq : φ₂ + a₂ * t =
          (φ₂ + a₂ * ((1 / 4 - φ₁) / a₁)) + (a₂ / (2 * a₁)) * τ := by
        dsimp [t]; field_simp [ha₁]; ring
      rwa [heq]
  rcases le_total |s₁| |s₂| with h12 | h21
  · exact helper s₁ s₂ θ₁ θ₂ hs₁ h12
  · rcases helper s₂ s₁ θ₂ θ₁ hs₂ h21 with ⟨t, h2, h1⟩
    exact ⟨t, h1, h2⟩

/-- For every non-integer real `α` (`∀ z : ℤ, α ≠ z`) and every shift `θ ∈ ℝ`, some integer
multiple `n ∈ ℤ` satisfies `1 / 4 ≤ distInt (θ + n * α)`. -/
lemma exists_int_add_mul_distInt_ge_quarter {α : ℝ} (hα : ∀ z : ℤ, α ≠ (z : ℝ)) (θ : ℝ) :
    ∃ n : ℤ, 1 / 4 ≤ distInt (θ + (n : ℝ) * α) := by
  have hd_pos : 0 < distInt α := (distInt_pos_iff_not_int α).mpr fun ⟨z, hz⟩ ↦ hα z hz
  have hd_half : distInt α ≤ 1 / 2 := distInt_le_half α
  by_cases hhalf : distInt α = 1 / 2
  · -- Then `Int.fract α = 1 / 2`, so `α = ⌊α⌋ + 1 / 2`:
    have hfr : Int.fract α = 1 / 2 := by
      simp only [distInt_eq_fract] at hhalf
      have h1 : 1 / 2 ≤ Int.fract α :=
        hhalf ▸ min_le_left (Int.fract α) (1 - Int.fract α)
      have h2 : 1 / 2 ≤ 1 - Int.fract α :=
        hhalf ▸ min_le_right (Int.fract α) (1 - Int.fract α)
      linarith
    have hsum : distInt θ + distInt (θ + ((1 : ℤ) : ℝ) * α) = 1 / 2 := by
      have heq : θ + ((1 : ℤ) : ℝ) * α = (θ + 1 / 2) + (⌊α⌋ : ℝ) := by
        push_cast; linarith [Int.floor_add_fract α]
      rw [heq, distInt_add_int, distInt_add_half]
      ring
    by_cases h0 : 1 / 4 ≤ distInt θ
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by linarith⟩
  · -- Now `0 < d < 1 / 2`, so an arithmetic progression of step `d ≤ 1 / 2` hits `[1/4, 3/4]`:
    have hd_lt : distInt α < 1 / 2 := lt_of_le_of_ne hd_half hhalf
    let d : ℝ := distInt α
    have hex_sign : ∃ (σ : ℤ) (z : ℤ), (σ = 1 ∨ σ = -1) ∧ (σ : ℝ) * α = (z : ℝ) + d := by
      by_cases hle : Int.fract α ≤ 1 - Int.fract α
      · refine ⟨1, ⌊α⌋, Or.inl rfl, ?_⟩
        dsimp [d]; simp only [distInt_eq_fract]; rw [min_eq_left hle]
        push_cast; linarith [Int.floor_add_fract α]
      · refine ⟨-1, -(⌊α⌋ + 1), Or.inr rfl, ?_⟩
        dsimp [d]; simp only [distInt_eq_fract]; rw [min_eq_right (le_of_not_ge hle)]
        push_cast; linarith [Int.floor_add_fract α]
    rcases hex_sign with ⟨σ, z₀, hσ, hσα⟩
    let ψ : ℝ := Int.fract θ
    let m : ℤ := ⌈(1 / 4 - ψ) / d⌉
    have hm_lo : (1 / 4 - ψ) / d ≤ (m : ℝ) := Int.le_ceil _
    have hm_hi : (m : ℝ) < (1 / 4 - ψ) / d + 1 := Int.ceil_lt_add_one _
    have hψ_lo : 1 / 4 ≤ ψ + (m : ℝ) * d := by
      have := (div_le_iff₀ hd_pos).mp hm_lo
      linarith
    have hψ_hi : ψ + (m : ℝ) * d ≤ 3 / 4 := by
      have := (lt_div_iff₀ hd_pos).mp (by linarith : (m : ℝ) - 1 < (1 / 4 - ψ) / d)
      linarith
    refine ⟨m * σ, ?_⟩
    have heq : θ + ((m * σ : ℤ) : ℝ) * α =
        (ψ + (m : ℝ) * d) + ((⌊θ⌋ + m * z₀ : ℤ) : ℝ) := by
      dsimp [ψ]
      push_cast
      have h1 : (m : ℝ) * ((σ : ℝ) * α) = (m : ℝ) * ((z₀ : ℝ) + d) := by rw [hσα]
      linarith [Int.floor_add_fract θ, h1]
    rw [heq, distInt_add_int]
    exact quarter_le_distInt_of_mem_Icc hψ_lo hψ_hi

/-- Homogeneous corollary (`θ = 0`): if `α ∉ ℤ`, some integer `n ∈ ℤ` satisfies
`1 / 4 ≤ distInt (n * α)`. -/
lemma exists_int_mul_distInt_ge_quarter {α : ℝ} (hα : ∀ z : ℤ, α ≠ (z : ℝ)) :
    ∃ n : ℤ, 1 / 4 ≤ distInt ((n : ℝ) * α) := by
  rcases exists_int_add_mul_distInt_ge_quarter hα 0 with ⟨n, hn⟩
  exact ⟨n, by simpa using hn⟩

/-- **Two-Interval Circle-Covering Lemma**: if `a₁ ≤ b₁`, `a₂ ≤ b₂`, and either one interval has
length `≥ 1` or there exists `k ∈ ℤ` such that `a₂ + k ≤ b₁` and `a₁ + 1 ≤ b₂ + k`, then
`(Icc a₁ b₁ + ℤ) ∪ (Icc a₂ b₂ + ℤ) = ℝ`. -/
lemma two_intervals_cover_mod_one {a₁ b₁ a₂ b₂ : ℝ} (_h₁ : a₁ ≤ b₁) (_h₂ : a₂ ≤ b₂)
    (hcov : 1 ≤ b₁ - a₁ ∨ 1 ≤ b₂ - a₂ ∨
      ∃ k : ℤ, a₂ + (k : ℝ) ≤ b₁ ∧ a₁ + 1 ≤ b₂ + (k : ℝ))
    (θ : ℝ) :
    ∃ n : ℤ, (a₁ ≤ θ + (n : ℝ) ∧ θ + (n : ℝ) ≤ b₁) ∨
      (a₂ ≤ θ + (n : ℝ) ∧ θ + (n : ℝ) ≤ b₂) := by
  have single_ge_one : ∀ {a b : ℝ}, 1 ≤ b - a →
      ∃ n : ℤ, a ≤ θ + (n : ℝ) ∧ θ + (n : ℝ) ≤ b := by
    intro a b hlen
    refine ⟨⌈a - θ⌉, ?_, ?_⟩
    · linarith [Int.le_ceil (a - θ)]
    · linarith [Int.ceil_lt_add_one (a - θ)]
  rcases hcov with hlen₁ | hlen₂ | ⟨k, hk₁, hk₂⟩
  · rcases single_ge_one hlen₁ with ⟨n, hn⟩
    exact ⟨n, Or.inl hn⟩
  · rcases single_ge_one hlen₂ with ⟨n, hn⟩
    exact ⟨n, Or.inr hn⟩
  · by_cases hlen₂' : 1 ≤ b₂ - a₂
    · rcases single_ge_one hlen₂' with ⟨n, hn⟩
      exact ⟨n, Or.inr hn⟩
    · have ha_le : a₁ ≤ a₂ + (k : ℝ) := by linarith
      have hspan : 1 ≤ (b₂ + (k : ℝ)) - a₁ := by linarith
      rcases single_ge_one hspan with ⟨n, hn_lo, hn_hi⟩
      by_cases hmid : θ + (n : ℝ) ≤ b₁
      · exact ⟨n, Or.inl ⟨hn_lo, hmid⟩⟩
      · refine ⟨n - k, Or.inr ⟨?_, ?_⟩⟩
        · push_cast; linarith
        · push_cast; linarith

/-! ### Section 3: The Sharp One-Shifted Three-Runner Theorem -/

/-- Given positive integers `v₀, v₁, v₂` with Bézout identity `v₀ * y - v₁ * u = 1` and an integer
`d` satisfying `v₁ - 3 * v₀ ≤ 4 * d ∧ 4 * d ≤ 3 * v₁ - v₀`, the interval
`[L_d, R_d] = [(4 v₀ d y + α_d) / (4 v₀ v₁), (4 v₀ d y + β_d) / (4 v₀ v₁)]`
(`α_d = max (v₁ - 4 d) v₀`, `β_d = min (3 v₁ - 4 d) (3 v₀)`) satisfies `1 / 4 ≤ distInt (v₀ t)`
and `1 / 4 ≤ distInt (v₁ t)` everywhere, and hits `1 / 4 ≤ distInt (v₂ t + θ)` for every `θ` with
`θ + n ∈ [1 / 4 - v₂ R_d, 3 / 4 - v₂ L_d]`. -/
private lemma exists_hit_of_bezout_interval {v₀ v₁ v₂ u y d n : ℤ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hbez : v₀ * y - v₁ * u = 1)
    (hd_lo : v₁ - 3 * v₀ ≤ 4 * d) (hd_hi : 4 * d ≤ 3 * v₁ - v₀)
    {θ : ℝ}
    (hθ_lo : 1 / 4 - (v₂ : ℝ) *
        (((4 * v₀ * d * y + min (3 * v₁ - 4 * d) (3 * v₀) : ℤ) : ℝ) /
          ((4 * v₀ * v₁ : ℤ) : ℝ)) ≤ θ + (n : ℝ))
    (hθ_hi : θ + (n : ℝ) ≤ 3 / 4 - (v₂ : ℝ) *
        (((4 * v₀ * d * y + max (v₁ - 4 * d) v₀ : ℤ) : ℝ) /
          ((4 * v₀ * v₁ : ℤ) : ℝ))) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ) := by
  let α : ℤ := max (v₁ - 4 * d) v₀
  let β : ℤ := min (3 * v₁ - 4 * d) (3 * v₀)
  have hαβ : α ≤ β := by dsimp [α, β]; omega
  let D : ℝ := ((4 * v₀ * v₁ : ℤ) : ℝ)
  have hD_pos : 0 < D := by
    dsimp [D]; exact_mod_cast (by nlinarith : 0 < 4 * v₀ * v₁)
  have hv₀R : (0 : ℝ) < (v₀ : ℝ) := by exact_mod_cast hv₀
  have hv₁R : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast hv₁
  have hv₂R : (0 : ℝ) < (v₂ : ℝ) := by exact_mod_cast hv₂
  let L : ℝ := ((4 * v₀ * d * y + α : ℤ) : ℝ) / D
  let R : ℝ := ((4 * v₀ * d * y + β : ℤ) : ℝ) / D
  have hLR : L ≤ R := by
    dsimp [L, R]
    apply div_le_div_of_nonneg_right _ (le_of_lt hD_pos)
    exact_mod_cast (by omega : 4 * v₀ * d * y + α ≤ 4 * v₀ * d * y + β)
  change 1 / 4 - (v₂ : ℝ) * R ≤ θ + (n : ℝ) at hθ_lo
  change θ + (n : ℝ) ≤ 3 / 4 - (v₂ : ℝ) * L at hθ_hi
  -- Pick `t ∈ [L, R]` such that `(v₂ : ℝ) * t + θ + n ∈ [1 / 4, 3 / 4]`:
  have hex_t : ∃ t : ℝ, L ≤ t ∧ t ≤ R ∧
      1 / 4 ≤ (v₂ : ℝ) * t + θ + (n : ℝ) ∧ (v₂ : ℝ) * t + θ + (n : ℝ) ≤ 3 / 4 := by
    by_cases hleft : 1 / 4 - (v₂ : ℝ) * L ≤ θ + (n : ℝ)
    · exact ⟨L, le_rfl, hLR, by linarith, by linarith⟩
    · let t : ℝ := (1 / 4 - (θ + (n : ℝ))) / (v₂ : ℝ)
      have ht_lo : L ≤ t := by
        dsimp [t]; rw [le_div_iff₀ hv₂R]; linarith
      have ht_hi : t ≤ R := by
        dsimp [t]; rw [div_le_iff₀ hv₂R]; linarith
      have ht_eq : (v₂ : ℝ) * t + θ + (n : ℝ) = 1 / 4 := by
        dsimp [t]; field_simp [ne_of_gt hv₂R]; ring
      exact ⟨t, ht_lo, ht_hi, by linarith, by linarith⟩
  rcases hex_t with ⟨t, htL, htR, hv₂_lo, hv₂_hi⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · -- `1 / 4 ≤ distInt (v₀ * t)`:
    have hid_u : 4 * v₀ * d * y = 4 * v₁ * d * u + 4 * d := by
      have : v₀ * y = 1 + v₁ * u := by linarith
      calc 4 * v₀ * d * y = 4 * d * (v₀ * y) := by ring
        _ = 4 * d * (1 + v₁ * u) := by rw [this]
        _ = 4 * v₁ * d * u + 4 * d := by ring
    have hv₀L : ((d * u : ℤ) : ℝ) + 1 / 4 ≤ (v₀ : ℝ) * L := by
      dsimp [L, D]
      rw [hid_u]
      have hα_ge : v₁ ≤ 4 * d + α := by dsimp [α]; omega
      have hαR : (v₁ : ℝ) ≤ ((4 * d + α : ℤ) : ℝ) := by exact_mod_cast hα_ge
      push_cast at hαR ⊢
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (v₀ : ℝ) * (v₁ : ℝ))]
      nlinarith
    have hv₀R_hi : (v₀ : ℝ) * R ≤ ((d * u : ℤ) : ℝ) + 3 / 4 := by
      dsimp [R, D]
      rw [hid_u]
      have hβ_le : 4 * d + β ≤ 3 * v₁ := by dsimp [β]; omega
      have hβR : ((4 * d + β : ℤ) : ℝ) ≤ 3 * (v₁ : ℝ) := by exact_mod_cast hβ_le
      push_cast at hβR ⊢
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (v₀ : ℝ) * (v₁ : ℝ))]
      nlinarith
    have hv₀t_lo : 1 / 4 ≤ (v₀ : ℝ) * t - ((d * u : ℤ) : ℝ) := by nlinarith
    have hv₀t_hi : (v₀ : ℝ) * t - ((d * u : ℤ) : ℝ) ≤ 3 / 4 := by nlinarith
    rw [← distInt_sub_int ((v₀ : ℝ) * t) (d * u)]
    exact quarter_le_distInt_of_mem_Icc hv₀t_lo hv₀t_hi
  · -- `1 / 4 ≤ distInt (v₁ * t)`:
    have hv₁L : ((d * y : ℤ) : ℝ) + 1 / 4 ≤ (v₁ : ℝ) * L := by
      dsimp [L, D]
      have hα_ge : v₀ ≤ α := by dsimp [α]; omega
      have hαR : (v₀ : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα_ge
      push_cast
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (v₀ : ℝ) * (v₁ : ℝ))]
      nlinarith
    have hv₁R_hi : (v₁ : ℝ) * R ≤ ((d * y : ℤ) : ℝ) + 3 / 4 := by
      dsimp [R, D]
      have hβ_le : β ≤ 3 * v₀ := by dsimp [β]; omega
      have hβR : (β : ℝ) ≤ 3 * (v₀ : ℝ) := by exact_mod_cast hβ_le
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (v₀ : ℝ) * (v₁ : ℝ))]
      nlinarith
    have hv₁t_lo : 1 / 4 ≤ (v₁ : ℝ) * t - ((d * y : ℤ) : ℝ) := by nlinarith
    have hv₁t_hi : (v₁ : ℝ) * t - ((d * y : ℤ) : ℝ) ≤ 3 / 4 := by nlinarith
    rw [← distInt_sub_int ((v₁ : ℝ) * t) (d * y)]
    exact quarter_le_distInt_of_mem_Icc hv₁t_lo hv₁t_hi
  · -- `1 / 4 ≤ distInt (v₂ * t + θ)`:
    rw [← distInt_add_int ((v₂ : ℝ) * t + θ) n]
    have : (v₂ : ℝ) * t + θ + (n : ℝ) = ((v₂ : ℝ) * t + θ) + (n : ℝ) := by ring
    exact quarter_le_distInt_of_mem_Icc hv₂_lo hv₂_hi

/-- Unified two-interval Bézout covering criterion in pure integer form (`q₁ = v₁ / g, q₂ = v₂ / g`):
if `d₁, d₂` are valid (`v₁ - 3 v₀ ≤ 4 d_i ≤ 3 v₁ - v₀`) and either one interval has length `≥ 1`
or there exist `m, s : ℤ` with `q₂ * y * (d₂ - d₁) = m * q₁ + s`,
`0 ≤ 4 * v₀ * s - 2 * v₀ * q₁ + q₂ * (β_{d₂} - α_{d₁})`, and
`0 ≤ 2 * v₀ * q₁ - 4 * v₀ * s + q₂ * (β_{d₁} - α_{d₂})`, then `∃ t` holds for all `θ ∈ ℝ`. -/
private lemma exists_hit_of_two_bezout_intervals {v₀ v₁ v₂ u y q₁ q₂ g d₁ d₂ : ℤ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hq₁ : 0 < q₁) (hg : 0 < g)
    (hv₁_eq : v₁ = g * q₁) (hv₂_eq : v₂ = g * q₂)
    (hbez : v₀ * y - v₁ * u = 1)
    (hd₁_lo : v₁ - 3 * v₀ ≤ 4 * d₁) (hd₁_hi : 4 * d₁ ≤ 3 * v₁ - v₀)
    (hd₂_lo : v₁ - 3 * v₀ ≤ 4 * d₂) (hd₂_hi : 4 * d₂ ≤ 3 * v₁ - v₀)
    (hcov :
      2 * v₀ * v₁ ≤ v₂ * (min (3 * v₁ - 4 * d₁) (3 * v₀) - max (v₁ - 4 * d₁) v₀) ∨
      2 * v₀ * v₁ ≤ v₂ * (min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₂) v₀) ∨
      ∃ m s : ℤ,
        q₂ * y * (d₂ - d₁) = m * q₁ + s ∧
        0 ≤ 4 * v₀ * s - 2 * v₀ * q₁ +
          q₂ * (min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) ∧
        0 ≤ 2 * v₀ * q₁ - 4 * v₀ * s +
          q₂ * (min (3 * v₁ - 4 * d₁) (3 * v₀) - max (v₁ - 4 * d₂) v₀))
    (θ : ℝ) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ) := by
  let α₁ : ℤ := max (v₁ - 4 * d₁) v₀
  let β₁ : ℤ := min (3 * v₁ - 4 * d₁) (3 * v₀)
  let α₂ : ℤ := max (v₁ - 4 * d₂) v₀
  let β₂ : ℤ := min (3 * v₁ - 4 * d₂) (3 * v₀)
  let D : ℝ := ((4 * v₀ * v₁ : ℤ) : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; exact_mod_cast (by nlinarith : 0 < 4 * v₀ * v₁)
  let L₁ : ℝ := ((4 * v₀ * d₁ * y + α₁ : ℤ) : ℝ) / D
  let R₁ : ℝ := ((4 * v₀ * d₁ * y + β₁ : ℤ) : ℝ) / D
  let L₂ : ℝ := ((4 * v₀ * d₂ * y + α₂ : ℤ) : ℝ) / D
  let R₂ : ℝ := ((4 * v₀ * d₂ * y + β₂ : ℤ) : ℝ) / D
  let a₁ : ℝ := 1 / 4 - (v₂ : ℝ) * R₁
  let b₁ : ℝ := 3 / 4 - (v₂ : ℝ) * L₁
  let a₂ : ℝ := 1 / 4 - (v₂ : ℝ) * R₂
  let b₂ : ℝ := 3 / 4 - (v₂ : ℝ) * L₂
  have hαβ₁ : α₁ ≤ β₁ := by dsimp [α₁, β₁]; omega
  have hαβ₂ : α₂ ≤ β₂ := by dsimp [α₂, β₂]; omega
  have ha₁b₁ : a₁ ≤ b₁ := by
    have hLR₁ : L₁ ≤ R₁ := div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 4 * v₀ * d₁ * y + α₁ ≤ 4 * v₀ * d₁ * y + β₁))
      (le_of_lt hD_pos)
    have hv₂_nn : (0 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast (le_of_lt hv₂)
    dsimp [a₁, b₁]; nlinarith
  have ha₂b₂ : a₂ ≤ b₂ := by
    have hLR₂ : L₂ ≤ R₂ := div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 4 * v₀ * d₂ * y + α₂ ≤ 4 * v₀ * d₂ * y + β₂))
      (le_of_lt hD_pos)
    have hv₂_nn : (0 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast (le_of_lt hv₂)
    dsimp [a₂, b₂]; nlinarith
  have hcovR : 1 ≤ b₁ - a₁ ∨ 1 ≤ b₂ - a₂ ∨
      ∃ k : ℤ, a₂ + (k : ℝ) ≤ b₁ ∧ a₁ + 1 ≤ b₂ + (k : ℝ) := by
    rcases hcov with h1 | h2 | ⟨m, s, hms, hsm1, hsm2⟩
    · left
      have h1R : (2 : ℝ) * (v₀ : ℝ) * (v₁ : ℝ) ≤ (v₂ : ℝ) * ((β₁ : ℝ) - (α₁ : ℝ)) := by
        exact_mod_cast h1
      have hdiff : b₁ - a₁ = 1 / 2 + (v₂ : ℝ) * ((β₁ : ℝ) - (α₁ : ℝ)) / D := by
        dsimp [a₁, b₁, L₁, R₁, D]; push_cast; field_simp [ne_of_gt hD_pos]; ring
      rw [hdiff]
      have hge : 1 / 2 ≤ (v₂ : ℝ) * ((β₁ : ℝ) - (α₁ : ℝ)) / D := by
        rw [le_div_iff₀ hD_pos]; dsimp [D]; push_cast; linarith
      linarith
    · right; left
      have h2R : (2 : ℝ) * (v₀ : ℝ) * (v₁ : ℝ) ≤ (v₂ : ℝ) * ((β₂ : ℝ) - (α₂ : ℝ)) := by
        exact_mod_cast h2
      have hdiff : b₂ - a₂ = 1 / 2 + (v₂ : ℝ) * ((β₂ : ℝ) - (α₂ : ℝ)) / D := by
        dsimp [a₂, b₂, L₂, R₂, D]; push_cast; field_simp [ne_of_gt hD_pos]; ring
      rw [hdiff]
      have hge : 1 / 2 ≤ (v₂ : ℝ) * ((β₂ : ℝ) - (α₂ : ℝ)) / D := by
        rw [le_div_iff₀ hD_pos]; dsimp [D]; push_cast; linarith
      linarith
    · right; right
      refine ⟨m + 1, ?_, ?_⟩
      · have hDq : (0 : ℝ) < ((4 * v₀ * q₁ : ℤ) : ℝ) := by
          exact_mod_cast (by nlinarith : 0 < 4 * v₀ * q₁)
        have hid : b₁ - (a₂ + ((m + 1 : ℤ) : ℝ)) =
            ((4 * v₀ * s - 2 * v₀ * q₁ + q₂ * (β₂ - α₁) : ℤ) : ℝ) /
              ((4 * v₀ * q₁ : ℤ) : ℝ) := by
          dsimp [a₂, b₁, L₁, R₂, D]
          have hv₁R : (v₁ : ℝ) = (g : ℝ) * (q₁ : ℝ) := by exact_mod_cast hv₁_eq
          have hv₂R : (v₂ : ℝ) = (g : ℝ) * (q₂ : ℝ) := by exact_mod_cast hv₂_eq
          have hmsR : (q₂ : ℝ) * (y : ℝ) * ((d₂ : ℝ) - (d₁ : ℝ)) =
              (m : ℝ) * (q₁ : ℝ) + (s : ℝ) := by exact_mod_cast hms
          have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
          have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq₁)
          have hv₀R : (v₀ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv₀)
          push_cast
          rw [hv₁R, hv₂R]
          field_simp [hgR, hq₁R, hv₀R]
          linear_combination 4 * (v₀ : ℝ) * hmsR
        have hnn : (0 : ℝ) ≤ (b₁ - (a₂ + ((m + 1 : ℤ) : ℝ))) := by
          rw [hid]
          exact div_nonneg (by exact_mod_cast hsm1) (le_of_lt hDq)
        linarith
      · have hDq : (0 : ℝ) < ((4 * v₀ * q₁ : ℤ) : ℝ) := by
          exact_mod_cast (by nlinarith : 0 < 4 * v₀ * q₁)
        have hid : (b₂ + ((m + 1 : ℤ) : ℝ)) - (a₁ + 1) =
            ((2 * v₀ * q₁ - 4 * v₀ * s + q₂ * (β₁ - α₂) : ℤ) : ℝ) /
              ((4 * v₀ * q₁ : ℤ) : ℝ) := by
          dsimp [a₁, b₂, L₂, R₁, D]
          have hv₁R : (v₁ : ℝ) = (g : ℝ) * (q₁ : ℝ) := by exact_mod_cast hv₁_eq
          have hv₂R : (v₂ : ℝ) = (g : ℝ) * (q₂ : ℝ) := by exact_mod_cast hv₂_eq
          have hmsR : (q₂ : ℝ) * (y : ℝ) * ((d₂ : ℝ) - (d₁ : ℝ)) =
              (m : ℝ) * (q₁ : ℝ) + (s : ℝ) := by exact_mod_cast hms
          have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg)
          have hq₁R : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq₁)
          have hv₀R : (v₀ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv₀)
          push_cast
          rw [hv₁R, hv₂R]
          field_simp [hgR, hq₁R, hv₀R]
          linear_combination -4 * (v₀ : ℝ) * hmsR
        have hnn : (0 : ℝ) ≤ (b₂ + ((m + 1 : ℤ) : ℝ)) - (a₁ + 1) := by
          rw [hid]
          exact div_nonneg (by exact_mod_cast hsm2) (le_of_lt hDq)
        linarith
  rcases two_intervals_cover_mod_one ha₁b₁ ha₂b₂ hcovR θ with ⟨n, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
  · exact exists_hit_of_bezout_interval hv₀ hv₁ hv₂ hbez hd₁_lo hd₁_hi hlo hhi
  · exact exists_hit_of_bezout_interval hv₀ hv₁ hv₂ hbez hd₂_lo hd₂_hi hlo hhi

/-- Clamped Bézout index `d₁(v₀, v₁, δ)` kept as an opaque definition so downstream linear
arithmetic never unfolds nested `max`/`min` trees. -/
private def clampedD (v₀ v₁ δ : ℤ) : ℤ :=
  max ((v₁ - 3 * v₀ + 3) / 4) (min ((3 * v₁ - v₀) / 4 - δ) ((v₁ - v₀ - δ) / 2))

private lemma clamped_d_bounds {v₀ v₁ δ d₁ d₂ : ℤ} (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁) (hδ1 : 1 ≤ δ)
    (hspan : δ ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4)
    (hd₁ : d₁ = clampedD v₀ v₁ δ) (hd₂ : d₂ = d₁ + δ) :
    (v₁ - 3 * v₀ ≤ 4 * d₁ ∧ 4 * d₁ ≤ 3 * v₁ - v₀) ∧
    (v₁ - 3 * v₀ ≤ 4 * d₂ ∧ 4 * d₂ ≤ 3 * v₁ - v₀) ∧
    min (3 * v₁ - 4 * d₁) (3 * v₀) = 3 * v₀ ∧
    max (v₁ - 4 * d₂) v₀ = v₀ ∧
    (2 * δ ≤ v₁ → 0 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) ∧
    (v₁ - v₀ + 2 ≤ 2 * δ →
      2 * v₁ - 4 * δ ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) := by
  subst hd₁; subst hd₂
  dsimp [clampedD]
  omega

private lemma unclamped_d_of_le_half {v₀ v₁ δ d₁ d₂ : ℤ} (hv₀ : 1 ≤ v₀) (_hlt : v₀ < v₁)
    (_hδ1 : 1 ≤ δ) (h2δ : 2 * δ ≤ v₁)
    (hspan : δ ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4)
    (hd₁ : d₁ = clampedD v₀ v₁ δ) (hd₂ : d₂ = d₁ + δ) :
    d₁ = (v₁ - v₀ - δ) / 2 ∧
    0 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀ ∧
    (2 * δ ≤ v₁ - v₀ - 1 →
      2 * v₀ - 1 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) ∧
    (v₁ - v₀ + 2 ≤ 2 * δ →
      min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀ = 2 * v₁ - 4 * δ) ∧
    (2 * δ = v₁ - v₀ + 1 →
      2 * v₀ - 3 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) ∧
    (2 * δ = v₁ - v₀ →
      2 * v₀ - 2 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) := by
  subst hd₁; subst hd₂
  dsimp [clampedD]
  omega

private lemma span_ge_half_of_not_one_four_dvd {v₀ v₁ : ℤ} (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁)
    (hnot : ¬ (v₀ = 1 ∧ 4 ∣ v₁)) :
    v₁ / 2 ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 := by
  by_cases hv₀2 : 2 ≤ v₀
  · omega
  · have hv₀1 : v₀ = 1 := by omega
    have hmod0 : v₁ % 4 ≠ 0 := fun h0 ↦ hnot ⟨hv₀1, Int.dvd_of_emod_eq_zero h0⟩
    have hdiv4 := Int.mul_ediv_add_emod v₁ 4
    have hrem : v₁ % 4 = 1 ∨ v₁ % 4 = 2 ∨ v₁ % 4 = 3 := by omega
    subst hv₀1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, v₁ = 4 * k + v₁ % 4 := ⟨v₁ / 4, by linarith⟩
    rcases hrem with hr | hr | hr <;> (rw [hr] at hk; rw [hk] at hlt ⊢; omega)

private lemma span_overflow_odd_cases {v₀ v₁ r δ_a d₁ d₂ : ℤ}
    (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁) (hv₁_odd : v₁ = 2 * r + 1)
    (_hδ1 : 1 ≤ δ_a) (_hδr : δ_a ≤ r) (h2δ : v₁ - v₀ ≤ 2 * δ_a)
    (hd₁ : d₁ = clampedD v₀ v₁ δ_a) (hd₂ : d₂ = d₁ + δ_a)
    (hover : (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 < v₁ - δ_a) :
    (2 * δ_a = v₁ - v₀ ∧ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀ = 2 * v₀) ∨
    (2 * δ_a = v₁ - v₀ + 1 ∧ 2 ≤ v₀ ∧
      2 * v₀ - 2 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) := by
  subst hd₁; subst hd₂
  dsimp [clampedD]
  have hdiv4 := Int.mul_ediv_add_emod (v₁ - v₀) 4
  have hrem : (v₁ - v₀) % 4 = 0 ∨ (v₁ - v₀) % 4 = 1 ∨
      (v₁ - v₀) % 4 = 2 ∨ (v₁ - v₀) % 4 = 3 := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v₀ = 2 * r + 1 - (4 * m + (v₁ - v₀) % 4) :=
    ⟨(v₁ - v₀) / 4, by linarith⟩
  rcases hrem with hr | hr | hr | hr <;>
    (rw [hr] at hm; subst hv₁_odd; subst hm; omega)

private lemma int_gcd_pos_of_pos_left {a : ℤ} (ha : 0 < a) (b : ℤ) :
    0 < (Int.gcd a b : ℤ) := by
  by_contra hle
  have h0 : Int.gcd a b = 0 := by omega
  have ha0 : a = 0 := (Int.gcd_eq_zero_iff.mp h0).1
  omega

/-- Subcase `v₁ ≤ v₂` of `one_shifted_coprime_lt`. -/
private lemma one_shifted_coprime_lt_ge {v₀ v₁ v₂ y u : ℤ}
    (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁) (hv₁₂ : v₁ ≤ v₂) (hbez : v₀ * y - v₁ * u = 1) (θ : ℝ) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ) := by
  have hv₀_pos : 0 < v₀ := by omega
  have hv₁_pos : 0 < v₁ := by omega
  have hv₂_pos : 0 < v₂ := by omega
  by_cases hgap : v₀ + 2 ≤ v₁
  · let d : ℤ := (v₁ - v₀) / 2
    exact exists_hit_of_two_bezout_intervals hv₀_pos hv₁_pos hv₂_pos hv₁_pos zero_lt_one
      (by ring) (by ring) hbez (d₁ := d) (d₂ := d)
      (by dsimp [d]; omega) (by dsimp [d]; omega)
      (by dsimp [d]; omega) (by dsimp [d]; omega)
      (Or.inl (by
        have h1 : max (v₁ - 4 * d) v₀ = v₀ := by dsimp [d]; omega
        have h2 : min (3 * v₁ - 4 * d) (3 * v₀) = 3 * v₀ := by dsimp [d]; omega
        rw [h1, h2]
        have : 3 * v₀ - v₀ = 2 * v₀ := by ring
        rw [this]; nlinarith)) θ
  · have hv₁_succ : v₁ = v₀ + 1 := by omega
    have hbez₀ : v₀ * v₀ - v₁ * (v₀ - 1) = 1 := by rw [hv₁_succ]; ring
    by_cases hv₂_eq : v₂ = v₁
    · exact exists_hit_of_two_bezout_intervals (q₁ := 1) (q₂ := 1) (g := v₁)
        hv₀_pos hv₁_pos hv₂_pos zero_lt_one hv₁_pos
        (by ring) (by omega) hbez₀ (d₁ := 0) (d₂ := 1)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr (Or.inr ⟨v₀ - 1, 1, by ring, by omega, by omega⟩)) θ
    · have hv₂_ge : v₀ + 2 ≤ v₂ := by omega
      by_cases hv₀2 : 2 ≤ v₀
      · exact exists_hit_of_two_bezout_intervals (q₁ := v₁) (q₂ := v₂) (g := 1)
          hv₀_pos hv₁_pos hv₂_pos hv₁_pos zero_lt_one
          (by ring) (by ring) hbez₀ (d₁ := 0) (d₂ := 0)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by
            have h1 : max (v₁ - 4 * (0 : ℤ)) v₀ = v₀ + 1 := by omega
            have h2 : min (3 * v₁ - 4 * (0 : ℤ)) (3 * v₀) = 3 * v₀ := by omega
            rw [h1, h2, hv₁_succ]
            nlinarith)) θ
      · have hv₀1 : v₀ = 1 := by omega
        have hv₁2 : v₁ = 2 := by omega
        by_cases hv₂3 : v₂ = 3
        · exact exists_hit_of_two_bezout_intervals (q₁ := 2) (q₂ := 3) (g := 1)
            hv₀_pos hv₁_pos hv₂_pos (by omega) zero_lt_one
            (by omega) (by omega) hbez₀ (d₁ := 0) (d₂ := 1)
            (by omega) (by omega) (by omega) (by omega)
            (Or.inr (Or.inr ⟨1, 1, by omega,
              by subst hv₀1; subst hv₁2; norm_num,
              by subst hv₀1; subst hv₁2; norm_num⟩)) θ
        · have hv₂4 : 4 ≤ v₂ := by omega
          exact exists_hit_of_two_bezout_intervals (q₁ := 2) (q₂ := v₂) (g := 1)
            hv₀_pos hv₁_pos hv₂_pos (by omega) zero_lt_one
            (by omega) (by omega) hbez₀ (d₁ := 0) (d₂ := 0)
            (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by
              subst hv₀1; subst hv₁2
              have hval : min (3 * (2 : ℤ) - 4 * 0) (3 * 1) - max ((2 : ℤ) - 4 * 0) 1 = 1 := by
                decide
              rw [hval]; omega)) θ

/-- Complementary modular-inverse residue pair `c₁ = (inv * t) % q₁`, `c₂ = (-inv * t) % q₁`. -/
private lemma one_shifted_mod_pair {q₁ q₂ y inv k_inv t : ℤ}
    (hq₁_pos : 0 < q₁) (hk_inv : (q₂ * y) * inv = 1 + k_inv * q₁)
    (ht1 : 1 ≤ t) (htq : t < q₁) :
    ∃ c₁ c₂ : ℤ, 1 ≤ c₁ ∧ c₁ < q₁ ∧ 1 ≤ c₂ ∧ c₂ < q₁ ∧ c₁ + c₂ = q₁ ∧
      (q₂ * y * c₁) % q₁ = t ∧ (q₂ * y * c₂) % q₁ = q₁ - t := by
  let c₁ : ℤ := (inv * t) % q₁
  let c₂ : ℤ := (-inv * t) % q₁
  have hc₁_0 : 0 ≤ c₁ := Int.emod_nonneg _ (ne_of_gt hq₁_pos)
  have hc₁_lt : c₁ < q₁ := Int.emod_lt_of_pos _ hq₁_pos
  have hc₂_0 : 0 ≤ c₂ := Int.emod_nonneg _ (ne_of_gt hq₁_pos)
  have hc₂_lt : c₂ < q₁ := Int.emod_lt_of_pos _ hq₁_pos
  have hmul₁ : (q₂ * y * c₁) % q₁ = t := by
    have hdiv : q₁ * ((inv * t) / q₁) + c₁ = inv * t := Int.mul_ediv_add_emod (inv * t) q₁
    have heq : q₂ * y * c₁ = t + (k_inv * t - q₂ * y * ((inv * t) / q₁)) * q₁ := by
      linear_combination t * hk_inv + (q₂ * y) * hdiv
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) htq]
  have hmul₂ : (q₂ * y * c₂) % q₁ = q₁ - t := by
    have hdiv : q₁ * ((-inv * t) / q₁) + c₂ = -inv * t := Int.mul_ediv_add_emod (-inv * t) q₁
    have heq : q₂ * y * c₂ = (q₁ - t) + (-1 - k_inv * t - q₂ * y * ((-inv * t) / q₁)) * q₁ := by
      linear_combination -t * hk_inv + (q₂ * y) * hdiv
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hc₁_pos : 1 ≤ c₁ := by
    by_contra h0
    have hc0 : c₁ = 0 := by omega
    rw [hc0, mul_zero, Int.zero_emod] at hmul₁
    omega
  have hc₂_pos : 1 ≤ c₂ := by
    by_contra h0
    have hc0 : c₂ = 0 := by omega
    rw [hc0, mul_zero, Int.zero_emod] at hmul₂
    omega
  have hsum : c₁ + c₂ = q₁ := by
    have hdiv1 : q₁ * ((inv * t) / q₁) + c₁ = inv * t := Int.mul_ediv_add_emod (inv * t) q₁
    have hdiv2 : q₁ * ((-inv * t) / q₁) + c₂ = -inv * t := Int.mul_ediv_add_emod (-inv * t) q₁
    have hdvd : q₁ ∣ (c₁ + c₂) := ⟨-((inv * t) / q₁ + (-inv * t) / q₁), by linarith⟩
    rcases hdvd with ⟨k, hk⟩
    have hk1 : 0 < k := by nlinarith
    have hk2 : k < 2 := by nlinarith
    have : k = 1 := by omega
    subst this; linarith
  exact ⟨c₁, c₂, hc₁_pos, hc₁_lt, hc₂_pos, hc₂_lt, hsum, hmul₁, hmul₂⟩

/-- Main subcase `1 ≤ v₂ < v₁` with `¬ (v₀ = 1 ∧ 4 ∣ v₁ ∧ g = 1)` of `one_shifted_coprime_lt`,
taking `(y, u, g, q₁, q₂, inv, k_inv)` as plain variables so linear arithmetic runs with zero
definition-unfolding overhead. -/
private lemma one_shifted_coprime_lt_main {v₀ v₁ v₂ y u g q₁ q₂ inv k_inv : ℤ}
    (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁) (hv₂ : 1 ≤ v₂) (hv₂_lt : v₂ < v₁)
    (hg_pos : 0 < g) (hq₁_ge2 : 2 ≤ q₁) (hq₂_pos : 0 < q₂)
    (hv₁_eq : v₁ = g * q₁) (hv₂_eq : v₂ = g * q₂)
    (hbez : v₀ * y - v₁ * u = 1)
    (hk_inv : (q₂ * y) * inv = 1 + k_inv * q₁)
    (hexc_near : ¬ (v₀ = 1 ∧ 4 ∣ v₁ ∧ g = 1)) (θ : ℝ) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ) := by
  have hv₀_pos : 0 < v₀ := by omega
  have hv₁_pos : 0 < v₁ := by omega
  have hv₂_pos : 0 < v₂ := by omega
  have hq₁_pos : 0 < q₁ := by omega
  have hd_span : q₁ / 2 ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 := by
    by_cases h14 : v₀ = 1 ∧ 4 ∣ v₁
    · rcases h14 with ⟨hv₀1, ⟨k₀, hk₀⟩⟩
      have hg2 : 2 ≤ g := by
        by_contra hlt2
        have hg1 : g = 1 := by omega
        exact hexc_near ⟨hv₀1, ⟨k₀, hk₀⟩, hg1⟩
      have hq₁_le : q₁ ≤ 2 * k₀ := by nlinarith
      subst hv₀1; rw [hk₀]; omega
    · have hq₁_le : q₁ ≤ v₁ := by nlinarith
      have hspan_v₁ := span_ge_half_of_not_one_four_dvd hv₀ hlt h14
      have : q₁ / 2 ≤ v₁ / 2 := by omega
      omega
  obtain ⟨r, hr_def⟩ : ∃ r : ℤ, r = q₁ / 2 := ⟨q₁ / 2, rfl⟩
  have hr_lo : 1 ≤ r := by omega
  have hr_lt : r < q₁ := by omega
  rcases one_shifted_mod_pair hq₁_pos hk_inv hr_lo hr_lt with
    ⟨c₁, c₂, hc₁_pos, hc₁_lt, hc₂_pos, hc₂_lt, hsum, hmul₁, hmul₂⟩
  obtain ⟨δ_a, hδa_def⟩ : ∃ δ_a : ℤ, δ_a = min c₁ c₂ := ⟨min c₁ c₂, rfl⟩
  have hδa_lo : 1 ≤ δ_a := by rw [hδa_def]; omega
  have hδa_hi : δ_a ≤ r := by rw [hδa_def]; omega
  obtain ⟨s_a, m_a, hdiv_a, hsa_0, hsa_lt⟩ :
      ∃ s_a m_a : ℤ, q₁ * m_a + s_a = q₂ * y * δ_a ∧ 0 ≤ s_a ∧ s_a < q₁ :=
    ⟨(q₂ * y * δ_a) % q₁, (q₂ * y * δ_a) / q₁, Int.mul_ediv_add_emod _ _,
      Int.emod_nonneg _ (ne_of_gt hq₁_pos), Int.emod_lt_of_pos _ hq₁_pos⟩
  have hsa_eq_mod : s_a = (q₂ * y * δ_a) % q₁ := by
    have : q₂ * y * δ_a = s_a + m_a * q₁ := by linarith
    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hsa_0 hsa_lt]
  have hsa_val : s_a = r ∨ s_a = q₁ - r := by
    rw [hsa_eq_mod, hδa_def]
    by_cases hle : c₁ ≤ c₂
    · rw [min_eq_left hle]; exact Or.inl hmul₁
    · rw [min_eq_right (le_of_not_ge hle)]; exact Or.inr hmul₂
  have hcong_a : q₁ ∣ (q₂ * δ_a - v₀ * s_a) := by
    have hy_id : v₀ * y = 1 + g * u * q₁ := by
      have : v₁ * u = g * u * q₁ := by rw [hv₁_eq]; ring
      linarith
    refine ⟨v₀ * m_a - q₂ * δ_a * g * u, ?_⟩
    linear_combination v₀ * hdiv_a.symm - q₂ * δ_a * hy_id
  have hδa_span : δ_a ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 := by omega
  have h2δa_v₁ : 2 * δ_a ≤ v₁ := by
    have : 2 * r ≤ q₁ := by omega
    have : q₁ ≤ v₁ := by nlinarith
    omega
  obtain ⟨d₁, hd₁_def⟩ : ∃ d₁ : ℤ, d₁ = clampedD v₀ v₁ δ_a := ⟨clampedD v₀ v₁ δ_a, rfl⟩
  obtain ⟨d₂, hd₂_def⟩ : ∃ d₂ : ℤ, d₂ = d₁ + δ_a := ⟨d₁ + δ_a, rfl⟩
  rcases clamped_d_bounds hv₀ hlt hδa_lo hδa_span hd₁_def hd₂_def with
    ⟨hd₁_valid, hd₂_valid, hβ₁_a, hα₂_a, _, _⟩
  rcases unclamped_d_of_le_half hv₀ hlt hδa_lo h2δa_v₁ hδa_span hd₁_def hd₂_def with
    ⟨hd₁_unclamped, hba_nn_a, hba_lt_a, hba_gt2_a, hba_eq1_a, hba_eq_a⟩
  have hspan_over := fun {r' : ℤ} (hv₁_odd : v₁ = 2 * r' + 1) (hδr : δ_a ≤ r')
    (h2δ : v₁ - v₀ ≤ 2 * δ_a)
    (hover : (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 < v₁ - δ_a) ↦
    span_overflow_odd_cases hv₀ hlt hv₁_odd hδa_lo hδr h2δ hd₁_def hd₂_def hover
  clear hd₁_def
  have hsm2_a : 0 ≤ 2 * v₀ * q₁ - 4 * v₀ * s_a +
      q₂ * (min (3 * v₁ - 4 * d₁) (3 * v₀) - max (v₁ - 4 * d₂) v₀) := by
    rw [hβ₁_a, hα₂_a]
    have h2s : 2 * s_a ≤ q₁ + 1 := by
      rcases hsa_val with hs | hs <;> (clear * - hs hr_def hq₁_pos; omega)
    have : 2 * v₀ * q₁ - 4 * v₀ * s_a + q₂ * (3 * v₀ - v₀) =
        2 * v₀ * (q₁ + q₂ - 2 * s_a) := by ring
    rw [this]
    clear * - hv₀ hq₂_pos h2s; nlinarith
  by_cases hsm1_a : 0 ≤ 4 * v₀ * s_a - 2 * v₀ * q₁ +
      q₂ * (min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀)
  · exact exists_hit_of_two_bezout_intervals hv₀_pos hv₁_pos hv₂_pos hq₁_pos hg_pos
      hv₁_eq hv₂_eq hbez hd₁_valid.1 hd₁_valid.2 hd₂_valid.1 hd₂_valid.2
      (Or.inr (Or.inr ⟨m_a, s_a, by
        have : d₂ - d₁ = δ_a := by linarith only [hd₂_def]
        rw [this]; linarith only [hdiv_a], hsm1_a, hsm2_a⟩)) θ
  · have hsm1_neg : 4 * v₀ * s_a - 2 * v₀ * q₁ +
        q₂ * (min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀) < 0 := not_le.mp hsm1_a
    have hq₁_odd_sa : q₁ = 2 * r + 1 ∧ s_a = r := by
      by_contra hnot
      have h2s_ge : q₁ ≤ 2 * s_a := by
        rcases hsa_val with hs | hs <;> (clear * - hs hr_def hq₁_pos hnot; omega)
      clear * - hv₀ hq₂_pos h2s_ge hba_nn_a hsm1_neg; nlinarith
    rcases hq₁_odd_sa with ⟨hq₁_odd, hsa_r⟩
    obtain ⟨δ_b, hδb_def⟩ : ∃ δ_b : ℤ, δ_b = q₁ - δ_a := ⟨q₁ - δ_a, rfl⟩
    have hδb_pos : 1 ≤ δ_b := by clear * - hδb_def hδa_hi hq₁_odd hr_lo; omega
    have hg1_or_ge2 : 2 ≤ g ∨ (g = 1 ∧ v₁ - v₀ ≤ 2 * δ_a) := by
      by_cases hg2 : 2 ≤ g
      · exact Or.inl hg2
      · right
        have hg1 : g = 1 := by clear * - hg_pos hg2; omega
        refine ⟨hg1, ?_⟩
        by_contra hlt_diff
        have h2δ_le : 2 * δ_a ≤ v₁ - v₀ - 1 := by clear * - hlt_diff; omega
        have hq₁_eq : q₁ = v₁ := by rw [hv₁_eq, hg1, one_mul]
        have hba_ge : 2 * v₀ - 1 ≤ min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀ :=
          hba_lt_a h2δ_le
        have hsm_bound : -2 * v₀ + q₂ * (2 * v₀ - 1) < 0 := by
          have hlead : 4 * v₀ * s_a - 2 * v₀ * q₁ = -2 * v₀ := by rw [hsa_r, hq₁_odd]; ring
          rw [hlead] at hsm1_neg
          clear * - hq₂_pos hba_ge hsm1_neg; nlinarith
        by_cases hq₂_1 : q₂ = 1
        · rcases hcong_a with ⟨k_c, hk_c⟩
          rw [hq₂_1, one_mul, hsa_r, hq₁_eq] at hk_c
          have hdvd : v₁ ∣ (2 * δ_a + v₀) := ⟨2 * k_c + v₀, by
            have hv₁_2r : v₁ = 2 * r + 1 := by linarith only [hq₁_eq, hq₁_odd]
            linear_combination 2 * hk_c - v₀ * hv₁_2r⟩
          have hle_v₁ := Int.le_of_dvd (by clear * - hδa_lo hv₀; omega : 0 < 2 * δ_a + v₀) hdvd
          clear * - hle_v₁ h2δ_le hv₀; omega
        · have hq₂_2 : 2 ≤ q₂ := by clear * - hq₂_pos hq₂_1; omega
          have hv₀1 : v₀ = 1 := by clear * - hv₀ hq₂_2 hsm_bound; nlinarith
          have hq₂_eq2 : q₂ = 2 := by clear * - hv₀1 hq₂_2 hsm_bound; nlinarith
          rcases hcong_a with ⟨k_c, hk_c⟩
          rw [hq₂_eq2, hv₀1, one_mul, hsa_r, hq₁_eq] at hk_c
          have hdvd : v₁ ∣ (4 * δ_a + 1) := ⟨2 * k_c + 1, by
            have hv₁_2r : v₁ = 2 * r + 1 := by linarith only [hq₁_eq, hq₁_odd]
            linear_combination 2 * hk_c - hv₁_2r⟩
          rcases hdvd with ⟨m_d, hm_d⟩
          have hm1 : m_d = 1 := by clear * - hm_d h2δ_le hv₀1 hδa_lo; nlinarith
          have hv₁_4δ : v₁ = 4 * δ_a + 1 := by rw [hm_d, hm1, mul_one]
          have hba_exact : min (3 * v₁ - 4 * d₂) (3 * v₀) - max (v₁ - 4 * d₁) v₀ = 2 := by
            rw [hd₂_def, hd₁_unclamped, hv₁_4δ, hv₀1]
            clear * - hδa_lo; omega
          rw [hba_exact, hv₀1, hq₂_eq2, hsa_r, hq₁_odd] at hsm1_neg
          clear * - hsm1_neg; omega
    have hδb_span : δ_b ≤ (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 := by
      rcases hg1_or_ge2 with hg2 | ⟨hg1, h2δ_ge⟩
      · by_cases h14 : v₀ = 1 ∧ 4 ∣ v₁
        · rcases h14 with ⟨hv₀1, ⟨k₀, hk₀⟩⟩
          have hg4 : 4 ≤ g := by
            have h4eq : 4 * k₀ = g * (2 * r + 1) := by rw [← hk₀, hv₁_eq, hq₁_odd]
            by_contra hlt4
            have hg23 : g = 2 ∨ g = 3 := by clear * - hg2 hlt4; omega
            clear * - h4eq hg23; rcases hg23 with rfl | rfl <;> omega
          have hq₁_le : q₁ ≤ k₀ := by clear * - hk₀ hv₁_eq hg4 hq₁_pos; nlinarith
          clear * - hδb_def hδa_lo hq₁_le hq₁_pos hv₀1 hk₀
          subst hv₀1; rw [hk₀]; omega
        · have hv₁_ge : 2 * q₁ ≤ v₁ := by clear * - hv₁_eq hg2 hq₁_pos; nlinarith
          have hspan_v₁ := span_ge_half_of_not_one_four_dvd hv₀ hlt h14
          clear * - hδb_def hδa_lo hv₁_ge hspan_v₁; omega
      · have hq₁_eq : q₁ = v₁ := by rw [hv₁_eq, hg1, one_mul]
        have hv₁_odd : v₁ = 2 * r + 1 := by linarith only [hq₁_eq, hq₁_odd]
        by_contra hover_neg
        have hover : (3 * v₁ - v₀) / 4 - (v₁ - 3 * v₀ + 3) / 4 < v₁ - δ_a := by
          clear * - hover_neg hδb_def hq₁_eq; omega
        have hlead_a : 4 * v₀ * s_a - 2 * v₀ * q₁ = -2 * v₀ := by
          rw [hsa_r, hq₁_odd]; ring
        rcases hspan_over hv₁_odd hδa_hi h2δ_ge hover with
          ⟨_, hval_2v₀⟩ | ⟨h2δ_eq1, hv₀2, hval_2v₀m2⟩
        · rw [hlead_a, hval_2v₀] at hsm1_neg
          clear * - hv₀ hq₂_pos hsm1_neg; nlinarith
        · by_cases hq₂_1 : q₂ = 1
          · rcases hcong_a with ⟨k_c, hk_c⟩
            rw [hq₂_1, one_mul, hsa_r, hq₁_eq] at hk_c
            have hdvd1 : v₁ ∣ 1 := ⟨2 * k_c + v₀ - 1, by
              linear_combination 2 * hk_c - h2δ_eq1 - v₀ * hv₁_odd⟩
            have hle1 := Int.le_of_dvd zero_lt_one hdvd1
            clear * - hv₁_odd hr_lo hle1; omega
          · have hq₂_2 : 2 ≤ q₂ := by clear * - hq₂_pos hq₂_1; omega
            rw [hlead_a] at hsm1_neg
            clear * - hv₀2 hq₂_2 hval_2v₀m2 hsm1_neg; nlinarith
    obtain ⟨d₁b, hd₁b_def⟩ : ∃ d₁b : ℤ, d₁b = clampedD v₀ v₁ δ_b := ⟨clampedD v₀ v₁ δ_b, rfl⟩
    obtain ⟨d₂b, hd₂b_def⟩ : ∃ d₂b : ℤ, d₂b = d₁b + δ_b := ⟨d₁b + δ_b, rfl⟩
    rcases clamped_d_bounds hv₀ hlt hδb_pos hδb_span hd₁b_def hd₂b_def with
      ⟨hd₁b_valid, hd₂b_valid, hβ₁b, hα₂b, hnn_b, hdiff_ge_b⟩
    clear hd₁b_def
    obtain ⟨s_b, m_b, hdiv_b, hsb_0, hsb_lt⟩ :
        ∃ s_b m_b : ℤ, q₁ * m_b + s_b = q₂ * y * δ_b ∧ 0 ≤ s_b ∧ s_b < q₁ :=
      ⟨(q₂ * y * δ_b) % q₁, (q₂ * y * δ_b) / q₁, Int.mul_ediv_add_emod _ _,
        Int.emod_nonneg _ (ne_of_gt hq₁_pos), Int.emod_lt_of_pos _ hq₁_pos⟩
    have hsb_eq : s_b = r + 1 := by
      have hsb_mod : s_b = (q₂ * y * δ_b) % q₁ := by
        have : q₂ * y * δ_b = s_b + m_b * q₁ := by linarith only [hdiv_b]
        rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hsb_0 hsb_lt]
      have heq : q₂ * y * δ_b = (r + 1) + (q₂ * y - m_a - 1) * q₁ := by
        rw [hsa_r] at hdiv_a
        linear_combination q₂ * y * hδb_def + hdiv_a + hq₁_odd
      rw [hsb_mod, heq, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by clear * - hr_lo; omega) (by clear * - hr_lo hq₁_odd; omega)]
    have hsm2_b : 0 ≤ 2 * v₀ * q₁ - 4 * v₀ * s_b +
        q₂ * (min (3 * v₁ - 4 * d₁b) (3 * v₀) - max (v₁ - 4 * d₂b) v₀) := by
      rw [hβ₁b, hα₂b, hsb_eq, hq₁_odd]
      have : 2 * v₀ * (2 * r + 1) - 4 * v₀ * (r + 1) + q₂ * (3 * v₀ - v₀) =
          2 * v₀ * (q₂ - 1) := by ring
      rw [this]; clear * - hv₀ hq₂_pos; nlinarith
    have hsm1_b : 0 ≤ 4 * v₀ * s_b - 2 * v₀ * q₁ +
        q₂ * (min (3 * v₁ - 4 * d₂b) (3 * v₀) - max (v₁ - 4 * d₁b) v₀) := by
      have hlead : 4 * v₀ * s_b - 2 * v₀ * q₁ = 2 * v₀ := by
        rw [hsb_eq, hq₁_odd]; ring
      rw [hlead]
      rcases hg1_or_ge2 with hg2 | ⟨hg1, h2δ_ge⟩
      · have h2δb_v₁ : 2 * δ_b ≤ v₁ := by
          have hv1_2q : 2 * q₁ ≤ v₁ := by clear * - hv₁_eq hg2 hq₁_pos; nlinarith
          clear * - hv1_2q hδb_def hδa_lo; omega
        have hval_nn := hnn_b h2δb_v₁
        clear * - hv₀ hq₂_pos hval_nn; nlinarith
      · have hq₁_eq : q₁ = v₁ := by rw [hv₁_eq, hg1, one_mul]
        have h2δb_ge : v₁ - v₀ + 2 ≤ 2 * δ_b := by
          clear * - hδb_def hq₁_eq hq₁_odd hδa_hi hv₀; omega
        have hdiff_ge := hdiff_ge_b h2δb_ge
        have hlead_a : 4 * v₀ * s_a - 2 * v₀ * q₁ = -2 * v₀ := by
          rw [hsa_r, hq₁_odd]; ring
        by_cases h2δ_gt2 : v₁ - v₀ + 2 ≤ 2 * δ_a
        · have hba_a := hba_gt2_a h2δ_gt2
          rw [hlead_a, hba_a] at hsm1_neg
          have hneg_rel : 2 * v₁ - 4 * δ_b = -(2 * v₁ - 4 * δ_a) := by
            clear * - hδb_def hq₁_eq; omega
          clear * - hq₂_pos hsm1_neg hdiff_ge hneg_rel; nlinarith
        · by_cases h2δ_eq1 : 2 * δ_a = v₁ - v₀ + 1
          · have hv₀2 : 2 ≤ v₀ := by clear * - h2δ_eq1 hq₁_eq hq₁_odd hδa_hi; omega
            have hba_ge1 := hba_eq1_a h2δ_eq1
            rw [hlead_a] at hsm1_neg
            have hsm_a_bound : -2 * v₀ + q₂ * (2 * v₀ - 3) < 0 := by
              clear * - hq₂_pos hba_ge1 hsm1_neg; nlinarith
            have hval_b_rel : 2 * v₁ - 4 * δ_b = 2 - 2 * v₀ := by
              clear * - hδb_def hq₁_eq h2δ_eq1; omega
            by_cases hq₂_1 : q₂ = 1
            · rw [hq₂_1, one_mul]
              clear * - hdiff_ge hval_b_rel; omega
            · by_cases hq₂_2 : q₂ = 2
              · have hv₀_eq2 : v₀ = 2 := by
                  rw [hq₂_2] at hsm_a_bound; clear * - hv₀2 hsm_a_bound; omega
                rw [hq₂_2]
                linarith only [hv₀_eq2, hdiff_ge, hval_b_rel]
              · have hq₂_3 : 3 ≤ q₂ := by clear * - hq₂_pos hq₂_1 hq₂_2; omega
                have hv₀_eq2 : v₀ = 2 := by clear * - hv₀2 hq₂_3 hsm_a_bound; nlinarith
                have hq₂_eq3 : q₂ = 3 := by
                  rw [hv₀_eq2] at hsm_a_bound; clear * - hq₂_3 hsm_a_bound; omega
                have hδa_r : δ_a = r := by
                  clear * - h2δ_eq1 hv₀_eq2 hq₁_eq hq₁_odd; omega
                rcases hcong_a with ⟨k_c, hk_c⟩
                rw [hq₂_eq3, hv₀_eq2, hsa_r, hδa_r, hq₁_odd] at hk_c
                have hdvd_r : (2 * r + 1) ∣ r := ⟨k_c, by linarith only [hk_c]⟩
                have hle_r := Int.le_of_dvd (by clear * - hr_lo; omega : 0 < r) hdvd_r
                clear * - hr_lo hle_r; omega
          · have h2δ_eq : 2 * δ_a = v₁ - v₀ := by
              clear * - h2δ_ge h2δ_gt2 h2δ_eq1; omega
            by_cases hq₂_1 : q₂ = 1
            · have hrel0 : 2 * v₁ - 4 * δ_b = -2 * v₀ := by
                clear * - hδb_def hq₁_eq h2δ_eq; omega
              rw [hq₂_1, one_mul]
              clear * - hdiff_ge hrel0; omega
            · by_cases hq₂_2 : q₂ = 2
              · rcases hcong_a with ⟨k_c, hk_c⟩
                rw [hq₂_2, hsa_r, hq₁_eq, h2δ_eq] at hk_c
                have hv₁_2r : v₁ = 2 * r + 1 := by linarith only [hq₁_eq, hq₁_odd]
                have hdvd_prod : v₁ ∣ v₀ * (r + 1) := ⟨1 - k_c, by linarith only [hk_c, hv₁_2r]⟩
                rcases hdvd_prod with ⟨m_p, hm_p⟩
                have hdvd_r1 : v₁ ∣ (r + 1) := ⟨y * m_p - u * (r + 1), by
                  linear_combination -(r + 1) * hbez + y * hm_p⟩
                have hle_r1 := Int.le_of_dvd (by clear * - hr_lo; omega : 0 < r + 1) hdvd_r1
                clear * - hv₁_2r hr_lo hle_r1; omega
              · have hq₂_3 : 3 ≤ q₂ := by clear * - hq₂_pos hq₂_1 hq₂_2; omega
                by_cases hv₀_2 : 2 ≤ v₀
                · have hba_ge2 := hba_eq_a h2δ_eq
                  rw [hlead_a] at hsm1_neg
                  clear * - hv₀_2 hq₂_3 hba_ge2 hsm1_neg; nlinarith
                · have hv₀1 : v₀ = 1 := by clear * - hv₀ hv₀_2; omega
                  have hr_eq : r = δ_a := by
                    clear * - h2δ_eq hv₀1 hq₁_eq hq₁_odd; omega
                  rcases hcong_a with ⟨k_c, hk_c⟩
                  rw [hv₀1, one_mul, hsa_r, ← hr_eq, hq₁_eq] at hk_c
                  have hv₁_2r : v₁ = 2 * r + 1 := by linarith only [hq₁_eq, hq₁_odd]
                  have hdvd_qm1 : v₁ ∣ (q₂ - 1) := ⟨q₂ - 1 - 2 * k_c, by
                    linear_combination -(q₂ - 1) * hv₁_2r - 2 * hk_c⟩
                  have hle_qm1 := Int.le_of_dvd (by clear * - hq₂_3; omega : 0 < q₂ - 1) hdvd_qm1
                  have hq₂_lt_v₁ : q₂ < v₁ := by
                    have hv₂_eq' : v₂ = q₂ := by rw [hv₂_eq, hg1, one_mul]
                    linarith only [hv₂_lt, hv₂_eq']
                  clear * - hle_qm1 hq₂_lt_v₁; omega
    exact exists_hit_of_two_bezout_intervals hv₀_pos hv₁_pos hv₂_pos hq₁_pos hg_pos
      hv₁_eq hv₂_eq hbez hd₁b_valid.1 hd₁b_valid.2 hd₂b_valid.1 hd₂b_valid.2
      (Or.inr (Or.inr ⟨m_b, s_b, by
        have : d₂b - d₁b = δ_b := by linarith only [hd₂b_def]
        rw [this]; linarith only [hdiv_b], hsm1_b, hsm2_b⟩)) θ

/-- Core coprime ordered case (`1 ≤ v₀ < v₁`, `gcd(v₀, v₁) = 1`, `1 ≤ v₂`, excluding
`(1, 4m, 1)`) of the One-Shifted Three-Runner Theorem. -/
private lemma one_shifted_coprime_lt {v₀ v₁ v₂ : ℤ}
    (hv₀ : 1 ≤ v₀) (hlt : v₀ < v₁) (hgcd : Int.gcd v₀ v₁ = 1) (hv₂ : 1 ≤ v₂)
    (hnot_exc : ¬ (v₀ = 1 ∧ v₂ = 1 ∧ 4 ∣ v₁)) (θ : ℝ) :
    ∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ) := by
  have hv₀_pos : 0 < v₀ := by omega
  have hv₁_pos : 0 < v₁ := by omega
  have hv₂_pos : 0 < v₂ := by omega
  obtain ⟨y, u, hbez⟩ : ∃ y u : ℤ, v₀ * y - v₁ * u = 1 := by
    refine ⟨Int.gcdA v₀ v₁, -Int.gcdB v₀ v₁, ?_⟩
    have h := Int.gcd_eq_gcd_ab v₀ v₁
    rw [hgcd] at h; push_cast at h; linarith
  by_cases hv₁₂ : v₁ ≤ v₂
  · exact one_shifted_coprime_lt_ge hv₀ hlt hv₁₂ hbez θ
  have hv₂_lt : v₂ < v₁ := not_le.mp hv₁₂
  obtain ⟨g, q₁, q₂, hg_pos, hq₁_ge2, hq₂_pos, hv₁_eq, hv₂_eq, inv, k_inv, hk_inv⟩ :
      ∃ g q₁ q₂ : ℤ, 0 < g ∧ 2 ≤ q₁ ∧ 0 < q₂ ∧ v₁ = g * q₁ ∧ v₂ = g * q₂ ∧
        ∃ inv k_inv : ℤ, (q₂ * y) * inv = 1 + k_inv * q₁ := by
    let g₀ : ℤ := (Int.gcd v₁ v₂ : ℤ)
    have hg_dvd₁ : g₀ ∣ v₁ := Int.gcd_dvd_left v₁ v₂
    have hg_dvd₂ : g₀ ∣ v₂ := Int.gcd_dvd_right v₁ v₂
    have hg_pos : 0 < g₀ := int_gcd_pos_of_pos_left hv₁_pos v₂
    let q₁₀ : ℤ := v₁ / g₀
    let q₂₀ : ℤ := v₂ / g₀
    have hv₁_eq : v₁ = g₀ * q₁₀ := (Int.mul_ediv_cancel' hg_dvd₁).symm
    have hv₂_eq : v₂ = g₀ * q₂₀ := (Int.mul_ediv_cancel' hg_dvd₂).symm
    have hq₁_ge2 : 2 ≤ q₁₀ := by
      by_contra hle1
      have : v₁ ≤ g₀ := by nlinarith
      have : g₀ ≤ v₂ := Int.le_of_dvd hv₂_pos hg_dvd₂
      omega
    have hq₂_pos : 0 < q₂₀ := by nlinarith
    let a_g : ℤ := Int.gcdA v₁ v₂
    let b_g : ℤ := Int.gcdB v₁ v₂
    have hbez_g : q₁₀ * a_g + q₂₀ * b_g = 1 := by
      have h := Int.gcd_eq_gcd_ab v₁ v₂
      change g₀ = v₁ * a_g + v₂ * b_g at h
      rw [hv₁_eq, hv₂_eq] at h
      have : g₀ * (q₁₀ * a_g + q₂₀ * b_g - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hg0 | h0 <;> omega
    refine ⟨g₀, q₁₀, q₂₀, hg_pos, hq₁_ge2, hq₂_pos, hv₁_eq, hv₂_eq,
      v₀ * b_g, g₀ * u * (1 - q₁₀ * a_g) - a_g, ?_⟩
    have hy_id : v₀ * y = 1 + g₀ * q₁₀ * u := by rw [← hv₁_eq]; linarith
    have hq₂_id : q₂₀ * b_g = 1 - q₁₀ * a_g := by linarith
    calc
      (q₂₀ * y) * (v₀ * b_g) = (v₀ * y) * (q₂₀ * b_g) := by ring
      _ = (1 + g₀ * q₁₀ * u) * (1 - q₁₀ * a_g) := by rw [hy_id, hq₂_id]
      _ = 1 + (g₀ * u * (1 - q₁₀ * a_g) - a_g) * q₁₀ := by ring
  have hq₁_pos : 0 < q₁ := by omega
  by_cases hexc_near : v₀ = 1 ∧ 4 ∣ v₁ ∧ g = 1
  · rcases hexc_near with ⟨hv₀1, ⟨k₀, hk₀⟩, hg1⟩
    have hk₀_pos : 1 ≤ k₀ := by omega
    have hv₂_ge2 : 2 ≤ v₂ := by
      by_contra hlt2
      have hv₂1 : v₂ = 1 := by omega
      exact hnot_exc ⟨hv₀1, hv₂1, ⟨k₀, hk₀⟩⟩
    have hq₁_4k : q₁ = 4 * k₀ := by rw [hg1, one_mul] at hv₁_eq; omega
    have hq₂_v₂ : q₂ = v₂ := by rw [hg1, one_mul] at hv₂_eq; omega
    rcases one_shifted_mod_pair hq₁_pos hk_inv (t := 2 * k₀ - 1) (by omega) (by omega) with
      ⟨c₁, c₂, hc₁_pos, hc₁_lt, hc₂_pos, hc₂_lt, hsum, hmul₁, hmul₂⟩
    obtain ⟨δ, hδ_def⟩ : ∃ δ : ℤ, δ = min c₁ c₂ := ⟨min c₁ c₂, rfl⟩
    have hc₁_ne_2k : c₁ ≠ 2 * k₀ := by
      intro h2k
      have hdiv := Int.mul_ediv_add_emod (q₂ * y * c₁) q₁
      rw [hmul₁, h2k, hq₁_4k] at hdiv
      have : 2 ∣ (2 * k₀ - 1) := ⟨(q₂ * y) * k₀ - 2 * k₀ * ((q₂ * y * (2 * k₀)) / (4 * k₀)), by
        have h1 : 4 * k₀ * ((q₂ * y * (2 * k₀)) / (4 * k₀)) + (2 * k₀ - 1) =
            (q₂ * y) * (2 * k₀) := by simpa [mul_assoc] using hdiv
        linarith⟩
      omega
    have hδ_lo : 1 ≤ δ := by rw [hδ_def]; omega
    have hδ_hi : δ ≤ 2 * k₀ - 1 := by rw [hδ_def]; omega
    let s : ℤ := (q₂ * y * δ) % q₁
    let m : ℤ := (q₂ * y * δ) / q₁
    have hms : q₂ * y * ((k₀ + δ) - k₀) = m * q₁ + s := by
      have hdiv := Int.mul_ediv_add_emod (q₂ * y * δ) q₁
      have : (k₀ + δ) - k₀ = δ := by ring
      rw [this]; dsimp [m, s]; linarith
    have hs_val : s = 2 * k₀ - 1 ∨ s = 2 * k₀ + 1 := by
      dsimp [s]; rw [hδ_def]
      by_cases hle : c₁ ≤ c₂
      · rw [min_eq_left hle]; exact Or.inl hmul₁
      · rw [min_eq_right (le_of_not_ge hle)]; right
        have : q₁ - (2 * k₀ - 1) = 2 * k₀ + 1 := by omega
        rw [← this]; exact hmul₂
    refine exists_hit_of_two_bezout_intervals hv₀_pos hv₁_pos hv₂_pos hq₁_pos hg_pos
      hv₁_eq hv₂_eq hbez (d₁ := k₀) (d₂ := k₀ + δ)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr ⟨m, s, hms, ?_, ?_⟩)) θ
    · have hgap1 : min (3 * v₁ - 4 * (k₀ + δ)) (3 * v₀) - max (v₁ - 4 * k₀) v₀ = 2 := by omega
      rw [hgap1, hv₀1, hq₁_4k, hq₂_v₂]
      rcases hs_val with hs | hs <;> omega
    · have hgap2 : min (3 * v₁ - 4 * k₀) (3 * v₀) - max (v₁ - 4 * (k₀ + δ)) v₀ = 2 := by omega
      rw [hgap2, hv₀1, hq₁_4k, hq₂_v₂]
      rcases hs_val with hs | hs <;> omega
  · exact one_shifted_coprime_lt_main hv₀ hlt hv₂ hv₂_lt hg_pos hq₁_ge2 hq₂_pos
      hv₁_eq hv₂_eq hbez hk_inv hexc_near θ

/-- Sufficiency in the exceptional `(1, 4m, 1)` family whenever `1 / (16 m) ≤ distInt (θ - 1 / 2)`:
evaluating on `[L_m, R_m]` (`d = m`) or `[L_{3m-1}, R_{3m-1}]` (`d = 3m - 1`) hits `[1/4, 3/4]`. -/
private lemma one_shifted_exc_hit_of_distInt_ge {m : ℤ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 1 / (16 * (m : ℝ)) ≤ distInt (θ - 1 / 2)) :
    ∃ t : ℝ, 1 / 4 ≤ distInt (((1 : ℤ) : ℝ) * t) ∧
      1 / 4 ≤ distInt (((4 * m : ℤ) : ℝ) * t) ∧
      1 / 4 ≤ distInt (((1 : ℤ) : ℝ) * t + θ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h16m : (0 : ℝ) < 16 * (m : ℝ) := by linarith
  let f : ℝ := Int.fract (θ - 1 / 2)
  have hf_lo : 1 / (16 * (m : ℝ)) ≤ f := by
    simp only [distInt_eq_fract] at hθ; exact le_trans hθ (min_le_left _ _)
  have hf_hi : f ≤ 1 - 1 / (16 * (m : ℝ)) := by
    simp only [distInt_eq_fract] at hθ
    have := le_trans hθ (min_le_right _ _)
    linarith
  have hθ_decomp : θ = (f - 1 / 2) + ((⌊θ - 1 / 2⌋ : ℝ) + 1) := by
    dsimp [f]; linarith [Int.floor_add_fract (θ - 1 / 2)]
  let n : ℤ := -(⌊θ - 1 / 2⌋ + 1)
  have hθn : θ + (n : ℝ) = f - 1 / 2 := by
    dsimp [n]; push_cast; linarith
  have hbez : (1 : ℤ) * 1 - (4 * m) * 0 = 1 := by ring
  by_cases hhalf : f ≤ 1 / 2
  · -- `θ + n ∈ [-1 / 2 + 1 / (16m), 0] ⊆ [1/4 - R_{3m-1}, 3/4 - L_{3m-1}]` (`d = 3m - 1`):
    refine exists_hit_of_bezout_interval (v₀ := 1) (v₁ := 4 * m) (v₂ := 1) (u := 0) (y := 1)
      (d := 3 * m - 1) (n := n) zero_lt_one (by omega) zero_lt_one hbez
      (by omega) (by omega) ?_ ?_
    · rw [hθn]
      have hmin : min (3 * (4 * m) - 4 * (3 * m - 1)) (3 * 1) = (3 : ℤ) := by omega
      rw [hmin]
      have heq : (((4 * 1 * (3 * m - 1) * 1 + 3 : ℤ) : ℝ) / ((4 * 1 * (4 * m) : ℤ) : ℝ)) =
          (12 * (m : ℝ) - 1) / (16 * (m : ℝ)) := by push_cast; ring
      rw [heq]
      have : 1 / 4 - ((1 : ℤ) : ℝ) * ((12 * (m : ℝ) - 1) / (16 * (m : ℝ))) =
          -1 / 2 + 1 / (16 * (m : ℝ)) := by
        push_cast; field_simp [ne_of_gt h16m]; ring
      linarith
    · rw [hθn]
      have hmax : max (4 * m - 4 * (3 * m - 1)) 1 = (1 : ℤ) := by omega
      rw [hmax]
      have heq : (((4 * 1 * (3 * m - 1) * 1 + 1 : ℤ) : ℝ) / ((4 * 1 * (4 * m) : ℤ) : ℝ)) =
          (12 * (m : ℝ) - 3) / (16 * (m : ℝ)) := by push_cast; ring
      rw [heq]
      have : (0 : ℝ) ≤ 3 / 4 - ((1 : ℤ) : ℝ) * ((12 * (m : ℝ) - 3) / (16 * (m : ℝ))) := by
        push_cast; rw [sub_nonneg, one_mul, div_le_div_iff₀ h16m (by norm_num)]; linarith
      linarith
  · -- `1 / 2 < f ≤ 1 - 1 / (16m) ⇒ θ + n ∈ (0, 1 / 2 - 1 / (16m)] ⊆ [1/4 - R_m, 3/4 - L_m]`:
    refine exists_hit_of_bezout_interval (v₀ := 1) (v₁ := 4 * m) (v₂ := 1) (u := 0) (y := 1)
      (d := m) (n := n) zero_lt_one (by omega) zero_lt_one hbez
      (by omega) (by omega) ?_ ?_
    · rw [hθn]
      have hmin : min (3 * (4 * m) - 4 * m) (3 * 1) = (3 : ℤ) := by omega
      rw [hmin]
      have heq : (((4 * 1 * m * 1 + 3 : ℤ) : ℝ) / ((4 * 1 * (4 * m) : ℤ) : ℝ)) =
          (4 * (m : ℝ) + 3) / (16 * (m : ℝ)) := by push_cast; ring
      rw [heq]
      have : 1 / 4 - ((1 : ℤ) : ℝ) * ((4 * (m : ℝ) + 3) / (16 * (m : ℝ))) ≤ 0 := by
        push_cast; rw [sub_nonpos, one_mul, div_le_div_iff₀ (by norm_num) h16m]; linarith
      linarith
    · rw [hθn]
      have hmax : max (4 * m - 4 * m) 1 = (1 : ℤ) := by omega
      rw [hmax]
      have heq : (((4 * 1 * m * 1 + 1 : ℤ) : ℝ) / ((4 * 1 * (4 * m) : ℤ) : ℝ)) =
          (4 * (m : ℝ) + 1) / (16 * (m : ℝ)) := by push_cast; ring
      rw [heq]
      have : 3 / 4 - ((1 : ℤ) : ℝ) * ((4 * (m : ℝ) + 1) / (16 * (m : ℝ))) =
          1 / 2 - 1 / (16 * (m : ℝ)) := by
        push_cast; field_simp [ne_of_gt h16m]; ring
      linarith

/-- **The Sharp One-Shifted Three-Runner Theorem**:
for any positive integers `v₀, v₁, v₂ ≥ 1` with `gcd(gcd(v₀, v₁), v₂) = 1` and any real shift
`θ ∈ ℝ`, EITHER:
* `v₂ = 1 ∧ v₀ = 1 ∧ 4 ∣ v₁ ∧ distInt (θ - 1 / 2) < 1 / (4 * v₁)`, OR
* `v₂ = 1 ∧ v₁ = 1 ∧ 4 ∣ v₀ ∧ distInt (θ - 1 / 2) < 1 / (4 * v₀)`, OR
* there exists `t ∈ ℝ` such that `1 / 4 ≤ distInt (v₀ * t)`, `1 / 4 ≤ distInt (v₁ * t)`, and
  `1 / 4 ≤ distInt (v₂ * t + θ)`. -/
theorem one_shifted_three_runner_quarter {v₀ v₁ v₂ : ℤ}
    (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hgcd : Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ = 1) (θ : ℝ) :
    (v₂ = 1 ∧ v₀ = 1 ∧ 4 ∣ v₁ ∧ distInt (θ - 1 / 2) < 1 / (4 * (v₁ : ℝ))) ∨
    (v₂ = 1 ∧ v₁ = 1 ∧ 4 ∣ v₀ ∧ distInt (θ - 1 / 2) < 1 / (4 * (v₀ : ℝ))) ∨
    (∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ)) := by
  let g₀ : ℤ := (Int.gcd v₀ v₁ : ℤ)
  have hg₀_pos : 0 < g₀ := int_gcd_pos_of_pos_left (by omega : 0 < v₀) v₁
  by_cases hg₀_ge2 : 2 ≤ g₀
  · -- Case `gcd(v₀, v₁) ≥ 2`: periodic coset shift mod `1 / g₀` hits `[1/4, 3/4]` for every `θ`:
    right; right
    have hdvd₀ : g₀ ∣ v₀ := Int.gcd_dvd_left v₀ v₁
    have hdvd₁ : g₀ ∣ v₁ := Int.gcd_dvd_right v₀ v₁
    let a₀ : ℤ := v₀ / g₀
    let a₁ : ℤ := v₁ / g₀
    have hv₀_eq : v₀ = g₀ * a₀ := (Int.mul_ediv_cancel' hdvd₀).symm
    have hv₁_eq : v₁ = g₀ * a₁ := (Int.mul_ediv_cancel' hdvd₁).symm
    have ha₀_pos : 0 < a₀ := by nlinarith
    have ha₁_pos : 0 < a₁ := by nlinarith
    rcases inhomogeneous_two_runner_quarter (s₁ := (a₀ : ℝ)) (s₂ := (a₁ : ℝ))
        (by exact_mod_cast (ne_of_gt ha₀_pos)) (by exact_mod_cast (ne_of_gt ha₁_pos)) 0 0 with
      ⟨u₀, hu₀_0, hu₀_1⟩
    rw [zero_add] at hu₀_0 hu₀_1
    have hg₀R_pos : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg₀_pos
    have hbez_v₂ : v₂ * Int.gcdA v₂ g₀ + g₀ * Int.gcdB v₂ g₀ = 1 := by
      have h := Int.gcd_eq_gcd_ab v₂ g₀
      have hcomm : Int.gcd v₂ g₀ = Int.gcd g₀ v₂ := Int.gcd_comm v₂ g₀
      rw [hcomm, hgcd] at h
      push_cast at h; linarith
    let ψ : ℝ := (v₂ : ℝ) * (u₀ / (g₀ : ℝ)) + θ
    let m₀ : ℤ := ⌈(g₀ : ℝ) * (1 / 4 - ψ)⌉
    let k : ℤ := m₀ * Int.gcdA v₂ g₀
    let t : ℝ := (u₀ + (k : ℝ)) / (g₀ : ℝ)
    refine ⟨t, ?_, ?_, ?_⟩
    · have heq : (v₀ : ℝ) * t = (a₀ : ℝ) * u₀ + ((a₀ * k : ℤ) : ℝ) := by
        dsimp [t]; rw [hv₀_eq]; push_cast; field_simp [ne_of_gt hg₀R_pos]
      rwa [heq, distInt_add_int]
    · have heq : (v₁ : ℝ) * t = (a₁ : ℝ) * u₀ + ((a₁ * k : ℤ) : ℝ) := by
        dsimp [t]; rw [hv₁_eq]; push_cast; field_simp [ne_of_gt hg₀R_pos]
      rwa [heq, distInt_add_int]
    · have hv₂k : (v₂ : ℝ) * (k : ℝ) = (m₀ : ℝ) - (g₀ : ℝ) * ((m₀ * Int.gcdB v₂ g₀ : ℤ) : ℝ) := by
        dsimp [k]; push_cast
        have hR : (v₂ : ℝ) * (Int.gcdA v₂ g₀ : ℝ) + (g₀ : ℝ) * (Int.gcdB v₂ g₀ : ℝ) = 1 := by
          exact_mod_cast hbez_v₂
        linear_combination (m₀ : ℝ) * hR
      have heq : (v₂ : ℝ) * t + θ =
          (ψ + (m₀ : ℝ) / (g₀ : ℝ)) - ((m₀ * Int.gcdB v₂ g₀ : ℤ) : ℝ) := by
        dsimp [t, ψ]; field_simp [ne_of_gt hg₀R_pos]; linear_combination hv₂k
      rw [heq, distInt_sub_int]
      have hm_lo : (g₀ : ℝ) * (1 / 4 - ψ) ≤ (m₀ : ℝ) := Int.le_ceil _
      have hm_hi : (m₀ : ℝ) < (g₀ : ℝ) * (1 / 4 - ψ) + 1 := Int.ceil_lt_add_one _
      have hg2R : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
      have hlo : 1 / 4 ≤ ψ + (m₀ : ℝ) / (g₀ : ℝ) := by
        have := (le_div_iff₀ hg₀R_pos).mpr (by linarith : (1 / 4 - ψ) * (g₀ : ℝ) ≤ (m₀ : ℝ))
        linarith
      have hhi : ψ + (m₀ : ℝ) / (g₀ : ℝ) ≤ 3 / 4 := by
        have h1 : (m₀ : ℝ) / (g₀ : ℝ) < (1 / 4 - ψ) + 1 / (g₀ : ℝ) := by
          rw [div_lt_iff₀ hg₀R_pos]
          have : ((1 / 4 - ψ) + 1 / (g₀ : ℝ)) * (g₀ : ℝ) = (g₀ : ℝ) * (1 / 4 - ψ) + 1 := by
            field_simp [ne_of_gt hg₀R_pos]
          linarith
        have h2 : 1 / (g₀ : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hg2R
        linarith
      exact quarter_le_distInt_of_mem_Icc hlo hhi
  · -- Now `gcd(v₀, v₁) = 1`:
    have hg₀_1 : Int.gcd v₀ v₁ = 1 := by
      have : (Int.gcd v₀ v₁ : ℤ) = (1 : ℕ) := by dsimp [g₀] at hg₀_pos hg₀_ge2; omega
      exact Int.ofNat_inj.mp this
    rcases lt_trichotomy v₀ v₁ with hlt | heq | hgt
    · by_cases hexc : v₀ = 1 ∧ v₂ = 1 ∧ 4 ∣ v₁
      · rcases hexc with ⟨rfl, rfl, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by omega
        by_cases hθ_lt : distInt (θ - 1 / 2) < 1 / (4 * ((4 * m : ℤ) : ℝ))
        · exact Or.inl ⟨rfl, rfl, ⟨m, rfl⟩, hθ_lt⟩
        · right; right
          apply one_shifted_exc_hit_of_distInt_ge hm1
          have : (4 : ℝ) * ((4 * m : ℤ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
          rw [← this]; exact not_lt.mp hθ_lt
      · exact Or.inr (Or.inr (one_shifted_coprime_lt hv₀ hlt hg₀_1 hv₂ hexc θ))
    · -- `v₀ = v₁` and `gcd(v₀, v₁) = 1` forces `v₀ = v₁ = 1`:
      right; right
      subst heq
      have hv₀1 : v₀ = 1 := by
        have : Int.gcd v₀ v₀ = 1 := hg₀_1
        have hself : (Int.gcd v₀ v₀ : ℤ) = v₀ := by
          rw [Int.gcd_self]; exact Int.natAbs_of_nonneg (by omega)
        omega
      subst hv₀1
      rcases exists_mem_Icc_distInt_ge_quarter_of_half_le (a := (1 / 4 : ℝ)) (b := 3 / 4)
          (s := ((v₂ : ℤ) : ℝ)) (by norm_num)
          (by
            have hv₂R : (1 : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast hv₂
            rw [abs_of_nonneg (by linarith)]; linarith) θ with
        ⟨t, ht1, ht2, hdist₂⟩
      refine ⟨t, ?_, ?_, ?_⟩
      · simpa using quarter_le_distInt_of_mem_Icc ht1 ht2
      · simpa using quarter_le_distInt_of_mem_Icc ht1 ht2
      · simpa [add_comm] using hdist₂
    · -- `v₁ < v₀`: swap `v₀` and `v₁`:
      have hg₀_1_symm : Int.gcd v₁ v₀ = 1 := by rw [Int.gcd_comm]; exact hg₀_1
      by_cases hexc : v₁ = 1 ∧ v₂ = 1 ∧ 4 ∣ v₀
      · rcases hexc with ⟨rfl, rfl, ⟨m, rfl⟩⟩
        have hm1 : 1 ≤ m := by omega
        by_cases hθ_lt : distInt (θ - 1 / 2) < 1 / (4 * ((4 * m : ℤ) : ℝ))
        · exact Or.inr (Or.inl ⟨rfl, rfl, ⟨m, rfl⟩, hθ_lt⟩)
        · right; right
          rcases one_shifted_exc_hit_of_distInt_ge hm1 (by
            have : (4 : ℝ) * ((4 * m : ℤ) : ℝ) = 16 * (m : ℝ) := by push_cast; ring
            rw [← this]; exact not_lt.mp hθ_lt) with ⟨t, h1, h4m, hθt⟩
          exact ⟨t, h4m, h1, hθt⟩
      · right; right
        rcases one_shifted_coprime_lt hv₁ hgt hg₀_1_symm hv₂ hexc θ with ⟨t, h1, h0, h2⟩
        exact ⟨t, h0, h1, h2⟩

/-- **Rational-Speed One-Shifted Three-Runner Corollary**:
for any nonzero rationals `r₀ ≠ 0, r₁ ≠ 0, r₂ ≠ 0` and any real shift `θ ∈ ℝ`, EITHER:
* `(∃ m : ℤ, 1 ≤ m ∧ |r₀| = |r₂| ∧ |r₁| = (4 * m : ℚ) * |r₂| ∧ distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)))`, OR
* `(∃ m : ℤ, 1 ≤ m ∧ |r₁| = |r₂| ∧ |r₀| = (4 * m : ℚ) * |r₂| ∧ distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)))`, OR
* `∃ t : ℝ, 1 / 4 ≤ distInt ((r₀ : ℝ) * t) ∧ 1 / 4 ≤ distInt ((r₁ : ℝ) * t) ∧ 1 / 4 ≤ distInt ((r₂ : ℝ) * t + θ)`. -/
theorem one_shifted_three_runner_rat {r₀ r₁ r₂ : ℚ}
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (θ : ℝ) :
    (∃ m : ℤ, 1 ≤ m ∧ |r₀| = |r₂| ∧ |r₁| = (4 * m : ℚ) * |r₂| ∧
      distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ))) ∨
    (∃ m : ℤ, 1 ≤ m ∧ |r₁| = |r₂| ∧ |r₀| = (4 * m : ℚ) * |r₂| ∧
      distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ))) ∨
    (∃ t : ℝ, 1 / 4 ≤ distInt ((r₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₂ : ℝ) * t + θ)) := by
  let D : ℕ := r₀.den * r₁.den * r₂.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos r₀.pos r₁.pos) r₂.pos
  let n₀ : ℤ := |r₀.num| * (r₁.den : ℤ) * (r₂.den : ℤ)
  let n₁ : ℤ := |r₁.num| * (r₀.den : ℤ) * (r₂.den : ℤ)
  let n₂ : ℤ := |r₂.num| * (r₀.den : ℤ) * (r₁.den : ℤ)
  have hn₀_pos : 0 < n₀ := by
    have : 0 < |r₀.num| := abs_pos.mpr (Rat.num_ne_zero.mpr hr₀)
    have h1 : (0 : ℤ) < (r₁.den : ℤ) := by exact_mod_cast r₁.pos
    have h2 : (0 : ℤ) < (r₂.den : ℤ) := by exact_mod_cast r₂.pos
    dsimp [n₀]; positivity
  have hn₁_pos : 0 < n₁ := by
    have : 0 < |r₁.num| := abs_pos.mpr (Rat.num_ne_zero.mpr hr₁)
    have h1 : (0 : ℤ) < (r₀.den : ℤ) := by exact_mod_cast r₀.pos
    have h2 : (0 : ℤ) < (r₂.den : ℤ) := by exact_mod_cast r₂.pos
    dsimp [n₁]; positivity
  have hn₂_pos : 0 < n₂ := by
    have : 0 < |r₂.num| := abs_pos.mpr (Rat.num_ne_zero.mpr hr₂)
    have h1 : (0 : ℤ) < (r₀.den : ℤ) := by exact_mod_cast r₀.pos
    have h2 : (0 : ℤ) < (r₁.den : ℤ) := by exact_mod_cast r₁.pos
    dsimp [n₂]; positivity
  -- Direct `Rat.num_div_den` identity:
  have hrat_abs : ∀ q : ℚ, |q| = (|q.num| : ℚ) / (q.den : ℚ) := by
    intro q
    have hden_abs : |(q.den : ℚ)| = (q.den : ℚ) := abs_of_nonneg (Nat.cast_nonneg q.den)
    have hnum_abs : |(q.num : ℚ)| = ((|q.num| : ℤ) : ℚ) := (Int.cast_abs (R := ℚ) (a := q.num)).symm
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, hnum_abs, hden_abs]
  have hmul₀ : |r₀| * (D : ℚ) = (n₀ : ℚ) := by
    rw [hrat_abs r₀]; dsimp [D, n₀]; push_cast
    have hd : (r₀.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₀.pos)
    field_simp [hd]
  have hmul₁ : |r₁| * (D : ℚ) = (n₁ : ℚ) := by
    rw [hrat_abs r₁]; dsimp [D, n₁]; push_cast
    have hd : (r₁.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₁.pos)
    field_simp [hd]
  have hmul₂ : |r₂| * (D : ℚ) = (n₂ : ℚ) := by
    rw [hrat_abs r₂]; dsimp [D, n₂]; push_cast
    have hd : (r₂.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₂.pos)
    field_simp [hd]
  let g01 : ℤ := (Int.gcd n₀ n₁ : ℤ)
  have hg01_pos : 0 < g01 := int_gcd_pos_of_pos_left hn₀_pos n₁
  let G : ℤ := (Int.gcd g01 n₂ : ℤ)
  have hG_pos : 0 < G := int_gcd_pos_of_pos_left hg01_pos n₂
  have hG_dvd₀ : G ∣ n₀ := dvd_trans (Int.gcd_dvd_left g01 n₂) (Int.gcd_dvd_left n₀ n₁)
  have hG_dvd₁ : G ∣ n₁ := dvd_trans (Int.gcd_dvd_left g01 n₂) (Int.gcd_dvd_right n₀ n₁)
  have hG_dvd₂ : G ∣ n₂ := Int.gcd_dvd_right g01 n₂
  let v₀ : ℤ := n₀ / G
  let v₁ : ℤ := n₁ / G
  let v₂ : ℤ := n₂ / G
  have hn₀_eq : n₀ = G * v₀ := (Int.mul_ediv_cancel' hG_dvd₀).symm
  have hn₁_eq : n₁ = G * v₁ := (Int.mul_ediv_cancel' hG_dvd₁).symm
  have hn₂_eq : n₂ = G * v₂ := (Int.mul_ediv_cancel' hG_dvd₂).symm
  have hv₀_pos : 1 ≤ v₀ := by nlinarith
  have hv₁_pos : 1 ≤ v₁ := by nlinarith
  have hv₂_pos : 1 ≤ v₂ := by nlinarith
  have hgcd_v : Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ = 1 := by
    let H : ℤ := (Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ : ℤ)
    have hH_pos : 0 < H := int_gcd_pos_of_pos_left (int_gcd_pos_of_pos_left (by omega) v₁) v₂
    have hH0 : G * H ∣ n₀ := by
      rw [hn₀_eq]; exact mul_dvd_mul_left G (dvd_trans (Int.gcd_dvd_left _ v₂) (Int.gcd_dvd_left v₀ v₁))
    have hH1 : G * H ∣ n₁ := by
      rw [hn₁_eq]; exact mul_dvd_mul_left G (dvd_trans (Int.gcd_dvd_left _ v₂) (Int.gcd_dvd_right v₀ v₁))
    have hH2 : G * H ∣ n₂ := by
      rw [hn₂_eq]; exact mul_dvd_mul_left G (Int.gcd_dvd_right _ v₂)
    have hGH_g01 : G * H ∣ g01 := Int.dvd_coe_gcd hH0 hH1
    have hGH_G : G * H ∣ G := Int.dvd_coe_gcd hGH_g01 hH2
    have hle : G * H ≤ G := Int.le_of_dvd hG_pos hGH_G
    have hH_ge1 : 1 ≤ H := by omega
    have hH_le1 : H ≤ 1 := by nlinarith
    have hH1_eq : (Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ : ℤ) = (1 : ℕ) := by
      change H = 1; omega
    exact Int.ofNat_inj.mp hH1_eq
  rcases one_shifted_three_runner_quarter hv₀_pos hv₁_pos hv₂_pos hgcd_v θ with
    ⟨hv₂1, hv₀1, ⟨m, hm_eq⟩, hθ_lt⟩ | ⟨hv₂1, hv₁1, ⟨m, hm_eq⟩, hθ_lt⟩ | ⟨t₀, ht₀_0, ht₀_1, ht₀_2⟩
  · left
    have hm1 : 1 ≤ m := by omega
    have hθ_orig : distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)) := by
      have h16 : (4 : ℝ) * (v₁ : ℝ) = 16 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
      rwa [h16] at hθ_lt
    have hD_nz : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD_pos)
    have hr₀_eq : |r₀| = |r₂| := by
      apply mul_right_cancel₀ hD_nz
      rw [hmul₀, hmul₂, hn₀_eq, hn₂_eq, hv₀1, hv₂1]
    have hr₁_eq : |r₁| = (4 * m : ℚ) * |r₂| := by
      apply mul_right_cancel₀ hD_nz
      rw [hmul₁, mul_assoc, hmul₂, hn₁_eq, hn₂_eq, hm_eq, hv₂1]
      push_cast; ring
    exact ⟨m, hm1, hr₀_eq, hr₁_eq, hθ_orig⟩
  · right; left
    have hm1 : 1 ≤ m := by omega
    have hθ_orig : distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)) := by
      have h16 : (4 : ℝ) * (v₀ : ℝ) = 16 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
      rwa [h16] at hθ_lt
    have hD_nz : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD_pos)
    have hr₁_eq : |r₁| = |r₂| := by
      apply mul_right_cancel₀ hD_nz
      rw [hmul₁, hmul₂, hn₁_eq, hn₂_eq, hv₁1, hv₂1]
    have hr₀_eq : |r₀| = (4 * m : ℚ) * |r₂| := by
      apply mul_right_cancel₀ hD_nz
      rw [hmul₀, mul_assoc, hmul₂, hn₀_eq, hn₂_eq, hm_eq, hv₂1]
      push_cast; ring
    exact ⟨m, hm1, hr₁_eq, hr₀_eq, hθ_orig⟩
  · right; right
    let sgn₂ : ℝ := if 0 < r₂ then 1 else -1
    let t : ℝ := sgn₂ * (((D : ℝ) / (G : ℝ)) * t₀)
    have hD_R : (D : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hD_pos)
    have hG_R : (G : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hG_pos)
    have hmul₀R : |(r₀ : ℝ)| * ((D : ℝ) / (G : ℝ)) = (v₀ : ℝ) := by
      have hQ : |r₀| * ((D : ℚ) / (G : ℚ)) = (v₀ : ℚ) := by
        have hG_Q : (G : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hG_pos)
        rw [← mul_div_assoc, hmul₀, hn₀_eq]; push_cast; field_simp [hG_Q]
      have hR := congrArg (fun q : ℚ ↦ (q : ℝ)) hQ
      simpa [Rat.cast_abs] using hR
    have hmul₁R : |(r₁ : ℝ)| * ((D : ℝ) / (G : ℝ)) = (v₁ : ℝ) := by
      have hQ : |r₁| * ((D : ℚ) / (G : ℚ)) = (v₁ : ℚ) := by
        have hG_Q : (G : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hG_pos)
        rw [← mul_div_assoc, hmul₁, hn₁_eq]; push_cast; field_simp [hG_Q]
      have hR := congrArg (fun q : ℚ ↦ (q : ℝ)) hQ
      simpa [Rat.cast_abs] using hR
    have hmul₂R : |(r₂ : ℝ)| * ((D : ℝ) / (G : ℝ)) = (v₂ : ℝ) := by
      have hQ : |r₂| * ((D : ℚ) / (G : ℚ)) = (v₂ : ℚ) := by
        have hG_Q : (G : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hG_pos)
        rw [← mul_div_assoc, hmul₂, hn₂_eq]; push_cast; field_simp [hG_Q]
      have hR := congrArg (fun q : ℚ ↦ (q : ℝ)) hQ
      simpa [Rat.cast_abs] using hR
    have hdist_abs : ∀ (x y : ℝ), distInt (x * y) = distInt (|x| * |y|) := by
      intro x y
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      · rw [abs_of_nonneg hx, abs_of_nonpos hy, mul_neg, distInt_neg]
      · rw [abs_of_nonpos hx, abs_of_nonneg hy, neg_mul, distInt_neg]
      · rw [abs_of_nonpos hx, abs_of_nonpos hy, neg_mul_neg]
    have hsgn₂_abs : |sgn₂| = 1 := by
      dsimp [sgn₂]; split_ifs <;> norm_num
    have hDG_pos : 0 < (D : ℝ) / (G : ℝ) :=
      div_pos (by exact_mod_cast hD_pos) (by exact_mod_cast hG_pos)
    have hv₀_nn : (0 : ℝ) ≤ (v₀ : ℝ) := by exact_mod_cast (by omega : 0 ≤ v₀)
    have hv₁_nn : (0 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast (by omega : 0 ≤ v₁)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [hdist_abs (r₀ : ℝ) t]
      dsimp [t]
      rw [abs_mul, hsgn₂_abs, one_mul, abs_mul, abs_of_pos hDG_pos, ← mul_assoc, hmul₀R,
        ← abs_of_nonneg hv₀_nn, ← hdist_abs (v₀ : ℝ) t₀]
      exact ht₀_0
    · rw [hdist_abs (r₁ : ℝ) t]
      dsimp [t]
      rw [abs_mul, hsgn₂_abs, one_mul, abs_mul, abs_of_pos hDG_pos, ← mul_assoc, hmul₁R,
        ← abs_of_nonneg hv₁_nn, ← hdist_abs (v₁ : ℝ) t₀]
      exact ht₀_1
    · have hr₂_sgn : (r₂ : ℝ) * sgn₂ = |(r₂ : ℝ)| := by
        dsimp [sgn₂]; split_ifs with hpos
        · have : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hpos
          rw [mul_one, abs_of_pos this]
        · have : (r₂ : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (not_lt.mp hpos) hr₂)
          rw [abs_of_neg this]; ring
      have heq : (r₂ : ℝ) * t + θ = (v₂ : ℝ) * t₀ + θ := by
        dsimp [t]
        calc (r₂ : ℝ) * (sgn₂ * ((D : ℝ) / (G : ℝ) * t₀)) + θ
            = (((r₂ : ℝ) * sgn₂) * ((D : ℝ) / (G : ℝ))) * t₀ + θ := by ring
          _ = (v₂ : ℝ) * t₀ + θ := by rw [hr₂_sgn, hmul₂R]
      rwa [heq]

/-- Every integer `k ≥ 2` is realized as `b2ExtIndex a b` for some `(a, b) ∈ ℤ^2 \ {(0, 0)}`:
even values `k = 2m` occur at `(0, m)` and odd values `k = 2m + 1` occur at `(1, 1 - m)`. -/
theorem exists_b2ExtIndex_eq {k : ℤ} (hk : 2 ≤ k) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ b2ExtIndex a b = k := by
  by_cases heven : k % 2 = 0
  · refine ⟨0, k / 2, Or.inr (by omega), ?_⟩
    unfold b2ExtIndex
    simp only [abs_eq_max_neg]
    omega
  · refine ⟨1, 1 - k / 2, Or.inl (by omega), ?_⟩
    unfold b2ExtIndex
    simp only [abs_eq_max_neg]
    omega

/-- The set of maximum loneliness values attained across the `B_2`-extension family
`b2ExtSubtorus a b` (`(a, b) ≠ (0, 0)`) is `{k / (4k + 1) : k ≥ 2}`. -/
theorem subtorusMaxLoneliness_b2Ext_set_eq :
    {x : ℝ | ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ x = subtorusMaxLoneliness (b2ExtSubtorus a b)} =
      {x : ℝ | ∃ k : ℤ, 2 ≤ k ∧ x = (k : ℝ) / (4 * (k : ℝ) + 1)} := by
  ext x
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨b2ExtIndex a b, two_le_b2ExtIndex hab, (subtorusMaxLoneliness_b2ExtSubtorus hab).1⟩
  · rintro ⟨k, hk, rfl⟩
    rcases exists_b2ExtIndex_eq hk with ⟨a, b, hab, hidx⟩
    refine ⟨a, b, hab, ?_⟩
    rw [(subtorusMaxLoneliness_b2ExtSubtorus hab).1, hidx]

/-- Sharpness (necessity) on the `{1, 1, 4m}` exceptional window: for every `m ≥ 1` and
`θ ∈ ℝ` with `distInt (θ - 1 / 2) < 1 / (16 * m)`, no `t ∈ ℝ` simultaneously achieves
`distInt t ≥ 1 / 4`, `distInt (4m * t) ≥ 1 / 4`, and `distInt (t + θ) ≥ 1 / 4`. -/
theorem not_exists_one_shifted_quarter_of_four_mul {m : ℤ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ))) :
    ¬ ∃ t : ℝ, 1 / 4 ≤ distInt t ∧
      1 / 4 ≤ distInt ((4 * (m : ℝ)) * t) ∧
      1 / 4 ≤ distInt (t + θ) := by
  rintro ⟨t, ht0, ht1, ht2⟩
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  let r : ℝ := Int.fract t
  let kt : ℤ := ⌊t⌋
  have hr_eq : t = r + (kt : ℝ) := by dsimp [r, kt]; linarith [Int.floor_add_fract t]
  have hr_lo : 1 / 4 ≤ r := (distInt_ge_iff t (1 / 4)).mp ht0 |>.1
  have hr_hi : r ≤ 3 / 4 := by
    have h := (distInt_ge_iff t (1 / 4)).mp ht0 |>.2
    dsimp [r]; linarith
  let s : ℝ := Int.fract (θ - 1 / 2)
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hs_eq : θ - 1 / 2 = s + (⌊θ - 1 / 2⌋ : ℝ) := by
    dsimp [s]; linarith [Int.floor_add_fract (θ - 1 / 2)]
  have hδ_ex : ∃ (z : ℤ) (δ : ℝ), θ = 1 / 2 + δ + (z : ℝ) ∧ |δ| < 1 / (16 * (m : ℝ)) := by
    by_cases hslt : s < 1 / 2
    · refine ⟨⌊θ - 1 / 2⌋, s, by linarith, ?_⟩
      have hd : distInt (θ - 1 / 2) = s := by
        rw [distInt_eq_fract]
        exact min_eq_left (by dsimp [s] at hslt ⊢; linarith)
      rw [abs_of_nonneg hs0, ← hd]
      exact hθ
    · refine ⟨⌊θ - 1 / 2⌋ + 1, s - 1, by push_cast; linarith, ?_⟩
      have hd : distInt (θ - 1 / 2) = 1 - s := by
        rw [distInt_eq_fract]
        exact min_eq_right (by dsimp [s] at hslt ⊢; linarith)
      have habs : |s - 1| = 1 - s := by rw [abs_of_neg (by linarith)]; ring
      rw [habs, ← hd]
      exact hθ
  rcases hδ_ex with ⟨zθ, δ, hθ_eq, hδ_lt⟩
  rw [abs_lt] at hδ_lt
  have hprod : (4 * (m : ℝ)) * (1 / (16 * (m : ℝ))) = 1 / 4 := by
    field_simp [ne_of_gt hm_pos]; ring
  by_cases hleft : r < 1 / 4 + 1 / (16 * (m : ℝ))
  · have hbound := distInt_le_abs_sub_int ((4 * (m : ℝ)) * t) (4 * m * kt + m)
    have hdiff : (4 * (m : ℝ)) * t - ((4 * m * kt + m : ℤ) : ℝ) =
        (4 * (m : ℝ)) * r - (m : ℝ) := by
      rw [hr_eq]; push_cast; ring
    rw [hdiff] at hbound
    have hlo : (0 : ℝ) ≤ (4 * (m : ℝ)) * r - (m : ℝ) := by nlinarith
    have hhi : (4 * (m : ℝ)) * r - (m : ℝ) < 1 / 4 := by nlinarith
    rw [abs_of_nonneg hlo] at hbound
    linarith
  · by_cases hright : 3 / 4 - 1 / (16 * (m : ℝ)) < r
    · have hbound := distInt_le_abs_sub_int ((4 * (m : ℝ)) * t) (4 * m * kt + 3 * m)
      have hdiff : (4 * (m : ℝ)) * t - ((4 * m * kt + 3 * m : ℤ) : ℝ) =
          (4 * (m : ℝ)) * r - 3 * (m : ℝ) := by
        rw [hr_eq]; push_cast; ring
      rw [hdiff] at hbound
      have hhi : (4 * (m : ℝ)) * r - 3 * (m : ℝ) ≤ 0 := by nlinarith
      have hlo : -(1 / 4 : ℝ) < (4 * (m : ℝ)) * r - 3 * (m : ℝ) := by nlinarith
      rw [abs_of_nonpos hhi] at hbound
      linarith
    · have hbound := distInt_le_abs_sub_int (t + θ) (kt + zθ + 1)
      have hdiff : (t + θ) - ((kt + zθ + 1 : ℤ) : ℝ) = r - 1 / 2 + δ := by
        rw [hr_eq, hθ_eq]; push_cast; ring
      rw [hdiff] at hbound
      have habs : |r - 1 / 2 + δ| < 1 / 4 := by
        rw [abs_lt]
        constructor <;> linarith [hδ_lt.1, hδ_lt.2]
      linarith

/-- **Sharp One-Shifted Three-Runner Theorem at Threshold `1 / 4` (Biconditional Form)**:
for coprime positive integers `v₀, v₁, v₂ ≥ 1` (`Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ = 1`) and any
real shift `θ ∈ ℝ`, there exists `t ∈ ℝ` with `distInt (v₀ t) ≥ 1 / 4`, `distInt (v₁ t) ≥ 1 / 4`,
and `distInt (v₂ t + θ) ≥ 1 / 4` **if and only if** `(v₀, v₁, v₂, θ)` does not lie in the
exceptional window `v₂ = 1`, `{v₀, v₁} = {1, 4m}` (`m ≥ 1`), and
`distInt (θ - 1 / 2) < 1 / (16m)`. -/
theorem one_shifted_three_runner_quarter_iff {v₀ v₁ v₂ : ℤ}
    (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (hgcd : Int.gcd ((Int.gcd v₀ v₁ : ℤ)) v₂ = 1) (θ : ℝ) :
    (∃ t : ℝ, 1 / 4 ≤ distInt ((v₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((v₂ : ℝ) * t + θ)) ↔
    ¬ ((v₂ = 1 ∧ v₀ = 1 ∧ 4 ∣ v₁ ∧ distInt (θ - 1 / 2) < 1 / (4 * (v₁ : ℝ))) ∨
       (v₂ = 1 ∧ v₁ = 1 ∧ 4 ∣ v₀ ∧ distInt (θ - 1 / 2) < 1 / (4 * (v₀ : ℝ)))) := by
  constructor
  · rintro ⟨t, ht0, ht1, ht2⟩ hbad
    rcases hbad with ⟨hv₂1, hv₀1, ⟨m, hm_eq⟩, hθ⟩ | ⟨hv₂1, hv₁1, ⟨m, hm_eq⟩, hθ⟩
    · have hm1 : 1 ≤ m := by omega
      have hθ' : distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)) := by
        have hv₁R : 4 * (v₁ : ℝ) = 16 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
        rwa [← hv₁R]
      apply not_exists_one_shifted_quarter_of_four_mul hm1 hθ'
      refine ⟨t, ?_, ?_, ?_⟩
      · simpa [hv₀1] using ht0
      · have : (v₁ : ℝ) * t = (4 * (m : ℝ)) * t := by rw [hm_eq]; push_cast; ring
        rwa [← this]
      · simpa [hv₂1] using ht2
    · have hm1 : 1 ≤ m := by omega
      have hθ' : distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)) := by
        have hv₀R : 4 * (v₀ : ℝ) = 16 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
        rwa [← hv₀R]
      apply not_exists_one_shifted_quarter_of_four_mul hm1 hθ'
      refine ⟨t, ?_, ?_, ?_⟩
      · simpa [hv₁1] using ht1
      · have : (v₀ : ℝ) * t = (4 * (m : ℝ)) * t := by rw [hm_eq]; push_cast; ring
        rwa [← this]
      · simpa [hv₂1] using ht2
  · intro hnot
    rcases one_shifted_three_runner_quarter hv₀ hv₁ hv₂ hgcd θ with h1 | h2 | hex
    · exact False.elim (hnot (Or.inl h1))
    · exact False.elim (hnot (Or.inr h2))
    · exact hex

private lemma distInt_eq_of_abs_eq {a b : ℝ} (h : |a| = |b|) : distInt a = distInt b := by
  rcases abs_eq_abs.mp h with rfl | rfl
  · rfl
  · rw [distInt_neg]

/-- **Sharp Rational One-Shifted Three-Runner Theorem at Threshold `1 / 4` (Biconditional Form)**:
for nonzero rationals `r₀, r₁, r₂ ≠ 0` and any real shift `θ ∈ ℝ`, there exists `t ∈ ℝ` with
`distInt (r₀ t) ≥ 1 / 4`, `distInt (r₁ t) ≥ 1 / 4`, and `distInt (r₂ t + θ) ≥ 1 / 4` **if and only
if** `{|r₀|, |r₁|} = {|r₂|, 4m |r₂|}` (`m ≥ 1`) with `distInt (θ - 1 / 2) < 1 / (16m)` does not
hold. -/
theorem one_shifted_three_runner_rat_iff {r₀ r₁ r₂ : ℚ}
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (θ : ℝ) :
    (∃ t : ℝ, 1 / 4 ≤ distInt ((r₀ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₁ : ℝ) * t) ∧
      1 / 4 ≤ distInt ((r₂ : ℝ) * t + θ)) ↔
    ¬ ((∃ m : ℤ, 1 ≤ m ∧ |r₀| = |r₂| ∧ |r₁| = (4 * m : ℚ) * |r₂| ∧
         distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ))) ∨
       (∃ m : ℤ, 1 ≤ m ∧ |r₁| = |r₂| ∧ |r₀| = (4 * m : ℚ) * |r₂| ∧
         distInt (θ - 1 / 2) < 1 / (16 * (m : ℝ)))) := by
  constructor
  · rintro ⟨t, ht0, ht1, ht2⟩ hbad
    rcases hbad with ⟨m, hm1, hr02, hr12, hθ⟩ | ⟨m, hm1, hr12, hr02, hθ⟩
    · apply not_exists_one_shifted_quarter_of_four_mul hm1 hθ
      have hr02R : |(r₀ : ℝ)| = |(r₂ : ℝ)| := by
        have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hr02
        simpa [Rat.cast_abs] using h
      have hr12R : |(r₁ : ℝ)| = (4 * (m : ℝ)) * |(r₂ : ℝ)| := by
        have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hr12
        simpa [Rat.cast_abs] using h
      have h4m_nn : (0 : ℝ) ≤ 4 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      refine ⟨(r₂ : ℝ) * t, ?_, ?_, ht2⟩
      · have habs : |(r₂ : ℝ) * t| = |(r₀ : ℝ) * t| := by
          rw [abs_mul, abs_mul, hr02R]
        rwa [distInt_eq_of_abs_eq habs]
      · have habs : |(4 * (m : ℝ)) * ((r₂ : ℝ) * t)| = |(r₁ : ℝ) * t| := by
          rw [abs_mul, abs_of_nonneg h4m_nn, abs_mul, abs_mul, hr12R]; ring
        rwa [distInt_eq_of_abs_eq habs]
    · apply not_exists_one_shifted_quarter_of_four_mul hm1 hθ
      have hr12R : |(r₁ : ℝ)| = |(r₂ : ℝ)| := by
        have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hr12
        simpa [Rat.cast_abs] using h
      have hr02R : |(r₀ : ℝ)| = (4 * (m : ℝ)) * |(r₂ : ℝ)| := by
        have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hr02
        simpa [Rat.cast_abs] using h
      have h4m_nn : (0 : ℝ) ≤ 4 * (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      refine ⟨(r₂ : ℝ) * t, ?_, ?_, ht2⟩
      · have habs : |(r₂ : ℝ) * t| = |(r₁ : ℝ) * t| := by
          rw [abs_mul, abs_mul, hr12R]
        rwa [distInt_eq_of_abs_eq habs]
      · have habs : |(4 * (m : ℝ)) * ((r₂ : ℝ) * t)| = |(r₀ : ℝ) * t| := by
          rw [abs_mul, abs_of_nonneg h4m_nn, abs_mul, abs_mul, hr02R]; ring
        rwa [distInt_eq_of_abs_eq habs]
  · intro hnot
    rcases one_shifted_three_runner_rat hr₀ hr₁ hr₂ θ with h1 | h2 | hex
    · exact False.elim (hnot (Or.inl h1))
    · exact False.elim (hnot (Or.inr h2))
    · exact hex

end TruthMines.LonelyRunnerCodimensionThree
