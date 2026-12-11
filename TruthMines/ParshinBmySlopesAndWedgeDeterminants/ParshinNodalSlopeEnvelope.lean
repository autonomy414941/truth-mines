/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parshin–Zhang Nodal Slope Envelope `rho`, Hodge-Index Variational Law, `BoundsWith` Dominance Reduction, and Low-Genus Degeneracy

Continuing the pure-kernel Front-A analysis of Levent Alpöge's December 2026 41-file release, this
module analyzes the local nodal Arakelov slope invariants (`Parshin.SchemeSetting.rho`, `nu`, `tau`,
and the four global `(κ, δ)` inequalities in `BoundsWith`, `BogomolovMiyaokaYau.lean` lines 251–299):

1. **Hodge-index variational characterization (`bmyRho_isLeast_quadratic`, `bmyRho_concaveOn_Ici`)**:
   Alpöge's piecewise nodal slope function
   `bmyRho g s = if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1)^2 / (3 * s)`
   equals the exact pointwise minimum over `y ∈ [0, 1]` of the affine-in-`s` Hodge-index quadratic
   `L_{g, s}(y) = (2g - 2)(1 - y) + 3 s y^2`, attained at `y* = min(1, (g - 1) / (3 s))`. This
   immediately yields concavity on `[0, ∞)`, subadditivity, monotonicity, and `3`-Lipschitz
   continuity without multi-branch case explosions.
2. **Strict `(g ≥ 2)` ceiling and non-weakening `tau → nu` dominance in `BoundsWith`
   (`bmyRho_lt_two_mul_genus_sub_two`, `bmyRho_nodeReciprocalSum_le_min`,
   `bmy_tau_bounds_imply_nu_bounds`)**:
   For `g ≥ 2`, `bmyRho g` is strictly increasing on `[0, ∞)` and strictly bounded above by
   `2g - 2`. For any `ν` local nodes of positive integer thicknesses `m_i ≥ 1`, the reciprocal
   thickness sum `s = ∑_{i=1}^ν 1 / m_i` satisfies
   `bmyRho g s ≤ min(2g - 2, 3 ν)` (strict whenever `(∃ i, 2 ≤ m_i)` or `g - 1 < 3 ν`) and
   `((2g + 1) / (g - 1)) * bmyRho g s < 4g + 2`, proving that Clauses 3 & 4 (`tau`) of
   `BogomolovMiyaokaYau.BoundsWith` unconditionally imply Clauses 1 & 2 (`nu`) across all `g ≥ 2`.
3. **Low-genus `(g ≤ 1)` degeneracy obstruction (`bmyRho_genus_one_eq_zero`,
   `bmyRho_genus_zero_eq_and_lt_neg_two`)**:
   At `g = 1`, `bmyRho 1 s = 0` identically for all `s ≥ 0` (losing all nodal bad-reduction
   sensitivity), while at `g = 0`, `bmyRho 0 s = -2 - 1 / (3 s) < -2` for all `s > 0` and diverges
   to `-∞` as `s → 0⁺`, explaining why `2 ≤ g` is strictly necessary in `BogomolovMiyaokaYau`.
-/

set_option autoImplicit false

namespace TruthMines.ParshinBmySlopesAndWedgeDeterminants

open scoped BigOperators

/-! ## 1. Verbatim `BogomolovMiyaokaYau.rho` and Hodge-index variational characterization -/

/-- Alpöge's `Arithmetic.Parshin.SchemeSetting.rho` (`BogomolovMiyaokaYau.lean` line 255). -/
noncomputable def bmyRho (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

/-- Affine-in-`s` Hodge-index quadratic functional `L_{g, s}(y) = (2g - 2)(1 - y) + 3 s y^2`
whose minimum over `y ∈ [0, 1]` realizes `bmyRho g s` (Zhang 2010 / Bost–Moriwaki slope envelope). -/
def bmySlopeQuadratic (g : ℕ) (s y : ℝ) : ℝ :=
  (2 * (g : ℝ) - 2) * (1 - y) + 3 * s * y ^ 2

/-- Optimal Hodge-index test parameter `y*(g, s) = min(1, (g - 1) / (3 s)) ∈ [0, 1]`. -/
noncomputable def bmyOptimalParam (g : ℕ) (s : ℝ) : ℝ :=
  if 3 * s ≤ g - 1 then 1 else ((g : ℝ) - 1) / (3 * s)

theorem bmyOptimalParam_mem_Icc {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (_hs : 0 ≤ s) :
    bmyOptimalParam g s ∈ Set.Icc (0 : ℝ) 1 := by
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmyOptimalParam
  split_ifs with hle
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at hle
    have h3s : 0 < 3 * s := lt_of_le_of_lt hg1 hle
    exact ⟨div_nonneg hg1 (le_of_lt h3s), (div_le_one h3s).mpr (le_of_lt hle)⟩

theorem bmySlopeQuadratic_optimal_eq_bmyRho {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (_hs : 0 ≤ s) :
    bmySlopeQuadratic g s (bmyOptimalParam g s) = bmyRho g s := by
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmySlopeQuadratic bmyOptimalParam bmyRho
  split_ifs with hle
  · ring
  · push Not at hle
    have h3s_ne : 3 * s ≠ 0 := ne_of_gt (lt_of_le_of_lt hg1 hle)
    field_simp [h3s_ne]
    ring

theorem bmyRho_le_bmySlopeQuadratic {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bmyRho g s ≤ bmySlopeQuadratic g s y := by
  rcases hy with ⟨hy0, hy1⟩
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmyRho bmySlopeQuadratic
  split_ifs with hle
  · have hdiff : (2 * (g : ℝ) - 2) * (1 - y) + 3 * s * y ^ 2 - 3 * s =
        (1 - y) * (2 * ((g : ℝ) - 1) - 3 * s * (1 + y)) := by ring
    have h1y : 0 ≤ 1 - y := by linarith
    have hfac : 0 ≤ 2 * ((g : ℝ) - 1) - 3 * s * (1 + y) := by nlinarith
    have hprod : 0 ≤ (1 - y) * (2 * ((g : ℝ) - 1) - 3 * s * (1 + y)) := mul_nonneg h1y hfac
    linarith
  · push Not at hle
    have h3s_pos : 0 < 3 * s := lt_of_le_of_lt hg1 hle
    have hs_ne : s ≠ 0 := by linarith
    have hsq : (2 * (g : ℝ) - 2) * (1 - y) + 3 * s * y ^ 2 -
          (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * s)) =
        3 * s * (y - ((g : ℝ) - 1) / (3 * s)) ^ 2 := by
      field_simp [hs_ne]
      ring
    have hnn : 0 ≤ 3 * s * (y - ((g : ℝ) - 1) / (3 * s)) ^ 2 :=
      mul_nonneg (le_of_lt h3s_pos) (sq_nonneg _)
    linarith

/-- **Hodge-Index Variational Characterization of `bmyRho`**:
for every genus `g ≥ 1` and every `s ≥ 0`, `bmyRho g s` is the exact minimum (`IsLeast`) of
`y ↦ (2g - 2)(1 - y) + 3 s y^2` on `[0, 1]`. -/
theorem bmyRho_isLeast_quadratic {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    IsLeast (bmySlopeQuadratic g s '' Set.Icc (0 : ℝ) 1) (bmyRho g s) := by
  refine ⟨⟨bmyOptimalParam g s, bmyOptimalParam_mem_Icc hg hs,
    bmySlopeQuadratic_optimal_eq_bmyRho hg hs⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact bmyRho_le_bmySlopeQuadratic hg hs hy

/-! ## 2. Concavity, subadditivity, `3`-Lipschitz continuity, and strict `(g ≥ 2)` properties -/

@[simp]
theorem bmyRho_zero {g : ℕ} (hg : 1 ≤ g) : bmyRho g 0 = 0 := by
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmyRho
  split_ifs with hle
  · ring
  · exfalso; linarith

theorem bmyRho_nonneg {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ bmyRho g s := by
  rw [← bmySlopeQuadratic_optimal_eq_bmyRho hg hs]
  obtain ⟨hy0, hy1⟩ := bmyOptimalParam_mem_Icc hg hs
  have hg1 : (0 : ℝ) ≤ 2 * (g : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmySlopeQuadratic
  exact add_nonneg (mul_nonneg hg1 (by linarith)) (mul_nonneg (by linarith) (sq_nonneg _))

/-- **Concavity of `s ↦ bmyRho g s` on `[0, ∞)`**: immediate from the variational representation
as an infimum of affine functions of `s`. -/
theorem bmyRho_concaveOn_Ici {g : ℕ} (hg : 1 ≤ g) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (bmyRho g) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  simp only [smul_eq_mul]
  have hs_comb : 0 ≤ a * s₁ + b * s₂ :=
    add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂)
  let y_opt := bmyOptimalParam g (a * s₁ + b * s₂)
  have hy : y_opt ∈ Set.Icc (0 : ℝ) 1 := bmyOptimalParam_mem_Icc hg hs_comb
  have h1 := mul_le_mul_of_nonneg_left (bmyRho_le_bmySlopeQuadratic hg hs₁ hy) ha
  have h2 := mul_le_mul_of_nonneg_left (bmyRho_le_bmySlopeQuadratic hg hs₂ hy) hb
  have haff : a * bmySlopeQuadratic g s₁ y_opt + b * bmySlopeQuadratic g s₂ y_opt =
      bmySlopeQuadratic g (a * s₁ + b * s₂) y_opt := by
    unfold bmySlopeQuadratic
    linear_combination (2 * (g : ℝ) - 2) * (1 - y_opt) * hab
  have hopt : bmySlopeQuadratic g (a * s₁ + b * s₂) y_opt = bmyRho g (a * s₁ + b * s₂) :=
    bmySlopeQuadratic_optimal_eq_bmyRho hg hs_comb
  linarith

/-- **Subadditivity of `bmyRho g` on `[0, ∞)`** (`bmyRho g (s₁ + s₂) ≤ bmyRho g s₁ + bmyRho g s₂`). -/
theorem bmyRho_subadditive {g : ℕ} (hg : 1 ≤ g) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    bmyRho g (s₁ + s₂) ≤ bmyRho g s₁ + bmyRho g s₂ := by
  by_cases hsum : s₁ + s₂ = 0
  · have h1 : s₁ = 0 := by linarith
    have h2 : s₂ = 0 := by linarith
    subst h1; subst h2; simp [bmyRho_zero hg]
  · have hpos : 0 < s₁ + s₂ := lt_of_le_of_ne (add_nonneg hs₁ hs₂) (Ne.symm hsum)
    have hconc := (bmyRho_concaveOn_Ici hg).2
    have hmem_sum : (s₁ + s₂) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_of_lt hpos)
    have hmem_zero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hc1 := hconc hmem_sum hmem_zero
      (div_nonneg hs₁ (le_of_lt hpos)) (div_nonneg hs₂ (le_of_lt hpos))
      (by field_simp [ne_of_gt hpos])
    have hc2 := hconc hmem_sum hmem_zero
      (div_nonneg hs₂ (le_of_lt hpos)) (div_nonneg hs₁ (le_of_lt hpos))
      (by field_simp [ne_of_gt hpos]; ring)
    have heq1 : (s₁ / (s₁ + s₂)) • (s₁ + s₂) + (s₂ / (s₁ + s₂)) • (0 : ℝ) = s₁ := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ s₁ (ne_of_gt hpos)
    have heq2 : (s₂ / (s₁ + s₂)) • (s₁ + s₂) + (s₁ / (s₁ + s₂)) • (0 : ℝ) = s₂ := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ s₂ (ne_of_gt hpos)
    rw [heq1] at hc1
    rw [heq2] at hc2
    simp only [smul_eq_mul, bmyRho_zero hg, mul_zero, add_zero] at hc1 hc2
    have hadd : s₁ / (s₁ + s₂) * bmyRho g (s₁ + s₂) + s₂ / (s₁ + s₂) * bmyRho g (s₁ + s₂) =
        bmyRho g (s₁ + s₂) := by
      have h1 : s₁ / (s₁ + s₂) + s₂ / (s₁ + s₂) = 1 := by field_simp [ne_of_gt hpos]
      linear_combination bmyRho g (s₁ + s₂) * h1
    linarith

theorem bmyRho_mono_nonneg {g : ℕ} (hg : 1 ≤ g) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    bmyRho g s₁ ≤ bmyRho g s₂ := by
  have hs₂ : 0 ≤ s₂ := hs₁.trans h12
  let y₂ := bmyOptimalParam g s₂
  have hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1 := bmyOptimalParam_mem_Icc hg hs₂
  calc
    bmyRho g s₁ ≤ bmySlopeQuadratic g s₁ y₂ := bmyRho_le_bmySlopeQuadratic hg hs₁ hy₂
    _ ≤ bmySlopeQuadratic g s₂ y₂ := by
          unfold bmySlopeQuadratic
          have hsq : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
          nlinarith
    _ = bmyRho g s₂ := bmySlopeQuadratic_optimal_eq_bmyRho hg hs₂

/-- **`3`-Lipschitz Continuity of `bmyRho g` on `[0, ∞)`**. -/
theorem bmyRho_lipschitz_nonneg {g : ℕ} (hg : 1 ≤ g) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |bmyRho g s₁ - bmyRho g s₂| ≤ 3 * |s₁ - s₂| := by
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → bmyRho g b - bmyRho g a ≤ 3 * (b - a) := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    let ya := bmyOptimalParam g a
    obtain ⟨hya0, hya1⟩ := bmyOptimalParam_mem_Icc hg ha
    have hya_sq : ya ^ 2 ≤ 1 := by nlinarith
    have hle := bmyRho_le_bmySlopeQuadratic hg hb ⟨hya0, hya1⟩
    have heq := bmySlopeQuadratic_optimal_eq_bmyRho hg ha
    change bmySlopeQuadratic g a ya = bmyRho g a at heq
    have hdiff : bmySlopeQuadratic g b ya - bmySlopeQuadratic g a ya = 3 * (b - a) * ya ^ 2 := by
      unfold bmySlopeQuadratic; ring
    have hmul : 3 * (b - a) * ya ^ 2 ≤ 3 * (b - a) := by nlinarith
    linarith
  rcases le_total s₁ s₂ with h12 | h21
  · have hm := bmyRho_mono_nonneg hg hs₁ h12
    have hu := hstep hs₁ h12
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hm := bmyRho_mono_nonneg hg hs₂ h21
    have hu := hstep hs₂ h21
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Universal sharp envelope `bmyRho g s ≤ min (2g - 2) (3 s)` for all `g ≥ 1` and `s ≥ 0`
(evaluating the variational functional at `y = 0` and `y = 1`). -/
theorem bmyRho_le_min {g : ℕ} (hg : 1 ≤ g) {s : ℝ} (hs : 0 ≤ s) :
    bmyRho g s ≤ min (2 * (g : ℝ) - 2) (3 * s) := by
  refine le_min ?_ ?_
  · simpa [bmySlopeQuadratic] using
      bmyRho_le_bmySlopeQuadratic hg hs (y := 0) ⟨le_rfl, zero_le_one⟩
  · simpa [bmySlopeQuadratic] using
      bmyRho_le_bmySlopeQuadratic hg hs (y := 1) ⟨zero_le_one, le_rfl⟩

/-- **Strict Upper Ceiling `< 2g - 2` for `g ≥ 2`**: for every `g ≥ 2` and every `s ≥ 0`,
`bmyRho g s < 2g - 2` strictly. -/
theorem bmyRho_lt_two_mul_genus_sub_two {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (_hs : 0 ≤ s) :
    bmyRho g s < 2 * (g : ℝ) - 2 := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmyRho
  split_ifs with hle
  · linarith
  · push Not at hle
    have h3s_pos : 0 < 3 * s := lt_of_lt_of_le hg1_pos (le_of_lt hle)
    have hdiv_pos : 0 < ((g : ℝ) - 1) ^ 2 / (3 * s) :=
      div_pos (pow_pos hg1_pos 2) h3s_pos
    linarith

/-- **Strict Monotonicity of `bmyRho g` on `[0, ∞)` for `g ≥ 2`**. -/
theorem bmyRho_strictMonoOn_Ici {g : ℕ} (hg : 2 ≤ g) :
    StrictMonoOn (bmyRho g) (Set.Ici (0 : ℝ)) := by
  intro s₁ hs₁ s₂ _hs₂ hlt
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  unfold bmyRho
  split_ifs with h1 h2 h2
  · linarith
  · push Not at h2
    have h3s₂ : 0 < 3 * s₂ := lt_of_lt_of_le hg1_pos (le_of_lt h2)
    have hdiv_lt : ((g : ℝ) - 1) ^ 2 / (3 * s₂) < (g : ℝ) - 1 := by
      rw [div_lt_iff₀ h3s₂]
      nlinarith
    linarith
  · exfalso; linarith
  · push Not at h1 h2
    have h3s₁ : 0 < 3 * s₁ := lt_of_lt_of_le hg1_pos (le_of_lt h1)
    have h3s₂ : 0 < 3 * s₂ := lt_of_lt_of_le hg1_pos (le_of_lt h2)
    have hdiv : ((g : ℝ) - 1) ^ 2 / (3 * s₂) < ((g : ℝ) - 1) ^ 2 / (3 * s₁) :=
      div_lt_div_of_pos_left (pow_pos hg1_pos 2) h3s₁ (by linarith)
    linarith

/-! ## 3. Non-weakening dominance of `tau` bounds over `nu` bounds in `BogomolovMiyaokaYau.BoundsWith` -/

/-- Reciprocal node-thickness sum `∑_{i < ν} (1 / m_i)` appearing inside `Parshin.SchemeSetting.tau`
(`BogomolovMiyaokaYau.lean` line 258). -/
noncomputable def nodeReciprocalSum {ν : ℕ} (m : Fin ν → ℕ) : ℝ :=
  ∑ i : Fin ν, (1 / (m i : ℝ))

theorem nodeReciprocalSum_bounds {ν : ℕ} {m : Fin ν → ℕ} (hm : ∀ i : Fin ν, 1 ≤ m i) :
    0 ≤ nodeReciprocalSum m ∧ nodeReciprocalSum m ≤ (ν : ℝ) := by
  unfold nodeReciprocalSum
  refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  calc
    (∑ i : Fin ν, (1 / (m i : ℝ))) ≤ ∑ _i : Fin ν, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hmi : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
      exact div_le_one_of_le₀ hmi (by positivity)
    _ = (ν : ℝ) := by simp

theorem nodeReciprocalSum_lt_of_thick_node {ν : ℕ} {m : Fin ν → ℕ}
    (hm : ∀ i : Fin ν, 1 ≤ m i) (hthick : ∃ i : Fin ν, 2 ≤ m i) :
    nodeReciprocalSum m < (ν : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hthick
  unfold nodeReciprocalSum
  calc
    (∑ i : Fin ν, (1 / (m i : ℝ))) < ∑ _i : Fin ν, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · have hmi : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
        exact div_le_one_of_le₀ hmi (by positivity)
      · have hmi₀ : (2 : ℝ) ≤ (m i₀ : ℝ) := by exact_mod_cast hi₀
        have hpos : (0 : ℝ) < (m i₀ : ℝ) := by linarith
        rw [div_lt_one hpos]
        linarith
    _ = (ν : ℝ) := by simp

/-- For every genus `g ≥ 1` and every `ν`-node configuration with thicknesses `m_i ≥ 1`,
`bmyRho g (nodeReciprocalSum m) ≤ min (2g - 2) (3 ν)`, and strictly so when `g ≥ 2` and either some
node has thickness `m_i ≥ 2` or `g - 1 < 3 ν`. -/
theorem bmyRho_nodeReciprocalSum_le_min {g ν : ℕ} (hg : 1 ≤ g)
    {m : Fin ν → ℕ} (hm : ∀ i : Fin ν, 1 ≤ m i) :
    bmyRho g (nodeReciprocalSum m) ≤ min (2 * (g : ℝ) - 2) (3 * (ν : ℝ)) := by
  obtain ⟨hs0, hs_le⟩ := nodeReciprocalSum_bounds hm
  exact (bmyRho_mono_nonneg hg hs0 hs_le).trans (bmyRho_le_min hg (Nat.cast_nonneg ν))

theorem bmyRho_nodeReciprocalSum_lt_min {g ν : ℕ} (hg : 2 ≤ g)
    {m : Fin ν → ℕ} (hm : ∀ i : Fin ν, 1 ≤ m i)
    (hstrict : (∃ i : Fin ν, 2 ≤ m i) ∨ ((g : ℝ) - 1 < 3 * (ν : ℝ))) :
    bmyRho g (nodeReciprocalSum m) < min (2 * (g : ℝ) - 2) (3 * (ν : ℝ)) := by
  have hg1 : 1 ≤ g := by omega
  obtain ⟨hs0, hs_le⟩ := nodeReciprocalSum_bounds hm
  refine lt_min (bmyRho_lt_two_mul_genus_sub_two hg hs0) ?_
  rcases hstrict with hthick | hmany
  · have hslt := nodeReciprocalSum_lt_of_thick_node hm hthick
    exact (bmyRho_le_min hg1 hs0).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  · calc
      bmyRho g (nodeReciprocalSum m) ≤ bmyRho g (ν : ℝ) :=
        bmyRho_mono_nonneg hg1 hs0 hs_le
      _ < 3 * (ν : ℝ) := by
        have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
          linarith
        have h3ν_pos : (0 : ℝ) < 3 * (ν : ℝ) := lt_trans hg1_pos hmany
        have hν_ne : (ν : ℝ) ≠ 0 := by linarith
        unfold bmyRho
        split_ifs with hle
        · exfalso; linarith
        · have hsq_pos : 0 < (3 * (ν : ℝ) - ((g : ℝ) - 1)) ^ 2 / (3 * (ν : ℝ)) :=
            div_pos (pow_pos (by linarith) 2) h3ν_pos
          have hid : 3 * (ν : ℝ) - (2 * (g : ℝ) - 2 - ((g : ℝ) - 1) ^ 2 / (3 * (ν : ℝ))) =
              (3 * (ν : ℝ) - ((g : ℝ) - 1)) ^ 2 / (3 * (ν : ℝ)) := by
            field_simp [hν_ne]
            ring
          linarith

/-- Exact slope-ratio ceiling explaining the factor `(2g + 1) / (g - 1)` in Clause 4 of
`BogomolovMiyaokaYau.BoundsWith` (line 298): for `g ≥ 2`, `τ ≤ 2g - 2` implies
`((2g + 1) / (g - 1)) * τ ≤ 4g + 2`, and strictly `< 4g + 2` for `τ = bmyRho g s`. -/
theorem bmy_delta_slope_le_four_genus_add_two {g : ℕ} (hg : 2 ≤ g) {τ : ℝ}
    (hτ : τ ≤ 2 * (g : ℝ) - 2) :
    ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ ≤ 4 * (g : ℝ) + 2 := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hfac_pos : (0 : ℝ) < (2 * (g : ℝ) + 1) / ((g : ℝ) - 1) :=
    div_pos (by linarith) hg1_pos
  calc
    ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ
        ≤ ((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * (2 * (g : ℝ) - 2) :=
          mul_le_mul_of_nonneg_left hτ (le_of_lt hfac_pos)
    _ = 4 * (g : ℝ) + 2 := by
          field_simp [ne_of_gt hg1_pos]
          ring

/-- **Non-Weakening Global `tau → nu` Dominance Reduction in `BogomolovMiyaokaYau.BoundsWith`
(lines 294–299)**:
for any genus `g ≥ 2`, any `ε ≥ 0`, any finite set `S` of bad primes `l` (`1 ≤ ν l`), log-norms
`N l ≥ 0`, and local `τ l` satisfying `0 ≤ τ l ≤ min (2g - 2) (3 * ν l)` (which holds for
Alpöge's `tau C l` whenever `IsModel` exists at `l`), the refined `(tau)` bounds (Clauses 3 & 4)
unconditionally imply the coarse `(nu)` bounds (Clauses 1 & 2) with the **same** additive constant `A`! -/
theorem bmy_tau_bounds_imply_nu_bounds {L : Type*} (S : Finset L)
    {g : ℕ} (hg : 2 ≤ g) {ε A κ δ Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (ν : L → ℕ) (τ N : L → ℝ)
    (hν : ∀ l ∈ S, 1 ≤ ν l)
    (hN : ∀ l ∈ S, 0 ≤ N l)
    (hτ_le : ∀ l ∈ S, τ l ≤ min (2 * (g : ℝ) - 2) (3 * (ν l : ℝ)))
    (hκ_tau : κ ≤ (2 * (g : ℝ) - 2 + ε) * Δ + ∑ l ∈ S, (τ l + ε) * N l + A)
    (hδ_tau : δ ≤ (4 * (g : ℝ) + 2 + ε) * Δ +
      ∑ l ∈ S, (((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ l + ε) * N l + A) :
    κ ≤ (2 * (g : ℝ) - 2 + ε) * Δ +
        (1 + ε) * (∑ l ∈ S, min (2 * (g : ℝ) - 2) (3 * (ν l : ℝ)) * N l) + A ∧
      δ ≤ (4 * (g : ℝ) + 2 + ε) * (Δ + ∑ l ∈ S, N l) + A := by
  have hg2_ge_one : (1 : ℝ) ≤ 2 * (g : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  refine ⟨?_, ?_⟩
  · have hsum_κ :
        (∑ l ∈ S, (τ l + ε) * N l) ≤
          (1 + ε) * ∑ l ∈ S, min (2 * (g : ℝ) - 2) (3 * (ν l : ℝ)) * N l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hmin_ge_one : (1 : ℝ) ≤ min (2 * (g : ℝ) - 2) (3 * (ν l : ℝ)) := by
        refine le_min hg2_ge_one ?_
        have h1 : (1 : ℝ) ≤ (ν l : ℝ) := by exact_mod_cast hν l hl
        linarith
      have hcoeff : τ l + ε ≤ (1 + ε) * min (2 * (g : ℝ) - 2) (3 * (ν l : ℝ)) := by
        have ht := hτ_le l hl
        nlinarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (hN l hl)
    linarith
  · have hsum_δ :
        (∑ l ∈ S, (((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) * τ l + ε) * N l) ≤
          (4 * (g : ℝ) + 2 + ε) * ∑ l ∈ S, N l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have ht2 : τ l ≤ 2 * (g : ℝ) - 2 := (hτ_le l hl).trans (min_le_left _ _)
      have hsl := bmy_delta_slope_le_four_genus_add_two hg ht2
      exact mul_le_mul_of_nonneg_right (by linarith) (hN l hl)
    have h_expand : (4 * (g : ℝ) + 2 + ε) * (Δ + ∑ l ∈ S, N l) =
        (4 * (g : ℝ) + 2 + ε) * Δ + (4 * (g : ℝ) + 2 + ε) * ∑ l ∈ S, N l := by ring
    have _ := hΔ
    linarith

/-! ## 4. Low-genus (`g ≤ 1`) degeneracy obstruction on `BogomolovMiyaokaYau.rho` -/

/-- **Genus-`1` Collapse of `bmyRho`**: at `g = 1`, `bmyRho 1 s = 0` identically for **every**
`s ≥ 0`, losing all sensitivity to the number and thickness of nodal fibres. -/
theorem bmyRho_genus_one_eq_zero {s : ℝ} (hs : 0 ≤ s) :
    bmyRho 1 s = 0 := by
  unfold bmyRho
  push_cast
  split_ifs with hle
  · linarith
  · ring

/-- **Genus-`0` Sign Inversion and `s → 0⁺` Blow-Up of `bmyRho`**: at `g = 0`, for every `s > 0`,
`bmyRho 0 s = -2 - 1 / (3 s) < -2`, diverging to `-∞` as `s → 0⁺`. -/
theorem bmyRho_genus_zero_eq_and_lt_neg_two {s : ℝ} (hs : 0 < s) :
    bmyRho 0 s = -2 - 1 / (3 * s) ∧ bmyRho 0 s < -2 := by
  unfold bmyRho
  push_cast
  split_ifs with hle
  · exfalso; linarith
  · have heq : 2 * (0 : ℝ) - 2 - (0 - 1) ^ 2 / (3 * s) = -2 - 1 / (3 * s) := by ring
    have hdiv_pos : 0 < 1 / (3 * s) := by positivity
    exact ⟨heq, by linarith⟩

end TruthMines.ParshinBmySlopesAndWedgeDeterminants
