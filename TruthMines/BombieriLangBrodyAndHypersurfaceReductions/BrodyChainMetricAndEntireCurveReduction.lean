/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Kobayashi–Brody Chain Pseudo-Metric, Entire-Curve Infimum Collapse, and Projective-Line Barrier

This module formalizes and analyzes the complex-analytic Kobayashi–Brody chain pseudo-metric
`Chain`, `HyperbolicModulo`, and `NoEntireCurve` from Levent Alpöge's December 7, 2026
`BombieriLangHeights.lean` (lines 225–249, 304–335) and `BombieriLangConjecture.lean`
(lines 183–191):

1. **Exact Poincaré Disk Step Positivity, Zero-Length Projective-Ray Characterization, Scaling
   Invariance, & Triangle Concatenation (`poincareStep_nonneg_and_eq_zero_iff`,
   `alpogeChain_nonneg`, `alpogeChain_zero_iff_ray`, `alpogeChain_smul_left`,
   `alpogeChain_smul_right`, `alpogeChain_trans`)**:
   Every chain `AlpogeChain S L p q` has `0 ≤ L`, satisfies `AlpogeChain S 0 p q ↔ ∃ c ≠ 0, q = c • p`,
   is projectively invariant in both endpoints (`d ≠ 0 → AlpogeChain S L (d • p) q` and
   `AlpogeChain S L p (d • q)`), and satisfies exact additive concatenation
   `AlpogeChain S L₁ p q → AlpogeChain S L₂ q r → AlpogeChain S (L₁ + L₂) p r` for **every**
   subset `S ⊆ AlpogeSpace N`.
2. **Entire-Curve Disk Rescaling Infimum Collapse & Exact Brody–Green Dichotomy
   (`entireCurve_chain_arbitrarily_short`, `hyperbolicModulo_imp_entireCurve_dichotomy`,
   `hyperbolicModulo_empty_imp_noEntireCurve`)**:
   Along any entire holomorphic curve `f : ℂ → AlpogeSpace N` (`Differentiable ℂ f`) with image in
   `S`, rescaling `X_R(w) = f (z₀ + R * w)` on `Metric.ball 0 1` produces
   `AlpogeChain S L (f z₀) (f z₁)` with `0 ≤ L < ε` for every `ε > 0` and every `z₀, z₁ : ℂ`.
   Consequently, `AlpogeHyperbolicModulo S Δ` unconditionally forces **every** entire holomorphic
   curve `f : ℂ → S` either to lie completely inside the boundary locus `Δ` (`∀ z, f z ∈ Δ`) or to
   be projectively constant (`∀ z w i j, f z i * f w j = f z j * f w i`); in particular,
   `AlpogeHyperbolicModulo S ∅ → AlpogeNoEntireCurve S`.
3. **Affine/Projective Line Obstruction to `AlpogeHyperbolicModulo`
   (`not_alpogeHyperbolicModulo_of_line_not_in_boundary`)**:
   Whenever `S` contains a holomorphic line `z ↦ p + z • v` (`z ∈ ℂ`) with non-collinear direction
   (`p i * v j ≠ p j * v i` for some `i, j`) that is not wholly contained in `Δ`,
   `¬ AlpogeHyperbolicModulo S Δ`.
-/

set_option autoImplicit false

namespace TruthMines.BombieriLangBrodyAndHypersurfaceReductions

open Metric

/-! ## 1. Verbatim `BombieriLangHeights.Arithmetic.Hyperbolic` definitions -/

/-- Verbatim `BombieriLangHeights.Arithmetic.Hyperbolic.Space` (line 227). -/
abbrev AlpogeSpace (N : ℕ) : Type := Fin N → ℂ

/-- Verbatim `BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve` (line 233). -/
def AlpogeNoEntireCurve {N : ℕ} (S : Set (AlpogeSpace N)) : Prop :=
  ∀ f : ℂ → AlpogeSpace N, Differentiable ℂ f → (∀ z, f z ∈ S) →
    ∀ z w i j, f z i * f w j = f z j * f w i

/-- Verbatim `BombieriLangHeights.Arithmetic.Hyperbolic.Chain` (line 240). -/
inductive AlpogeChain {N : ℕ} (S : Set (AlpogeSpace N)) :
    ℝ → AlpogeSpace N → AlpogeSpace N → Prop
  | refl (p : AlpogeSpace N) (c : ℂ) : c ≠ 0 → AlpogeChain S 0 p (c • p)
  | step (L : ℝ) (p : AlpogeSpace N) (X : ℂ → AlpogeSpace N) (a c : ℂ) :
      DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      ‖a‖ < 1 → c ≠ 0 →
      AlpogeChain S L p (X 0) →
      AlpogeChain S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

/-- Verbatim `BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo` (line 246). -/
def AlpogeHyperbolicModulo {N : ℕ} (S Δ : Set (AlpogeSpace N)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, AlpogeChain S L p q) →
    (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

/-! ## 2. Poincaré step positivity, zero-length projective-ray characterization, and concatenation -/

/-- For `‖a‖ < 1`, the Poincaré disk step cost `Real.log ((1 + ‖a‖) / (1 - ‖a‖))` is non-negative,
and vanishes if and only if `a = 0`. -/
theorem poincareStep_nonneg_and_eq_zero_iff {a : ℂ} (ha : ‖a‖ < 1) :
    0 ≤ Real.log ((1 + ‖a‖) / (1 - ‖a‖)) ∧
      (Real.log ((1 + ‖a‖) / (1 - ‖a‖)) = 0 ↔ a = 0) := by
  have hden_pos : 0 < 1 - ‖a‖ := by linarith
  have hnn : 0 ≤ ‖a‖ := norm_nonneg a
  have hge1 : 1 ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hpos : 0 < (1 + ‖a‖) / (1 - ‖a‖) := lt_of_lt_of_le zero_lt_one hge1
  refine ⟨Real.log_nonneg hge1, ?_⟩
  rw [Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hm1)
    · linarith
    · have heq : 1 + ‖a‖ = 1 * (1 - ‖a‖) := (div_eq_iff (ne_of_gt hden_pos)).mp h1
      have hnorm0 : ‖a‖ = 0 := by linarith
      exact norm_eq_zero.mp hnorm0
    · linarith
  · rintro rfl
    simp

/-- Every `AlpogeChain S L p q` has non-negative length `0 ≤ L`. -/
theorem alpogeChain_nonneg {N : ℕ} {S : Set (AlpogeSpace N)} {L : ℝ}
    {p q : AlpogeSpace N} (h : AlpogeChain S L p q) :
    0 ≤ L := by
  induction h with
  | refl _ _ _ => exact le_rfl
  | step L _ _ a _ _ _ ha _ _ ih =>
      have hstep := (poincareStep_nonneg_and_eq_zero_iff ha).1
      linarith

/-- A chain `AlpogeChain S L p q` has length `L = 0` if and only if `q` lies in the punctured
complex ray `ℂˣ • p` (`∃ c : ℂ, c ≠ 0 ∧ q = c • p`). -/
theorem alpogeChain_zero_iff_ray {N : ℕ} {S : Set (AlpogeSpace N)}
    (p q : AlpogeSpace N) :
    AlpogeChain S 0 p q ↔ ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  constructor
  · generalize hL : (0 : ℝ) = L
    intro h
    induction h with
    | refl p₀ c hc => exact ⟨c, hc, rfl⟩
    | step L' p₀ X a c _ _ ha hc hprev ih =>
        have hL'_nn : 0 ≤ L' := alpogeChain_nonneg hprev
        have hstep_nn := (poincareStep_nonneg_and_eq_zero_iff ha).1
        have hL'0 : L' = 0 := by linarith
        have hstep0 : Real.log ((1 + ‖a‖) / (1 - ‖a‖)) = 0 := by linarith
        have ha0 : a = 0 := (poincareStep_nonneg_and_eq_zero_iff ha).2.mp hstep0
        obtain ⟨c₀, hc₀, hX0⟩ := ih hL'0.symm
        refine ⟨c * c₀, mul_ne_zero hc hc₀, ?_⟩
        rw [ha0, hX0, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact AlpogeChain.refl p c hc

/-- Right projective-ray invariance of `AlpogeChain`: for every `d ≠ 0`,
`AlpogeChain S L p q → AlpogeChain S L p (d • q)`. -/
theorem alpogeChain_smul_right {N : ℕ} {S : Set (AlpogeSpace N)} {L : ℝ}
    {p q : AlpogeSpace N} {d : ℂ} (hd : d ≠ 0) (h : AlpogeChain S L p q) :
    AlpogeChain S L p (d • q) := by
  cases h with
  | refl p c hc =>
      rw [smul_smul]
      exact AlpogeChain.refl p (d * c) (mul_ne_zero hd hc)
  | step L' p X a c hdiff hmem ha hc hprev =>
      rw [smul_smul]
      exact AlpogeChain.step L' p X a (d * c) hdiff hmem ha (mul_ne_zero hd hc) hprev

/-- Left projective-ray invariance of `AlpogeChain`: for every `d ≠ 0`,
`AlpogeChain S L p q → AlpogeChain S L (d • p) q`. -/
theorem alpogeChain_smul_left {N : ℕ} {S : Set (AlpogeSpace N)} {L : ℝ}
    {p q : AlpogeSpace N} {d : ℂ} (hd : d ≠ 0) (h : AlpogeChain S L p q) :
    AlpogeChain S L (d • p) q := by
  induction h with
  | refl p₀ c hc =>
      have heq : c • p₀ = (c * d⁻¹) • (d • p₀) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      rw [heq]
      exact AlpogeChain.refl (d • p₀) (c * d⁻¹) (mul_ne_zero hc (inv_ne_zero hd))
  | step L' p₀ X a c hdiff hmem ha hc _ ih =>
      exact AlpogeChain.step L' (d • p₀) X a c hdiff hmem ha hc ih

/-- **Triangle / Concatenation Law for `AlpogeChain`**:
for **every** subset `S : Set (AlpogeSpace N)`,
`AlpogeChain S L₁ p q → AlpogeChain S L₂ q r → AlpogeChain S (L₁ + L₂) p r`. -/
theorem alpogeChain_trans {N : ℕ} {S : Set (AlpogeSpace N)} {L₁ L₂ : ℝ}
    {p q r : AlpogeSpace N}
    (h₁ : AlpogeChain S L₁ p q) (h₂ : AlpogeChain S L₂ q r) :
    AlpogeChain S (L₁ + L₂) p r := by
  induction h₂ with
  | refl q₀ c hc =>
      rw [add_zero]
      exact alpogeChain_smul_right hc h₁
  | step L₂' q₀ X a c hdiff hmem ha hc _ ih =>
      rw [← add_assoc]
      exact AlpogeChain.step (L₁ + L₂') p X a c hdiff hmem ha hc (ih h₁)

/-! ## 3. Entire-curve disk rescaling infimum collapse and exact Brody–Green dichotomy -/

private theorem poincareStep_le_four_mul {t : ℝ} (ht_nn : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) ≤ 4 * t := by
  have hden_pos : 0 < 1 - t := by linarith
  have hge1 : 1 ≤ (1 + t) / (1 - t) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hpos : 0 < (1 + t) / (1 - t) := lt_of_lt_of_le zero_lt_one hge1
  have hrat_le : (1 + t) / (1 - t) ≤ 4 * t + 1 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hexp_le : (1 + t) / (1 - t) ≤ Real.exp (4 * t) :=
    le_trans hrat_le (Real.add_one_le_exp (4 * t))
  calc Real.log ((1 + t) / (1 - t))
      ≤ Real.log (Real.exp (4 * t)) := Real.log_le_log hpos hexp_le
    _ = 4 * t := Real.log_exp (4 * t)

/-- **Entire-Curve Disk Rescaling Theorem**:
for **every** entire holomorphic curve `f : ℂ → AlpogeSpace N` (`Differentiable ℂ f`) with
`∀ z, f z ∈ S`, **every** `z₀ z₁ : ℂ`, and **every** `ε > 0`, there exists `L` (`0 ≤ L < ε`)
such that `AlpogeChain S L (f z₀) (f z₁)`. -/
theorem entireCurve_chain_arbitrarily_short {N : ℕ} {S : Set (AlpogeSpace N)}
    {f : ℂ → AlpogeSpace N} (hf : Differentiable ℂ f) (hmem : ∀ z : ℂ, f z ∈ S)
    (z₀ z₁ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ L < ε ∧ AlpogeChain S L (f z₀) (f z₁) := by
  let R : ℝ := max (2 * ‖z₁ - z₀‖ + 1) (8 * ‖z₁ - z₀‖ / ε + 1)
  have hdist_nn : 0 ≤ ‖z₁ - z₀‖ := norm_nonneg _
  have hR_ge_left : 2 * ‖z₁ - z₀‖ + 1 ≤ R := le_max_left _ _
  have hR_ge_right : 8 * ‖z₁ - z₀‖ / ε + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  have hR_ne_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  let X : ℂ → AlpogeSpace N := fun w => f (z₀ + (R : ℂ) * w)
  let a : ℂ := (z₁ - z₀) / (R : ℂ)
  have hX_diff : Differentiable ℂ X :=
    hf.comp ((differentiable_const z₀).add ((differentiable_const (R : ℂ)).mul differentiable_id))
  have hX0 : X 0 = f z₀ := by simp [X]
  have hXa : (1 : ℂ) • X a = f z₁ := by
    dsimp [X, a]
    rw [one_smul, mul_div_cancel₀ _ hR_ne_c, add_sub_cancel]
  have ha_norm : ‖a‖ = ‖z₁ - z₀‖ / R := by
    dsimp [a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
  have ha_half : ‖a‖ ≤ 1 / 2 := by
    rw [ha_norm, div_le_iff₀ hR_pos]
    linarith
  have ha_lt1 : ‖a‖ < 1 := lt_of_le_of_lt ha_half (by norm_num)
  have h4a_lt : 4 * ‖a‖ < ε := by
    rw [ha_norm, ← mul_div_assoc, div_lt_iff₀ hR_pos]
    have hmul : 8 * ‖z₁ - z₀‖ < ε * R := by
      have h1 : 8 * ‖z₁ - z₀‖ / ε < R := by linarith
      exact (div_lt_iff₀' hε).mp h1
    linarith
  have hchain0 : AlpogeChain S 0 (f z₀) (X 0) := by
    rw [hX0]
    simpa using AlpogeChain.refl (f z₀) 1 one_ne_zero
  have hstep := AlpogeChain.step 0 (f z₀) X a 1 hX_diff.differentiableOn
    (fun w _ => hmem _) ha_lt1 one_ne_zero hchain0
  rw [zero_add, hXa] at hstep
  refine ⟨Real.log ((1 + ‖a‖) / (1 - ‖a‖)),
    (poincareStep_nonneg_and_eq_zero_iff ha_lt1).1,
    lt_of_le_of_lt (poincareStep_le_four_mul (norm_nonneg a) ha_half) h4a_lt,
    hstep⟩

/-- **Exact Brody–Green Entire-Curve Dichotomy**:
if `AlpogeHyperbolicModulo S Δ` holds, then **every** entire holomorphic curve
`f : ℂ → AlpogeSpace N` (`Differentiable ℂ f`) with `∀ z, f z ∈ S` either lies wholly inside the
degenerate locus `Δ` (`∀ z, f z ∈ Δ`) or is projectively constant
(`∀ z w i j, f z i * f w j = f z j * f w i`). -/
theorem hyperbolicModulo_imp_entireCurve_dichotomy {N : ℕ} {S Δ : Set (AlpogeSpace N)}
    (hhyp : AlpogeHyperbolicModulo S Δ)
    {f : ℂ → AlpogeSpace N} (hf : Differentiable ℂ f) (hmem : ∀ z : ℂ, f z ∈ S) :
    (∀ z : ℂ, f z ∈ Δ) ∨ (∀ z w : ℂ, ∀ i j : Fin N, f z i * f w j = f z j * f w i) := by
  by_cases hall : ∀ z : ℂ, f z ∈ Δ
  · exact Or.inl hall
  · refine Or.inr ?_
    push Not at hall
    rcases hall with ⟨z₀, hz₀_not_Δ⟩
    have hray : ∀ z : ℂ, ∃ c : ℂ, f z = c • f z₀ := by
      intro z
      have hshort : ∀ ε > 0, ∃ L < ε, AlpogeChain S L (f z₀) (f z) := by
        intro ε hε
        obtain ⟨L, _, hL_lt, hch⟩ := entireCurve_chain_arbitrarily_short hf hmem z₀ z hε
        exact ⟨L, hL_lt, hch⟩
      rcases hhyp (f z₀) (hmem z₀) (f z) (hmem z) hshort with hproj | ⟨h0Δ, _⟩
      · exact hproj
      · exact False.elim (hz₀_not_Δ h0Δ)
    intro z w i j
    obtain ⟨cz, hfz⟩ := hray z
    obtain ⟨cw, hfw⟩ := hray w
    rw [hfz, hfw]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Non-Weakening Special Case `Δ = ∅`**:
`AlpogeHyperbolicModulo S ∅` unconditionally implies `AlpogeNoEntireCurve S`. -/
theorem hyperbolicModulo_empty_imp_noEntireCurve {N : ℕ} {S : Set (AlpogeSpace N)}
    (hhyp : AlpogeHyperbolicModulo S ∅) :
    AlpogeNoEntireCurve S := by
  intro f hf hmem
  rcases hyperbolicModulo_imp_entireCurve_dichotomy hhyp hf hmem with hall | hconst
  · exact False.elim (hall 0)
  · exact hconst

/-! ## 4. Affine / projective line obstruction to `AlpogeHyperbolicModulo` -/

/-- **Projective-Line Obstruction to `AlpogeHyperbolicModulo`**:
if `S` contains a complex affine line `z ↦ p + z • v` (`∀ z : ℂ, p + z • v ∈ S`) with non-collinear
direction (`p i * v j ≠ p j * v i` for some `i, j : Fin N`) that is not wholly contained in `Δ`
(`∃ z₀ : ℂ, p + z₀ • v ∉ Δ`), then `¬ AlpogeHyperbolicModulo S Δ`. -/
theorem not_alpogeHyperbolicModulo_of_line_not_in_boundary
    {N : ℕ} {S Δ : Set (AlpogeSpace N)}
    (p v : AlpogeSpace N)
    (hline : ∀ z : ℂ, p + z • v ∈ S)
    {i j : Fin N} (hnoncol : p i * v j ≠ p j * v i)
    {z₀ : ℂ} (hnotΔ : p + z₀ • v ∉ Δ) :
    ¬ AlpogeHyperbolicModulo S Δ := by
  intro hhyp
  let f : ℂ → AlpogeSpace N := fun z => p + z • v
  have hf_diff : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro k
    exact (differentiable_const (p k)).add
      (differentiable_id.mul (differentiable_const (v k)))
  rcases hyperbolicModulo_imp_entireCurve_dichotomy hhyp hf_diff hline with hall | hconst
  · exact hnotΔ (hall z₀)
  · have h01 := hconst 0 1 i j
    dsimp [f] at h01
    simp only [zero_mul, add_zero, one_mul] at h01
    apply hnoncol
    linear_combination h01

end TruthMines.BombieriLangBrodyAndHypersurfaceReductions
