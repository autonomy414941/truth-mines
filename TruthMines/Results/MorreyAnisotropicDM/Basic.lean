module

public import TruthMines.Results.MorreyAnisotropicDM.Statement
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness Matrices, Sign-Flip Duality, and Non-Polyconvexity Bounds for `anisoDM`

This module provides internal witness matrices (`rot90`, `idMat`, `diagRefl`), the sign-flip
duality `anisoDM_neg_alpha`, the non-polyconvexity proof `not_polyconvex_anisoDM`, and the boundary
inequality `one_sub_abs_lt_sharpGammaPlus`.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set

namespace TruthMines.Results.MorreyAnisotropicDM

/-- Quarter-turn planar rotation matrix `J ∈ SO(2)`. -/
def rot90 : Mat2 := !![(0 : ℝ), -1; 1, 0]

/-- Explicit `2 × 2` identity matrix `I₂`. -/
def idMat : Mat2 := !![(1 : ℝ), 0; 0, 1]

/-- Traceless reflection matrix `diag(1, -1)`. -/
def diagRefl : Mat2 := !![(1 : ℝ), 0; 0, -1]

/-- Sign-flip duality: sending `α ↦ -α` is induced by left multiplication by `rot90 ∈ SO(2)`,
which swaps `divTrace` and `curlSkew` while preserving `det`. -/
theorem anisoDM_neg_alpha (α γ : ℝ) (X : Mat2) :
    anisoDM (-α) γ X = anisoDM α γ (rot90 * X) := by
  simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Sufficient condition for non-polyconvexity: whenever `|α| ≤ 1` and either `1 - |α| < γ` or
`γ < -1`, `anisoDM α γ` is not polyconvex on `ℝ^{2×2}`. -/
theorem not_polyconvex_anisoDM {α γ : ℝ} (hα : |α| ≤ 1)
    (hγ : 1 - |α| < γ ∨ γ < -1) : ¬ Polyconvex (anisoDM α γ) := by
  rintro ⟨g, hg, hfg⟩
  have heven : ∀ Z : Mat2, anisoDM α γ (-Z) = anisoDM α γ Z ∧ (-Z).det = Z.det := by
    intro Z
    constructor
    · simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, Matrix.det_fin_two,
        Matrix.neg_apply]
      ring
    · simp [Matrix.det_fin_two]
  have hg_pair : ∀ Z : Mat2, g (0, Z.det) ≤ anisoDM α γ Z := by
    intro Z
    have hmid := hg.2 (Set.mem_univ (Z, Z.det)) (Set.mem_univ (-Z, (-Z).det))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (Z, Z.det) + (1 / 2 : ℝ) • (-Z, (-Z).det) = (0, Z.det) := by
      rw [(heven Z).2]
      refine Prod.ext ?_ ?_
      · ext i j
        simp
      · simp; ring
    rw [hpt, ← hfg Z, ← hfg (-Z), (heven Z).1] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  have hg0 : g (0, 0) = 0 := by
    have h0 := hfg 0
    have hd0 : (0 : Mat2).det = 0 := by simp
    have hf0 : anisoDM α γ 0 = 0 := by simp [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq]
    rw [hd0, hf0] at h0
    exact h0.symm
  have hcomb : ∀ (Zpos Zneg : Mat2) (s t : ℝ), 0 < s → 0 < t →
      Zpos.det = s ^ 2 → Zneg.det = -(t ^ 2) →
      0 ≤ t ^ 2 * anisoDM α γ Zpos + s ^ 2 * anisoDM α γ Zneg := by
    intro Zpos Zneg s t hs ht hdp hdn
    have hden : 0 < s ^ 2 + t ^ 2 := by positivity
    set w₁ : ℝ := t ^ 2 / (s ^ 2 + t ^ 2)
    set w₂ : ℝ := s ^ 2 / (s ^ 2 + t ^ 2)
    have hw₁ : 0 ≤ w₁ := by positivity
    have hw₂ : 0 ≤ w₂ := by positivity
    have hw12 : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp; ring
    have hcvx := hg.2 (Set.mem_univ ((0 : Mat2), Zpos.det))
      (Set.mem_univ ((0 : Mat2), Zneg.det)) hw₁ hw₂ hw12
    have hzero : w₁ • ((0 : Mat2), Zpos.det) + w₂ • ((0 : Mat2), Zneg.det) = (0, 0) := by
      rw [hdp, hdn]
      ext
      · simp
      · dsimp [w₁, w₂]; simp; field_simp; ring
    rw [hzero, hg0] at hcvx
    simp only [smul_eq_mul] at hcvx
    have hle : 0 ≤ w₁ * anisoDM α γ Zpos + w₂ * anisoDM α γ Zneg := by
      nlinarith [hcvx, hg_pair Zpos, hg_pair Zneg, hw₁, hw₂]
    dsimp [w₁, w₂] at hle
    have hmul := mul_nonneg hle (le_of_lt hden)
    have hsimp : (t ^ 2 / (s ^ 2 + t ^ 2) * anisoDM α γ Zpos +
        s ^ 2 / (s ^ 2 + t ^ 2) * anisoDM α γ Zneg) * (s ^ 2 + t ^ 2) =
        t ^ 2 * anisoDM α γ Zpos + s ^ 2 * anisoDM α γ Zneg := by field_simp
    linarith
  have hneg_witness : (∃ (Zp : Mat2) (s : ℝ), 0 < s ∧ Zp.det = s ^ 2 ∧ anisoDM α γ Zp < 0) ∨
      (∃ (Zn : Mat2) (t : ℝ), 0 < t ∧ Zn.det = -(t ^ 2) ∧ anisoDM α γ Zn < 0) := by
    rcases hγ with hgt | hlt
    · left
      by_cases hα0 : 0 ≤ α
      · rw [abs_of_nonneg hα0] at hgt hα
        by_cases hα1 : α = 1
        · set ε : ℝ := min (1 / 2) (γ / (4 * (|γ| + 1)))
          have hγp : 0 < γ := by linarith
          have hεp : 0 < ε := by positivity
          refine ⟨!![ε, -1; 1, ε], Real.sqrt (1 + ε ^ 2), Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
          · rw [Real.sq_sqrt (by positivity)]; simp [Matrix.det_fin_two]; ring
          · subst hα1
            have hval : anisoDM 1 γ !![ε, -1; 1, ε] = 8 * ε ^ 2 * ((2 - γ) * ε ^ 2 - γ) := by
              simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, Matrix.det_fin_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              ring
            have hεle1 : ε ≤ 1 / 2 := min_le_left _ _
            have hεle2 : ε ≤ γ / (4 * (|γ| + 1)) := min_le_right _ _
            have h1 : ε ^ 2 ≤ ε := by nlinarith
            have h2 : (2 - γ) * ε ^ 2 ≤ 2 * ε := by nlinarith
            have h4 : 2 * (γ / (4 * (|γ| + 1))) < γ := by
              have hd : 1 < 2 * (|γ| + 1) := by linarith [abs_nonneg γ]
              have heq : 2 * (γ / (4 * (|γ| + 1))) = γ / (2 * (|γ| + 1)) := by
                have hne : |γ| + 1 ≠ 0 := by positivity
                field_simp; ring
              rw [heq]
              exact div_lt_self hγp hd
            rw [hval]; nlinarith [sq_pos_of_pos hεp]
        · have hαlt : α < 1 := lt_of_le_of_ne hα hα1
          refine ⟨rot90, 1, zero_lt_one, by simp [rot90, Matrix.det_fin_two], ?_⟩
          have hfJ : anisoDM α γ rot90 = 4 * (1 - α) * (1 - α - γ) := by
            simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90,
              Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            ring
          rw [hfJ]; nlinarith
      · have hαlt0 : α < 0 := lt_of_not_ge hα0
        rw [abs_of_neg hαlt0] at hgt hα
        by_cases hαm1 : α = -1
        · set ε : ℝ := min (1 / 2) (γ / (4 * (|γ| + 1)))
          have hγp : 0 < γ := by linarith
          have hεp : 0 < ε := by positivity
          refine ⟨!![(1 : ℝ), -ε; ε, 1], Real.sqrt (1 + ε ^ 2),
            Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
          · rw [Real.sq_sqrt (by positivity)]; simp [Matrix.det_fin_two]; ring
          · subst hαm1
            have hval : anisoDM (-1) γ !![(1 : ℝ), -ε; ε, 1] =
                8 * ε ^ 2 * ((2 - γ) * ε ^ 2 - γ) := by
              simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, Matrix.det_fin_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              ring
            have hεle1 : ε ≤ 1 / 2 := min_le_left _ _
            have hεle2 : ε ≤ γ / (4 * (|γ| + 1)) := min_le_right _ _
            have h1 : ε ^ 2 ≤ ε := by nlinarith
            have h2 : (2 - γ) * ε ^ 2 ≤ 2 * ε := by nlinarith
            have h4 : 2 * (γ / (4 * (|γ| + 1))) < γ := by
              have hd : 1 < 2 * (|γ| + 1) := by linarith [abs_nonneg γ]
              have heq : 2 * (γ / (4 * (|γ| + 1))) = γ / (2 * (|γ| + 1)) := by
                have hne : |γ| + 1 ≠ 0 := by positivity
                field_simp; ring
              rw [heq]
              exact div_lt_self hγp hd
            rw [hval]; nlinarith [sq_pos_of_pos hεp]
        · have hαgt : -1 < α := lt_of_le_of_ne (by linarith) (Ne.symm hαm1)
          refine ⟨idMat, 1, zero_lt_one, by simp [idMat, Matrix.det_fin_two], ?_⟩
          have hfI : anisoDM α γ idMat = 4 * (1 + α) * (1 + α - γ) := by
            simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, idMat,
              Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            ring
          rw [hfI]; nlinarith
    · right
      refine ⟨diagRefl, 1, zero_lt_one, by simp [diagRefl, Matrix.det_fin_two], ?_⟩
      have hfD : anisoDM α γ diagRefl = 4 * (1 + γ) := by
        simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, diagRefl,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [hfD]; linarith
  rcases hneg_witness with ⟨Zp, s, hs, hdp, hfZp⟩ | ⟨Zn, t, ht, hdn, hfZn⟩
  · set M : ℝ := |4 * (1 + γ)| + 1
    have hMp : 0 < M := by dsimp [M]; positivity
    set t : ℝ := Real.sqrt (-anisoDM α γ Zp / (2 * s ^ 2 * M))
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
    have hdn : (t • diagRefl).det = -(t ^ 2) := by
      simp [diagRefl, Matrix.det_fin_two]; ring
    have hfZn : anisoDM α γ (t • diagRefl) = 4 * (1 + γ) * t ^ 4 := by
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, diagRefl, Matrix.det_fin_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hc := hcomb Zp (t • diagRefl) s t hs ht hdp hdn
    have ht2 : t ^ 2 = -anisoDM α γ Zp / (2 * s ^ 2 * M) :=
      Real.sq_sqrt (le_of_lt (div_pos (by linarith) (by positivity)))
    have hbd : 4 * (1 + γ) ≤ M := by dsimp [M]; linarith [le_abs_self (4 * (1 + γ))]
    have h1 : s ^ 2 * (4 * (1 + γ) * t ^ 4) ≤ s ^ 2 * M * t ^ 2 * t ^ 2 := by
      have : 4 * (1 + γ) * t ^ 4 ≤ M * t ^ 4 := by nlinarith [hbd, sq_nonneg (t ^ 2)]
      nlinarith [sq_nonneg s]
    have h2 : s ^ 2 * M * t ^ 2 = -anisoDM α γ Zp / 2 := by
      have hsne : s ≠ 0 := ne_of_gt hs
      have hMne : M ≠ 0 := ne_of_gt hMp
      rw [ht2]; field_simp
    nlinarith [hc, hfZn, h1, h2, sq_pos_of_pos ht, hfZp]
  · set M : ℝ := |4 * (1 + α) * (1 + α - γ)| + 1
    have hMp : 0 < M := by dsimp [M]; positivity
    set s : ℝ := Real.sqrt (-anisoDM α γ Zn / (2 * t ^ 2 * M))
    have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
    have hdp : (s • idMat).det = s ^ 2 := by simp [idMat, Matrix.det_fin_two]; ring
    have hfZp : anisoDM α γ (s • idMat) = 4 * (1 + α) * (1 + α - γ) * s ^ 4 := by
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, idMat, Matrix.det_fin_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hc := hcomb (s • idMat) Zn s t hs ht hdp hdn
    have hs2 : s ^ 2 = -anisoDM α γ Zn / (2 * t ^ 2 * M) :=
      Real.sq_sqrt (le_of_lt (div_pos (by linarith) (by positivity)))
    have hbd : 4 * (1 + α) * (1 + α - γ) ≤ M := by
      dsimp [M]; linarith [le_abs_self (4 * (1 + α) * (1 + α - γ))]
    have h1 : t ^ 2 * (4 * (1 + α) * (1 + α - γ) * s ^ 4) ≤ t ^ 2 * M * s ^ 2 * s ^ 2 := by
      have : 4 * (1 + α) * (1 + α - γ) * s ^ 4 ≤ M * s ^ 4 := by
        nlinarith [hbd, sq_nonneg (s ^ 2)]
      nlinarith [sq_nonneg t]
    have h2 : t ^ 2 * M * s ^ 2 = -anisoDM α γ Zn / 2 := by
      have htne : t ≠ 0 := ne_of_gt ht
      have hMne : M ≠ 0 := ne_of_gt hMp
      rw [hs2]; field_simp
    nlinarith [hc, hfZp, h1, h2, sq_pos_of_pos hs, hfZn]

/-- For every `α ∈ (-1, 1)`, the sharp upper rank-one convexity threshold `sharpGammaPlus α` lies
strictly above the sufficient non-polyconvexity bound `1 - |α|` from `not_polyconvex_anisoDM` and satisfies the sharp boundary equation
`3 γ² + 2 |α| γ + 4 |α| - 4 = 0`. -/
theorem one_sub_abs_lt_sharpGammaPlus {α : ℝ} (hα : |α| < 1) :
    1 - |α| < sharpGammaPlus α ∧
      3 * (sharpGammaPlus α) ^ 2 + 2 * |α| * sharpGammaPlus α + 4 * |α| - 4 = 0 := by
  have hsq : |α| ^ 2 = α ^ 2 := sq_abs α
  have hdisc_gt : (3 - 2 * |α|) ^ 2 < α ^ 2 - 12 * |α| + 12 := by
    nlinarith [abs_nonneg α, hα, hsq]
  have hdisc_nonneg : 0 ≤ α ^ 2 - 12 * |α| + 12 :=
    le_of_lt (lt_of_le_of_lt (sq_nonneg _) hdisc_gt)
  have h3pos : 0 ≤ 3 - 2 * |α| := by linarith
  have hsqrt_gt : 3 - 2 * |α| < Real.sqrt (α ^ 2 - 12 * |α| + 12) := by
    rw [← Real.sqrt_sq h3pos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  constructor
  · dsimp [sharpGammaPlus]; linarith
  · dsimp [sharpGammaPlus]
    have hsq_rt : (Real.sqrt (α ^ 2 - 12 * |α| + 12)) ^ 2 = α ^ 2 - 12 * |α| + 12 :=
      Real.sq_sqrt hdisc_nonneg
    nlinarith [hsq_rt, hsq]

end TruthMines.Results.MorreyAnisotropicDM
