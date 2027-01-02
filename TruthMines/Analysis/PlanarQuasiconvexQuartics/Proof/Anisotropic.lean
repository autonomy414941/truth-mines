module

public import TruthMines.Analysis.PlanarQuasiconvexQuartics.Statement
public import Mathlib.LinearAlgebra.Matrix.Notation
import TruthMines.Analysis.PlanarQuasiconvexQuartics.Proof.CertificateData
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Anisotropic Dacorogna–Marcellini Quartics: Periodic Heat Flow, Preordering SOS Certificate, and Cone Separation

Proof module establishing `Quasiconvex → RankOneConvex` on `ℝ^{2×2}`, soundness of the 14-block
Schmüdgen-type preordering SOS certificate, periodic heat-semigroup monotonicity, non-polyconvexity
at the upper boundary `sharpGammaPlus α`, and linear-pullback cone separation for
`TruthMines.Analysis.PlanarQuasiconvexQuartics.Statement`.
-/

noncomputable section

open Filter Finset Function Matrix MeasureTheory Set Topology
open scoped Interval
open TruthMines.Analysis.PlanarQuasiconvexQuartics.CertData

namespace TruthMines.Analysis.PlanarQuasiconvexQuartics

section Basic
/-- Quarter-turn planar rotation matrix `J ∈ SO(2)`. -/
@[expose] public def rot90 : Mat2 := !![(0 : ℝ), -1; 1, 0]

/-- Explicit `2 × 2` identity matrix `I₂`. -/
@[expose] public def idMat : Mat2 := !![(1 : ℝ), 0; 0, 1]

/-- Traceless reflection matrix `diag(1, -1)`. -/
@[expose] public def diagRefl : Mat2 := !![(1 : ℝ), 0; 0, -1]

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
end Basic

section AlgebraicFoundations
/-- Exact rational Radau identity expressing Jensen's convexity gap of a univariate quartic as a
positive-weight combination of three values of `q(t) = 6 c₄ t² + 3 c₃ t + c₂`. -/
lemma quartic_jensen_radau_identity (c₄ c₃ c₂ c₁ c₀ x y a b : ℝ) (hab : a + b = 1) :
    a * (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) +
      b * (c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
      (c₄ * (a * x + b * y) ^ 4 + c₃ * (a * x + b * y) ^ 3 +
        c₂ * (a * x + b * y) ^ 2 + c₁ * (a * x + b * y) + c₀) =
    a * b * (y - x) ^ 2 *
      ((1 / 3 : ℝ) * (6 * c₄ * (a * x + b * y) ^ 2 + 3 * c₃ * (a * x + b * y) + c₂) +
       (2 / 3 : ℝ) * b * (6 * c₄ * (((1 + a) * x + b * y) / 2) ^ 2 +
         3 * c₃ * (((1 + a) * x + b * y) / 2) + c₂) +
       (2 / 3 : ℝ) * a * (6 * c₄ * ((a * x + (1 + b) * y) / 2) ^ 2 +
         3 * c₃ * ((a * x + (1 + b) * y) / 2) + c₂)) := by
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- Global convexity of a real univariate quartic polynomial `t ↦ c₄ t⁴ + c₃ t³ + c₂ t² + c₁ t + c₀`
is equivalent to pointwise nonnegativity of `t ↦ 6 c₄ t² + 3 c₃ t + c₂`. -/
public theorem quartic_convexOn_univ_iff (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) ↔
      ∀ t : ℝ, 0 ≤ 6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂ := by
  constructor
  · intro hcvx t
    have h_eps : ∀ ε : ℝ, 0 < ε → 0 ≤ (6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2 := by
      intro ε hε
      have hmid := hcvx.2 (Set.mem_univ (t - ε)) (Set.mem_univ (t + ε))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      have hgap : (1 / 2 : ℝ) * (c₄ * (t - ε) ^ 4 + c₃ * (t - ε) ^ 3 + c₂ * (t - ε) ^ 2 +
            c₁ * (t - ε) + c₀) +
          (1 / 2 : ℝ) * (c₄ * (t + ε) ^ 4 + c₃ * (t + ε) ^ 3 + c₂ * (t + ε) ^ 2 +
            c₁ * (t + ε) + c₀) -
          (c₄ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 4 +
            c₃ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 3 +
            c₂ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 2 +
            c₁ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) + c₀) =
          ε ^ 2 * ((6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2) := by
        ring
      have hnn : 0 ≤ ε ^ 2 * ((6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hε)
    by_contra hneg
    have hlt : 6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂ < 0 := lt_of_not_ge hneg
    set q₀ : ℝ := -(6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂)
    have hq₀ : 0 < q₀ := by dsimp [q₀]; linarith
    by_cases hc₄ : c₄ ≤ 0
    · have h1 := h_eps 1 zero_lt_one
      linarith
    · have hc4p : 0 < c₄ := lt_of_not_ge hc₄
      set ε : ℝ := Real.sqrt (q₀ / (2 * c₄))
      have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hq₀ (by positivity))
      have hε2 : ε ^ 2 = q₀ / (2 * c₄) := Real.sq_sqrt (le_of_lt (div_pos hq₀ (by positivity)))
      have h1 := h_eps ε hε
      have hc4e : c₄ * ε ^ 2 = q₀ / 2 := by
        rw [hε2]
        have hc4ne : c₄ ≠ 0 := ne_of_gt hc4p
        field_simp
      dsimp [q₀] at hc4e hq₀
      linarith
  · intro hq
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hid := quartic_jensen_radau_identity c₄ c₃ c₂ c₁ c₀ x y a b hab
    have h1 := hq (a * x + b * y)
    have h2 := hq (((1 + a) * x + b * y) / 2)
    have h3 := hq ((a * x + (1 + b) * y) / 2)
    have hinner : 0 ≤ (1 / 3 : ℝ) * (6 * c₄ * (a * x + b * y) ^ 2 + 3 * c₃ * (a * x + b * y) + c₂) +
        (2 / 3 : ℝ) * b * (6 * c₄ * (((1 + a) * x + b * y) / 2) ^ 2 +
          3 * c₃ * (((1 + a) * x + b * y) / 2) + c₂) +
        (2 / 3 : ℝ) * a * (6 * c₄ * ((a * x + (1 + b) * y) / 2) ^ 2 +
          3 * c₃ * ((a * x + (1 + b) * y) / 2) + c₂) := by
      nlinarith
    have hprod : 0 ≤ a * b * (y - x) ^ 2 := by positivity
    have hgap_nn : 0 ≤ a * (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) +
        b * (c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
        (c₄ * (a * x + b * y) ^ 4 + c₃ * (a * x + b * y) ^ 3 +
          c₂ * (a * x + b * y) ^ 2 + c₁ * (a * x + b * y) + c₀) := by
      rw [hid]
      exact mul_nonneg hprod hinner
    linarith

/-- Exact affine expansion of `det (A + t • rankOne a b)` in `t ∈ ℝ`. -/
lemma det_add_smul_rankOne (A : Mat2) (a b : Fin 2 → ℝ) (t : ℝ) :
    (A + t • rankOne a b).det =
      A.det + t * (A 0 0 * a 1 * b 1 + A 1 1 * a 0 * b 0 -
        A 0 1 * a 1 * b 0 - A 1 0 * a 0 * b 1) := by
  simp only [rankOne, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  ring

/-- Ball polyconvexity implies rank-one convexity on `ℝ^{2×2}`. -/
public theorem Polyconvex.rankOneConvex {f : Mat2 → ℝ} (hf : Polyconvex f) : RankOneConvex f := by
  rcases hf with ⟨g, hg, hfg⟩
  intro A a b
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ w₁ w₂ hw₁ hw₂ hw
  simp only [smul_eq_mul]
  have hcvx := hg.2 (Set.mem_univ (A + t₁ • rankOne a b, (A + t₁ • rankOne a b).det))
    (Set.mem_univ (A + t₂ • rankOne a b, (A + t₂ • rankOne a b).det)) hw₁ hw₂ hw
  have haff : w₁ • (A + t₁ • rankOne a b, (A + t₁ • rankOne a b).det) +
      w₂ • (A + t₂ • rankOne a b, (A + t₂ • rankOne a b).det) =
      (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b,
        (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b).det) := by
    rw [det_add_smul_rankOne A a b t₁, det_add_smul_rankOne A a b t₂,
      det_add_smul_rankOne A a b (w₁ * t₁ + w₂ * t₂)]
    have hw2 : w₂ = 1 - w₁ := by linarith
    refine Prod.ext ?_ ?_
    · ext i j
      simp only [Prod.smul_fst, Prod.fst_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hw2]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rw [hw2]; ring
  rw [haff, ← hfg (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b),
    ← hfg (A + t₁ • rankOne a b), ← hfg (A + t₂ • rankOne a b)] at hcvx
  simpa only [smul_eq_mul] using hcvx

/-- Rank-one convexity is preserved under left multiplication by `rot90`. -/
lemma RankOneConvex.comp_rot90 {f : Mat2 → ℝ} (hf : RankOneConvex f) :
    RankOneConvex (fun X => f (rot90 * X)) := by
  intro A a b
  let a' : Fin 2 → ℝ := ![-a 1, a 0]
  have hmul : ∀ t : ℝ, rot90 * (A + t • rankOne a b) = rot90 * A + t • rankOne a' b := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, rot90, rankOne, a', Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  have hcvx := hf (rot90 * A) a' b
  convert hcvx using 1
  ext t
  dsimp
  rw [hmul t]

/-- Necessity of `3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0` for rank-one convexity of `anisoDM α γ`
when `|α| ≤ 1`. -/
theorem rankOneConvex_anisoDM_imp_threshold {α γ : ℝ} (hα : |α| ≤ 1)
    (hrc : RankOneConvex (anisoDM α γ)) :
    3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 := by
  suffices hpos : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → RankOneConvex (anisoDM β γ) →
      3 * γ ^ 2 + 2 * β * γ + 4 * β - 4 ≤ 0 by
    by_cases h0 : 0 ≤ α
    · rw [abs_of_nonneg h0] at hα ⊢
      exact hpos h0 hα hrc
    · have hlt : α < 0 := lt_of_not_ge h0
      rw [abs_of_neg hlt] at hα ⊢
      have hrc_neg : RankOneConvex (anisoDM (-α) γ) := by
        have hcomp := hrc.comp_rot90
        convert hcomp using 1
        ext X
        exact anisoDM_neg_alpha α γ X
      exact hpos (by linarith) hα hrc_neg
  intro β hβ0 hβ1 hrcβ
  have hc2_nonneg : ∀ w zr : ℝ,
      0 ≤ (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w ^ 2 +
        4 * (β * γ + 2 * β - 2) * w * zr +
        (-β * γ - 2 * β + 6 * γ + 8) * zr ^ 2 := by
    intro w zr
    let A : Mat2 := !![zr / 2, -w / 2; w / 2, -zr / 2]
    let a₀ : Fin 2 → ℝ := ![-1, 1]
    let b₀ : Fin 2 → ℝ := ![1, 1]
    have hcvx := hrcβ A a₀ b₀
    set c₄ : ℝ := 4 * (β - 2) ^ 2
    set c₃ : ℝ := 4 * (β - 2) * (2 * β * w + γ * w + γ * zr - 2 * w + 2 * zr)
    set c₂ : ℝ := (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w ^ 2 +
      4 * (β * γ + 2 * β - 2) * w * zr +
      (-β * γ - 2 * β + 6 * γ + 8) * zr ^ 2
    set c₁ : ℝ := 2 * β ^ 2 * w ^ 3 + 2 * β * γ * w ^ 3 + β * γ * w ^ 2 * zr -
      β * γ * w * zr ^ 2 - 4 * β * w ^ 3 + 2 * β * w ^ 2 * zr - 2 * β * w * zr ^ 2 -
      2 * γ * w ^ 3 - 2 * γ * zr ^ 3 + 2 * w ^ 3 - 2 * w ^ 2 * zr + 2 * w * zr ^ 2 - 2 * zr ^ 3
    set c₀ : ℝ := anisoDM β γ A
    have hexp : (fun t : ℝ => anisoDM β γ (A + t • rankOne a₀ b₀)) =
        (fun t : ℝ => c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) := by
      ext t
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, A, a₀, b₀, rankOne,
        c₄, c₃, c₂, c₁, c₀, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hcvx
    have h0 := hcvx 0
    dsimp [c₂] at h0
    linarith
  have h_zr1 := hc2_nonneg 0 1
  have hden_le : β * γ + 2 * β - 6 * γ - 8 ≤ 0 := by linarith
  by_cases hden0 : β * γ + 2 * β - 6 * γ - 8 = 0
  · have hγ_neg : γ ≤ -6 / 5 := by nlinarith
    have hslope : 4 * (β * γ + 2 * β - 2) < 0 := by nlinarith
    set cw2 : ℝ := 6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8
    set sl : ℝ := 4 * (β * γ + 2 * β - 2)
    set z_test : ℝ := (|cw2| + 1) / (-sl)
    have htest := hc2_nonneg 1 z_test
    have hczr : -β * γ - 2 * β + 6 * γ + 8 = 0 := by linarith
    rw [hczr] at htest
    have hmul : sl * z_test = -(|cw2| + 1) := by
      dsimp [z_test]
      have hsl : sl ≠ 0 := ne_of_lt hslope
      field_simp
    have habs : cw2 ≤ |cw2| := le_abs_self cw2
    dsimp [cw2, sl] at hmul habs
    nlinarith
  · have hden_lt : β * γ + 2 * β - 6 * γ - 8 < 0 := lt_of_le_of_ne hden_le hden0
    set w_s : ℝ := 2 * (β * γ + 2 * β - 6 * γ - 8)
    set zr_s : ℝ := 4 * (β * γ + 2 * β - 2)
    have hstar := hc2_nonneg w_s zr_s
    have hfac : (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w_s ^ 2 +
        4 * (β * γ + 2 * β - 2) * w_s * zr_s +
        (-β * γ - 2 * β + 6 * γ + 8) * zr_s ^ 2 =
        12 * (β - 2) ^ 2 * (β * γ + 2 * β - 6 * γ - 8) *
          (3 * γ ^ 2 + 2 * β * γ + 4 * β - 4) := by
      dsimp [w_s, zr_s]; ring
    rw [hfac] at hstar
    have hb2 : 0 < 12 * (β - 2) ^ 2 := by
      have hne : β - 2 ≠ 0 := by linarith
      nlinarith [mul_self_pos.mpr hne]
    have hneg_fac : 12 * (β - 2) ^ 2 * (β * γ + 2 * β - 6 * γ - 8) < 0 :=
      mul_neg_of_pos_of_neg hb2 hden_lt
    nlinarith
end AlgebraicFoundations

section QCImpRC
/-! ### 1. Continuous midpoint-convex functions on `ℝ` are `ConvexOn ℝ Set.univ` -/

private lemma dyadic_convex_of_midpoint {g : ℝ → ℝ}
    (hmid : ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ∀ (n : ℕ) (k : ℕ), k ≤ 2 ^ n → ∀ x y : ℝ,
      g ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * g x + ((k : ℝ) / (2 : ℝ) ^ n) * g y := by
  intro n
  induction n with
  | zero =>
    intro k hk x y
    interval_cases k
    · norm_num
    · norm_num
  | succ n ih =>
    intro k hk x y
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : j ≤ 2 ^ n := by omega
      have hdiv : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (j : ℝ) / (2 : ℝ) ^ n := by
        push_cast; rw [pow_succ']; field_simp
      rw [hdiv]
      exact ih j hj x y
    · have hj1 : j + 1 ≤ 2 ^ n := by omega
      have hj0 : j ≤ 2 ^ n := Nat.le_of_succ_le hj1
      set t₀ : ℝ := (j : ℝ) / (2 : ℝ) ^ n
      set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      have ht_avg : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (t₀ + t₁) / 2 := by
        dsimp [t₀, t₁]; push_cast; rw [pow_succ']; ring
      rw [ht_avg]
      have hpt : (1 - (t₀ + t₁) / 2) * x + (t₀ + t₁) / 2 * y =
          (((1 - t₀) * x + t₀ * y) + ((1 - t₁) * x + t₁ * y)) / 2 := by ring
      rw [hpt]
      have hm := hmid ((1 - t₀) * x + t₀ * y) ((1 - t₁) * x + t₁ * y)
      have h0 := ih j hj0 x y
      have h1 := ih (j + 1) hj1 x y
      linarith

private lemma convexOn_univ_of_midpoint {g : ℝ → ℝ} (hg : Continuous g)
    (hmid : ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have ha_eq : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  let t : ℕ → ℝ := fun n => (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hle_n : ∀ n : ℕ,
      g ((1 - t n) * x + t n * y) ≤ (1 - t n) * g x + t n * g y := by
    intro n
    have hk_le : Nat.floor (b * (2 : ℝ) ^ n) ≤ 2 ^ n := by
      apply Nat.floor_le_of_le
      calc b * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hb1 (by positivity)
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
    exact dyadic_convex_of_midpoint hmid n _ hk_le x y
  have ht_lim : Tendsto t atTop (𝓝 b) := by
    have hlow : ∀ n : ℕ, b - (1 / 2 : ℝ) ^ n ≤ t n := by
      intro n
      dsimp [t]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : b * (2 : ℝ) ^ n - 1 ≤ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) := by
        linarith [Nat.lt_floor_add_one (b * (2 : ℝ) ^ n)]
      rw [one_div_pow]
      calc b - 1 / (2 : ℝ) ^ n = (b * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by field_simp
        _ ≤ (Nat.floor (b * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right hlt h2pos.le
    have hhigh : ∀ n : ℕ, t n ≤ b := by
      intro n
      dsimp [t]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ h2pos]
      exact Nat.floor_le (mul_nonneg hb h2pos.le)
    have hhalf : Tendsto (fun n : ℕ => b - (1 / 2 : ℝ) ^ n) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hhalf tendsto_const_nhds hlow hhigh
  have hlhs : Tendsto (fun n => g ((1 - t n) * x + t n * y)) atTop
      (𝓝 (g ((1 - b) * x + b * y))) :=
    (hg.tendsto _).comp
      (((tendsto_const_nhds.sub ht_lim).mul_const x).add (ht_lim.mul_const y))
  have hrhs : Tendsto (fun n => (1 - t n) * g x + t n * g y) atTop
      (𝓝 ((1 - b) * g x + b * g y)) :=
    (((tendsto_const_nhds.sub ht_lim).mul_const (g x)).add (ht_lim.mul_const (g y)))
  have hfin := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_n)
  simpa only [smul_eq_mul, ha_eq] using hfin

/-! ### 2. `C¹` 1D and 2D cubic Hermite cutoffs on `(0, 1)²` -/

private def hRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3

private def hRamp' (s : ℝ) : ℝ :=
  max 0 (6 * s * (1 - s))

private lemma hRamp_bounds (s : ℝ) : 0 ≤ hRamp s ∧ hRamp s ≤ 1 := by
  unfold hRamp
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · rw [not_le] at h0 h1
    refine ⟨?_, ?_⟩
    · have : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      linarith
    · have : 0 ≤ (1 - s) ^ 2 * (1 + 2 * s) := mul_nonneg (sq_nonneg (1 - s)) (by linarith)
      linarith

private lemma hRamp'_bounds (s : ℝ) : 0 ≤ hRamp' s ∧ hRamp' s ≤ 3 / 2 := by
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have hsq : 0 ≤ 6 * (s - 1 / 2) ^ 2 := by positivity
  linarith

private lemma hasDerivAt_polyRamp (s : ℝ) :
    HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * s * (1 - s)) s := by
  have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul 3
  have h3 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (2 * (3 * s ^ 2)) s :=
    (hasDerivAt_pow 3 s).const_mul 2
  convert h2.sub h3 using 1
  ring

private lemma hasDerivAt_hRamp (s : ℝ) : HasDerivAt hRamp (hRamp' s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
  · have heq : hRamp =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hs0] with t ht
      simp [hRamp, ht.le]
    have hval : hRamp' s = 0 := max_eq_left (by nlinarith)
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq
  · have hval : hRamp' 0 = 0 := by simp [hRamp']
    rw [hval]
    have hL : HasDerivWithinAt hRamp 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun t ht => ?_) (by simp [hRamp])
      simp [hRamp, mem_Iic.mp ht]
    have hR : HasDerivWithinAt hRamp 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 (Icc 0 1) 0 := by
        simpa using (hasDerivAt_polyRamp 0).hasDerivWithinAt
      have hp' : HasDerivWithinAt hRamp 0 (Icc 0 1) 0 := by
        refine hp.congr (fun t ht => ?_) (by simp [hRamp])
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · simp [hRamp]
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
          · norm_num [hRamp]
          · simp [hRamp, not_le.mpr hpos, not_le.mpr hlt1]
      exact hp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · have heq : hRamp =ᶠ[𝓝 s] fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3 := by
        filter_upwards [Ioo_mem_nhds hs_pos hs1] with t ht
        simp [hRamp, not_le.mpr ht.1, not_le.mpr ht.2]
      have hval : hRamp' s = 6 * s * (1 - s) := max_eq_right (by nlinarith)
      rw [hval]
      exact (hasDerivAt_polyRamp s).congr_of_eventuallyEq heq
    · have hval : hRamp' 1 = 0 := by simp [hRamp']
      rw [hval]
      have hL : HasDerivWithinAt hRamp 0 (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 (Icc 0 1) 1 := by
          simpa using (hasDerivAt_polyRamp 1).hasDerivWithinAt
        have hp' : HasDerivWithinAt hRamp 0 (Icc 0 1) 1 := by
          refine hp.congr (fun t ht => ?_) (by norm_num [hRamp])
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · simp [hRamp]
          · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
            · norm_num [hRamp]
            · simp [hRamp, not_le.mpr hpos, not_le.mpr hlt1]
        exact hp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)
      have hR : HasDerivWithinAt hRamp 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (1 : ℝ)).congr
          (fun t ht => ?_) (by norm_num [hRamp])
        have ht1 : 1 ≤ t := mem_Ici.mp ht
        have hnot0 : ¬ t ≤ 0 := by linarith
        simp [hRamp, hnot0, ht1]
      exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    · have heq : hRamp =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hs_gt1] with t ht
        have hnot0 : ¬ t ≤ 0 := by linarith
        simp [hRamp, hnot0, ht.le]
      have hval : hRamp' s = 0 := max_eq_left (by nlinarith)
      rw [hval]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_hRamp : ContDiff ℝ 1 hRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_hRamp s).differentiableAt, ?_⟩
  have hderiv : deriv hRamp = hRamp' := funext fun s => (hasDerivAt_hRamp s).deriv
  rw [hderiv]
  unfold hRamp'
  exact continuous_const.max (by continuity)

private def cutoff1D (m t : ℝ) : ℝ :=
  hRamp (m * t - 1) * hRamp (m * (1 - t) - 1)

private def cutoff1D' (m t : ℝ) : ℝ :=
  m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) -
    hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1))

private lemma hasDerivAt_cutoff1D (m t : ℝ) :
    HasDerivAt (cutoff1D m) (cutoff1D' m t) t := by
  have h1 : HasDerivAt (fun s : ℝ => m * s - 1) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => m * (1 - s) - 1) (-m) t := by
    have hs : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      simpa [Pi.sub_def] using hsub
    have hms := (hs.const_mul m).sub_const 1
    have heq : m * -1 = -m := by ring
    rw [heq] at hms
    exact hms
  have hc1 := (hasDerivAt_hRamp (m * t - 1)).comp t h1
  have hc2 := (hasDerivAt_hRamp (m * (1 - t) - 1)).comp t h2
  have hmul : HasDerivAt (cutoff1D m)
      (hRamp' (m * t - 1) * m * hRamp (m * (1 - t) - 1) +
        hRamp (m * t - 1) * (hRamp' (m * (1 - t) - 1) * -m)) t := hc1.mul hc2
  have hval : hRamp' (m * t - 1) * m * hRamp (m * (1 - t) - 1) +
      hRamp (m * t - 1) * (hRamp' (m * (1 - t) - 1) * -m) = cutoff1D' m t := by
    unfold cutoff1D'; ring
  rwa [hval] at hmul

private lemma contDiff_cutoff1D (m : ℝ) : ContDiff ℝ 1 (cutoff1D m) := by
  unfold cutoff1D
  exact (contDiff_hRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_hRamp.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

private lemma cutoff1D_bounds (m t : ℝ) : 0 ≤ cutoff1D m t ∧ cutoff1D m t ≤ 1 := by
  unfold cutoff1D
  have h1 := hRamp_bounds (m * t - 1)
  have h2 := hRamp_bounds (m * (1 - t) - 1)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

private lemma abs_cutoff1D'_le {m : ℝ} (hm : 0 ≤ m) (t : ℝ) : |cutoff1D' m t| ≤ 3 * m := by
  unfold cutoff1D'
  have b1 := hRamp_bounds (m * t - 1)
  have b2 := hRamp_bounds (m * (1 - t) - 1)
  have d1 := hRamp'_bounds (m * t - 1)
  have d2 := hRamp'_bounds (m * (1 - t) - 1)
  have p1 : 0 ≤ m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) :=
    mul_nonneg (mul_nonneg hm d1.1) b2.1
  have p2 : 0 ≤ hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1)) :=
    mul_nonneg b1.1 (mul_nonneg hm d2.1)
  have u1 : m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1) ≤ (3 / 2) * m := by
    calc m * hRamp' (m * t - 1) * hRamp (m * (1 - t) - 1)
        ≤ m * (3 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left d1.2 hm) b2.2 b2.1 (mul_nonneg hm (by norm_num))
      _ = (3 / 2) * m := by ring
  have u2 : hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1)) ≤ (3 / 2) * m := by
    calc hRamp (m * t - 1) * (m * hRamp' (m * (1 - t) - 1))
        ≤ 1 * (m * (3 / 2)) :=
          mul_le_mul b1.2 (mul_le_mul_of_nonneg_left d2.2 hm) (mul_nonneg hm d2.1) zero_le_one
      _ = (3 / 2) * m := by ring
  rw [abs_le]
  constructor <;> linarith

private lemma cutoff1D_eq_zero_of_not_mem {m t : ℝ} (hm : 0 < m)
    (ht : t ∉ Icc (1 / m) (1 - 1 / m)) : cutoff1D m t = 0 := by
  unfold cutoff1D
  by_cases hL : t < 1 / m
  · have hle : m * t - 1 ≤ 0 := by
      have : m * t < m * (1 / m) := mul_lt_mul_of_pos_left hL hm
      rw [mul_one_div_cancel (ne_of_gt hm)] at this
      linarith
    simp [hRamp, hle]
  · have hR : 1 - 1 / m < t := by
      by_contra hle
      exact ht ⟨not_lt.mp hL, not_lt.mp hle⟩
    have hle : m * (1 - t) - 1 ≤ 0 := by
      have : m * (1 - t) < m * (1 / m) := mul_lt_mul_of_pos_left (by linarith) hm
      rw [mul_one_div_cancel (ne_of_gt hm)] at this
      linarith
    simp [hRamp, hle]

private lemma cutoff1D_plateau {m t : ℝ} (hm : 0 < m)
    (ht1 : 2 / m ≤ t) (ht2 : t ≤ 1 - 2 / m) :
    cutoff1D m t = 1 ∧ cutoff1D' m t = 0 := by
  have hs1 : 1 ≤ m * t - 1 := by
    have : m * (2 / m) ≤ m * t := mul_le_mul_of_nonneg_left ht1 hm.le
    rw [mul_div_cancel₀ _ (ne_of_gt hm)] at this
    linarith
  have hs2 : 1 ≤ m * (1 - t) - 1 := by
    have : m * (2 / m) ≤ m * (1 - t) := mul_le_mul_of_nonneg_left (by linarith) hm.le
    rw [mul_div_cancel₀ _ (ne_of_gt hm)] at this
    linarith
  have hr1 : hRamp (m * t - 1) = 1 := by
    simp [hRamp, show ¬ m * t - 1 ≤ 0 by linarith, hs1]
  have hr2 : hRamp (m * (1 - t) - 1) = 1 := by
    simp [hRamp, show ¬ m * (1 - t) - 1 ≤ 0 by linarith, hs2]
  have hd1 : hRamp' (m * t - 1) = 0 := max_eq_left (by nlinarith)
  have hd2 : hRamp' (m * (1 - t) - 1) = 0 := max_eq_left (by nlinarith)
  exact ⟨by simp [cutoff1D, hr1, hr2], by simp [cutoff1D', hd1, hd2]⟩

private def cutoff2D (m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  cutoff1D m (x 0) * cutoff1D m (x 1)

private def cutoff2DPartial (m : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if j = 0 then cutoff1D' m (x 0) * cutoff1D m (x 1)
  else cutoff1D m (x 0) * cutoff1D' m (x 1)

private lemma contDiff_cutoff2D (m : ℝ) : ContDiff ℝ 1 (cutoff2D m) :=
  ((contDiff_cutoff1D m).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul
    ((contDiff_cutoff1D m).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

/-! ### 3. Smooth 1-periodic arcsine-modulated wave -/

private def wave (δ u : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))

private def wave' (δ u : ℝ) : ℝ :=
  (1 - δ) * Real.sin (2 * Real.pi * u) /
    Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2)

private lemma abs_one_sub_mul_cos_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    |(1 - δ) * Real.cos (2 * Real.pi * u)| < 1 := by
  rw [abs_mul, abs_of_pos (by linarith)]
  calc (1 - δ) * |Real.cos (2 * Real.pi * u)|
      ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by linarith)
    _ < 1 := by linarith

private lemma hasDerivAt_wave {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    HasDerivAt (wave δ) (wave' δ u) u := by
  have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
  have hne1 : (1 - δ) * Real.cos (2 * Real.pi * u) ≠ -1 := by
    intro h; rw [h, abs_neg, abs_one] at hlt; exact lt_irrefl 1 hlt
  have hne2 : (1 - δ) * Real.cos (2 * Real.pi * u) ≠ 1 := by
    intro h; rw [h, abs_one] at hlt; exact lt_irrefl 1 hlt
  have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ => (1 - δ) * Real.cos (2 * Real.pi * s))
      ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))) u :=
    ((Real.hasDerivAt_cos (2 * Real.pi * u)).comp u hlin).const_mul (1 - δ)
  have harc := (Real.hasDerivAt_arcsin hne1 hne2).comp u hcos
  have hmul : HasDerivAt (wave δ)
      (-(1 / (2 * Real.pi)) *
        (1 / Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2) *
          ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi))))) u :=
    harc.const_mul (-(1 / (2 * Real.pi)))
  have hval : -(1 / (2 * Real.pi)) *
      (1 / Real.sqrt (1 - ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2) *
        ((1 - δ) * (-Real.sin (2 * Real.pi * u) * (2 * Real.pi)))) = wave' δ u := by
    unfold wave'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rwa [hval] at hmul

private lemma continuous_wave' {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Continuous (wave' δ) := by
  unfold wave'
  refine Continuous.div (by continuity) (Real.continuous_sqrt.comp (by continuity)) fun u => ?_
  apply ne_of_gt (Real.sqrt_pos.mpr _)
  have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
  have hsq : ((1 - δ) * Real.cos (2 * Real.pi * u)) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ((1 - δ) * Real.cos (2 * Real.pi * u))]
  linarith

private lemma contDiff_wave {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ContDiff ℝ 1 (wave δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_wave hδ0 hδ1 u).differentiableAt, ?_⟩
  have hderiv : deriv (wave δ) = wave' δ := funext fun u => (hasDerivAt_wave hδ0 hδ1 u).deriv
  rw [hderiv]
  exact continuous_wave' hδ0 hδ1

private lemma abs_wave_le_one (δ u : ℝ) : |wave δ u| ≤ 1 := by
  unfold wave
  have harc : |Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc (1 / (2 * Real.pi)) * |Real.arcsin ((1 - δ) * Real.cos (2 * Real.pi * u))|
      ≤ (1 / (2 * Real.pi)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = 1 / 4 := by field_simp; ring
    _ ≤ 1 := by norm_num

private lemma abs_wave'_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : ℝ) :
    |wave' δ u| ≤ 1 := by
  unfold wave'
  set s : ℝ := Real.sin (2 * Real.pi * u)
  set c : ℝ := Real.cos (2 * Real.pi * u)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hden_pos : 0 < 1 - ((1 - δ) * c) ^ 2 := by
    have hlt := abs_one_sub_mul_cos_lt_one hδ0 hδ1 u
    have hsq : ((1 - δ) * c) ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((1 - δ) * c)]
    linarith
  have hnum_sq : ((1 - δ) * s) ^ 2 ≤ 1 - ((1 - δ) * c) ^ 2 := by
    have hdiff : 1 - ((1 - δ) * c) ^ 2 - ((1 - δ) * s) ^ 2 =
        1 - (1 - δ) ^ 2 * (s ^ 2 + c ^ 2) := by ring
    rw [hsc] at hdiff
    have hpos : 0 ≤ δ * (2 - δ) := mul_nonneg hδ0.le (by linarith)
    linarith
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hden_pos)]
  rw [div_le_one (Real.sqrt_pos.mpr hden_pos)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hnum_sq

private lemma periodic_wave' (δ : ℝ) : Periodic (wave' δ) 1 := by
  intro u
  unfold wave'
  have harg : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-! ### 4. Phase-averaged test maps and `Quasiconvex → RankOneConvex` -/

private def testWave (m δ : ℝ) (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => cutoff2D m x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)) * a i

private lemma contDiff_testWave (m : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) : ContDiff ℝ 1 (testWave m δ a b θ) := by
  refine contDiff_pi' fun i => ?_
  unfold testWave
  have harg : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => m * (b 0 * x 0 + b 1 * x 1) + θ) :=
    (contDiff_const.mul
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).add
       (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)))).add contDiff_const
  exact ((contDiff_cutoff2D m).mul
    (contDiff_const.mul ((contDiff_wave hδ0 hδ1).comp harg))).mul contDiff_const

private lemma tsupport_testWave_subset {m : ℝ} (hm : 5 ≤ m) (δ : ℝ)
    (a b : Fin 2 → ℝ) (θ : ℝ) :
    tsupport (testWave m δ a b θ) ⊆ unitSquare := by
  have hm_pos : 0 < m := by linarith
  let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Icc (1 / m) (1 - 1 / m)
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  have hsupp_K : support (testWave m δ a b θ) ⊆ K := by
    intro x hx
    rw [mem_support] at hx
    intro i _
    by_contra hnot
    have hc0 : cutoff1D m (x i) = 0 := cutoff1D_eq_zero_of_not_mem hm_pos hnot
    have hc2 : cutoff2D m x = 0 := by
      fin_cases i <;> (dsimp at hc0; simp [cutoff2D, hc0])
    apply hx
    ext k
    simp [testWave, hc2]
  have htsupp_K : tsupport (testWave m δ a b θ) ⊆ K :=
    closure_minimal hsupp_K hK_closed
  refine htsupp_K.trans fun x hx i _ => ?_
  have hxi : x i ∈ Icc (1 / m) (1 - 1 / m) := hx i trivial
  have h1m_pos : 0 < 1 / m := by positivity
  have h1m_lt : 1 / m < 1 / 2 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma jac_testWave {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) :
    jac (testWave m δ a b θ) x =
      Matrix.of fun i j =>
        a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j) +
          cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
  ext i j
  simp only [jac, Matrix.of_apply]
  have hφ_diff : DifferentiableAt ℝ (testWave m δ a b θ) x :=
    ((contDiff_testWave m hδ0 hδ1 a b θ).differentiable one_ne_zero) x
  let γ : ℝ → (Fin 2 → ℝ) := fun t => x + t • Pi.single j (1 : ℝ)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivAt γ (Pi.single j (1 : ℝ)) 0 := by
    let ej : Fin 2 → ℝ := Pi.single j 1
    have h1 : HasDerivAt (fun t : ℝ => id t • ej) ((1 : ℝ) • ej) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const ej
    have h2 := h1.const_add x
    simpa only [γ, ej, id_eq, one_smul] using h2
  have hcomp_vec : HasDerivAt (testWave m δ a b θ ∘ γ)
      (fderiv ℝ (testWave m δ a b θ) x (Pi.single j 1)) 0 := by
    have hf : HasFDerivAt (testWave m δ a b θ) (fderiv ℝ (testWave m δ a b θ) x) (γ 0) := by
      rw [hγ0]; exact hφ_diff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ_deriv
  have hcomp_i : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
      (fderiv ℝ (testWave m δ a b θ) x (Pi.single j 1) i) 0 := by
    let proj_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
    exact proj_i.hasFDerivAt.comp_hasDerivAt 0 hcomp_vec
  have h1d : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
      (a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j) +
        cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)))) 0 := by
    fin_cases j
    · dsimp only
      have hγ_coords : ∀ t, γ t 0 = x 0 + t ∧ γ t 1 = x 1 := fun t => by simp [γ]
      have hc2_deriv : HasDerivAt (fun t => cutoff2D m (γ t)) (cutoff2DPartial m 0 x) 0 := by
        have heq : (fun t => cutoff2D m (γ t)) = fun t => cutoff1D m (x 0 + t) * cutoff1D m (x 1) := by
          ext t; simp [cutoff2D, (hγ_coords t).1, (hγ_coords t).2]
        rw [heq]
        have hx0 : HasDerivAt (fun t : ℝ => x 0 + id t) 1 0 := by
          simpa only [zero_add] using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hc0 : HasDerivAt (fun t : ℝ => cutoff1D m (x 0 + t)) (cutoff1D' m (x 0)) 0 := by
          have h := (hasDerivAt_cutoff1D m (x 0 + 0)).comp 0 hx0
          simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h
        simpa only [cutoff2DPartial, ↓reduceIte] using hc0.mul_const (cutoff1D m (x 1))
      have hw_deriv : HasDerivAt
          (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
          (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0) 0 := by
        have heq : (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) =
            fun t => (m * (b 0 * x 0 + b 1 * x 1) + θ) + (m * b 0) * id t := by
          ext t; simp [id_eq, (hγ_coords t).1, (hγ_coords t).2]; ring
        have hlin : HasDerivAt (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) (m * b 0) 0 := by
          rw [heq]
          have h := ((hasDerivAt_id (0 : ℝ)).const_mul (m * b 0)).const_add
            (m * (b 0 * x 0 + b 1 * x 1) + θ)
          simpa only [mul_one] using h
        have hwc := (hasDerivAt_wave hδ0 hδ1 (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)).comp 0 hlin
        have hwcm : HasDerivAt
            (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
            ((1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 0))) 0 :=
          hwc.const_mul (1 / m)
        have hval : (1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 0)) =
            wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0 := by
          rw [(hγ_coords 0).1, (hγ_coords 0).2, add_zero]
          have : m ≠ 0 := ne_of_gt hm
          field_simp
        rwa [hval] at hwcm
      have hprod : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
          ((cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
            cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0)) * a i) 0 :=
        (hc2_deriv.mul hw_deriv).mul_const (a i)
      have hval : (cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
          cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0)) * a i =
          a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 0) +
            cutoff2DPartial m 0 x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
        rw [hγ0]; ring
      rwa [hval] at hprod
    · dsimp only
      have hγ_coords : ∀ t, γ t 0 = x 0 ∧ γ t 1 = x 1 + t := fun t => by simp [γ]
      have hc2_deriv : HasDerivAt (fun t => cutoff2D m (γ t)) (cutoff2DPartial m 1 x) 0 := by
        have heq : (fun t => cutoff2D m (γ t)) = fun t => cutoff1D m (x 0) * cutoff1D m (x 1 + t) := by
          ext t; simp [cutoff2D, (hγ_coords t).1, (hγ_coords t).2]
        rw [heq]
        have hx1 : HasDerivAt (fun t : ℝ => x 1 + id t) 1 0 := by
          simpa only [zero_add] using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        have hc1 : HasDerivAt (fun t : ℝ => cutoff1D m (x 1 + t)) (cutoff1D' m (x 1)) 0 := by
          have h := (hasDerivAt_cutoff1D m (x 1 + 0)).comp 0 hx1
          simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h
        simpa only [cutoff2DPartial, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using
          hc1.const_mul (cutoff1D m (x 0))
      have hw_deriv : HasDerivAt
          (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
          (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1) 0 := by
        have heq : (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) =
            fun t => (m * (b 0 * x 0 + b 1 * x 1) + θ) + (m * b 1) * id t := by
          ext t; simp [id_eq, (hγ_coords t).1, (hγ_coords t).2]; ring
        have hlin : HasDerivAt (fun t => m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ) (m * b 1) 0 := by
          rw [heq]
          have h := ((hasDerivAt_id (0 : ℝ)).const_mul (m * b 1)).const_add
            (m * (b 0 * x 0 + b 1 * x 1) + θ)
          simpa only [mul_one] using h
        have hwc := (hasDerivAt_wave hδ0 hδ1 (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)).comp 0 hlin
        have hwcm : HasDerivAt
            (fun t => (1 / m) * wave δ (m * (b 0 * (γ t 0) + b 1 * (γ t 1)) + θ))
            ((1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 1))) 0 :=
          hwc.const_mul (1 / m)
        have hval : (1 / m) * (wave' δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ) * (m * b 1)) =
            wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1 := by
          rw [(hγ_coords 0).1, (hγ_coords 0).2, add_zero]
          have : m ≠ 0 := ne_of_gt hm
          field_simp
        rwa [hval] at hwcm
      have hprod : HasDerivAt (fun t => testWave m δ a b θ (γ t) i)
          ((cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
            cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1)) * a i) 0 :=
        (hc2_deriv.mul hw_deriv).mul_const (a i)
      have hval : (cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * (γ 0 0) + b 1 * (γ 0 1)) + θ)) +
          cutoff2D m (γ 0) * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1)) * a i =
          a i * (cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b 1) +
            cutoff2DPartial m 1 x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))) := by
        rw [hγ0]; ring
      rwa [hval] at hprod
  exact hcomp_i.unique h1d

private lemma jac_testWave_entry_bound {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    |jac (testWave m δ a b θ) x i j| ≤ |a i| * (|b j| + 3) := by
  rw [jac_testWave hm hδ0 hδ1 a b θ x]
  simp only [Matrix.of_apply]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (a i))
  have hc2_le : |cutoff2D m x| ≤ 1 := by
    unfold cutoff2D
    have b0 := cutoff1D_bounds m (x 0)
    have b1 := cutoff1D_bounds m (x 1)
    rw [abs_of_nonneg (mul_nonneg b0.1 b1.1)]
    nlinarith
  have hw'_le : |wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| ≤ 1 :=
    abs_wave'_le_one hδ0 hδ1 _
  have hw_le : |wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| ≤ 1 :=
    abs_wave_le_one δ _
  have hcp_le : |cutoff2DPartial m j x| ≤ 3 * m := by
    unfold cutoff2DPartial
    split_ifs
    · rw [abs_mul]
      have b1 := cutoff1D_bounds m (x 1)
      rw [abs_of_nonneg b1.1]
      calc |cutoff1D' m (x 0)| * cutoff1D m (x 1)
          ≤ (3 * m) * 1 := mul_le_mul (abs_cutoff1D'_le hm.le _) b1.2 b1.1 (by positivity)
        _ = 3 * m := mul_one _
    · rw [abs_mul]
      have b0 := cutoff1D_bounds m (x 0)
      rw [abs_of_nonneg b0.1]
      calc cutoff1D m (x 0) * |cutoff1D' m (x 1)|
          ≤ 1 * (3 * m) := mul_le_mul b0.2 (abs_cutoff1D'_le hm.le _) (abs_nonneg _) zero_le_one
        _ = 3 * m := one_mul _
  have hterm1 : |cutoff2D m x * (wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) * b j)| ≤ |b j| := by
    rw [abs_mul, abs_mul]
    calc |cutoff2D m x| * (|wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ)| * |b j|)
        ≤ 1 * (1 * |b j|) := by
          apply mul_le_mul hc2_le
            (mul_le_mul_of_nonneg_right hw'_le (abs_nonneg _)) (by positivity) zero_le_one
      _ = |b j| := by ring
  have hterm2 : |cutoff2DPartial m j x * ((1 / m) * wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ))| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
    calc |cutoff2DPartial m j x| * ((1 / m) * |wave δ (m * (b 0 * x 0 + b 1 * x 1) + θ)|)
        ≤ (3 * m) * ((1 / m) * 1) := by
          apply mul_le_mul hcp_le
            (mul_le_mul_of_nonneg_left hw_le (by positivity)) (by positivity) (by positivity)
      _ = 3 := by field_simp
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private def innerSq (m : ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ => Ioo (2 / m) (1 - 2 / m)

private lemma jac_testWave_on_innerSq {m : ℝ} (hm : 5 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (a b : Fin 2 → ℝ) (θ : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ innerSq m) :
    jac (testWave m δ a b θ) x =
      wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) • rankOne a b := by
  have hm_pos : 0 < m := by linarith
  have hx0 := hx 0 trivial
  have hx1 := hx 1 trivial
  have hp0 := cutoff1D_plateau hm_pos hx0.1.le hx0.2.le
  have hp1 := cutoff1D_plateau hm_pos hx1.1.le hx1.2.le
  have hc2 : cutoff2D m x = 1 := by simp [cutoff2D, hp0.1, hp1.1]
  have hcp : ∀ j : Fin 2, cutoff2DPartial m j x = 0 := fun j => by
    fin_cases j <;> simp [cutoff2DPartial, hp0.2, hp1.2]
  rw [jac_testWave hm_pos hδ0 hδ1 a b θ x]
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, rankOne, smul_eq_mul, hc2, hcp j]
  ring

private lemma continuous_jac_uncurry (A : Mat2) {m : ℝ} (hm : 0 < m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (a b : Fin 2 → ℝ) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) => A + jac (testWave m δ a b p.1) p.2) := by
  refine continuous_matrix fun i j => ?_
  have heq : (fun p : ℝ × (Fin 2 → ℝ) => (A + jac (testWave m δ a b p.1) p.2) i j) =
      fun p : ℝ × (Fin 2 → ℝ) =>
        A i j + a i * (cutoff2D m p.2 * (wave' δ (m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1) * b j) +
          cutoff2DPartial m j p.2 * ((1 / m) * wave δ (m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1))) := by
    ext p
    rw [Matrix.add_apply, jac_testWave hm hδ0 hδ1 a b p.1 p.2, Matrix.of_apply]
  rw [heq]
  have hc1D : Continuous (cutoff1D m) := (contDiff_cutoff1D m).continuous
  have hc1D' : Continuous (cutoff1D' m) := by
    unfold cutoff1D'
    have hch : Continuous hRamp := contDiff_hRamp.continuous
    have hch' : Continuous hRamp' := by unfold hRamp'; exact continuous_const.max (by continuity)
    exact ((continuous_const.mul (hch'.comp (by continuity))).mul (hch.comp (by continuity))).sub
      ((hch.comp (by continuity)).mul (continuous_const.mul (hch'.comp (by continuity))))
  have hc2 : Continuous (fun p : ℝ × (Fin 2 → ℝ) => cutoff2D m p.2) :=
    (hc1D.comp ((continuous_apply 0).comp continuous_snd)).mul
      (hc1D.comp ((continuous_apply 1).comp continuous_snd))
  have hcp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => cutoff2DPartial m j p.2) := by
    by_cases hj : j = 0
    · simp only [cutoff2DPartial, hj, ↓reduceIte]
      exact (hc1D'.comp ((continuous_apply 0).comp continuous_snd)).mul
        (hc1D.comp ((continuous_apply 1).comp continuous_snd))
    · simp only [cutoff2DPartial, hj, ↓reduceIte]
      exact (hc1D.comp ((continuous_apply 0).comp continuous_snd)).mul
        (hc1D'.comp ((continuous_apply 1).comp continuous_snd))
  have harg : Continuous (fun p : ℝ × (Fin 2 → ℝ) => m * (b 0 * p.2 0 + b 1 * p.2 1) + p.1) :=
    (continuous_const.mul
      ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add
       (continuous_const.mul ((continuous_apply 1).comp continuous_snd)))).add continuous_fst
  have hw : Continuous (wave δ) := (contDiff_wave hδ0 hδ1).continuous
  have hw' : Continuous (wave' δ) := continuous_wave' hδ0 hδ1
  exact continuous_const.add (continuous_const.mul
    ((hc2.mul ((hw'.comp harg).mul continuous_const)).add
     (hcp.mul (continuous_const.mul (hw.comp harg)))))

private def testIntegrand (f : Mat2 → ℝ) (A : Mat2) (m δ : ℝ) (a b : Fin 2 → ℝ)
    (θ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  f (A + jac (testWave m δ a b θ) x)

private def phaseAvgIntegrand (f : Mat2 → ℝ) (A : Mat2) (m δ : ℝ) (a b : Fin 2 → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, testIntegrand f A m δ a b θ x

private lemma phase_avg_wave_step_m {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f)
    (A : Mat2) (a b : Fin 2 → ℝ) {M : ℝ}
    (hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℝ} (hm5 : 5 ≤ m) :
    f A ≤ (1 - 4 / m) ^ 2 * (∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b)) +
      M * (1 - (1 - 4 / m) ^ 2) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨I_δ, hI_δ⟩ : ∃ v : ℝ, v = ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) :=
    ⟨_, rfl⟩
  rw [← hI_δ]
  have hper_1d : Periodic (fun θ : ℝ => f (A + wave' δ θ • rankOne a b)) 1 := fun θ => by
    simp only [(periodic_wave' δ) θ]
  have hF_cont : Continuous (uncurry (testIntegrand f A m δ a b)) :=
    hf_cont.comp (continuous_jac_uncurry A hm_pos hδ0 hδ1 a b)
  have hF_bound : ∀ θ x, |testIntegrand f A m δ a b θ x| ≤ M := fun θ x => by
    apply hf_le_M
    intro i j
    simpa [Matrix.add_apply] using jac_testWave_entry_bound hm_pos hδ0 hδ1 a b θ x i j
  have hqc_θ : ∀ θ : ℝ, f A ≤ ∫ x in unitSquare, testIntegrand f A m δ a b θ x := fun θ =>
    hf_qc A (testWave m δ a b θ) (contDiff_testWave m hδ0 hδ1 a b θ)
      (tsupport_testWave_subset hm5 δ a b θ)
  have hK_prod : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Set.pi Set.univ fun _ : Fin 2 => Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hint_prod : Integrable (uncurry (testIntegrand f A m δ a b))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict unitSquare)) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (uncurry (testIntegrand f A m δ a b)) (uIoc (0 : ℝ) 1 ×ˢ unitSquare) volume
    refine (hF_cont.continuousOn.integrableOn_compact hK_prod).mono_set ?_
    exact Set.prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
      (Set.pi_mono fun _ _ => Ioo_subset_Icc_self)
  have houter_int : IntervalIntegrable
      (fun θ => ∫ x in unitSquare, testIntegrand f A m δ a b θ x) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact hint_prod.integral_prod_left
  have hint_le : f A ≤ ∫ x in unitSquare, phaseAvgIntegrand f A m δ a b x := by
    have hc : ∫ _ in (0 : ℝ)..1, f A = f A := by simp
    have h1 : f A ≤ ∫ θ in (0 : ℝ)..1, ∫ x in unitSquare, testIntegrand f A m δ a b θ x := by
      rw [← hc]
      exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const houter_int
        fun θ _ => hqc_θ θ
    rwa [intervalIntegral_integral_swap hint_prod] at h1
  have hinner_sub : innerSq m ⊆ unitSquare := by
    intro x hx i _
    have hxi := hx i trivial
    have h2m_pos : 0 < 2 / m := by positivity
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hinner_meas : MeasurableSet (innerSq m) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hunit_meas : MeasurableSet unitSquare :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hG_int_unit : IntegrableOn (phaseAvgIntegrand f A m δ a b) unitSquare volume := by
    have hG_eq : phaseAvgIntegrand f A m δ a b =
        fun x => ∫ θ in uIoc (0 : ℝ) 1, uncurry (testIntegrand f A m δ a b) (θ, x) := by
      ext x
      simp only [phaseAvgIntegrand, intervalIntegral.integral_of_le zero_le_one,
        uIoc_of_le zero_le_one, uncurry]
    rw [hG_eq]
    exact hint_prod.integral_prod_right
  have hsplit : ∫ x in unitSquare, phaseAvgIntegrand f A m δ a b x =
      (∫ x in innerSq m, phaseAvgIntegrand f A m δ a b x) +
        ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x := by
    rw [← setIntegral_union disjoint_sdiff_right (hunit_meas.diff hinner_meas)
      (hG_int_unit.mono_set hinner_sub) (hG_int_unit.mono_set sdiff_subset)]
    rw [union_sdiff_cancel hinner_sub]
  have hG_on_inner : ∀ x ∈ innerSq m, phaseAvgIntegrand f A m δ a b x = I_δ := by
    intro x hx
    rw [hI_δ]
    unfold phaseAvgIntegrand testIntegrand
    have hcongr : ∀ θ : ℝ,
        f (A + jac (testWave m δ a b θ) x) =
          f (A + wave' δ (m * (b 0 * x 0 + b 1 * x 1) + θ) • rankOne a b) := fun θ => by
      rw [jac_testWave_on_innerSq hm5 hδ0 hδ1 a b θ hx]
    simp_rw [hcongr]
    obtain ⟨c, hc⟩ : ∃ v : ℝ, v = m * (b 0 * x 0 + b 1 * x 1) := ⟨_, rfl⟩
    rw [← hc]
    have hshift : ∫ θ in (0 : ℝ)..1, f (A + wave' δ (c + θ) • rankOne a b) =
        ∫ θ in c + 0..c + 1, f (A + wave' δ θ • rankOne a b) :=
      intervalIntegral.integral_comp_add_left (fun θ => f (A + wave' δ θ • rankOne a b)) c
    rw [hshift, add_zero]
    simpa only [zero_add] using hper_1d.intervalIntegral_add_eq c 0
  have hvol_unit : (volume unitSquare).toReal = 1 := by
    unfold unitSquare
    rw [Real.volume_pi_Ioo_toReal (fun _ => zero_le_one)]
    norm_num
  have h2m_le : 2 / m ≤ 1 - 2 / m := by
    have h4m : 4 / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
    have hsum : 2 / m + 2 / m = 4 / m := by ring
    linarith
  have hvol_inner : (volume (innerSq m)).toReal = (1 - 4 / m) ^ 2 := by
    unfold innerSq
    rw [Real.volume_pi_Ioo_toReal (fun _ => h2m_le)]
    simp only [Fin.prod_univ_two]
    ring
  have hinner_val : ∫ x in innerSq m, phaseAvgIntegrand f A m δ a b x = (1 - 4 / m) ^ 2 * I_δ := by
    rw [setIntegral_congr_fun hinner_meas hG_on_inner, setIntegral_const, smul_eq_mul,
      Measure.real, hvol_inner]
  have hG_bound : ∀ x, |phaseAvgIntegrand f A m δ a b x| ≤ M := by
    intro x
    unfold phaseAvgIntegrand
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
      (f := fun θ => testIntegrand f A m δ a b θ x)
      (fun θ _ => by rw [Real.norm_eq_abs]; exact hF_bound θ x)
    simpa [Real.norm_eq_abs] using h1
  have hvol_unit_fin : volume unitSquare ≠ ⊤ := by
    unfold unitSquare
    rw [Real.volume_pi_Ioo]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hvol_diff : (volume (unitSquare \ innerSq m)).toReal = 1 - (1 - 4 / m) ^ 2 := by
    rw [measure_sdiff hinner_sub hinner_meas.nullMeasurableSet
      (ne_top_of_le_ne_top hvol_unit_fin (measure_mono hinner_sub))]
    rw [ENNReal.toReal_sub_of_le (measure_mono hinner_sub) hvol_unit_fin,
      hvol_unit, hvol_inner]
  have hdiff_le : ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x ≤
      M * (1 - (1 - 4 / m) ^ 2) := by
    have h1 : ∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x ≤
        ‖∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x‖ := Real.le_norm_self _
    have h2 : ‖∫ x in unitSquare \ innerSq m, phaseAvgIntegrand f A m δ a b x‖ ≤
        M * (volume (unitSquare \ innerSq m)).toReal := by
      have hfin : volume (unitSquare \ innerSq m) < ⊤ :=
        lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top hvol_unit_fin (measure_mono sdiff_subset))
      simpa only [Measure.real] using
        norm_setIntegral_le_of_norm_le_const hfin
          (fun x _ => by rw [Real.norm_eq_abs]; exact hG_bound x)
    rw [hvol_diff] at h2
    exact h1.trans h2
  linarith [hint_le, hsplit, hinner_val, hdiff_le]

private lemma phase_avg_wave_le {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f)
    (A : Mat2) (a b : Fin 2 → ℝ) {M : ℝ}
    (hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    f A ≤ ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) := by
  obtain ⟨I_δ, hI_δ⟩ : ∃ v : ℝ, v = ∫ θ in (0 : ℝ)..1, f (A + wave' δ θ • rankOne a b) :=
    ⟨_, rfl⟩
  rw [← hI_δ]
  have h_for_m : ∀ k : ℕ,
      f A ≤ (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2 * I_δ +
        M * (1 - (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) := by
    intro k
    rw [hI_δ]
    exact phase_avg_wave_step_m hf_cont hf_qc A a b hf_le_M hδ0 hδ1
      (by exact_mod_cast Nat.le_add_left 5 k)
  have h4div : Tendsto (fun k : ℕ => 4 / ((k + 5 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => (((k + 5 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 5) |>.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul 4
  have hsq_lim : Tendsto (fun k : ℕ => (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2) atTop
        (𝓝 (((1 : ℝ) - 0) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h4div).pow 2
    simpa only [sub_zero, one_pow] using h1
  have hrhs_lim : Tendsto
      (fun k : ℕ => (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2 * I_δ +
        M * (1 - (1 - 4 / ((k + 5 : ℕ) : ℝ)) ^ 2))
      atTop (𝓝 I_δ) := by
    have : I_δ = 1 * I_δ + M * (1 - 1) := by ring
    nth_rw 2 [this]
    exact (hsq_lim.mul_const I_δ).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsq_lim))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (Eventually.of_forall h_for_m)

/-- **Morrey Quasiconvexity Implies Rank-One Convexity**: every continuous quasiconvex function
`f : ℝ^{2×2} → ℝ` is rank-one convex. -/
public theorem Quasiconvex.rankOneConvex {f : Mat2 → ℝ} (hf_cont : Continuous f) (hf_qc : Quasiconvex f) :
    RankOneConvex f := by
  suffices hmid_mat : ∀ (A : Mat2) (a b : Fin 2 → ℝ),
      f A ≤ (f (A + rankOne a b) + f (A - rankOne a b)) / 2 by
    intro A a b
    refine convexOn_univ_of_midpoint ?_ fun x y => ?_
    · exact hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    · set mid : ℝ := (x + y) / 2
      set hlf : ℝ := (y - x) / 2
      have hmid_pt : A + mid • rankOne a b + rankOne (hlf • a) b = A + y • rankOne a b := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, mid, hlf]
        ring
      have hmid_mn : A + mid • rankOne a b - rankOne (hlf • a) b = A + x • rankOne a b := by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, rankOne, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, mid, hlf]
        ring
      have h := hmid_mat (A + mid • rankOne a b) (hlf • a) b
      rw [hmid_pt, hmid_mn] at h
      linarith
  intro A a b
  let boxPi : Set (Fin 2 → Fin 2 → ℝ) :=
    Set.pi Set.univ fun i => Set.pi Set.univ fun j =>
      Icc (A i j - |a i| * (|b j| + 3)) (A i j + |a i| * (|b j| + 3))
  have hboxPi_compact : IsCompact boxPi :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let boxMat : Set Mat2 := Matrix.of '' boxPi
  have hbox_compact : IsCompact boxMat :=
    hboxPi_compact.image (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i))
  obtain ⟨M₀, hM₀⟩ := hbox_compact.exists_bound_of_continuousOn hf_cont.continuousOn
  set M : ℝ := max M₀ 0
  have hf_le_M : ∀ Y : Mat2, (∀ i j, |Y i j - A i j| ≤ |a i| * (|b j| + 3)) → |f Y| ≤ M := by
    intro Y hY
    have hmem : Y ∈ boxMat := by
      show Y ∈ Matrix.of '' boxPi
      refine ⟨fun i j => Y i j, ?_, ?_⟩
      · intro i _ j _
        have hb := abs_le.mp (hY i j)
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · ext i j; rfl
    have h0 : |f Y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ Y hmem
    exact h0.trans (le_max_left _ _)
  let δseq : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  have hδ_pos : ∀ n, 0 < δseq n := fun n => by dsimp [δseq]; positivity
  have hδ_lt1 : ∀ n, δseq n < 1 := fun n => by
    dsimp [δseq]
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < n + 2)
  have hδ_lim : Tendsto δseq atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2) |>.inv_tendsto_atTop
    simpa [δseq, one_div] using hinv
  let H : ℕ → ℝ → ℝ := fun n θ => f (A + wave' (δseq n) θ • rankOne a b)
  have hH_cont : ∀ n, Continuous (H n) := fun n =>
    hf_cont.comp (continuous_const.add ((continuous_wave' (hδ_pos n) (hδ_lt1 n)).smul continuous_const))
  have hH_bound : ∀ n θ, ‖H n θ‖ ≤ M := fun n θ => by
    rw [Real.norm_eq_abs]
    apply hf_le_M
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, smul_eq_mul,
      add_sub_cancel_left]
    have hw := abs_wave'_le_one (hδ_pos n) (hδ_lt1 n) θ
    rw [abs_mul, abs_mul]
    calc |wave' (δseq n) θ| * (|a i| * |b j|)
        ≤ 1 * (|a i| * |b j|) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = |a i| * |b j| := one_mul _
      _ ≤ |a i| * (|b j| + 3) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hwave'_lim_pos : ∀ θ, 0 < Real.sin (2 * Real.pi * θ) →
      Tendsto (fun n => wave' (δseq n) θ) atTop (𝓝 1) := by
    intro θ hsin
    unfold wave'
    have hnum : Tendsto (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - δseq n) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hδ_lim
      simpa only [sub_zero, one_mul] using h1.mul_const (Real.sin (2 * Real.pi * θ))
    have hden : Tendsto
        (fun n => Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have heq_sin : Real.sqrt (1 - ((1 - 0) * Real.cos (2 * Real.pi * θ)) ^ 2) =
          Real.sin (2 * Real.pi * θ) := by
        have h1 : 1 - ((1 - (0 : ℝ)) * Real.cos (2 * Real.pi * θ)) ^ 2 =
            Real.sin (2 * Real.pi * θ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]
        rw [h1, Real.sqrt_sq hsin.le]
      rw [← heq_sin]
      exact (Real.continuous_sqrt.tendsto _).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const _).pow 2))
    have hlim : Tendsto
        (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ) /
          Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2))
        atTop (𝓝 (Real.sin (2 * Real.pi * θ) / Real.sin (2 * Real.pi * θ))) :=
      hnum.div hden (ne_of_gt hsin)
    rwa [div_self (ne_of_gt hsin)] at hlim
  have hwave'_lim_neg : ∀ θ, Real.sin (2 * Real.pi * θ) < 0 →
      Tendsto (fun n => wave' (δseq n) θ) atTop (𝓝 (-1)) := by
    intro θ hsin
    unfold wave'
    have hnum : Tendsto (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ)) atTop
        (𝓝 (Real.sin (2 * Real.pi * θ))) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - δseq n) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hδ_lim
      simpa only [sub_zero, one_mul] using h1.mul_const (Real.sin (2 * Real.pi * θ))
    have hden : Tendsto
        (fun n => Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2)) atTop
        (𝓝 (-Real.sin (2 * Real.pi * θ))) := by
      have heq_sin : Real.sqrt (1 - ((1 - 0) * Real.cos (2 * Real.pi * θ)) ^ 2) =
          -Real.sin (2 * Real.pi * θ) := by
        have h1 : 1 - ((1 - (0 : ℝ)) * Real.cos (2 * Real.pi * θ)) ^ 2 =
            (-Real.sin (2 * Real.pi * θ)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]
        rw [h1, Real.sqrt_sq (by linarith)]
      rw [← heq_sin]
      exact (Real.continuous_sqrt.tendsto _).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const _).pow 2))
    have hdiv : Real.sin (2 * Real.pi * θ) / (-Real.sin (2 * Real.pi * θ)) = -1 := by
      have hne : Real.sin (2 * Real.pi * θ) ≠ 0 := ne_of_lt hsin
      field_simp
    have hlim : Tendsto
        (fun n => (1 - δseq n) * Real.sin (2 * Real.pi * θ) /
          Real.sqrt (1 - ((1 - δseq n) * Real.cos (2 * Real.pi * θ)) ^ 2))
        atTop (𝓝 (Real.sin (2 * Real.pi * θ) / (-Real.sin (2 * Real.pi * θ)))) :=
      hnum.div hden (ne_of_gt (by linarith))
    rwa [hdiv] at hlim
  have hlim_half1 : Tendsto (fun n => ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), H n θ) atTop
      (𝓝 (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), f (A + rankOne a b))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun n => (hH_cont n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hH_bound n θ
    · exact intervalIntegrable_const
    · have hae : ∀ᵐ θ ∂volume, θ ≠ (1 / 2 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with θ hne hmem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmem
      have hlt : θ < 1 / 2 := lt_of_le_of_ne hmem.2 hne
      have hsin_pos : 0 < Real.sin (2 * Real.pi * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hmem.1])
          (by nlinarith [Real.pi_pos, hlt])
      have hw := hwave'_lim_pos θ hsin_pos
      have heq_add : A + (1 : ℝ) • rankOne a b = A + rankOne a b := by rw [one_smul]
      rw [← heq_add]
      exact (hf_cont.tendsto _).comp
        (tendsto_const_nhds.add (hw.smul_const (rankOne a b)))
  have hlim_half2 : Tendsto (fun n => ∫ θ in (1 / 2 : ℝ)..1, H n θ) atTop
      (𝓝 (∫ _ in (1 / 2 : ℝ)..1, f (A - rankOne a b))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun n => (hH_cont n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hH_bound n θ
    · exact intervalIntegrable_const
    · have hae : ∀ᵐ θ ∂volume, θ ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with θ hne hmem
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hmem
      have hlt : θ < 1 := lt_of_le_of_ne hmem.2 hne
      have hsin_neg : Real.sin (2 * Real.pi * θ) < 0 := by
        have hsub : 2 * Real.pi * θ = (2 * Real.pi * θ - Real.pi) + Real.pi := by ring
        rw [hsub, Real.sin_add_pi]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
          (by nlinarith [Real.pi_pos, hmem.1]) (by nlinarith [Real.pi_pos, hlt]))
      have hw := hwave'_lim_neg θ hsin_neg
      have heq_sub : A + (-1 : ℝ) • rankOne a b = A - rankOne a b := by
        ext i j; simp [sub_eq_add_neg]
      rw [← heq_sub]
      exact (hf_cont.tendsto _).comp
        (tendsto_const_nhds.add (hw.smul_const (rankOne a b)))
  have hsplit_n : ∀ n, ∫ θ in (0 : ℝ)..1, H n θ =
      (∫ θ in (0 : ℝ)..(1 / 2 : ℝ), H n θ) + ∫ θ in (1 / 2 : ℝ)..1, H n θ := fun n =>
    (intervalIntegral.integral_add_adjacent_intervals
      ((hH_cont n).intervalIntegrable 0 (1 / 2))
      ((hH_cont n).intervalIntegrable (1 / 2) 1)).symm
  have hlim_full : Tendsto (fun n => ∫ θ in (0 : ℝ)..1, H n θ) atTop
      (𝓝 ((f (A + rankOne a b) + f (A - rankOne a b)) / 2)) := by
    simp_rw [hsplit_n]
    have hval : (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), f (A + rankOne a b)) +
        (∫ _ in (1 / 2 : ℝ)..1, f (A - rankOne a b)) =
        (f (A + rankOne a b) + f (A - rankOne a b)) / 2 := by
      simp [intervalIntegral.integral_const]
      ring
    rw [← hval]
    exact hlim_half1.add hlim_half2
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_full
    (Eventually.of_forall fun n => phase_avg_wave_le hf_cont hf_qc A a b hf_le_M (hδ_pos n) (hδ_lt1 n))
end QCImpRC

section SchmudgenCertificate
/-! ### 1. Second directional derivative and 7 planar scalar-Jacobian null Lagrangians -/

/-- Traceless diagonal shear coordinate `z_r(X) = X₀₀ - X₁₁`. -/
@[expose] public def shearDiag (X : Mat2) : ℝ := X 0 0 - X 1 1

/-- Traceless off-diagonal shear coordinate `z_i(X) = X₀₁ + X₁₀`. -/
@[expose] public def shearOff (X : Mat2) : ℝ := X 0 1 + X 1 0

/-- Symmetric bilinear polarization of `anisoQuad α`. -/
@[expose] public def anisoQuadBilin (α : ℝ) (X V : Mat2) : ℝ :=
  (1 + α) * divTrace X * divTrace V + (1 - α) * curlSkew X * curlSkew V +
    shearDiag X * shearDiag V + shearOff X * shearOff V

/-- Symmetric bilinear polarization of `det` on `ℝ^{2×2}`:
`det(X + t V) = det X + t detBilin X V + t² det V`. -/
@[expose] public def detBilin (X V : Mat2) : ℝ :=
  X 0 0 * V 1 1 + X 1 1 * V 0 0 - X 0 1 * V 1 0 - X 1 0 * V 0 1

/-- Second directional derivative `(d²/dt²)|_{t=0} anisoDM α γ (X + t V)` of `anisoDM α γ`. -/
@[expose] public def anisoDMHessQuad (α γ : ℝ) (X V : Mat2) : ℝ :=
  anisoQuad α X * anisoQuad α V -
    2 * γ * (anisoQuad α X * V.det + anisoQuad α V * X.det) +
    2 * anisoQuadBilin α X V ^ 2 - 4 * γ * anisoQuadBilin α X V * detBilin X V

/-- Curl-free compatibility condition `∂₂ X_{i, 0} = ∂₁ X_{i, 1}` (`i ∈ {0, 1}`) on a matrix
1-jet `(D₁, D₂) = (∂₁ X, ∂₂ X)` arising from `X = A + ∇φ`. -/
@[expose] public def IsCurlFreeJet (D₁ D₂ : Mat2) : Prop :=
  D₂ 0 0 = D₁ 0 1 ∧ D₂ 1 0 = D₁ 1 1

/-- A pair `(Φ, Ψ)` of polynomial scalar functions on `ℝ^{2×2}` together with their exact
directional derivatives `dΦ, dΨ : Mat2 → Mat2 → ℝ`, forming the 2D scalar Jacobian
`dΦ(X)[D₁] dΨ(X)[D₂] - dΦ(X)[D₂] dΨ(X)[D₁]`. -/
public structure NullJacPair where
  Φ : Mat2 → ℝ
  dΦ : Mat2 → Mat2 → ℝ
  Ψ : Mat2 → ℝ
  dΨ : Mat2 → Mat2 → ℝ

/-- Evaluation of a 2D scalar Jacobian `∂₁(Φ(X)) ∂₂(Ψ(X)) - ∂₂(Φ(X)) ∂₁(Ψ(X))` on `(X, D₁, D₂)`. -/
@[expose] public def evalNullPair (P : NullJacPair) (X D₁ D₂ : Mat2) : ℝ :=
  P.dΦ X D₁ * P.dΨ X D₂ - P.dΦ X D₂ * P.dΨ X D₁

@[expose] public def d_zr_d2 (X V : Mat2) : ℝ :=
  shearDiag V * divTrace X ^ 2 + 2 * shearDiag X * divTrace X * divTrace V
@[expose] public def d_zi_d2 (X V : Mat2) : ℝ :=
  shearOff V * divTrace X ^ 2 + 2 * shearOff X * divTrace X * divTrace V
@[expose] public def d_zr_w2 (X V : Mat2) : ℝ :=
  shearDiag V * curlSkew X ^ 2 + 2 * shearDiag X * curlSkew X * curlSkew V
@[expose] public def d_zi_w2 (X V : Mat2) : ℝ :=
  shearOff V * curlSkew X ^ 2 + 2 * shearOff X * curlSkew X * curlSkew V
@[expose] public def d_zr_z2 (X V : Mat2) : ℝ :=
  (3 * shearDiag X ^ 2 + shearOff X ^ 2) * shearDiag V +
    2 * shearDiag X * shearOff X * shearOff V
@[expose] public def d_zi_z2 (X V : Mat2) : ℝ :=
  2 * shearDiag X * shearOff X * shearDiag V +
    (shearDiag X ^ 2 + 3 * shearOff X ^ 2) * shearOff V
@[expose] public def d_zr_dw (X V : Mat2) : ℝ :=
  shearDiag V * divTrace X * curlSkew X +
    shearDiag X * divTrace V * curlSkew X +
    shearDiag X * divTrace X * curlSkew V
@[expose] public def d_zi_dw (X V : Mat2) : ℝ :=
  shearOff V * divTrace X * curlSkew X +
    shearOff X * divTrace V * curlSkew X +
    shearOff X * divTrace X * curlSkew V
@[expose] public def d_d3 (X V : Mat2) : ℝ :=
  3 * divTrace X ^ 2 * divTrace V
@[expose] public def d_d_w2 (X V : Mat2) : ℝ :=
  divTrace V * curlSkew X ^ 2 + 2 * divTrace X * curlSkew X * curlSkew V
@[expose] public def d_d_z2 (X V : Mat2) : ℝ :=
  divTrace V * (shearDiag X ^ 2 + shearOff X ^ 2) +
    2 * divTrace X * (shearDiag X * shearDiag V + shearOff X * shearOff V)

/-- The 11 explicit polynomial scalar-Jacobian pairs spanning the 7 `SO(2)`-invariant curl-free
null-Lagrangian calibration generators. -/
@[expose] public def anisoNullPair : Fin 11 → NullJacPair
  | ⟨0, _⟩ => ⟨fun X => shearDiag X * divTrace X ^ 2, d_zr_d2, shearOff, fun _ V => shearOff V⟩
  | ⟨1, _⟩ => ⟨fun X => shearOff X * divTrace X ^ 2, d_zi_d2, shearDiag, fun _ V => shearDiag V⟩
  | ⟨2, _⟩ => ⟨fun X => shearDiag X * curlSkew X ^ 2, d_zr_w2, shearOff, fun _ V => shearOff V⟩
  | ⟨3, _⟩ => ⟨fun X => shearOff X * curlSkew X ^ 2, d_zi_w2, shearDiag, fun _ V => shearDiag V⟩
  | ⟨4, _⟩ => ⟨fun X => shearDiag X * (shearDiag X ^ 2 + shearOff X ^ 2), d_zr_z2,
      shearOff, fun _ V => shearOff V⟩
  | ⟨5, _⟩ => ⟨fun X => shearOff X * (shearDiag X ^ 2 + shearOff X ^ 2), d_zi_z2,
      shearDiag, fun _ V => shearDiag V⟩
  | ⟨6, _⟩ => ⟨fun X => shearDiag X * divTrace X * curlSkew X, d_zr_dw,
      shearDiag, fun _ V => shearDiag V⟩
  | ⟨7, _⟩ => ⟨fun X => shearOff X * divTrace X * curlSkew X, d_zi_dw,
      shearOff, fun _ V => shearOff V⟩
  | ⟨8, _⟩ => ⟨fun X => divTrace X ^ 3, d_d3, curlSkew, fun _ V => curlSkew V⟩
  | ⟨9, _⟩ => ⟨fun X => divTrace X * curlSkew X ^ 2, d_d_w2, curlSkew, fun _ V => curlSkew V⟩
  | ⟨10, _⟩ => ⟨fun X => divTrace X * (shearDiag X ^ 2 + shearOff X ^ 2), d_d_z2,
      curlSkew, fun _ V => curlSkew V⟩

/-- The 7 `SO(2)`-invariant curl-free null-Lagrangian generators `D₀, …, D₆`. -/
def nullGen (j : Fin 7) (X D₁ D₂ : Mat2) : ℝ :=
  match j with
  | ⟨0, _⟩ => -evalNullPair (anisoNullPair 0) X D₁ D₂ + evalNullPair (anisoNullPair 1) X D₁ D₂
  | ⟨1, _⟩ => -evalNullPair (anisoNullPair 2) X D₁ D₂ + evalNullPair (anisoNullPair 3) X D₁ D₂
  | ⟨2, _⟩ => -evalNullPair (anisoNullPair 4) X D₁ D₂ + evalNullPair (anisoNullPair 5) X D₁ D₂
  | ⟨3, _⟩ => evalNullPair (anisoNullPair 6) X D₁ D₂ + evalNullPair (anisoNullPair 7) X D₁ D₂
  | ⟨4, _⟩ => -evalNullPair (anisoNullPair 8) X D₁ D₂
  | ⟨5, _⟩ => -evalNullPair (anisoNullPair 9) X D₁ D₂
  | ⟨6, _⟩ => -evalNullPair (anisoNullPair 10) X D₁ D₂

/-- Parameter-monomial basis `agMonVal α γ mi` (`mi < 10`). -/
def agMonVal (α γ : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => γ
  | 2 => γ ^ 2
  | 3 => γ ^ 3
  | 4 => α
  | 5 => α * γ
  | 6 => α * γ ^ 2
  | 7 => α ^ 2
  | 8 => α ^ 2 * γ
  | 9 => α ^ 3
  | _ => 0

/-- Evaluation of a `(mi, coeff)` linear combination against `agMonVal α γ`. -/
def evalAGList (α γ : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (mi, c) :: rest => (c : ℝ) * agMonVal α γ mi + evalAGList α γ rest

/-- Exact rational polynomial multiplier `u_j(α, γ)` (`j ∈ Fin 7`) from `CertData.uHatTerms`. -/
def certMultiplier (α γ : ℝ) (j : Fin 7) : ℝ :=
  evalAGList α γ (getAtPairs uHatTerms j.1) / (sMult : ℝ)

/-- Coefficients `pairCoeff α γ r` (`r ∈ Fin 11`) rewriting `∑_{j=0}^6 u_j D_j` directly as a
11-term linear combination of single 2D scalar Jacobians `evalNullPair (anisoNullPair r)`. -/
def pairCoeff (α γ : ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => -certMultiplier α γ 0
  | ⟨1, _⟩ => certMultiplier α γ 0
  | ⟨2, _⟩ => -certMultiplier α γ 1
  | ⟨3, _⟩ => certMultiplier α γ 1
  | ⟨4, _⟩ => -certMultiplier α γ 2
  | ⟨5, _⟩ => certMultiplier α γ 2
  | ⟨6, _⟩ => certMultiplier α γ 3
  | ⟨7, _⟩ => certMultiplier α γ 3
  | ⟨8, _⟩ => -certMultiplier α γ 4
  | ⟨9, _⟩ => -certMultiplier α γ 5
  | ⟨10, _⟩ => -certMultiplier α γ 6

lemma sum_nullGen_eq_sum_nullPair (α γ : ℝ) (X D₁ D₂ : Mat2) :
    (∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂) =
      ∑ r : Fin 11, pairCoeff α γ r * evalNullPair (anisoNullPair r) X D₁ D₂ := by
  have h7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have h11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [h7, h11]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, not_false_eq_true, or_self]
  dsimp only [nullGen, pairCoeff]
  ring

/-! ### 2. Structural `IntTrie` evaluation bridge -/

private def decodeBits : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * decodeBits bs
  | true :: bs => 1 + 2 * decodeBits bs

private lemma length_miBits4 {mi : Nat} (hmi : mi < 10) :
    (getAtBits miBits4 mi).length = 4 := by
  interval_cases mi <;> rfl

private lemma decodeBits_miBits4 {mi : Nat} (hmi : mi < 10) :
    decodeBits (getAtBits miBits4 mi) = mi := by
  interval_cases mi <;> rfl

private lemma decodeBits_kiBits7 {ki : Nat} (hki : ki < 66) :
    decodeBits (getAtBits kiBits7 ki) = ki := by
  interval_cases ki <;> rfl

private lemma take4_append_of_len4 {xs ys : List Bool} (h : xs.length = 4) :
    (xs ++ ys).take 4 = xs := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

private lemma drop4_append_of_len4 {xs ys : List Bool} (h : xs.length = 4) :
    (xs ++ ys).drop 4 = ys := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp_all

private def evalTrie (val : List Bool → ℝ) (revPath : List Bool) : IntTrie → ℝ
  | .empty => 0
  | .node v l r =>
    (v : ℝ) * val revPath.reverse +
      evalTrie val (false :: revPath) l +
      evalTrie val (true :: revPath) r

private lemma evalTrie_trieSingle (val : List Bool → ℝ) (bs : List Bool) :
    ∀ (revPath : List Bool) (v : Int),
      evalTrie val revPath (trieSingle bs v) = (v : ℝ) * val (revPath.reverse ++ bs) := by
  induction bs with
  | nil =>
    intro revPath v
    simp [trieSingle, evalTrie]
  | cons b rest ih =>
    intro revPath v
    cases b
    · simp only [trieSingle, evalTrie, Int.cast_zero, zero_mul, zero_add, add_zero]
      rw [ih (false :: revPath) v]
      simp [List.reverse_cons]
    · simp only [trieSingle, evalTrie, Int.cast_zero, zero_mul, zero_add]
      rw [ih (true :: revPath) v]
      simp [List.reverse_cons]

private lemma evalTrie_trieMerge (val : List Bool → ℝ) :
    ∀ (t₁ t₂ : IntTrie) (revPath : List Bool),
      evalTrie val revPath (trieMerge t₁ t₂) =
        evalTrie val revPath t₁ + evalTrie val revPath t₂ := by
  intro t₁
  induction t₁ with
  | empty =>
    intro t₂ revPath
    cases t₂ <;> simp [trieMerge, evalTrie]
  | node v1 l1 r1 ihl ihr =>
    intro t₂ revPath
    cases t₂ with
    | empty => simp [trieMerge, evalTrie]
    | node v2 l2 r2 =>
      simp only [trieMerge, evalTrie, Int.cast_add, ihl l2 _, ihr r2 _]
      ring

private lemma evalTrie_mergePairs (val : List Bool → ℝ) :
    ∀ (ts : List IntTrie),
      ((mergePairs ts).map (evalTrie val [])).sum = (ts.map (evalTrie val [])).sum := by
  intro ts
  match ts with
  | [] => simp [mergePairs]
  | [t] => simp [mergePairs]
  | t1 :: t2 :: rest =>
    simp only [mergePairs, List.map_cons, List.sum_cons]
    rw [evalTrie_trieMerge, evalTrie_mergePairs val rest]
    ring

private lemma evalTrie_foldl (val : List Bool → ℝ) :
    ∀ (ts : List IntTrie) (acc : IntTrie),
      evalTrie val [] (ts.foldl trieMerge acc) =
        evalTrie val [] acc + (ts.map (evalTrie val [])).sum := by
  intro ts
  induction ts with
  | nil => intro acc; simp
  | cons t rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalTrie_trieMerge]
    ring

private lemma evalTrie_mergeAll (val : List Bool → ℝ) :
    ∀ (fuel : Nat) (ts : List IntTrie),
      evalTrie val [] (mergeAll fuel ts) = (ts.map (evalTrie val [])).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts
    match ts with
    | [] => simp [mergeAll, evalTrie]
    | [t] => simp [mergeAll]
    | t1 :: t2 :: rest =>
      simp only [mergeAll, List.foldl_cons, List.map_cons, List.sum_cons, evalTrie_foldl,
        evalTrie_trieMerge]
      ring
  | succ fuel ih =>
    intro ts
    match ts with
    | [] => simp [mergeAll, evalTrie]
    | [t] => simp [mergeAll]
    | t1 :: t2 :: rest =>
      change evalTrie val [] (mergeAll fuel (mergePairs (t1 :: t2 :: rest))) = _
      rw [ih, evalTrie_mergePairs]

private lemma evalTrie_eq_zero_of_trieAllZero (val : List Bool → ℝ) :
    ∀ (t : IntTrie) (revPath : List Bool),
      trieAllZero t = true → evalTrie val revPath t = 0 := by
  intro t
  induction t with
  | empty => intro _ _; rfl
  | node v l r ihl ihr =>
    intro revPath h
    unfold trieAllZero at h
    by_cases hv : (v == 0) = true
    · simp only [hv, ↓reduceIte] at h
      have hv0 : v = 0 := beq_iff_eq.mp hv
      by_cases hl : trieAllZero l = true
      · simp only [hl, ↓reduceIte] at h
        simp [evalTrie, hv0, ihl _ hl, ihr _ h]
      · simp only [hl] at h
        contradiction
    · simp only [hv] at h
      contradiction

/-! ### 3. 9-variable curl-free slice monomials and index validity -/

/-- Structural list indexing on `List ℝ` (with `0` default) so `dsimp` reduces lookups without
`DecidableEq` branches. -/
def getAtReal : List ℝ → Nat → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => getAtReal xs n

/-- Spatial curl-free slice monomial basis `jetMonVal` (`ki < 66`). -/
def jetMonVal (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (ki : Nat) : ℝ :=
  getAtReal
    [zr ^ 2 * p3i ^ 2, zr ^ 2 * p1i * p3i, zr ^ 2 * p1i ^ 2,
     zr ^ 2 * m1i * p3i, zr ^ 2 * m1i * p1i, zr ^ 2 * m1i ^ 2,
     zr ^ 2 * p3r ^ 2, zr ^ 2 * p1r * p3r, zr ^ 2 * p1r ^ 2,
     zr ^ 2 * m1r * p3r, zr ^ 2 * m1r * p1r, zr ^ 2 * m1r ^ 2,
     wv * zr * p3r * p3i, wv * zr * p3r * p1i, wv * zr * p3r * m1i,
     wv * zr * p1r * p3i, wv * zr * p1r * p1i, wv * zr * p1r * m1i,
     wv * zr * m1r * p3i, wv * zr * m1r * p1i, wv * zr * m1r * m1i,
     wv ^ 2 * p3i ^ 2, wv ^ 2 * p1i * p3i, wv ^ 2 * p1i ^ 2,
     wv ^ 2 * m1i * p3i, wv ^ 2 * m1i * p1i, wv ^ 2 * m1i ^ 2,
     wv ^ 2 * p3r ^ 2, wv ^ 2 * p1r * p3r, wv ^ 2 * p1r ^ 2,
     wv ^ 2 * m1r * p3r, wv ^ 2 * m1r * p1r, wv ^ 2 * m1r ^ 2,
     dv * zr * p3i ^ 2, dv * zr * p1i * p3i, dv * zr * p1i ^ 2,
     dv * zr * m1i * p3i, dv * zr * m1i * p1i, dv * zr * m1i ^ 2,
     dv * zr * p3r ^ 2, dv * zr * p1r * p3r, dv * zr * p1r ^ 2,
     dv * zr * m1r * p3r, dv * zr * m1r * p1r, dv * zr * m1r ^ 2,
     dv * wv * p3r * p3i, dv * wv * p3r * p1i, dv * wv * p3r * m1i,
     dv * wv * p1r * p3i, dv * wv * p1r * p1i, dv * wv * p1r * m1i,
     dv * wv * m1r * p3i, dv * wv * m1r * p1i, dv * wv * m1r * m1i,
     dv ^ 2 * p3i ^ 2, dv ^ 2 * p1i * p3i, dv ^ 2 * p1i ^ 2,
     dv ^ 2 * m1i * p3i, dv ^ 2 * m1i * p1i, dv ^ 2 * m1i ^ 2,
     dv ^ 2 * p3r ^ 2, dv ^ 2 * p1r * p3r, dv ^ 2 * p1r ^ 2,
     dv ^ 2 * m1r * p3r, dv ^ 2 * m1r * p1r, dv ^ 2 * m1r ^ 2]
    ki

private def evalBitKey (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (bs : List Bool) : ℝ :=
  agMonVal α γ (decodeBits (bs.take 4)) *
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (decodeBits (bs.drop 4))

private lemma evalTrie_trieSingleMK (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {mi ki : Nat} (hmi : mi < 10) (hki : ki < 66) (v : Int) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (trieSingleMK mi ki v) =
      (v : ℝ) * agMonVal α γ mi * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki := by
  unfold trieSingleMK
  rw [evalTrie_trieSingle]
  simp only [List.reverse_nil, List.nil_append, evalBitKey]
  have hlen := length_miBits4 hmi
  rw [take4_append_of_len4 hlen, drop4_append_of_len4 hlen,
    decodeBits_miBits4 hmi, decodeBits_kiBits7 hki, mul_assoc]

/-! ### 4. Symmetric diagonally-dominant PSD soundness (`checkBlockPSD`) -/

private def quadMat (r : Nat) (mRows : List (List Int)) (y : Nat → ℝ) : ℝ :=
  ∑ i ∈ range r, ∑ j ∈ range r, (getAtInt (getAtList mRows i) j : ℝ) * y i * y j

private lemma checkSymmPair_sound (i : Nat) (allMRows : List (List Int)) :
    ∀ (row : List Int) (j : Nat),
      checkSymmPair i j allMRows row = true →
        ∀ k < row.length, getAtInt row k = getAtInt (getAtList allMRows (j + k)) i := by
  intro row
  induction row with
  | nil => intro _ _ k hk; simp at hk
  | cons mij rest ih =>
    intro j h k hk
    unfold checkSymmPair at h
    by_cases heq : (mij == getAtInt (getAtList allMRows j) i) = true
    · simp only [heq, ↓reduceIte] at h
      cases k with
      | zero =>
        simp only [getAtInt, Nat.add_zero]
        exact beq_iff_eq.mp heq
      | succ k' =>
        simp only [List.length_cons] at hk
        have hrec := ih (j + 1) h k' (by omega)
        simpa only [getAtInt, show j + 1 + k' = j + (k' + 1) by omega] using hrec
    · simp only [heq] at h
      contradiction

private lemma checkSymmRows_sound (allMRows : List (List Int)) :
    ∀ (rows : List (List Int)) (i : Nat),
      checkSymmRows i allMRows rows = true →
        ∀ a < rows.length, ∀ b < (getAtList rows a).length,
          getAtInt (getAtList rows a) b = getAtInt (getAtList allMRows b) (i + a) := by
  intro rows
  induction rows with
  | nil => intro _ _ a ha; simp at ha
  | cons mRow rest ih =>
    intro i h a ha b hb
    unfold checkSymmRows at h
    by_cases hp : checkSymmPair i 0 allMRows mRow = true
    · simp only [hp, ↓reduceIte] at h
      cases a with
      | zero =>
        simp only [getAtList, Nat.add_zero] at hb ⊢
        simpa using checkSymmPair_sound i allMRows mRow 0 hp b hb
      | succ a' =>
        simp only [List.length_cons] at ha
        simp only [getAtList] at hb ⊢
        have hrec := ih (i + 1) h a' (by omega) b hb
        simpa only [show i + 1 + a' = i + (a' + 1) by omega] using hrec
    · simp only [hp] at h
      contradiction

private lemma dotList_comm : ∀ (u v : List Int), dotList u v = dotList v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [dotList, mul_comm x y, dotList_comm xs ys]

private lemma dotList_eq_sum :
    ∀ (N : Nat) (u v : List Int), u.length ≤ N →
      (dotList u v : ℝ) = ∑ k ∈ range N, (getAtInt u k : ℝ) * (getAtInt v k : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro u v hu
    cases u with
    | nil => cases v <;> simp [dotList]
    | cons _ _ => simp at hu
  | succ N ih =>
    intro u v hu
    cases u with
    | nil =>
      have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
      cases v <;> simp [dotList, hz]
    | cons x xs =>
      cases v with
      | nil =>
        have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
        simp [dotList, hz]
      | cons y ys =>
        simp only [List.length_cons] at hu
        rw [Finset.sum_range_succ']
        simp only [dotList, getAtInt, Int.cast_add, Int.cast_mul, ih xs ys (by omega)]
        ring

private lemma offDiagAbsSum_eq_sum (scale : Int) (i : Nat) (mRow lRow : List Int) :
    ∀ (mSub : List Int) (lSub : List (List Int)) (cur : Nat),
      mSub.length = lSub.length →
        (offDiagAbsSum scale i cur mRow lRow mSub lSub : ℝ) =
          ∑ t ∈ range mSub.length,
            if i = cur + t then 0
            else |(getAtInt mSub t : ℝ) - (scale : ℝ) * (dotList lRow (getAtList lSub t) : ℝ)| := by
  intro mSub
  induction mSub with
  | nil =>
    intro lSub cur _
    cases lSub <;> simp [offDiagAbsSum]
  | cons mij mRest ih =>
    intro lSub cur hlen
    cases lSub with
    | nil => simp at hlen
    | cons lOther lRest =>
      simp only [List.length_cons] at hlen ⊢
      rw [Finset.sum_range_succ']
      unfold offDiagAbsSum
      have hrec := ih lRest (cur + 1) (by omega)
      have htail : (∑ k ∈ range mRest.length,
          if i = cur + (k + 1) then (0 : ℝ)
          else |(getAtInt (mij :: mRest) (k + 1) : ℝ) -
            (scale : ℝ) * (dotList lRow (getAtList (lOther :: lRest) (k + 1)) : ℝ)|) =
          (offDiagAbsSum scale i (Nat.succ cur) mRow lRow mRest lRest : ℝ) := by
        rw [hrec]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [getAtInt, getAtList, show cur + (k + 1) = cur + 1 + k by omega]
      rw [htail]
      by_cases hic : i = cur
      · simp [hic]
      · have hb : Nat.beq i cur = false := Bool.eq_false_iff.mpr fun h => hic (Nat.beq_eq.mp h)
        have hcast : (Int.ofNat (Int.natAbs (mij - scale * dotList lRow lOther)) : ℝ) =
            |(mij : ℝ) - (scale : ℝ) * (dotList lRow lOther : ℝ)| := by
          have h1 : (Int.ofNat (Int.natAbs (mij - scale * dotList lRow lOther)) : ℝ) =
              (((mij - scale * dotList lRow lOther).natAbs : ℕ) : ℝ) := rfl
          rw [h1, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hic, getAtInt, getAtList,
          Int.cast_add, hcast]
        ring

private lemma checkDiagDomLoop_sound (scale : Int) (allMRows allLRows : List (List Int)) :
    ∀ (mSub lSub : List (List Int)) (i : Nat),
      checkDiagDomLoop scale i allMRows allLRows mSub lSub = true →
        mSub.length = lSub.length ∧
        ∀ t < mSub.length,
          (getAtList mSub t).length = allMRows.length ∧
          (getAtList lSub t).length = allMRows.length ∧
          offDiagAbsSum scale (i + t) 0 (getAtList mSub t) (getAtList lSub t)
              (getAtList mSub t) allLRows ≤
            getAtInt (getAtList mSub t) (i + t) -
              scale * dotList (getAtList lSub t) (getAtList lSub t) := by
  intro mSub
  induction mSub with
  | nil =>
    intro lSub i h
    cases lSub with
    | nil => exact ⟨rfl, fun _ ht => by simp at ht⟩
    | cons _ _ => simp [checkDiagDomLoop] at h
  | cons mRow mRest ih =>
    intro lSub i h
    cases lSub with
    | nil => simp [checkDiagDomLoop] at h
    | cons lRow lRest =>
      unfold checkDiagDomLoop at h
      by_cases hlen_ok : (Nat.beq mRow.length allMRows.length &&
          Nat.beq lRow.length allMRows.length) = true
      · simp only [hlen_ok, ↓reduceIte] at h
        simp only [Bool.and_eq_true, Nat.beq_eq] at hlen_ok
        by_cases hdom : offDiagAbsSum scale i 0 mRow lRow mRow allLRows ≤
            getAtInt mRow i - scale * dotList lRow lRow
        · simp only [hdom, ↓reduceIte] at h
          obtain ⟨hrest_len, hrest⟩ := ih lRest (i + 1) h
          refine ⟨by simp [hrest_len], fun t ht => ?_⟩
          cases t with
          | zero =>
            simpa only [getAtList, Nat.add_zero] using ⟨hlen_ok.1, hlen_ok.2, hdom⟩
          | succ t' =>
            simp only [List.length_cons] at ht
            have hr := hrest t' (by omega)
            simpa only [getAtList, show i + (t' + 1) = i + 1 + t' by omega] using hr
        · simp only [hdom, ↓reduceIte] at h
          contradiction
      · simp only [hlen_ok] at h
        contradiction

private lemma abs_pair_quad_nonneg (e a b : ℝ) :
    0 ≤ |e| * a ^ 2 + |e| * b ^ 2 + 2 * e * a * b := by
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he]
    have : |e| * a ^ 2 + |e| * b ^ 2 + 2 * e * a * b = e * (a + b) ^ 2 := by
      rw [abs_of_nonneg he]; ring
    nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_nonpos he]
    nlinarith [sq_nonneg (a - b)]

private lemma symm_diagDom_quad_nonneg (r : Nat) (E : Nat → Nat → ℝ)
    (hsymm : ∀ i ∈ range r, ∀ j ∈ range r, E i j = E j i)
    (hdom : ∀ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) ≤ E i i)
    (y : Nat → ℝ) :
    0 ≤ ∑ i ∈ range r, ∑ j ∈ range r, E i j * y i * y j := by
  have h2 : 2 * (∑ i ∈ range r, ∑ j ∈ range r, E i j * y i * y j) =
      2 * (∑ i ∈ range r, (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        ∑ i ∈ range r, ∑ j ∈ range r,
          if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j) := by
    have hsplit : ∀ i ∈ range r,
        (∑ j ∈ range r, E i j * y i * y j) =
          E i i * y i ^ 2 + ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
      intro i hi
      have hcongr : (∑ j ∈ range r, E i j * y i * y j) =
          ∑ j ∈ range r, ((if i = j then E i i * y i ^ 2 else 0) +
            (if i = j then 0 else E i j * y i * y j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      rw [hcongr, Finset.sum_add_distrib]
      simp [hi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
    have hterm_rhs :
        (∑ i ∈ range r, ∑ j ∈ range r,
          if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j)) =
        (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) +
        2 * ∑ i ∈ range r, ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
      have hsplit3 : ∀ i ∈ range r,
          (∑ j ∈ range r,
            if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j)) =
          (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2 +
          (∑ j ∈ range r, if i = j then 0 else |E j i| * y j ^ 2) +
          2 * ∑ j ∈ range r, if i = j then 0 else E i j * y i * y j := by
        intro i _
        rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]; ring
      rw [Finset.sum_congr rfl hsplit3, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hswap : (∑ i ∈ range r, ∑ j ∈ range r, if i = j then 0 else |E j i| * y j ^ 2) =
          ∑ j ∈ range r, (∑ i ∈ range r, if j = i then 0 else |E j i|) * y j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      rw [hswap]
    rw [hterm_rhs]
    have hsub : 2 * (∑ i ∈ range r, (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) =
        2 * (∑ i ∈ range r, E i i * y i ^ 2) -
          2 * (∑ i ∈ range r, (∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hnn1 : 0 ≤ ∑ i ∈ range r,
      (E i i - ∑ j ∈ range r, if i = j then 0 else |E i j|) * y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hdom i hi)) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ i ∈ range r, ∑ j ∈ range r,
      if i = j then 0 else (|E i j| * y i ^ 2 + |E j i| * y j ^ 2 + 2 * E i j * y i * y j) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rw [hsymm j hj i hi]
      exact abs_pair_quad_nonneg (E i j) (y i) (y j)
  linarith

private lemma checkBlockPSD_quadMat_nonneg {scale : Int} (hscale : 0 ≤ scale) {blk : BlockCert}
    (hpsd : checkBlockPSD scale blk = true) (y : Nat → ℝ) :
    0 ≤ quadMat blk.rDim blk.mRows y := by
  unfold checkBlockPSD at hpsd
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpsd
  rcases hpsd with ⟨⟨⟨⟨⟨⟨⟨hm_len, hl_len⟩, _⟩, _⟩, _⟩, _⟩, hsymm_b⟩, hdom_b⟩
  obtain ⟨_, hloop⟩ := checkDiagDomLoop_sound scale blk.mRows blk.lRows blk.mRows blk.lRows 0 hdom_b
  let E : Nat → Nat → ℝ := fun i j =>
    (getAtInt (getAtList blk.mRows i) j : ℝ) -
      (scale : ℝ) * (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ)
  have hsymm_M : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim,
      getAtInt (getAtList blk.mRows i) j = getAtInt (getAtList blk.mRows j) i := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have hrow_len : (getAtList blk.mRows i).length = blk.rDim := by
      have h := (hloop i (by omega)).1
      omega
    simpa using checkSymmRows_sound blk.mRows blk.mRows 0 hsymm_b i (by omega) j (by omega)
  have hsymm_E : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim, E i j = E j i := by
    intro i hi j hj
    dsimp [E]
    rw [hsymm_M i hi j hj, dotList_comm]
  have hdom_E : ∀ i ∈ range blk.rDim,
      (∑ j ∈ range blk.rDim, if i = j then 0 else |E i j|) ≤ E i i := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨hm_i_len, _, hdom_i⟩ := hloop i (by omega)
    simp only [Nat.zero_add] at hdom_i
    have hdom_r : (offDiagAbsSum scale i 0 (getAtList blk.mRows i) (getAtList blk.lRows i)
        (getAtList blk.mRows i) blk.lRows : ℝ) ≤ E i i := by
      dsimp [E]
      exact_mod_cast hdom_i
    have hoff_eq := offDiagAbsSum_eq_sum scale i (getAtList blk.mRows i) (getAtList blk.lRows i)
      (getAtList blk.mRows i) blk.lRows 0 (by omega)
    have hr_eq : (getAtList blk.mRows i).length = blk.rDim := by omega
    rw [hr_eq] at hoff_eq
    simp only [Nat.zero_add] at hoff_eq
    rwa [hoff_eq] at hdom_r
  have hE_nn := symm_diagDom_quad_nonneg blk.rDim E hsymm_E hdom_E y
  have hL_nn : 0 ≤ ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
      (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j := by
    have hrewrite : (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
        (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j) =
        ∑ k ∈ range blk.rDim,
          (∑ i ∈ range blk.rDim, (getAtInt (getAtList blk.lRows i) k : ℝ) * y i) ^ 2 := by
      have hdot_ij : ∀ i ∈ range blk.rDim, ∀ j ∈ range blk.rDim,
          (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j =
            ∑ k ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) := by
        intro i hi j _
        rw [Finset.mem_range] at hi
        have hli_len : (getAtList blk.lRows i).length ≤ blk.rDim := by
          have h := (hloop i (by omega)).2.1
          omega
        rw [dotList_eq_sum blk.rDim _ _ hli_len, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
            (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j)
          = ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim, ∑ k ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hdot_ij i hi j hj
        _ = ∑ i ∈ range blk.rDim, ∑ k ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ range blk.rDim, ∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
              ((getAtInt (getAtList blk.lRows i) k : ℝ) * y i) *
                ((getAtInt (getAtList blk.lRows j) k : ℝ) * y j) := Finset.sum_comm
        _ = ∑ k ∈ range blk.rDim,
              (∑ i ∈ range blk.rDim, (getAtInt (getAtList blk.lRows i) k : ℝ) * y i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hrewrite]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdecomp : quadMat blk.rDim blk.mRows y =
      (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim, E i j * y i * y j) +
        (scale : ℝ) * (∑ i ∈ range blk.rDim, ∑ j ∈ range blk.rDim,
          (dotList (getAtList blk.lRows i) (getAtList blk.lRows j) : ℝ) * y i * y j) := by
    unfold quadMat
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [E]; ring
  rw [hdecomp]
  have hsc_r : (0 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  exact add_nonneg hE_nn (mul_nonneg hsc_r hL_nn)

/-! ### 5. Factorization of `blockTrie` and slice nonnegativity at `X₀₁ + X₁₀ = 0` -/

private def getAtGrp : List (List (List Int)) → Nat → List (List Int)
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, Nat.succ n => getAtGrp xs n

private def bEvenVec (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (i : Nat) : ℝ :=
  getAtReal
    [dv * m1r, dv * p1r, dv * p3r, zr * m1r, zr * p1r, zr * p3r, wv * m1i, wv * p1i, wv * p3i]
    i

private def bOddVec (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) (i : Nat) : ℝ :=
  getAtReal
    [dv * m1i, dv * p1i, dv * p3i, zr * m1i, zr * p1i, zr * p3i, wv * m1r, wv * p1r, wv * p3r]
    i


private lemma bEvMon_entry_lt66 {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    getAtNat (getAtNatList bEvMon i1) i2 < 66 := by
  interval_cases i1 <;> interval_cases i2 <;> decide

private lemma bOdMon_entry_lt66 {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    getAtNat (getAtNatList bOdMon i1) i2 < 66 := by
  interval_cases i1 <;> interval_cases i2 <;> decide

private lemma jetMonVal_bEvMon_lt3 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 3) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon_3_6 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 3 ≤ i1) (h1b : i1 < 6) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon_6_9 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 6 ≤ i1) (h1b : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bEvMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bEvenVec]; ring)

private lemma jetMonVal_bEvMon (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bEvMon i1) i2) =
      bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  by_cases h3 : i1 < 3
  · exact jetMonVal_bEvMon_lt3 dv wv zr m1r p1r p3r m1i p1i p3i h3 h2
  · by_cases h6 : i1 < 6
    · exact jetMonVal_bEvMon_3_6 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h6 h2
    · exact jetMonVal_bEvMon_6_9 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h1 h2

private lemma jetMonVal_bOdMon_lt3 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 3) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon_3_6 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 3 ≤ i1) (h1b : i1 < 6) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon_6_9 (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1a : 6 ≤ i1) (h1b : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  interval_cases i1 <;> interval_cases i2 <;>
    (simp only [bOdMon, getAtNatList, getAtNat, jetMonVal, getAtReal, bOddVec]; ring)

private lemma jetMonVal_bOdMon (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {i1 i2 : Nat} (h1 : i1 < 9) (h2 : i2 < 9) :
    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bOdMon i1) i2) =
      bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i1 *
        bOddVec dv wv zr m1r p1r p3r m1i p1i p3i i2 := by
  by_cases h3 : i1 < 3
  · exact jetMonVal_bOdMon_lt3 dv wv zr m1r p1r p3r m1i p1i p3i h3 h2
  · by_cases h6 : i1 < 6
    · exact jetMonVal_bOdMon_3_6 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h6 h2
    · exact jetMonVal_bOdMon_6_9 dv wv zr m1r p1r p3r m1i p1i p3i (by omega) h1 h2

private def checkAllTermIndices : Bool :=
  hessTerms.all (fun (mi, ki, _) => decide (mi < 10) && decide (ki < 66)) &&
  genTerms.all (fun gt => gt.all (fun (ki, _) => decide (ki < 66))) &&
  uHatTerms.all (fun ut => ut.all (fun (mi, _) => decide (mi < 10))) &&
  allBlocks.all (fun blk =>
    blk.agSlotGrid.all (fun row => row.all (fun wl => wl.all (fun (mi, _) => decide (mi < 10)))))

private lemma allTermIndices_ok : checkAllTermIndices = true := by decide

private lemma evalTrie_slotTries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {ki : Nat} (hki : ki < 66) (qVal : Int) (wList : List (Nat × Int))
    (hw : ∀ p ∈ wList, p.1 < 10) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (slotTries ki qVal wList) =
      (qVal : ℝ) * evalAGList α γ wList * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki := by
  unfold slotTries
  rw [evalTrie_mergeAll]
  induction wList with
  | nil => simp [evalAGList]
  | cons p rest ih =>
    rcases p with ⟨mi, w8⟩
    simp only [List.map_cons, List.sum_cons, evalAGList]
    have hmi : mi < 10 := hw (mi, w8) (by simp)
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ hmi hki (w8 * qVal),
      ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma dotList_matVec_eq_sum :
    ∀ (mRows : List (List Int)) (u : List Int) (v : List Int) (r : Nat),
      mRows.length = r →
      (∀ a < r, (getAtList mRows a).length ≤ r) →
      u.length ≤ mRows.length →
      (dotList u (matVec mRows v) : ℝ) =
        ∑ a ∈ range r, ∑ b ∈ range r,
          (getAtInt (getAtList mRows a) b : ℝ) * (getAtInt u a : ℝ) * (getAtInt v b : ℝ) := by
  intro mRows u v r hmr hrow hu
  have h1 : ∀ (rows : List (List Int)) (w : List Int),
      w.length ≤ rows.length →
      (dotList w (matVec rows v) : ℝ) =
        ∑ a ∈ range rows.length, (getAtInt w a : ℝ) * (dotList (getAtList rows a) v : ℝ) := by
    intro rows
    induction rows with
    | nil =>
      intro w hw
      cases w with
      | nil => simp [dotList]
      | cons _ _ => simp at hw
    | cons r0 rRest ih =>
      intro w hw
      cases w with
      | nil =>
        have hz : ∀ k, getAtInt [] k = 0 := fun k => by cases k <;> rfl
        simp [dotList, hz]
      | cons x xs =>
        simp only [List.length_cons] at hw ⊢
        have hstep : (dotList (x :: xs) (matVec (r0 :: rRest) v) : ℝ) =
            (x : ℝ) * (dotList r0 v : ℝ) + (dotList xs (matVec rRest v) : ℝ) := by
          change ((x * dotList r0 v + dotList xs (matVec rRest v) : Int) : ℝ) = _
          push_cast; rfl
        rw [hstep, ih xs (by omega), Finset.sum_range_succ']
        simp only [getAtInt, getAtList]
        ring
  rw [h1 mRows u hu, hmr]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [dotList_eq_sum r (getAtList mRows a) v (hrow a ha), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma evalTrie_cols2Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMonRow : List Nat) (wList : List (Nat × Int)) (vCol1 : List Int)
    (hw : ∀ p ∈ wList, p.1 < 10) :
    ∀ (mvSub : List (List Int)) (i2 : Nat),
      (∀ t < mvSub.length, getAtNat bMonRow (i2 + t) < 66) →
      ((cols2Tries bMonRow wList vCol1 i2 mvSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        evalAGList α γ wList *
          ∑ t ∈ range mvSub.length,
            (dotList vCol1 (getAtList mvSub t) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + t)) := by
  intro mvSub
  induction mvSub with
  | nil => intro _ _; simp [cols2Tries]
  | cons mvCol2 mvRest ih =>
    intro i2 hb
    simp only [cols2Tries, List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    have hrec := ih (i2 + 1) (fun t ht => by
      have h := hb (t + 1) (by simp [List.length_cons]; omega)
      simpa only [show i2 + (t + 1) = i2 + 1 + t by omega] using h)
    have htail : (∑ k ∈ range mvRest.length,
        (dotList vCol1 (getAtList (mvCol2 :: mvRest) (k + 1)) : ℝ) *
          jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + (k + 1)))) =
        ∑ k ∈ range mvRest.length,
          (dotList vCol1 (getAtList mvRest k) : ℝ) *
            jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow (i2 + 1 + k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtList, show i2 + (k + 1) = i2 + 1 + k by omega]
    rw [hrec, htail]
    have hki0 : getAtNat bMonRow i2 < 66 := by
      simpa using hb 0 (by simp)
    by_cases hq : (dotList vCol1 mvCol2 == 0) = true
    · have hq0 : dotList vCol1 mvCol2 = 0 := beq_iff_eq.mp hq
      simp [evalTrie, getAtList, hq0]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, getAtList, Nat.add_zero]
      rw [evalTrie_slotTries _ _ _ _ _ _ _ _ _ _ _ hki0 _ _ hw]
      ring

private lemma getAtList_map_matVec (mRows : List (List Int)) :
    ∀ (grp : List (List Int)) (t : Nat),
      t < grp.length →
      getAtList (grp.map (fun vc => matVec mRows vc)) t = matVec mRows (getAtList grp t) := by
  intro grp
  induction grp with
  | nil => intro t ht; simp at ht
  | cons c rest ih =>
    intro t ht
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [List.length_cons] at ht
      exact ih t' (by omega)

private lemma getAtGrp_map (mRows : List (List Int)) :
    ∀ (grps : List (List (List Int))) (m : Nat),
      m < grps.length →
      getAtGrp (grps.map (fun grp => grp.map (fun vc => matVec mRows vc))) m =
        (getAtGrp grps m).map (fun vc => matVec mRows vc) := by
  intro grps
  induction grps with
  | nil => intro m hm; simp at hm
  | cons g rest ih =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih m' (by omega)

private lemma evalTrie_groups2Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMonRow : List Nat) (wRow : List (List (Nat × Int))) (vCol1 : List Int)
    (hb : ∀ i2 < 9, getAtNat bMonRow i2 < 66)
    (hw_idx : ∀ m2 < wRow.length, ∀ p ∈ getAtPairs wRow m2, p.1 < 10) :
    ∀ (mvSub : List (List (List Int))) (m2 : Nat),
      m2 + mvSub.length ≤ wRow.length →
      (∀ s < mvSub.length, (getAtGrp mvSub s).length = 9) →
      ((groups2Tries bMonRow wRow vCol1 m2 mvSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ s ∈ range mvSub.length,
          evalAGList α γ (getAtPairs wRow (m2 + s)) *
            ∑ i2 ∈ range 9,
              (dotList vCol1 (getAtList (getAtGrp mvSub s) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2) := by
  intro mvSub
  induction mvSub with
  | nil => intro _ _ _; simp [groups2Tries]
  | cons mvGrp2 mvRest ih =>
    intro m2 hmlen h9
    simp only [groups2Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have h9_0 : mvGrp2.length = 9 := h9 0 (by simp)
    have hw0 : ∀ p ∈ getAtPairs wRow m2, p.1 < 10 :=
      hw_idx m2 (by simp [List.length_cons] at hmlen; omega)
    rw [evalTrie_cols2Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw0 mvGrp2 0
      (fun t ht => by rw [h9_0] at ht; simpa using hb t ht)]
    rw [h9_0]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (m2 + 1) (by simp [List.length_cons] at hmlen; omega)
      (fun s hs => h9 (s + 1) (by simp [List.length_cons]; omega))
    rw [hrec]
    have htail : (∑ k ∈ range mvRest.length,
        evalAGList α γ (getAtPairs wRow (m2 + (k + 1))) *
          ∑ i2 ∈ range 9,
            (dotList vCol1 (getAtList (getAtGrp (mvGrp2 :: mvRest) (k + 1)) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2)) =
        ∑ k ∈ range mvRest.length,
          evalAGList α γ (getAtPairs wRow (m2 + 1 + k)) *
            ∑ i2 ∈ range 9,
              (dotList vCol1 (getAtList (getAtGrp mvRest k) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat bMonRow i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtGrp, show m2 + (k + 1) = m2 + 1 + k by omega]
    rw [htail, getAtGrp]
    ring

private lemma evalTrie_cols1Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMon : List (List Nat)) (wRow : List (List (Nat × Int)))
    (mvGroups : List (List (List Int)))
    (hb : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66)
    (hw_len : mvGroups.length ≤ wRow.length)
    (hw_idx : ∀ m2 < wRow.length, ∀ p ∈ getAtPairs wRow m2, p.1 < 10)
    (hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9) :
    ∀ (vSub : List (List Int)) (i1 : Nat),
      i1 + vSub.length ≤ 9 →
      ((cols1Tries bMon wRow mvGroups i1 vSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ t ∈ range vSub.length,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs wRow m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList vSub t) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon (i1 + t)) i2) := by
  intro vSub
  induction vSub with
  | nil => intro _ _; simp [cols1Tries]
  | cons vCol1 vRest ih =>
    intro i1 hi1
    simp only [cols1Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have hi1_lt : i1 < 9 := by simp [List.length_cons] at hi1; omega
    rw [evalTrie_groups2Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hb i1 hi1_lt) hw_idx mvGroups 0
      (by omega) hmv9]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (i1 + 1) (by simp [List.length_cons] at hi1; omega)
    rw [hrec]
    have htail : (∑ k ∈ range vRest.length,
        ∑ m2 ∈ range mvGroups.length,
          evalAGList α γ (getAtPairs wRow m2) *
            ∑ i2 ∈ range 9,
              (dotList (getAtList (vCol1 :: vRest) (k + 1)) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                  (getAtNat (getAtNatList bMon (i1 + (k + 1))) i2)) =
        ∑ k ∈ range vRest.length,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs wRow m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList vRest k) (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon (i1 + 1 + k)) i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtList, show i1 + (k + 1) = i1 + 1 + k by omega]
    rw [htail, getAtList]
    ring

private lemma evalTrie_groups1Tries (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (bMon : List (List Nat)) (agSlotGrid : List (List (List (Nat × Int))))
    (mvGroups : List (List (List Int)))
    (hb : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66)
    (hgrid_row : ∀ m1 < agSlotGrid.length, mvGroups.length ≤ (getAtGrid agSlotGrid m1).length)
    (hgrid_idx : ∀ m1 < agSlotGrid.length, ∀ m2 < (getAtGrid agSlotGrid m1).length,
      ∀ p ∈ getAtPairs (getAtGrid agSlotGrid m1) m2, p.1 < 10)
    (hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9) :
    ∀ (vGrpsSub : List (List (List Int))) (m1 : Nat),
      m1 + vGrpsSub.length ≤ agSlotGrid.length →
      (∀ s < vGrpsSub.length, (getAtGrp vGrpsSub s).length = 9) →
      ((groups1Tries bMon agSlotGrid mvGroups m1 vGrpsSub).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
        ∑ s ∈ range vGrpsSub.length,
          ∑ i1 ∈ range 9,
            ∑ m2 ∈ range mvGroups.length,
              evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + s)) m2) *
                ∑ i2 ∈ range 9,
                  (dotList (getAtList (getAtGrp vGrpsSub s) i1)
                    (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                      (getAtNat (getAtNatList bMon i1) i2) := by
  intro vGrpsSub
  induction vGrpsSub with
  | nil => intro _ _ _; simp [groups1Tries]
  | cons vGrp1 vGrpsRest ih =>
    intro m1 hm1 hv9
    simp only [groups1Tries, List.map_cons, List.sum_cons, List.length_cons, evalTrie_mergeAll]
    rw [Finset.sum_range_succ']
    have hm1_lt : m1 < agSlotGrid.length := by simp [List.length_cons] at hm1; omega
    have hv9_0 : vGrp1.length = 9 := hv9 0 (by simp)
    rw [evalTrie_cols1Tries _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
      (hgrid_row m1 hm1_lt) (hgrid_idx m1 hm1_lt) hmv9 vGrp1 0 (by omega)]
    rw [hv9_0]
    simp only [Nat.zero_add, Nat.add_zero]
    have hrec := ih (m1 + 1) (by simp [List.length_cons] at hm1; omega)
      (fun s hs => hv9 (s + 1) (by simp [List.length_cons]; omega))
    rw [hrec]
    have htail : (∑ k ∈ range vGrpsRest.length,
        ∑ i1 ∈ range 9,
          ∑ m2 ∈ range mvGroups.length,
            evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + (k + 1))) m2) *
              ∑ i2 ∈ range 9,
                (dotList (getAtList (getAtGrp (vGrp1 :: vGrpsRest) (k + 1)) i1)
                  (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                  jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                    (getAtNat (getAtNatList bMon i1) i2)) =
        ∑ k ∈ range vGrpsRest.length,
          ∑ i1 ∈ range 9,
            ∑ m2 ∈ range mvGroups.length,
              evalAGList α γ (getAtPairs (getAtGrid agSlotGrid (m1 + 1 + k)) m2) *
                ∑ i2 ∈ range 9,
                  (dotList (getAtList (getAtGrp vGrpsRest k) i1)
                    (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                    jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                      (getAtNat (getAtNatList bMon i1) i2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [getAtGrp, show m1 + (k + 1) = m1 + 1 + k by omega]
    rw [htail, getAtGrp]
    ring

private lemma list_all_at_grp :
    ∀ (grps : List (List (List Int))) (P : List (List Int) → Bool),
      grps.all P = true → ∀ m < grps.length, P (getAtGrp grps m) = true := by
  intro grps P
  induction grps with
  | nil => intro _ m hm; simp at hm
  | cons g rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma list_all_at_list :
    ∀ (cols : List (List Int)) (P : List Int → Bool),
      cols.all P = true → ∀ i < cols.length, P (getAtList cols i) = true := by
  intro cols P
  induction cols with
  | nil => intro _ i hi; simp at hi
  | cons c rest ih =>
    intro hall i hi
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero => exact hall.1
    | succ i' =>
      simp only [List.length_cons] at hi
      exact ih hall.2 i' (by omega)

private lemma list_all_at_grid :
    ∀ (grid : List (List (List (Nat × Int)))) (P : List (List (Nat × Int)) → Bool),
      grid.all P = true → ∀ m < grid.length, P (getAtGrid grid m) = true := by
  intro grid P
  induction grid with
  | nil => intro _ m hm; simp at hm
  | cons r rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma list_all_at_pairs :
    ∀ (row : List (List (Nat × Int))) (P : List (Nat × Int) → Bool),
      row.all P = true → ∀ m < row.length, P (getAtPairs row m) = true := by
  intro row P
  induction row with
  | nil => intro _ m hm; simp at hm
  | cons wl rest ih =>
    intro hall m hm
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases m with
    | zero => exact hall.1
    | succ m' =>
      simp only [List.length_cons] at hm
      exact ih hall.2 m' (by omega)

private lemma evalTrie_blockTrie_nonneg
    (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    {blk : BlockCert} (hpsd : checkBlockPSD nLcm blk = true)
    (hidx : blk.agSlotGrid.all
      (fun row => row.all (fun wl => wl.all (fun (mi, _) => decide (mi < 10)))) = true)
    {W : ℝ} (hW : 0 ≤ W) (zSlot : Nat → ℝ)
    (hfac : ∀ m1 < blk.nSlots, ∀ m2 < blk.nSlots,
      evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) =
        8 * W * zSlot m1 * zSlot m2) :
    0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blk) := by
  have hpsd_copy := hpsd
  unfold checkBlockPSD at hpsd
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpsd
  rcases hpsd with ⟨⟨⟨⟨⟨⟨⟨hm_len, hl_len⟩, hv_len⟩, hg_len⟩, hg_rows⟩, hv_cols⟩, _⟩, hdom_b⟩
  obtain ⟨_, hloop⟩ := checkDiagDomLoop_sound nLcm blk.mRows blk.lRows blk.mRows blk.lRows 0 hdom_b
  have hm_row_le : ∀ a < blk.rDim, (getAtList blk.mRows a).length ≤ blk.rDim := by
    intro a ha
    have h := (hloop a (by omega)).1
    omega
  let bVec : Nat → ℝ :=
    if blk.isEven then bEvenVec dv wv zr m1r p1r p3r m1i p1i p3i
    else bOddVec dv wv zr m1r p1r p3r m1i p1i p3i
  let bMon := if blk.isEven then bEvMon else bOdMon
  have hb_lt : ∀ i1 < 9, ∀ i2 < 9, getAtNat (getAtNatList bMon i1) i2 < 66 := by
    intro i1 h1 i2 h2
    dsimp [bMon]
    split_ifs
    · exact bEvMon_entry_lt66 h1 h2
    · exact bOdMon_entry_lt66 h1 h2
  have hb_fac : ∀ i1 < 9, ∀ i2 < 9,
      jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i (getAtNat (getAtNatList bMon i1) i2) =
        bVec i1 * bVec i2 := by
    intro i1 h1 i2 h2
    dsimp [bMon, bVec]
    split_ifs
    · exact jetMonVal_bEvMon dv wv zr m1r p1r p3r m1i p1i p3i h1 h2
    · exact jetMonVal_bOdMon dv wv zr m1r p1r p3r m1i p1i p3i h1 h2
  let mvGroups := blk.vGroups.map (fun grp => grp.map (fun vc => matVec blk.mRows vc))
  have hmv_len : mvGroups.length = blk.nSlots := by simp [mvGroups, hv_len]
  have hv_grp9 : ∀ m < blk.nSlots, (getAtGrp blk.vGroups m).length = 9 := by
    intro m hm
    have h1 := list_all_at_grp blk.vGroups _ hv_cols m (by omega)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    exact h1.1
  have hv_col_r : ∀ m < blk.nSlots, ∀ i < 9,
      (getAtList (getAtGrp blk.vGroups m) i).length = blk.rDim := by
    intro m hm i hi
    have h1 := list_all_at_grp blk.vGroups _ hv_cols m (by omega)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    have h2 := list_all_at_list (getAtGrp blk.vGroups m) _ h1.2 i (by rw [h1.1]; exact hi)
    exact Nat.beq_eq.mp h2
  have hmv9 : ∀ m2 < mvGroups.length, (getAtGrp mvGroups m2).length = 9 := by
    intro m2 hm2
    rw [hmv_len] at hm2
    rw [getAtGrp_map blk.mRows blk.vGroups m2 (by omega), List.length_map]
    exact hv_grp9 m2 hm2
  have hgrid_row : ∀ m1 < blk.agSlotGrid.length,
      mvGroups.length ≤ (getAtGrid blk.agSlotGrid m1).length := by
    intro m1 hm1
    have hr := Nat.beq_eq.mp (list_all_at_grid blk.agSlotGrid _ hg_rows m1 hm1)
    omega
  have hgrid_idx : ∀ m1 < blk.agSlotGrid.length, ∀ m2 < (getAtGrid blk.agSlotGrid m1).length,
      ∀ p ∈ getAtPairs (getAtGrid blk.agSlotGrid m1) m2, p.1 < 10 := by
    intro m1 hm1 m2 hm2 p hp
    have hr1 := list_all_at_grid blk.agSlotGrid _ hidx m1 hm1
    have hr2 := list_all_at_pairs (getAtGrid blk.agSlotGrid m1) _ hr1 m2 hm2
    rw [List.all_eq_true] at hr2
    exact of_decide_eq_true (hr2 p hp)
  unfold blockTrie
  rw [evalTrie_mergeAll]
  show (0 : ℝ) ≤ ((groups1Tries bMon blk.agSlotGrid mvGroups 0 blk.vGroups).map
    (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum
  rw [evalTrie_groups1Tries _ _ _ _ _ _ _ _ _ _ _ bMon blk.agSlotGrid mvGroups
    hb_lt hgrid_row hgrid_idx hmv9 blk.vGroups 0 (by omega)
    (fun s hs => hv_grp9 s (by omega))]
  rw [hv_len, hmv_len]
  simp only [Nat.zero_add]
  let y : Nat → ℝ := fun a =>
    ∑ m ∈ range blk.nSlots, ∑ i ∈ range 9,
      zSlot m * bVec i * (getAtInt (getAtList (getAtGrp blk.vGroups m) i) a : ℝ)
  have hquad_eq :
      (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
        evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
          ∑ i2 ∈ range 9,
            (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
              (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                (getAtNat (getAtNatList bMon i1) i2)) =
      8 * W * quadMat blk.rDim blk.mRows y := by
    have hinner : ∀ m1 ∈ range blk.nSlots, ∀ i1 ∈ range 9, ∀ m2 ∈ range blk.nSlots,
        evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
          (∑ i2 ∈ range 9,
            (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
              (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
              jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                (getAtNat (getAtNatList bMon i1) i2)) =
        8 * W * ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
          (getAtInt (getAtList blk.mRows a) b : ℝ) *
            (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
            (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
      intro m1 hm1 i1 hi1 m2 hm2
      rw [Finset.mem_range] at hm1 hi1 hm2
      rw [hfac m1 hm1 m2 hm2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 hi2 => ?_
      rw [Finset.mem_range] at hi2
      rw [hb_fac i1 hi1 i2 hi2]
      have hmv_col : getAtList (getAtGrp mvGroups m2) i2 =
          matVec blk.mRows (getAtList (getAtGrp blk.vGroups m2) i2) := by
        dsimp [mvGroups]
        rw [getAtGrp_map blk.mRows blk.vGroups m2 (by omega)]
        exact getAtList_map_matVec blk.mRows (getAtGrp blk.vGroups m2) i2
          (by rw [hv_grp9 m2 hm2]; exact hi2)
      rw [hmv_col]
      have hu_le : (getAtList (getAtGrp blk.vGroups m1) i1).length ≤ blk.mRows.length := by
        rw [hv_col_r m1 hm1 i1 hi1, hm_len]
      rw [dotList_matVec_eq_sum blk.mRows _ _ blk.rDim hm_len hm_row_le hu_le]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    calc (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
          evalAGList α γ (getAtPairs (getAtGrid blk.agSlotGrid m1) m2) *
            ∑ i2 ∈ range 9,
              (dotList (getAtList (getAtGrp blk.vGroups m1) i1)
                (getAtList (getAtGrp mvGroups m2) i2) : ℝ) *
                jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i
                  (getAtNat (getAtNatList bMon i1) i2))
        = ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
            (8 * W * ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ))) :=
          Finset.sum_congr rfl fun m1 hm1 => Finset.sum_congr rfl fun i1 hi1 =>
            Finset.sum_congr rfl fun m2 hm2 => hinner m1 hm1 i1 hi1 m2 hm2
      _ = 8 * W * ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
            ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ = 8 * W * quadMat blk.rDim blk.mRows y := by
          congr 1
          unfold quadMat
          simp only [y]
          have hrhs : (∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
              (getAtInt (getAtList blk.mRows a) b : ℝ) *
                (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                  zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                (∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ))) =
              ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9, ∑ m2 ∈ range blk.nSlots,
                ∑ i2 ∈ range 9, ∑ a ∈ range blk.rDim, ∑ b ∈ range blk.rDim,
                  (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                    (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)) := by
            trans (∑ a ∈ range blk.rDim, ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                ∑ b ∈ range blk.rDim, ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                    (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
            · refine Finset.sum_congr rfl fun a _ => ?_
              trans (∑ b ∈ range blk.rDim, ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                  ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                    (getAtInt (getAtList blk.mRows a) b : ℝ) *
                      (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                      (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
              · refine Finset.sum_congr rfl fun b _ => ?_
                have hM1 : (getAtInt (getAtList blk.mRows a) b : ℝ) *
                    (∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                      zSlot m1 * bVec i1 *
                        (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) =
                    ∑ m1 ∈ range blk.nSlots, ∑ i1 ∈ range 9,
                      (getAtInt (getAtList blk.mRows a) b : ℝ) *
                        (zSlot m1 * bVec i1 *
                          (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) := by
                  simp only [Finset.mul_sum]
                rw [hM1, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m1 _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i1 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m2 _ => Finset.mul_sum _ _ _
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i1 _ => ?_
              trans (∑ a ∈ range blk.rDim, ∑ m2 ∈ range blk.nSlots, ∑ i2 ∈ range 9,
                  ∑ b ∈ range blk.rDim,
                    (getAtInt (getAtList blk.mRows a) b : ℝ) *
                      (zSlot m1 * bVec i1 * (getAtInt (getAtList (getAtGrp blk.vGroups m1) i1) a : ℝ)) *
                      (zSlot m2 * bVec i2 * (getAtInt (getAtList (getAtGrp blk.vGroups m2) i2) b : ℝ)))
              · refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m2 _ => Finset.sum_comm
          exact hrhs.symm
  rw [hquad_eq]
  have hq_nn := checkBlockPSD_quadMat_nonneg (by decide : (0 : Int) ≤ nLcm) hpsd_copy y
  exact mul_nonneg (by linarith) hq_nn

private def zSlot3 (α γ : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => γ
  | 2 => α
  | _ => 0

private def zSlot1 : Nat → ℝ
  | 0 => 1
  | _ => 0

private lemma all14Blocks_eval_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    0 ≤ ((allBlocks.map blockTrie).map
      (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum := by
  have hpsd_all := all14PSD_ok
  unfold checkAll14PSD allBlocks at hpsd_all
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hpsd_all
  rcases hpsd_all with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩
  have hidx_all := allTermIndices_ok
  unfold checkAllTermIndices at hidx_all
  simp only [Bool.and_eq_true] at hidx_all
  have hidx_blks := hidx_all.2
  unfold allBlocks at hidx_blks
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hidx_blks
  rcases hidx_blks with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13⟩
  have hΔ : 0 ≤ 4 - 4 * α - 2 * α * γ - 3 * γ ^ 2 := by linarith
  have h1mα : 0 ≤ 1 - α := by linarith
  have hb0 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert0) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp0 hi0 zero_le_one (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert0, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb1 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert1) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp1 hi1 zero_le_one (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert1, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb2 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert2) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp2 hi2 hα0 (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert2, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb3 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert3) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp3 hi3 hα0 (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert3, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb4 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert4) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp4 hi4 h1mα (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert4, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb5 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert5) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp5 hi5 h1mα (zSlot3 α γ)
      (fun m1 hm1 m2 hm2 => by
        change m1 < 3 at hm1; change m2 < 3 at hm2
        interval_cases m1 <;> interval_cases m2 <;>
          (dsimp only [blockCert5, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot3];
           push_cast; ring))
  have hb6 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert6) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp6 hi6 hΔ zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert6, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb7 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert7) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp7 hi7 hΔ zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert7, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb8 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert8) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp8 hi8 (mul_nonneg hα0 h1mα) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert8, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb9 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert9) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp9 hi9 (mul_nonneg hα0 h1mα) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert9, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb10 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert10) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp10 hi10 (mul_nonneg hα0 hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert10, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb11 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert11) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp11 hi11 (mul_nonneg hα0 hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert11, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb12 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert12) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp12 hi12 (mul_nonneg h1mα hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert12, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  have hb13 : 0 ≤ evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (blockTrie blockCert13) :=
    evalTrie_blockTrie_nonneg α γ dv wv zr m1r p1r p3r m1i p1i p3i hp13 hi13 (mul_nonneg h1mα hΔ) zSlot1
      (fun m1 hm1 m2 hm2 => by
        obtain rfl : m1 = 0 := by change m1 < 1 at hm1; omega
        obtain rfl : m2 = 0 := by change m2 < 1 at hm2; omega
        dsimp only [blockCert13, getAtGrid, getAtPairs, evalAGList, agMonVal, zSlot1]
        push_cast; ring)
  unfold allBlocks
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

/-! ### 6. Connecting `scaledTermsTrie` and `allGensTries` to `anisoDMHessQuad` and `nullGen` -/

private def evalHessList (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    List (Nat × Nat × Int) → ℝ
  | [] => 0
  | (mi, ki, c) :: rest =>
    (c : ℝ) * agMonVal α γ mi * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki +
      evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i rest

private def evalJetList (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (ki, c) :: rest =>
    (c : ℝ) * jetMonVal dv wv zr m1r p1r p3r m1i p1i p3i ki +
      evalJetList dv wv zr m1r p1r p3r m1i p1i p3i rest

private lemma evalTrie_scaledTermsTrie (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (scale : Int) (terms : List (Nat × Nat × Int))
    (hidx : ∀ t ∈ terms, t.1 < 10 ∧ t.2.1 < 66) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (scaledTermsTrie scale terms) =
      (scale : ℝ) * evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i terms := by
  unfold scaledTermsTrie
  rw [evalTrie_mergeAll]
  induction terms with
  | nil => simp [evalHessList]
  | cons tr rest ih =>
    rcases tr with ⟨mi, ki, c⟩
    have ht := hidx (mi, ki, c) (by simp)
    simp only [List.map_cons, List.sum_cons, evalHessList]
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ ht.1 ht.2 (scale * c),
      ih (fun q hq => hidx q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma evalTrie_genUTrie_row (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (mi : Nat) (hmi : mi < 10) (uVal : Int) (gTerms : List (Nat × Int))
    (hg : ∀ p ∈ gTerms, p.1 < 66) :
    ((gTerms.map (fun (ki, gc) => trieSingleMK mi ki (-(uVal * gc)))).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
      -((uVal : ℝ) * agMonVal α γ mi *
        evalJetList dv wv zr m1r p1r p3r m1i p1i p3i gTerms) := by
  induction gTerms with
  | nil => simp [evalJetList]
  | cons gp gRest ihg =>
    rcases gp with ⟨ki, gc⟩
    have hki : ki < 66 := hg (ki, gc) (by simp)
    simp only [List.map_cons, List.sum_cons, evalJetList]
    rw [evalTrie_trieSingleMK _ _ _ _ _ _ _ _ _ _ _ hmi hki (-(uVal * gc)),
      ihg (fun q hq => hg q (List.mem_cons_of_mem _ hq))]
    push_cast
    ring

private lemma evalTrie_genUTrie (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ)
    (gTerms uTerms : List (Nat × Int))
    (hg : ∀ p ∈ gTerms, p.1 < 66) (hu : ∀ p ∈ uTerms, p.1 < 10) :
    evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [] (genUTrie gTerms uTerms) =
      -(evalAGList α γ uTerms * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i gTerms) := by
  unfold genUTrie
  rw [evalTrie_mergeAll]
  induction uTerms with
  | nil => simp [evalAGList]
  | cons up uRest ihu =>
    rcases up with ⟨mi, uVal⟩
    have hmi : mi < 10 := hu (mi, uVal) (by simp)
    simp only [List.map_cons, List.sum_cons, evalAGList]
    rw [evalTrie_mergeAll,
      evalTrie_genUTrie_row α γ dv wv zr m1r p1r p3r m1i p1i p3i mi hmi uVal gTerms hg,
      ihu (fun q hq => hu q (List.mem_cons_of_mem _ hq))]
    ring

private def sliceMat (dv wv zr : ℝ) : Mat2 :=
  !![(dv + zr) / 2, -wv / 2; wv / 2, (dv - zr) / 2]

private def sliceD1 (m1r p1r p3r m1i p1i p3i : ℝ) : Mat2 :=
  !![(m1r + 2 * p1r + p3r) / 2, (p3i - m1i) / 2;
     (m1i + 2 * p1i + p3i) / 2, (m1r - p3r) / 2]

private def sliceD2 (m1r p1r p3r m1i p1i p3i : ℝ) : Mat2 :=
  !![(p3i - m1i) / 2, (2 * p1r - p3r - m1r) / 2;
     (m1r - p3r) / 2, (2 * p1i - p3i - m1i) / 2]

private def sliceHessSum (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) : ℝ :=
  anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD1 m1r p1r p3r m1i p1i p3i) +
    anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD2 m1r p1r p3r m1i p1i p3i)

private def hessJet (targetMi : Nat) : List (Nat × Int) :=
  (hessTerms.filter (fun t => Nat.beq t.1 targetMi)).map (fun t => (t.2.1, t.2.2))

private lemma evalHessTerms_ag_decomp (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
      evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 0) +
      γ * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 1) +
      α * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 4) +
      (α * γ) * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 5) +
      (α ^ 2) * evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 7) := by
  dsimp only [hessTerms, hessJet, List.filter, List.map, Nat.beq, evalHessList, evalJetList,
    agMonVal]
  push_cast
  ring

private lemma sliceHessSum_ag_decomp (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    sliceHessSum α γ dv wv zr m1r p1r p3r m1i p1i p3i =
      sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i +
      γ * (sliceHessSum 0 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) +
      α * ((sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2) +
      (α * γ) * (((sliceHessSum 1 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 1 dv wv zr m1r p1r p3r m1i p1i p3i) -
        (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
          sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i)) / 2) +
      (α ^ 2) * ((sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i +
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        2 * sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2) := by
  dsimp only [sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin]
  ring

private lemma hessJet0_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 0) =
      sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet1_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 1) =
      sliceHessSum 0 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet4_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 4) =
      (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet5_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 5) =
      ((sliceHessSum 1 1 dv wv zr m1r p1r p3r m1i p1i p3i -
        sliceHessSum (-1) 1 dv wv zr m1r p1r p3r m1i p1i p3i) -
        (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i -
          sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i)) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma hessJet7_eq (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (hessJet 7) =
      (sliceHessSum 1 0 dv wv zr m1r p1r p3r m1i p1i p3i +
        sliceHessSum (-1) 0 dv wv zr m1r p1r p3r m1i p1i p3i -
        2 * sliceHessSum 0 0 dv wv zr m1r p1r p3r m1i p1i p3i) / 2 := by
  dsimp only [hessJet, hessTerms, List.filter, List.map, Nat.beq, evalJetList, jetMonVal,
    getAtReal, sliceHessSum, anisoDMHessQuad, anisoQuad, anisoQuadBilin, detBilin, divTrace,
    curlSkew, shearNormSq, shearDiag, shearOff]
  simp only [Matrix.det_fin_two, sliceMat, sliceD1, sliceD2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma evalHessTerms_eq_slice (α γ dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
      anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD1 m1r p1r p3r m1i p1i p3i) +
        anisoDMHessQuad α γ (sliceMat dv wv zr) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  change evalHessList α γ dv wv zr m1r p1r p3r m1i p1i p3i hessTerms =
    sliceHessSum α γ dv wv zr m1r p1r p3r m1i p1i p3i
  rw [evalHessTerms_ag_decomp, sliceHessSum_ag_decomp,
    hessJet0_eq, hessJet1_eq, hessJet4_eq, hessJet5_eq, hessJet7_eq]

private lemma evalGenTerms_eq_slice_lt4 (j : Fin 7) (hj : j.1 < 4)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  fin_cases j
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_d2, d_zi_d2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_w2, d_zi_w2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_z2, d_zi_z2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_zr_dw, d_zi_dw, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · simp at hj
  · simp at hj
  · simp at hj

private lemma evalGenTerms_eq_slice_ge4 (j : Fin 7) (hj : 4 ≤ j.1)
    (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp at hj
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d3, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d_w2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  · dsimp only [genTerms, getAtPairs, evalJetList, jetMonVal, getAtReal, nullGen, evalNullPair,
      anisoNullPair, d_d_z2, divTrace, curlSkew, shearDiag, shearOff,
      sliceMat, sliceD1, sliceD2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring

private lemma evalGenTerms_eq_slice (j : Fin 7) (dv wv zr m1r p1r p3r m1i p1i p3i : ℝ) :
    evalJetList dv wv zr m1r p1r p3r m1i p1i p3i (getAtPairs genTerms j.1) =
      nullGen j (sliceMat dv wv zr)
        (sliceD1 m1r p1r p3r m1i p1i p3i) (sliceD2 m1r p1r p3r m1i p1i p3i) := by
  by_cases hj : j.1 < 4
  · exact evalGenTerms_eq_slice_lt4 j hj dv wv zr m1r p1r p3r m1i p1i p3i
  · exact evalGenTerms_eq_slice_ge4 j (by omega) dv wv zr m1r p1r p3r m1i p1i p3i

private lemma slice_calibrated_dissipation_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (X D₁ D₂ : Mat2) (hzi : shearOff X = 0) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
      ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
  set dv := divTrace X
  set wv := curlSkew X
  set zr := shearDiag X
  set m1r := ((D₁ 0 0 + D₁ 1 1) + (D₂ 1 0 - D₂ 0 1)) / 2
  set p1r := ((D₁ 0 0 + D₁ 1 1) - (D₂ 1 0 - D₂ 0 1)) / 2
  set m1i := ((D₁ 1 0 - D₁ 0 1) - (D₂ 0 0 + D₂ 1 1)) / 2
  set p1i := ((D₁ 1 0 - D₁ 0 1) + (D₂ 0 0 + D₂ 1 1)) / 2
  set p3r := (D₁ 0 0 - D₁ 1 1) - p1r
  set p3i := (D₁ 0 1 + D₁ 1 0) - p1i
  have hX_eq : X = sliceMat dv wv zr := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceMat, dv, wv, zr, divTrace, curlSkew,
        shearDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one];
       dsimp only [shearOff] at hzi; linarith)
  have hD1_eq : D₁ = sliceD1 m1r p1r p3r m1i p1i p3i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceD1, m1r, p1r, p3r, m1i, p1i, p3i,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       linarith [hcf.1, hcf.2])
  have hD2_eq : D₂ = sliceD2 m1r p1r p3r m1i p1i p3i := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sliceD2, m1r, p1r, p3r, m1i, p1i, p3i,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
       linarith [hcf.1, hcf.2])
  have hid := evalTrie_eq_zero_of_trieAllZero
    (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) _ [] identity660_ok
  rw [evalTrie_trieMerge, evalTrie_trieMerge, evalTrie_mergeAll, evalTrie_mergeAll] at hid
  have hidx_all := allTermIndices_ok
  unfold checkAllTermIndices at hidx_all
  simp only [Bool.and_eq_true] at hidx_all
  rcases hidx_all with ⟨⟨⟨hidx_hess, hidx_gen⟩, hidx_u⟩, _⟩
  have hhess_eval :
      evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) []
        (scaledTermsTrie (-sMult) hessTerms) =
      -(sMult : ℝ) * (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂) := by
    rw [evalTrie_scaledTermsTrie _ _ _ _ _ _ _ _ _ _ _ (-sMult) hessTerms]
    · rw [evalHessTerms_eq_slice, ← hX_eq, ← hD1_eq, ← hD2_eq]
      push_cast; ring
    · intro t ht
      rw [List.all_eq_true] at hidx_hess
      have h := hidx_hess t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
  have hgens_eval :
      ((allGensTries genTerms uHatTerms).map
        (evalTrie (evalBitKey α γ dv wv zr m1r p1r p3r m1i p1i p3i) [])).sum =
      -(sMult : ℝ) * ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
    have hg_len : genTerms.length = 7 := by decide
    have hu_len : uHatTerms.length = 7 := by decide
    have hg_idx : ∀ j : Fin 7, ∀ p ∈ getAtPairs genTerms j.1, p.1 < 66 := by
      intro j p hp
      have h1 := list_all_at_pairs genTerms _ hidx_gen j.1 (by rw [hg_len]; exact j.2)
      rw [List.all_eq_true] at h1
      exact of_decide_eq_true (h1 p hp)
    have hu_idx : ∀ j : Fin 7, ∀ p ∈ getAtPairs uHatTerms j.1, p.1 < 10 := by
      intro j p hp
      have h1 := list_all_at_pairs uHatTerms _ hidx_u j.1 (by rw [hu_len]; exact j.2)
      rw [List.all_eq_true] at h1
      exact of_decide_eq_true (h1 p hp)
    have hall7 : allGensTries genTerms uHatTerms =
        [genUTrie (getAtPairs genTerms (0 : Fin 7).1) (getAtPairs uHatTerms (0 : Fin 7).1),
         genUTrie (getAtPairs genTerms (1 : Fin 7).1) (getAtPairs uHatTerms (1 : Fin 7).1),
         genUTrie (getAtPairs genTerms (2 : Fin 7).1) (getAtPairs uHatTerms (2 : Fin 7).1),
         genUTrie (getAtPairs genTerms (3 : Fin 7).1) (getAtPairs uHatTerms (3 : Fin 7).1),
         genUTrie (getAtPairs genTerms (4 : Fin 7).1) (getAtPairs uHatTerms (4 : Fin 7).1),
         genUTrie (getAtPairs genTerms (5 : Fin 7).1) (getAtPairs uHatTerms (5 : Fin 7).1),
         genUTrie (getAtPairs genTerms (6 : Fin 7).1) (getAtPairs uHatTerms (6 : Fin 7).1)] := rfl
    rw [hall7]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 0) (hu_idx 0),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 1) (hu_idx 1),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 2) (hu_idx 2),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 3) (hu_idx 3),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 4) (hu_idx 4),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 5) (hu_idx 5),
        evalTrie_genUTrie _ _ _ _ _ _ _ _ _ _ _ _ _ (hg_idx 6) (hu_idx 6)]
    rw [evalGenTerms_eq_slice 0, evalGenTerms_eq_slice 1, evalGenTerms_eq_slice 2,
        evalGenTerms_eq_slice 3, evalGenTerms_eq_slice 4, evalGenTerms_eq_slice 5,
        evalGenTerms_eq_slice 6]
    rw [← hX_eq, ← hD1_eq, ← hD2_eq]
    have h7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [h7]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, not_false_eq_true, or_self, certMultiplier]
    have hs_ne : (sMult : ℝ) ≠ 0 := by
      have : (0 : Int) < sMult := by decide
      have hr : (0 : ℝ) < (sMult : ℝ) := by exact_mod_cast this
      exact ne_of_gt hr
    field_simp
    ring
  rw [hhess_eval, hgens_eval] at hid
  have hblks_nn := all14Blocks_eval_nonneg hα0 hα1 hbd dv wv zr m1r p1r p3r m1i p1i p3i
  have hs_pos : (0 : ℝ) < (sMult : ℝ) := by
    have : (0 : Int) < sMult := by decide
    exact_mod_cast this
  have hscaled_nn : 0 ≤ (sMult : ℝ) *
      (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
        ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂) := by
    linarith
  exact nonneg_of_mul_nonneg_right hscaled_nn hs_pos

/-! ### 7. Conformal `SO(2)` half-angle lifting to arbitrary 4D curl-free 1-jets -/

private def confRot (c s : ℝ) : Mat2 := !![c, -s; s, c]

private def conjRot (c s : ℝ) (M : Mat2) : Mat2 :=
  confRot c s * M * (confRot c s).transpose

private def jetRot1 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  c • conjRot c s D₁ - s • conjRot c s D₂

private def jetRot2 (c s : ℝ) (D₁ D₂ : Mat2) : Mat2 :=
  s • conjRot c s D₁ + c • conjRot c s D₂

private lemma isCurlFreeJet_rot (c s : ℝ) {D₁ D₂ : Mat2} (hcf : IsCurlFreeJet D₁ D₂) :
    IsCurlFreeJet (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) := by
  rcases hcf with ⟨h0, h1⟩
  refine ⟨?_, ?_⟩ <;>
    (simp only [jetRot1, jetRot2, conjRot, confRot, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, h0, h1]; ring)

private lemma spin_coords_conjRot (α c s : ℝ) (M : Mat2) :
    divTrace (conjRot c s M) = (c ^ 2 + s ^ 2) * divTrace M ∧
    curlSkew (conjRot c s M) = (c ^ 2 + s ^ 2) * curlSkew M ∧
    shearDiag (conjRot c s M) = (c ^ 2 - s ^ 2) * shearDiag M - 2 * c * s * shearOff M ∧
    shearOff (conjRot c s M) = 2 * c * s * shearDiag M + (c ^ 2 - s ^ 2) * shearOff M ∧
    (conjRot c s M).det = (c ^ 2 + s ^ 2) ^ 2 * M.det ∧
    anisoQuad α (conjRot c s M) = (c ^ 2 + s ^ 2) ^ 2 * anisoQuad α M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [conjRot, confRot, anisoQuad, divTrace, curlSkew, shearNormSq, shearDiag, shearOff,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

private lemma spin_coords_jetRot1 (c s : ℝ) (D₁ D₂ : Mat2) :
    divTrace (jetRot1 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (c * divTrace D₁ - s * divTrace D₂) ∧
    curlSkew (jetRot1 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (c * curlSkew D₁ - s * curlSkew D₂) ∧
    shearDiag (jetRot1 c s D₁ D₂) =
      c * ((c ^ 2 - s ^ 2) * shearDiag D₁ - 2 * c * s * shearOff D₁) -
      s * ((c ^ 2 - s ^ 2) * shearDiag D₂ - 2 * c * s * shearOff D₂) ∧
    shearOff (jetRot1 c s D₁ D₂) =
      c * (2 * c * s * shearDiag D₁ + (c ^ 2 - s ^ 2) * shearOff D₁) -
      s * (2 * c * s * shearDiag D₂ + (c ^ 2 - s ^ 2) * shearOff D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [jetRot1, conjRot, confRot, divTrace, curlSkew, shearDiag, shearOff,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; ring)

private lemma spin_coords_jetRot2 (c s : ℝ) (D₁ D₂ : Mat2) :
    divTrace (jetRot2 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (s * divTrace D₁ + c * divTrace D₂) ∧
    curlSkew (jetRot2 c s D₁ D₂) = (c ^ 2 + s ^ 2) * (s * curlSkew D₁ + c * curlSkew D₂) ∧
    shearDiag (jetRot2 c s D₁ D₂) =
      s * ((c ^ 2 - s ^ 2) * shearDiag D₁ - 2 * c * s * shearOff D₁) +
      c * ((c ^ 2 - s ^ 2) * shearDiag D₂ - 2 * c * s * shearOff D₂) ∧
    shearOff (jetRot2 c s D₁ D₂) =
      s * (2 * c * s * shearDiag D₁ + (c ^ 2 - s ^ 2) * shearOff D₁) +
      c * (2 * c * s * shearDiag D₂ + (c ^ 2 - s ^ 2) * shearOff D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [jetRot2, conjRot, confRot, divTrace, curlSkew, shearDiag, shearOff,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]; ring)

private lemma det_eq_spin (M : Mat2) :
    M.det = (divTrace M ^ 2 + curlSkew M ^ 2 - shearDiag M ^ 2 - shearOff M ^ 2) / 4 := by
  simp only [divTrace, curlSkew, shearDiag, shearOff, Matrix.det_fin_two]; ring

private lemma detBilin_eq_spin (X V : Mat2) :
    detBilin X V =
      (divTrace X * divTrace V + curlSkew X * curlSkew V -
        shearDiag X * shearDiag V - shearOff X * shearOff V) / 2 := by
  simp only [detBilin, divTrace, curlSkew, shearDiag, shearOff]; ring

private lemma anisoQuad_eq_spin (α : ℝ) (M : Mat2) :
    anisoQuad α M =
      (1 + α) * divTrace M ^ 2 + (1 - α) * curlSkew M ^ 2 + shearDiag M ^ 2 + shearOff M ^ 2 := by
  simp only [anisoQuad, shearNormSq, shearDiag, shearOff]; ring

private lemma anisoDMHessQuad_rot_eq (α γ c s : ℝ) (X D₁ D₂ : Mat2) :
    anisoDMHessQuad α γ (conjRot c s X) (jetRot1 c s D₁ D₂) +
      anisoDMHessQuad α γ (conjRot c s X) (jetRot2 c s D₁ D₂) =
      (c ^ 2 + s ^ 2) ^ 5 * (anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂) := by
  have hx := spin_coords_conjRot α c s X
  have h1 := spin_coords_jetRot1 c s D₁ D₂
  have h2 := spin_coords_jetRot2 c s D₁ D₂
  simp only [anisoDMHessQuad, anisoQuadBilin, det_eq_spin, detBilin_eq_spin, anisoQuad_eq_spin,
    hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  ring

private lemma nullGen_rot_eq (j : Fin 7) (c s : ℝ) (X D₁ D₂ : Mat2) :
    nullGen j (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) =
      (c ^ 2 + s ^ 2) ^ 5 * nullGen j X D₁ D₂ := by
  have hx := spin_coords_conjRot 0 c s X
  have h1 := spin_coords_jetRot1 c s D₁ D₂
  have h2 := spin_coords_jetRot2 c s D₁ D₂
  fin_cases j <;>
    (simp only [nullGen, evalNullPair, anisoNullPair, d_zr_d2, d_zi_d2, d_zr_w2, d_zi_w2,
      d_zr_z2, d_zi_z2, d_zr_dw, d_zi_dw, d_d3, d_d_w2, d_d_z2,
      hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]; ring)

private lemma exists_confRot_shearOff_zero (X : Mat2) :
    ∃ c s : ℝ, 0 < c ^ 2 + s ^ 2 ∧ shearOff (conjRot c s X) = 0 := by
  by_cases hzi : shearOff X = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    rw [(spin_coords_conjRot 0 1 0 X).2.2.2.1, hzi]
    ring
  · set zr := shearDiag X
    set zi := shearOff X
    set r := Real.sqrt (zr ^ 2 + zi ^ 2)
    refine ⟨r + zr, -zi, ?_, ?_⟩
    · have hzi_pos : 0 < (-zi) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hzi)
      linarith [sq_nonneg (r + zr)]
    · rw [(spin_coords_conjRot 0 (r + zr) (-zi) X).2.2.2.1]
      have hr2 : r ^ 2 = zr ^ 2 + zi ^ 2 := Real.sq_sqrt (by positivity)
      change 2 * (r + zr) * (-zi) * zr + ((r + zr) ^ 2 - (-zi) ^ 2) * zi = 0
      linear_combination zi * hr2

/-- **Pointwise Full-4D Null-Lagrangian-Calibrated Heat-Dissipation Inequality**:
For all `0 ≤ α ≤ 1` and `γ ∈ ℝ` satisfying `3 γ² + 2 α γ + 4 α - 4 ≤ 0`, every matrix `X ∈ ℝ^{2×2}`
and every curl-free matrix 1-jet `(D₁, D₂)` satisfies
`0 ≤ D²P_{α, γ}(X)[D₁, D₁] + D²P_{α, γ}(X)[D₂, D₂] + ∑_{j=0}^6 u_j(α, γ) D_j(X, D₁, D₂)`. -/
theorem pointwise_calibrated_dissipation_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0)
    (X D₁ D₂ : Mat2) (hcf : IsCurlFreeJet D₁ D₂) :
    0 ≤ anisoDMHessQuad α γ X D₁ + anisoDMHessQuad α γ X D₂ +
      ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
  obtain ⟨c, s, hcs_pos, hzi0⟩ := exists_confRot_shearOff_zero X
  have hslice := slice_calibrated_dissipation_nonneg hα0 hα1 hbd
    (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂) hzi0 (isCurlFreeJet_rot c s hcf)
  rw [anisoDMHessQuad_rot_eq] at hslice
  have hgens : (∑ j : Fin 7, certMultiplier α γ j *
      nullGen j (conjRot c s X) (jetRot1 c s D₁ D₂) (jetRot2 c s D₁ D₂)) =
      (c ^ 2 + s ^ 2) ^ 5 * ∑ j : Fin 7, certMultiplier α γ j * nullGen j X D₁ D₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nullGen_rot_eq]; ring
  rw [hgens, ← mul_add] at hslice
  exact nonneg_of_mul_nonneg_right hslice (pow_pos hcs_pos 5)
end SchmudgenCertificate

section HeatFlow
/-! ### 1. Unit-square iterated integral bridge and 1-periodic derivative vanishing -/

private def closedUnitSquare : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

private lemma isCompact_closedUnitSquare : IsCompact closedUnitSquare :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma unitSquare_subset_closedUnitSquare : unitSquare ⊆ closedUnitSquare := by
  intro x hx i hi
  exact Ioo_subset_Icc_self (hx i hi)

private lemma vec2_mem_closedUnitSquare {x₀ x₁ : ℝ}
    (h0 : x₀ ∈ Set.Icc (0 : ℝ) 1) (h1 : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    ![x₀, x₁] ∈ closedUnitSquare := by
  intro i _
  fin_cases i <;> simpa using ‹_›

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma volume_unitSquare_toReal : (volume unitSquare).toReal = 1 := by
  unfold unitSquare
  rw [Real.volume_pi_Ioo_toReal (fun _ => zero_le_one)]
  norm_num

private lemma volume_unitSquare_ne_top : volume unitSquare ≠ ⊤ := by
  unfold unitSquare
  rw [Real.volume_pi_Ioo]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private instance isFiniteMeasure_restrict_unitSquare :
    IsFiniteMeasure (volume.restrict unitSquare) :=
  ⟨by simpa using volume_unitSquare_ne_top.lt_top⟩

private lemma integral_unitSquare_eq_iterated {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    (∫ x in unitSquare, g x) = ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, g ![x₀, x₁] := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have he_apply : ∀ p : ℝ × ℝ, e p = ![p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have himg : e '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = unitSquare := by
    ext x
    constructor
    · rintro ⟨⟨x₀, x₁⟩, ⟨h0, h1⟩, rfl⟩ i _
      rw [he_apply]
      fin_cases i <;> simpa
    · intro hx
      refine ⟨(x 0, x 1), ⟨hx 0 (mem_univ _), hx 1 (mem_univ _)⟩, ?_⟩
      ext i
      rw [he_apply]
      fin_cases i <;> rfl
  rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding g]
  have hcomp : Continuous (fun p : ℝ × ℝ => g (e p)) := by
    have h1 : (fun p : ℝ × ℝ => g (e p)) = g ∘ fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) := by
      ext p; exact congrArg g (he_apply p)
    rw [h1]
    exact hg.comp continuous_vec2
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => g (e p))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) :=
    (hcomp.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ x in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g (e x) ∂(volume.prod volume)) = _
  rw [MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => g (e p)) hint_prod]
  simp_rw [he_apply]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_swap_01 {h : ℝ → ℝ → ℝ}
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, h x₀ x₁) =
      ∫ x₁ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, h x₀ x₁ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (uncurry h)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (uncurry h) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) volume
    exact (hh.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma integral_partial0_eq_zero (H H' : (Fin 2 → ℝ) → ℝ)
    (hH' : Continuous H')
    (hderiv : ∀ x₀ x₁ : ℝ, HasDerivAt (fun s => H ![s, x₁]) (H' ![x₀, x₁]) x₀)
    (hper : ∀ x₁ : ℝ, H ![1, x₁] = H ![0, x₁]) :
    (∫ x in unitSquare, H' x) = 0 := by
  rw [integral_unitSquare_eq_iterated hH',
    intervalIntegral_swap_01 (hH'.comp continuous_vec2)]
  have hzero : ∀ x₁ : ℝ, (∫ x₀ in (0 : ℝ)..1, H' ![x₀, x₁]) = 0 := by
    intro x₁
    have hcont : Continuous (fun x₀ : ℝ => H' ![x₀, x₁]) :=
      hH'.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x₀ _ => hderiv x₀ x₁) (hcont.intervalIntegrable 0 1), hper x₁, sub_self]
  simp [hzero]

private lemma integral_partial1_eq_zero (H H' : (Fin 2 → ℝ) → ℝ)
    (hH' : Continuous H')
    (hderiv : ∀ x₀ x₁ : ℝ, HasDerivAt (fun s => H ![x₀, s]) (H' ![x₀, x₁]) x₁)
    (hper : ∀ x₀ : ℝ, H ![x₀, 1] = H ![x₀, 0]) :
    (∫ x in unitSquare, H' x) = 0 := by
  rw [integral_unitSquare_eq_iterated hH']
  have hzero : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1, H' ![x₀, x₁]) = 0 := by
    intro x₀
    have hcont : Continuous (fun x₁ : ℝ => H' ![x₀, x₁]) :=
      hH'.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x₁ _ => hderiv x₀ x₁) (hcont.intervalIntegrable 0 1), hper x₀, sub_self]
  simp [hzero]

/-! ### 2. Chain-rule derivatives of `anisoNullPair` and `anisoDM` -/

/-- First directional derivative `(d/dt)|_{t=0} anisoDM α γ (X + t V)`. -/
def anisoDMDeriv (α γ : ℝ) (X V : Mat2) : ℝ :=
  anisoQuadBilin α X V * (anisoQuad α X - 2 * γ * X.det) -
    γ * anisoQuad α X * detBilin X V

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' s₀ : ℝ}
       (hg : HasDerivAt g g' s₀) (hf : ∀ s, f s = g s) (hf' : f' = g') :
       HasDerivAt f f' s₀ := by
  have hfg : f = g := funext hf
  subst hfg hf'
  exact hg

private lemma hasDerivAt_spin_coords {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ ∧
    HasDerivAt (fun s => curlSkew (Y s)) (curlSkew V) s₀ ∧
    HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ ∧
    HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_congr ((hY 0 0).add (hY 1 1)) (fun s => by simp [divTrace]) rfl
  · exact hasDerivAt_congr ((hY 1 0).sub (hY 0 1)) (fun s => by simp [curlSkew]) rfl
  · exact hasDerivAt_congr ((hY 0 0).sub (hY 1 1)) (fun s => by simp [shearDiag]) rfl
  · exact hasDerivAt_congr ((hY 0 1).add (hY 1 0)) (fun s => by simp [shearOff]) rfl

private lemma hasDerivAt_nullPair_Φ (r : Fin 11) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => (anisoNullPair r).Φ (Y s)) ((anisoNullPair r).dΦ (Y s₀) V) s₀ := by
  obtain ⟨hd, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hY
  fin_cases r
  · exact hasDerivAt_congr (hzr.mul (hd.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_d2]; ring)
  · exact hasDerivAt_congr (hzi.mul (hd.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_d2]; ring)
  · exact hasDerivAt_congr (hzr.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_w2]; ring)
  · exact hasDerivAt_congr (hzi.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_w2]; ring)
  · exact hasDerivAt_congr (hzr.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_z2]; ring)
  · exact hasDerivAt_congr (hzi.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_z2]; ring)
  · exact hasDerivAt_congr ((hzr.mul hd).mul hw)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_dw]; ring)
  · exact hasDerivAt_congr ((hzi.mul hd).mul hw)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_dw]; ring)
  · exact hasDerivAt_congr (hd.pow 3)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d3])
  · exact hasDerivAt_congr (hd.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d_w2]; ring)
  · exact hasDerivAt_congr (hd.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d_z2]; ring)

private lemma hasDerivAt_nullPair_dΨ (r : Fin 11) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => (anisoNullPair r).dΨ (Y s) (W s))
      ((anisoNullPair r).dΨ (Y s₀) W') s₀ := by
  obtain ⟨_, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hW
  fin_cases r <;> simpa [anisoNullPair]

private lemma hasDerivAt_anisoQuad (α : ℝ) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => anisoQuad α (Y s)) (2 * anisoQuadBilin α (Y s₀) V) s₀ := by
  obtain ⟨hd, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hY
  exact hasDerivAt_congr
    ((((hd.pow 2).const_mul (1 + α)).add ((hw.pow 2).const_mul (1 - α))).add
      ((hzr.pow 2).add (hzi.pow 2)))
    (fun s => by simp [anisoQuad, shearNormSq, shearDiag, shearOff])
    (by simp [anisoQuadBilin]; ring)

private lemma hasDerivAt_det {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => (Y s).det) (detBilin (Y s₀) V) s₀ := by
  exact hasDerivAt_congr (((hY 0 0).mul (hY 1 1)).sub ((hY 0 1).mul (hY 1 0)))
    (fun s => by simp [Matrix.det_fin_two])
    (by simp [detBilin]; ring)

private lemma hasDerivAt_anisoDM (α γ : ℝ) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => anisoDM α γ (Y s)) (anisoDMDeriv α γ (Y s₀) V) s₀ := by
  have hQ := hasDerivAt_anisoQuad α hY
  have hD := hasDerivAt_det hY
  exact hasDerivAt_congr
    ((hQ.const_mul (1 / 4 : ℝ)).mul (hQ.sub (hD.const_mul (4 * γ))))
    (fun s => by simp [anisoDM])
    (by simp [anisoDMDeriv]; ring)

private lemma hasDerivAt_anisoDMDeriv_self (α γ : ℝ) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀)
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => anisoDMDeriv α γ (Y s) (W s))
      (anisoDMHessQuad α γ (Y s₀) (W s₀) + anisoDMDeriv α γ (Y s₀) W') s₀ := by
  obtain ⟨hdY, hwY, hzrY, hziY⟩ := hasDerivAt_spin_coords hY
  obtain ⟨hdW, hwW, hzrW, hziW⟩ := hasDerivAt_spin_coords hW
  have hQ := hasDerivAt_anisoQuad α hY
  have hD := hasDerivAt_det hY
  have hBQ : HasDerivAt (fun s => anisoQuadBilin α (Y s) (W s))
      (anisoQuad α (W s₀) + anisoQuadBilin α (Y s₀) W') s₀ :=
    hasDerivAt_congr
      (((((hdY.const_mul (1 + α)).mul hdW).add
          ((hwY.const_mul (1 - α)).mul hwW)).add
          (hzrY.mul hzrW)).add (hziY.mul hziW))
      (fun s => by simp [anisoQuadBilin])
      (by simp [anisoQuad, shearNormSq, shearDiag, shearOff, anisoQuadBilin]; ring)
  have hBD : HasDerivAt (fun s => detBilin (Y s) (W s))
      (2 * (W s₀).det + detBilin (Y s₀) W') s₀ :=
    hasDerivAt_congr
      (((((hY 0 0).mul (hW 1 1)).add ((hY 1 1).mul (hW 0 0))).sub
          ((hY 0 1).mul (hW 1 0))).sub ((hY 1 0).mul (hW 0 1)))
      (fun s => by simp [detBilin])
      (by simp [Matrix.det_fin_two, detBilin]; ring)
  exact hasDerivAt_congr
    ((hBQ.mul (hQ.sub (hD.const_mul (2 * γ)))).sub ((hQ.const_mul γ).mul hBD))
    (fun s => by simp [anisoDMDeriv])
    (by simp [anisoDMHessQuad, anisoDMDeriv]; ring)

/-! ### 3. Finite 2D trigonometric-heat Jacobian semigroup and energy monotonicity -/

/-- A single 2D vector Fourier mode `(m₀, m₁) ∈ ℤ²` with vector amplitudes `a, b : Fin 2 → ℝ`. -/
structure TrigMode2D where
  m0 : ℤ
  m1 : ℤ
  a : Fin 2 → ℝ
  b : Fin 2 → ℝ

private def modeFreq0 (M : TrigMode2D) : ℝ := 2 * Real.pi * (M.m0 : ℝ)
private def modeFreq1 (M : TrigMode2D) : ℝ := 2 * Real.pi * (M.m1 : ℝ)
private def modeRate (M : TrigMode2D) : ℝ := modeFreq0 M ^ 2 + modeFreq1 M ^ 2
private def modePhase (M : TrigMode2D) (x : Fin 2 → ℝ) : ℝ :=
  modeFreq0 M * x 0 + modeFreq1 M * x 1

private def modeFreq (M : TrigMode2D) (j : Fin 2) : ℝ :=
  if j = 0 then modeFreq0 M else modeFreq1 M

private def jacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j *
      (M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x))

private def d0JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M *
      (-M.b i * Real.sin (modePhase M x) - M.a i * Real.cos (modePhase M x))

private def d1JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M *
      (-M.b i * Real.sin (modePhase M x) - M.a i * Real.cos (modePhase M x))

private def d00JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M ^ 2 *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def d11JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M ^ 2 *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def d01JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M * modeFreq1 M *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def sumMatModes (f : TrigMode2D → Mat2) : List TrigMode2D → Mat2
  | [] => 0
  | M :: rest => f M + sumMatModes f rest

private lemma sumMatModes_apply (f : TrigMode2D → Mat2) (L : List TrigMode2D) (i j : Fin 2) :
    sumMatModes f L i j = (L.map (fun M => f M i j)).sum := by
  induction L with
  | nil => simp [sumMatModes]
  | cons M rest ih => simp [sumMatModes, ih]

private def jacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => jacTrigMode t M x) L

private def d0JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d0JacTrigMode t M x) L

private def d1JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d1JacTrigMode t M x) L

private def d00JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d00JacTrigMode t M x) L

private def d11JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d11JacTrigMode t M x) L

private def d01JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d01JacTrigMode t M x) L

private lemma modePhase_per0 (M : TrigMode2D) (x₁ : ℝ) :
    Real.cos (modePhase M ![1, x₁]) = Real.cos (modePhase M ![0, x₁]) ∧
    Real.sin (modePhase M ![1, x₁]) = Real.sin (modePhase M ![0, x₁]) := by
  have hph : modePhase M ![1, x₁] = modePhase M ![0, x₁] + (M.m0 : ℝ) * (2 * Real.pi) := by
    simp [modePhase, modeFreq0, modeFreq1]; ring
  rw [hph]
  exact ⟨Real.cos_add_int_mul_two_pi _ M.m0, Real.sin_add_int_mul_two_pi _ M.m0⟩

private lemma modePhase_per1 (M : TrigMode2D) (x₀ : ℝ) :
    Real.cos (modePhase M ![x₀, 1]) = Real.cos (modePhase M ![x₀, 0]) ∧
    Real.sin (modePhase M ![x₀, 1]) = Real.sin (modePhase M ![x₀, 0]) := by
  have hph : modePhase M ![x₀, 1] = modePhase M ![x₀, 0] + (M.m1 : ℝ) * (2 * Real.pi) := by
    simp [modePhase, modeFreq0, modeFreq1]; ring
  rw [hph]
  exact ⟨Real.cos_add_int_mul_two_pi _ M.m1, Real.sin_add_int_mul_two_pi _ M.m1⟩

private lemma trigPoly_per0 (t : ℝ) (L : List TrigMode2D) (x₁ : ℝ) :
    jacTrigPoly t L ![1, x₁] = jacTrigPoly t L ![0, x₁] ∧
    d0JacTrigPoly t L ![1, x₁] = d0JacTrigPoly t L ![0, x₁] ∧
    d1JacTrigPoly t L ![1, x₁] = d1JacTrigPoly t L ![0, x₁] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    obtain ⟨hc, hs⟩ := modePhase_per0 M x₁
    simp [jacTrigMode, d0JacTrigMode, d1JacTrigMode, hc, hs]

private lemma trigPoly_per1 (t : ℝ) (L : List TrigMode2D) (x₀ : ℝ) :
    jacTrigPoly t L ![x₀, 1] = jacTrigPoly t L ![x₀, 0] ∧
    d0JacTrigPoly t L ![x₀, 1] = d0JacTrigPoly t L ![x₀, 0] ∧
    d1JacTrigPoly t L ![x₀, 1] = d1JacTrigPoly t L ![x₀, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    obtain ⟨hc, hs⟩ := modePhase_per1 M x₀
    simp [jacTrigMode, d0JacTrigMode, d1JacTrigMode, hc, hs]

private lemma isCurlFreeJet_trigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) :
    IsCurlFreeJet (d0JacTrigPoly t L x) (d1JacTrigPoly t L x) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩ <;>
  · simp only [d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    simp only [d0JacTrigMode, d1JacTrigMode, modeFreq, Matrix.of_apply, h10, ↓reduceIte]
    ring

private lemma hasDerivAt_list_sum {α' : Type*} (L : List α') (f : α' → ℝ → ℝ) (f' : α' → ℝ)
    {s₀ : ℝ} (hf : ∀ a ∈ L, HasDerivAt (f a) (f' a) s₀) :
    HasDerivAt (fun s => (L.map (fun a => f a s)).sum) ((L.map f').sum) s₀ := by
  induction L with
  | nil => simpa using hasDerivAt_const s₀ (0 : ℝ)
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hasDerivAt_congr
      ((hf a (by simp)).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))
      (fun s => by simp) rfl

private lemma hasDerivAt_modePhase0 (M : TrigMode2D) (x₀ x₁ : ℝ) :
    HasDerivAt (fun s => modePhase M ![s, x₁]) (modeFreq0 M) x₀ :=
  hasDerivAt_congr
    (((hasDerivAt_id' x₀).const_mul (modeFreq0 M)).add
      (hasDerivAt_const x₀ (modeFreq1 M * x₁)))
    (fun s => by simp [modePhase])
    (by ring)

private lemma hasDerivAt_modePhase1 (M : TrigMode2D) (x₀ x₁ : ℝ) :
    HasDerivAt (fun s => modePhase M ![x₀, s]) (modeFreq1 M) x₁ :=
  hasDerivAt_congr
    ((hasDerivAt_const x₁ (modeFreq0 M * x₀)).add
      ((hasDerivAt_id' x₁).const_mul (modeFreq1 M)))
    (fun s => by simp [modePhase])
    (by ring)

private lemma hasDerivAt_trigPoly_x0 (t : ℝ) (L : List TrigMode2D) (x₀ x₁ : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly t L ![s, x₁] i j)
      (d0JacTrigPoly t L ![x₀, x₁] i j) x₀ ∧
    HasDerivAt (fun s => d0JacTrigPoly t L ![s, x₁] i j)
      (d00JacTrigPoly t L ![x₀, x₁] i j) x₀ ∧
    HasDerivAt (fun s => d1JacTrigPoly t L ![s, x₁] i j)
      (d01JacTrigPoly t L ![x₀, x₁] i j) x₀ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [jacTrigPoly, d0JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => jacTrigMode t M ![s, x₁] i j)
      (fun M => d0JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.cos.const_mul (M.b i)).sub (hp.sin.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j))
      (fun s => by simp [jacTrigMode])
      (by simp [d0JacTrigMode]; ring)
  · simp only [d0JacTrigPoly, d00JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d0JacTrigMode t M ![s, x₁] i j)
      (fun M => d00JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M))
      (fun s => by simp [d0JacTrigMode])
      (by simp [d00JacTrigMode]; ring)
  · simp only [d1JacTrigPoly, d01JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d1JacTrigMode t M ![s, x₁] i j)
      (fun M => d01JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M))
      (fun s => by simp [d1JacTrigMode])
      (by simp [d01JacTrigMode]; ring)

private lemma hasDerivAt_trigPoly_x1 (t : ℝ) (L : List TrigMode2D) (x₀ x₁ : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly t L ![x₀, s] i j)
      (d1JacTrigPoly t L ![x₀, x₁] i j) x₁ ∧
    HasDerivAt (fun s => d1JacTrigPoly t L ![x₀, s] i j)
      (d11JacTrigPoly t L ![x₀, x₁] i j) x₁ ∧
    HasDerivAt (fun s => d0JacTrigPoly t L ![x₀, s] i j)
      (d01JacTrigPoly t L ![x₀, x₁] i j) x₁ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [jacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => jacTrigMode t M ![x₀, s] i j)
      (fun M => d1JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.cos.const_mul (M.b i)).sub (hp.sin.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j))
      (fun s => by simp [jacTrigMode])
      (by simp [d1JacTrigMode]; ring)
  · simp only [d1JacTrigPoly, d11JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d1JacTrigMode t M ![x₀, s] i j)
      (fun M => d11JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M))
      (fun s => by simp [d1JacTrigMode])
      (by simp [d11JacTrigMode]; ring)
  · simp only [d0JacTrigPoly, d01JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d0JacTrigMode t M ![x₀, s] i j)
      (fun M => d01JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M))
      (fun s => by simp [d0JacTrigMode])
      (by simp [d01JacTrigMode]; ring)

private lemma hasDerivAt_jacTrigPoly_t (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly s L x i j)
      ((d00JacTrigPoly t L x + d11JacTrigPoly t L x) i j) t := by
  simp only [jacTrigPoly, Matrix.add_apply, d00JacTrigPoly, d11JacTrigPoly, sumMatModes_apply,
    ← List.sum_map_add]
  refine hasDerivAt_list_sum L (fun M s => jacTrigMode s M x i j)
    (fun M => d00JacTrigMode t M x i j + d11JacTrigMode t M x i j) fun M _ => ?_
  have hexp : HasDerivAt (fun s => Real.exp (-modeRate M * s))
      (Real.exp (-modeRate M * t) * (-modeRate M)) t :=
    hasDerivAt_congr (((hasDerivAt_id' t).const_mul (-modeRate M)).exp)
      (fun _ => rfl) (by ring)
  exact hasDerivAt_congr
    (hexp.mul_const
      (modeFreq M j * (M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x))))
    (fun s => by simp [jacTrigMode]; ring)
    (by simp [d00JacTrigMode, d11JacTrigMode, modeRate]; ring)

private lemma continuous_list_sum {X : Type*} [TopologicalSpace X] (L : List TrigMode2D)
    {f : TrigMode2D → X → ℝ} (hf : ∀ M ∈ L, Continuous (f M)) :
    Continuous (fun x => (L.map (fun M => f M x)).sum) := by
  induction L with
  | nil => simpa using continuous_const
  | cons M rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf M (by simp)).add (ih fun M' hM' => hf M' (List.mem_cons_of_mem _ hM'))

private lemma continuous_modePhase (M : TrigMode2D) : Continuous (modePhase M) :=
  (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))

private lemma continuous_trigPoly_entries (t : ℝ) (L : List TrigMode2D) (i j : Fin 2) :
    Continuous (fun x => jacTrigPoly t L x i j) ∧
    Continuous (fun x => d0JacTrigPoly t L x i j) ∧
    Continuous (fun x => d1JacTrigPoly t L x i j) ∧
    Continuous (fun x => d00JacTrigPoly t L x i j) ∧
    Continuous (fun x => d11JacTrigPoly t L x i j) ∧
    Continuous (fun x => d01JacTrigPoly t L x i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, d00JacTrigPoly, d11JacTrigPoly,
      d01JacTrigPoly, sumMatModes_apply]
    refine continuous_list_sum L fun M _ => ?_
    have hp := continuous_modePhase M
    simp only [jacTrigMode, d0JacTrigMode, d1JacTrigMode, d00JacTrigMode, d11JacTrigMode,
      d01JacTrigMode, Matrix.of_apply]
    continuity

private lemma continuous_mat_entry (i j : Fin 2) : Continuous (fun X : Mat2 => X i j) := by
  have h1 : Continuous (fun X : Fin 2 → Fin 2 → ℝ => X i) := continuous_apply i
  have h2 : Continuous (fun r : Fin 2 → ℝ => r j) := continuous_apply j
  exact h2.comp h1

private lemma continuous_comp2 {W α' β' γ' : Type*}
    [TopologicalSpace W] [TopologicalSpace α'] [TopologicalSpace β'] [TopologicalSpace γ']
    {F : α' → β' → γ'} (hF : Continuous (fun p : α' × β' => F p.1 p.2))
    {f : W → α'} {g : W → β'} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun w => F (f w) (g w)) :=
  hF.comp (hf.prodMk hg)

/-- Continuity of the two-parameter quartic polynomial `anisoDM α γ` on `ℝ^{2×2}`. -/
lemma continuous_anisoDM (α γ : ℝ) : Continuous (anisoDM α γ) := by
  have c00 := continuous_mat_entry 0 0
  have c01 := continuous_mat_entry 0 1
  have c10 := continuous_mat_entry 1 0
  have c11 := continuous_mat_entry 1 1
  have hd : Continuous divTrace := c00.add c11
  have hw : Continuous curlSkew := c10.sub c01
  have hzr : Continuous shearDiag := c00.sub c11
  have hzi : Continuous shearOff := c01.add c10
  have hdet : Continuous (fun X : Mat2 => X.det) := by
    have h1 : (fun X : Mat2 => X.det) = fun X => X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
      ext X; exact Matrix.det_fin_two X
    rw [h1]
    exact (c00.mul c11).sub (c01.mul c10)
  have hQ : Continuous (anisoQuad α) := by
    have h1 : anisoQuad α = fun X =>
        (1 + α) * divTrace X ^ 2 + (1 - α) * curlSkew X ^ 2 +
          (shearDiag X ^ 2 + shearOff X ^ 2) := by
      ext X; simp [anisoQuad, shearNormSq, shearDiag, shearOff]
    rw [h1]
    exact ((continuous_const.mul (hd.pow 2)).add (continuous_const.mul (hw.pow 2))).add
      ((hzr.pow 2).add (hzi.pow 2))
  unfold anisoDM
  exact (continuous_const.mul hQ).mul (hQ.sub (continuous_const.mul hdet))

private lemma continuous_mat_of_entries {X : Type*} [TopologicalSpace X] {F : X → Mat2}
    (hF : ∀ i j : Fin 2, Continuous (fun x => F x i j)) : Continuous F :=
  continuous_pi fun i => continuous_pi fun j => hF i j

private lemma continuous_nullPair_Φ (r : Fin 11) : Continuous (anisoNullPair r).Φ := by
  have c00 := continuous_mat_entry 0 0
  have c01 := continuous_mat_entry 0 1
  have c10 := continuous_mat_entry 1 0
  have c11 := continuous_mat_entry 1 1
  have hd : Continuous divTrace := c00.add c11
  have hw : Continuous curlSkew := c10.sub c01
  have hzr : Continuous shearDiag := c00.sub c11
  have hzi : Continuous shearOff := c01.add c10
  fin_cases r <;> dsimp only [anisoNullPair]
  · exact hzr.mul (hd.pow 2)
  · exact hzi.mul (hd.pow 2)
  · exact hzr.mul (hw.pow 2)
  · exact hzi.mul (hw.pow 2)
  · exact hzr.mul ((hzr.pow 2).add (hzi.pow 2))
  · exact hzi.mul ((hzr.pow 2).add (hzi.pow 2))
  · exact (hzr.mul hd).mul hw
  · exact (hzi.mul hd).mul hw
  · exact hd.pow 3
  · exact hd.mul (hw.pow 2)
  · exact hd.mul ((hzr.pow 2).add (hzi.pow 2))

private lemma continuous_nullPair_dΦ (r : Fin 11) :
    Continuous (fun p : Mat2 × Mat2 => (anisoNullPair r).dΦ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have dx : Continuous (fun p : Mat2 × Mat2 => divTrace p.1) := x00.add x11
  have wx : Continuous (fun p : Mat2 × Mat2 => curlSkew p.1) := x10.sub x01
  have zrx : Continuous (fun p : Mat2 × Mat2 => shearDiag p.1) := x00.sub x11
  have zix : Continuous (fun p : Mat2 × Mat2 => shearOff p.1) := x01.add x10
  have dv : Continuous (fun p : Mat2 × Mat2 => divTrace p.2) := v00.add v11
  have wv : Continuous (fun p : Mat2 × Mat2 => curlSkew p.2) := v10.sub v01
  have zrv : Continuous (fun p : Mat2 × Mat2 => shearDiag p.2) := v00.sub v11
  have ziv : Continuous (fun p : Mat2 × Mat2 => shearOff p.2) := v01.add v10
  fin_cases r <;>
    dsimp only [anisoNullPair, d_zr_d2, d_zi_d2, d_zr_w2, d_zi_w2, d_zr_z2, d_zi_z2,
      d_zr_dw, d_zi_dw, d_d3, d_d_w2, d_d_z2]
  · exact (zrv.mul (dx.pow 2)).add (((continuous_const.mul zrx).mul dx).mul dv)
  · exact (ziv.mul (dx.pow 2)).add (((continuous_const.mul zix).mul dx).mul dv)
  · exact (zrv.mul (wx.pow 2)).add (((continuous_const.mul zrx).mul wx).mul wv)
  · exact (ziv.mul (wx.pow 2)).add (((continuous_const.mul zix).mul wx).mul wv)
  · exact (((continuous_const.mul (zrx.pow 2)).add (zix.pow 2)).mul zrv).add
      (((continuous_const.mul zrx).mul zix).mul ziv)
  · exact ((((continuous_const.mul zrx).mul zix).mul zrv)).add
      (((zrx.pow 2).add (continuous_const.mul (zix.pow 2))).mul ziv)
  · exact (((zrv.mul dx).mul wx).add ((zrx.mul dv).mul wx)).add ((zrx.mul dx).mul wv)
  · exact (((ziv.mul dx).mul wx).add ((zix.mul dv).mul wx)).add ((zix.mul dx).mul wv)
  · exact (continuous_const.mul (dx.pow 2)).mul dv
  · exact (dv.mul (wx.pow 2)).add (((continuous_const.mul dx).mul wx).mul wv)
  · exact (dv.mul ((zrx.pow 2).add (zix.pow 2))).add
      ((continuous_const.mul dx).mul ((zrx.mul zrv).add (zix.mul ziv)))

private lemma continuous_nullPair_dΨ (r : Fin 11) :
    Continuous (fun p : Mat2 × Mat2 => (anisoNullPair r).dΨ p.1 p.2) := by
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have wv : Continuous (fun p : Mat2 × Mat2 => curlSkew p.2) := v10.sub v01
  have zrv : Continuous (fun p : Mat2 × Mat2 => shearDiag p.2) := v00.sub v11
  have ziv : Continuous (fun p : Mat2 × Mat2 => shearOff p.2) := v01.add v10
  fin_cases r <;> dsimp only [anisoNullPair]
  · exact ziv
  · exact zrv
  · exact ziv
  · exact zrv
  · exact ziv
  · exact zrv
  · exact zrv
  · exact ziv
  · exact wv
  · exact wv
  · exact wv

private lemma continuous_anisoQuad_fst (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuad α p.1) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have h1 : (fun p : Mat2 × Mat2 => anisoQuad α p.1) = fun p =>
      (1 + α) * (p.1 0 0 + p.1 1 1) ^ 2 + (1 - α) * (p.1 1 0 - p.1 0 1) ^ 2 +
        ((p.1 0 0 - p.1 1 1) ^ 2 + (p.1 0 1 + p.1 1 0) ^ 2) := by
    ext p; simp [anisoQuad, divTrace, curlSkew, shearNormSq]
  rw [h1]
  exact ((continuous_const.mul ((x00.add x11).pow 2)).add
    (continuous_const.mul ((x10.sub x01).pow 2))).add
    (((x00.sub x11).pow 2).add ((x01.add x10).pow 2))

private lemma continuous_anisoQuad_snd (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuad α p.2) := by
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have h1 : (fun p : Mat2 × Mat2 => anisoQuad α p.2) = fun p =>
      (1 + α) * (p.2 0 0 + p.2 1 1) ^ 2 + (1 - α) * (p.2 1 0 - p.2 0 1) ^ 2 +
        ((p.2 0 0 - p.2 1 1) ^ 2 + (p.2 0 1 + p.2 1 0) ^ 2) := by
    ext p; simp [anisoQuad, divTrace, curlSkew, shearNormSq]
  rw [h1]
  exact ((continuous_const.mul ((v00.add v11).pow 2)).add
    (continuous_const.mul ((v10.sub v01).pow 2))).add
    (((v00.sub v11).pow 2).add ((v01.add v10).pow 2))

private lemma continuous_anisoQuadBilin (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuadBilin α p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  unfold anisoQuadBilin divTrace curlSkew shearDiag shearOff
  exact ((((continuous_const.mul (x00.add x11)).mul (v00.add v11)).add
    ((continuous_const.mul (x10.sub x01)).mul (v10.sub v01))).add
    ((x00.sub x11).mul (v00.sub v11))).add
    ((x01.add x10).mul (v01.add v10))

private lemma continuous_detBilin :
    Continuous (fun p : Mat2 × Mat2 => detBilin p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  unfold detBilin
  exact (((x00.mul v11).add (x11.mul v00)).sub (x01.mul v10)).sub (x10.mul v01)

private lemma continuous_anisoDMDeriv (α γ : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoDMDeriv α γ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have hdx : Continuous (fun p : Mat2 × Mat2 => p.1.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.1.det) =
        fun p => p.1 0 0 * p.1 1 1 - p.1 0 1 * p.1 1 0 := by
      ext p; exact Matrix.det_fin_two p.1
    rw [h1]
    exact (x00.mul x11).sub (x01.mul x10)
  have hqx := continuous_anisoQuad_fst α
  have hbq := continuous_anisoQuadBilin α
  have hbd := continuous_detBilin
  unfold anisoDMDeriv
  exact (hbq.mul (hqx.sub (continuous_const.mul hdx))).sub
    ((continuous_const.mul hqx).mul hbd)

private lemma continuous_anisoDMHessQuad (α γ : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoDMHessQuad α γ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have hdx : Continuous (fun p : Mat2 × Mat2 => p.1.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.1.det) =
        fun p => p.1 0 0 * p.1 1 1 - p.1 0 1 * p.1 1 0 := by
      ext p; exact Matrix.det_fin_two p.1
    rw [h1]; exact (x00.mul x11).sub (x01.mul x10)
  have hdv : Continuous (fun p : Mat2 × Mat2 => p.2.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.2.det) =
        fun p => p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0 := by
      ext p; exact Matrix.det_fin_two p.2
    rw [h1]; exact (v00.mul v11).sub (v01.mul v10)
  have hqx := continuous_anisoQuad_fst α
  have hqv := continuous_anisoQuad_snd α
  have hbq := continuous_anisoQuadBilin α
  have hbd := continuous_detBilin
  unfold anisoDMHessQuad
  exact (((hqx.mul hqv).sub (continuous_const.mul ((hqx.mul hdv).add (hqv.mul hdx)))).add
    (continuous_const.mul (hbq.pow 2))).sub
    (((continuous_const.mul hbq).mul hbd))

private lemma integral_nullPair_trigPoly_eq_zero (r : Fin 11) (A : Mat2) (t : ℝ)
    (L : List TrigMode2D) :
    (∫ x in unitSquare, evalNullPair (anisoNullPair r)
      (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) = 0 := by
  let X : (Fin 2 → ℝ) → Mat2 := fun x => A + jacTrigPoly t L x
  let D₁ : (Fin 2 → ℝ) → Mat2 := d0JacTrigPoly t L
  let D₂ : (Fin 2 → ℝ) → Mat2 := d1JacTrigPoly t L
  let D₁₂ : (Fin 2 → ℝ) → Mat2 := d01JacTrigPoly t L
  let P := anisoNullPair r
  have hX_cont : Continuous X := continuous_const.add
    (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1)
  have hD1_cont : Continuous D₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.1
  have hD2_cont : Continuous D₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.1
  have hD12_cont : Continuous D₁₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.2.2.2
  let H₀ : (Fin 2 → ℝ) → ℝ := fun x => P.Φ (X x) * P.dΨ (X x) (D₂ x)
  let H₀' : (Fin 2 → ℝ) → ℝ := fun x =>
    P.dΦ (X x) (D₁ x) * P.dΨ (X x) (D₂ x) + P.Φ (X x) * P.dΨ (X x) (D₁₂ x)
  let H₁ : (Fin 2 → ℝ) → ℝ := fun x => P.Φ (X x) * P.dΨ (X x) (D₁ x)
  let H₁' : (Fin 2 → ℝ) → ℝ := fun x =>
    P.dΦ (X x) (D₂ x) * P.dΨ (X x) (D₁ x) + P.Φ (X x) * P.dΨ (X x) (D₁₂ x)
  have hH0'_cont : Continuous H₀' :=
    (((continuous_nullPair_dΦ r).comp (hX_cont.prodMk hD1_cont)).mul
      ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD2_cont))).add
      (((continuous_nullPair_Φ r).comp hX_cont).mul
        ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD12_cont)))
  have hH1'_cont : Continuous H₁' :=
    (((continuous_nullPair_dΦ r).comp (hX_cont.prodMk hD2_cont)).mul
      ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD1_cont))).add
      (((continuous_nullPair_Φ r).comp hX_cont).mul
        ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD12_cont)))
  have hint0 : (∫ x in unitSquare, H₀' x) = 0 := by
    refine integral_partial0_eq_zero H₀ H₀' hH0'_cont (fun x₀ x₁ => ?_) (fun x₁ => ?_)
    · have hX0 : ∀ i j : Fin 2, HasDerivAt (fun s => X ![s, x₁] i j) (D₁ ![x₀, x₁] i j) x₀ :=
        fun i j => (hasDerivAt_trigPoly_x0 t L x₀ x₁ i j).1.const_add (A i j)
      have hD20 : ∀ i j : Fin 2, HasDerivAt (fun s => D₂ ![s, x₁] i j) (D₁₂ ![x₀, x₁] i j) x₀ :=
        fun i j => (hasDerivAt_trigPoly_x0 t L x₀ x₁ i j).2.2
      exact hasDerivAt_congr ((hasDerivAt_nullPair_Φ r hX0).mul (hasDerivAt_nullPair_dΨ r hD20))
        (fun _ => rfl) rfl
    · obtain ⟨hJ, _, h2⟩ := trigPoly_per0 t L x₁
      dsimp only [H₀, X, D₂]
      rw [hJ, h2]
  have hint1 : (∫ x in unitSquare, H₁' x) = 0 := by
    refine integral_partial1_eq_zero H₁ H₁' hH1'_cont (fun x₀ x₁ => ?_) (fun x₀ => ?_)
    · have hX1 : ∀ i j : Fin 2, HasDerivAt (fun s => X ![x₀, s] i j) (D₂ ![x₀, x₁] i j) x₁ :=
        fun i j => (hasDerivAt_trigPoly_x1 t L x₀ x₁ i j).1.const_add (A i j)
      have hD11 : ∀ i j : Fin 2, HasDerivAt (fun s => D₁ ![x₀, s] i j) (D₁₂ ![x₀, x₁] i j) x₁ :=
        fun i j => (hasDerivAt_trigPoly_x1 t L x₀ x₁ i j).2.2
      exact hasDerivAt_congr ((hasDerivAt_nullPair_Φ r hX1).mul (hasDerivAt_nullPair_dΨ r hD11))
        (fun _ => rfl) rfl
    · obtain ⟨hJ, h1, _⟩ := trigPoly_per1 t L x₀
      dsimp only [H₁, X, D₁]
      rw [hJ, h1]
  have hdiff : (fun x => evalNullPair P (X x) (D₁ x) (D₂ x)) = fun x => H₀' x - H₁' x := by
    ext x; dsimp only [evalNullPair, H₀', H₁']; ring
  have hint_H0 : IntegrableOn H₀' unitSquare volume :=
    (hH0'_cont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_H1 : IntegrableOn H₁' unitSquare volume :=
    (hH1'_cont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  change (∫ x in unitSquare, evalNullPair P (X x) (D₁ x) (D₂ x)) = 0
  rw [hdiff, MeasureTheory.integral_sub hint_H0 hint_H1, hint0, hint1, sub_self]

private lemma integral_sum_nullPair_trigPoly_eq_zero (coeff : Fin 11 → ℝ) (A : Mat2) (t : ℝ)
    (L : List TrigMode2D) :
    (∫ x in unitSquare, ∑ r : Fin 11, coeff r *
      evalNullPair (anisoNullPair r)
        (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) = 0 := by
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_nullPair_trigPoly_eq_zero, mul_zero]
  · intro r _
    have hX : Continuous (fun x => A + jacTrigPoly t L x) := continuous_const.add
      (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1)
    have hD1 : Continuous (d0JacTrigPoly t L) :=
      continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.1
    have hD2 : Continuous (d1JacTrigPoly t L) :=
      continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.1
    have hcont : Continuous (fun x => coeff r * evalNullPair (anisoNullPair r)
        (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) :=
      continuous_const.mul
        ((((continuous_nullPair_dΦ r).comp (hX.prodMk hD1)).mul
          ((continuous_nullPair_dΨ r).comp (hX.prodMk hD2))).sub
         (((continuous_nullPair_dΦ r).comp (hX.prodMk hD2)).mul
          ((continuous_nullPair_dΨ r).comp (hX.prodMk hD1))))
    exact (hcont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare

private def genTrigIntegrand (f : Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  f (A + jacTrigPoly t L x)

private def genTrigIntegrandDeriv (df : Mat2 → Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  df (A + jacTrigPoly t L x) (d00JacTrigPoly t L x + d11JacTrigPoly t L x)

private def genTrigEnergy (f : Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ) : ℝ :=
  ∫ x in unitSquare, genTrigIntegrand f A L t x

private lemma hasDerivAt_genTrigEnergy
    {f : Mat2 → ℝ} {df : Mat2 → Mat2 → ℝ}
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (A : Mat2) (L : List TrigMode2D) (t₀ : ℝ) :
    HasDerivAt (genTrigEnergy f A L)
      (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) t₀ := by
  have hJ_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) => A + jacTrigPoly p.1 L p.2) := by
    refine continuous_const.add (continuous_mat_of_entries fun i j => ?_)
    simp only [jacTrigPoly, sumMatModes_apply]
    refine continuous_list_sum L fun M _ => ?_
    have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
      (continuous_modePhase M).comp continuous_snd
    simp only [jacTrigMode, Matrix.of_apply]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      continuous_const).mul
      ((continuous_const.mul (Real.continuous_cos.comp hp)).sub
        (continuous_const.mul (Real.continuous_sin.comp hp)))
  have hLap_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      d00JacTrigPoly p.1 L p.2 + d11JacTrigPoly p.1 L p.2) := by
    refine (continuous_mat_of_entries fun i j => ?_).add
      (continuous_mat_of_entries fun i j => ?_)
    · simp only [d00JacTrigPoly, sumMatModes_apply]
      refine continuous_list_sum L fun M _ => ?_
      have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
        (continuous_modePhase M).comp continuous_snd
      simp only [d00JacTrigMode, Matrix.of_apply]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).mul continuous_const).mul
        ((continuous_const.mul (Real.continuous_cos.comp hp)).add
          (continuous_const.mul (Real.continuous_sin.comp hp)))
    · simp only [d11JacTrigPoly, sumMatModes_apply]
      refine continuous_list_sum L fun M _ => ?_
      have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
        (continuous_modePhase M).comp continuous_snd
      simp only [d11JacTrigMode, Matrix.of_apply]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).mul continuous_const).mul
        ((continuous_const.mul (Real.continuous_cos.comp hp)).add
          (continuous_const.mul (Real.continuous_sin.comp hp)))
  have hF'_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) => genTrigIntegrandDeriv df A L p.1 p.2) :=
    continuous_comp2 hdf_cont hJ_joint hLap_joint
  have hF_cont : ∀ t : ℝ, Continuous (genTrigIntegrand f A L t) := fun t =>
    hf_cont.comp (continuous_const.add
      (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1))
  have hF'_cont : ∀ t : ℝ, Continuous (genTrigIntegrandDeriv df A L t) := fun t =>
    continuous_comp2 hF'_joint continuous_const continuous_id
  have hs_nhds : Set.Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_closedUnitSquare).exists_bound_of_continuousOn
    (f := fun p : ℝ × (Fin 2 → ℝ) => genTrigIntegrandDeriv df A L p.1 p.2) hF'_joint.continuousOn
  have hbound : ∀ᵐ x ∂(volume.restrict unitSquare),
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖genTrigIntegrandDeriv df A L t x‖ ≤ B := by
    have hmeas_sq : MeasurableSet unitSquare := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    rw [ae_restrict_iff' hmeas_sq]
    exact Eventually.of_forall fun x hx t ht =>
      hB (t, x) ⟨ht, unitSquare_subset_closedUnitSquare hx⟩
  have hdiff_pt : ∀ᵐ x ∂(volume.restrict unitSquare),
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
        HasDerivAt (fun s => genTrigIntegrand f A L s x) (genTrigIntegrandDeriv df A L t x) t :=
    Eventually.of_forall fun x t _ =>
      hdf_chain fun i j => (hasDerivAt_jacTrigPoly_t t L x i j).const_add (A i j)
  have hF0_int : Integrable (genTrigIntegrand f A L t₀) (volume.restrict unitSquare) :=
    ((hF_cont t₀).continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    hF0_int (hF'_cont t₀).aestronglyMeasurable hbound (integrable_const B) hdiff_pt).2

private lemma integral_genTrigIntegrandDeriv_nonpos
    {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) (t₀ : ℝ) :
    (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) ≤ 0 := by
  let X : (Fin 2 → ℝ) → Mat2 := fun x => A + jacTrigPoly t₀ L x
  let D₁ : (Fin 2 → ℝ) → Mat2 := d0JacTrigPoly t₀ L
  let D₂ : (Fin 2 → ℝ) → Mat2 := d1JacTrigPoly t₀ L
  let D₁₁ : (Fin 2 → ℝ) → Mat2 := d00JacTrigPoly t₀ L
  let D₂₂ : (Fin 2 → ℝ) → Mat2 := d11JacTrigPoly t₀ L
  have hX_c : Continuous X := continuous_const.add
    (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).1)
  have hD1_c : Continuous D₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.1
  have hD2_c : Continuous D₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.1
  have hD11_c : Continuous D₁₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.2.1
  have hD22_c : Continuous D₂₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.2.2.1
  let G₀ : (Fin 2 → ℝ) → ℝ := fun x => df (X x) (D₁ x)
  let G₀' : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₁ x) + df (X x) (D₁₁ x)
  let G₁ : (Fin 2 → ℝ) → ℝ := fun x => df (X x) (D₂ x)
  let G₁' : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₂ x) + df (X x) (D₂₂ x)
  have hG0'_c : Continuous G₀' :=
    (continuous_comp2 hhfq_cont hX_c hD1_c).add (continuous_comp2 hdf_cont hX_c hD11_c)
  have hG1'_c : Continuous G₁' :=
    (continuous_comp2 hhfq_cont hX_c hD2_c).add (continuous_comp2 hdf_cont hX_c hD22_c)
  have hintG0 : (∫ x in unitSquare, G₀' x) = 0 := by
    refine integral_partial0_eq_zero G₀ G₀' hG0'_c (fun x₀ x₁ => ?_) (fun x₁ => ?_)
    · exact hdf_self
        (fun i j => (hasDerivAt_trigPoly_x0 t₀ L x₀ x₁ i j).1.const_add (A i j))
        (fun i j => (hasDerivAt_trigPoly_x0 t₀ L x₀ x₁ i j).2.1)
    · obtain ⟨hJ, h1, _⟩ := trigPoly_per0 t₀ L x₁
      dsimp only [G₀, X, D₁]; rw [hJ, h1]
  have hintG1 : (∫ x in unitSquare, G₁' x) = 0 := by
    refine integral_partial1_eq_zero G₁ G₁' hG1'_c (fun x₀ x₁ => ?_) (fun x₀ => ?_)
    · exact hdf_self
        (fun i j => (hasDerivAt_trigPoly_x1 t₀ L x₀ x₁ i j).1.const_add (A i j))
        (fun i j => (hasDerivAt_trigPoly_x1 t₀ L x₀ x₁ i j).2.1)
    · obtain ⟨hJ, _, h2⟩ := trigPoly_per1 t₀ L x₀
      dsimp only [G₁, X, D₂]; rw [hJ, h2]
  let Diss : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₁ x) + hfq (X x) (D₂ x)
  have hDiss_c : Continuous Diss :=
    (continuous_comp2 hhfq_cont hX_c hD1_c).add (continuous_comp2 hhfq_cont hX_c hD2_c)
  have hF'_eq : genTrigIntegrandDeriv df A L t₀ = fun x => G₀' x + G₁' x - Diss x := by
    ext x
    dsimp only [genTrigIntegrandDeriv, G₀', G₁', Diss, X, D₁, D₂, D₁₁, D₂₂]
    rw [hdf_add]
    ring
  have hint_G0 : IntegrableOn G₀' unitSquare volume :=
    (hG0'_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_G1 : IntegrableOn G₁' unitSquare volume :=
    (hG1'_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_Diss : IntegrableOn Diss unitSquare volume :=
    (hDiss_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hE'_eq : (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) =
      -(∫ x in unitSquare, Diss x) := by
    have hint_G01 : IntegrableOn (fun x => G₀' x + G₁' x) unitSquare volume :=
      hint_G0.add hint_G1
    rw [hF'_eq, MeasureTheory.integral_sub hint_G01 hint_Diss,
      MeasureTheory.integral_add hint_G0 hint_G1, hintG0, hintG1]
    ring
  have hNull0 := integral_sum_nullPair_trigPoly_eq_zero coeff A t₀ L
  have hNull_c : Continuous (fun x => ∑ r : Fin 11,
      coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x)) :=
    continuous_finsetSum _ fun r _ => continuous_const.mul
      ((((continuous_nullPair_dΦ r).comp (hX_c.prodMk hD1_c)).mul
        ((continuous_nullPair_dΨ r).comp (hX_c.prodMk hD2_c))).sub
       (((continuous_nullPair_dΦ r).comp (hX_c.prodMk hD2_c)).mul
        ((continuous_nullPair_dΨ r).comp (hX_c.prodMk hD1_c))))
  have hint_Null : IntegrableOn
      (fun x => ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x))
      unitSquare volume :=
    (hNull_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hCal_nn : 0 ≤ ∫ x in unitSquare,
      (Diss x + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x)) := by
    refine MeasureTheory.setIntegral_nonneg
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun x _ => ?_
    exact hcal (X x) (D₁ x) (D₂ x) (isCurlFreeJet_trigPoly t₀ L x)
  rw [MeasureTheory.integral_add hint_Diss hint_Null, hNull0, add_zero] at hCal_nn
  linarith

private lemma genTrigEnergy_le_zero
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) {T : ℝ} (hT : 0 ≤ T) :
    genTrigEnergy f A L T ≤ genTrigEnergy f A L 0 := by
  have hdiff : Differentiable ℝ (genTrigEnergy f A L) := fun t =>
    (hasDerivAt_genTrigEnergy hf_cont hdf_cont hdf_chain A L t).differentiableAt
  have hanti : AntitoneOn (genTrigEnergy f A L) (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t _ => by
        rw [(hasDerivAt_genTrigEnergy hf_cont hdf_cont hdf_chain A L t).deriv]
        exact integral_genTrigIntegrandDeriv_nonpos coeff hdf_cont hdf_add hhfq_cont
          hdf_self hcal A L t
  exact hanti ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT

private def matToVec4 (M : Mat2) : Fin 4 → ℝ :=
  ![M 0 0, M 0 1, M 1 0, M 1 1]

private def vec4ToMat (v : Fin 4 → ℝ) : Mat2 :=
  !![v 0, v 1; v 2, v 3]

private lemma vec4ToMat_matToVec4 (M : Mat2) : vec4ToMat (matToVec4 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma continuous_matToVec4 : Continuous matToVec4 := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · simpa [matToVec4] using continuous_mat_entry 0 0
  · simpa [matToVec4] using continuous_mat_entry 0 1
  · simpa [matToVec4] using continuous_mat_entry 1 0
  · simpa [matToVec4] using continuous_mat_entry 1 1

private lemma continuous_vec4ToMat : Continuous vec4ToMat := by
  refine continuous_mat_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa [vec4ToMat] using continuous_apply (0 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (1 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (2 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (3 : Fin 4)

private lemma tendsto_unitSquare_of_unif {ι : Type*} {l : Filter ι}
    {f : Mat2 → ℝ} (hf_cont : Continuous f) (A : Mat2)
    {J : (Fin 2 → ℝ) → Mat2} {Jk : ι → (Fin 2 → ℝ) → Mat2}
    (hJ_cont : Continuous J) (hJk_cont : ∀ k, Continuous (Jk k))
    (hunif : ∀ δ > 0, ∀ᶠ k in l, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |Jk k x i j - J x i j| ≤ δ) :
    Tendsto (fun k => ∫ x in unitSquare, f (A + Jk k x)) l
      (𝓝 (∫ x in unitSquare, f (A + J x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F4 : (Fin 4 → ℝ) → ℝ := fun v => f (vec4ToMat v)
  have hF4_c : Continuous F4 := hf_cont.comp continuous_vec4ToMat
  obtain ⟨R, hR⟩ := isCompact_closedUnitSquare.exists_bound_of_continuousOn
    (continuous_matToVec4.comp (continuous_const.add hJ_cont)).continuousOn
  have hK : IsCompact (Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2)) :=
    isCompact_closedBall (0 : Fin 4 → ℝ) (|R| + 2)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF4_c.continuousOn)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  filter_upwards [hunif δ hδ_pos] with k hk
  have hpt : ∀ x ∈ unitSquare,
      ‖f (A + Jk k x) - f (A + J x)‖ ≤ ε / 2 := by
    intro x hx
    have hxc : x ∈ closedUnitSquare := unitSquare_subset_closedUnitSquare hx
    have hdist_le : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) ≤ δ := by
      rw [dist_pi_le_iff hδ_pos.le]
      intro idx
      fin_cases idx
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 0 0
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 0 1
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 1 0
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 1 1
    have hdist : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) < δ₀ :=
      lt_of_le_of_lt hdist_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
    have hAJ_mem : matToVec4 (A + J x) ∈ Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖matToVec4 (A + J x)‖ ≤ R := hR x hxc
      linarith [le_abs_self R]
    have hAJk_mem : matToVec4 (A + Jk k x) ∈ Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖matToVec4 (A + J x)‖ ≤ R := hR x hxc
      have h2 : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) ≤ 1 :=
        hdist_le.trans (min_le_right _ _)
      have htri : ‖matToVec4 (A + Jk k x)‖ ≤
          dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) + ‖matToVec4 (A + J x)‖ := by
        simpa [dist_eq_norm] using
          norm_add_le (matToVec4 (A + Jk k x) - matToVec4 (A + J x)) (matToVec4 (A + J x))
      linarith [le_abs_self R]
    have hd_f := hδ₀ (matToVec4 (A + Jk k x)) hAJk_mem (matToVec4 (A + J x)) hAJ_mem hdist
    dsimp only [F4] at hd_f
    rw [vec4ToMat_matToVec4, vec4ToMat_matToVec4, Real.dist_eq] at hd_f
    rw [Real.norm_eq_abs]
    exact le_of_lt hd_f
  have hint_k : IntegrableOn (fun x => f (A + Jk k x)) unitSquare volume :=
    ((hf_cont.comp (continuous_const.add (hJk_cont k))).continuousOn.integrableOn_compact
      isCompact_closedUnitSquare).mono_set unitSquare_subset_closedUnitSquare
  have hint_0 : IntegrableOn (fun x => f (A + J x)) unitSquare volume :=
    ((hf_cont.comp (continuous_const.add hJ_cont)).continuousOn.integrableOn_compact
      isCompact_closedUnitSquare).mono_set unitSquare_subset_closedUnitSquare
  rw [Real.dist_eq, ← MeasureTheory.integral_sub hint_k hint_0, ← Real.norm_eq_abs]
  have hnorm_le : ‖∫ x in unitSquare, (f (A + Jk k x) - f (A + J x))‖ ≤
      (ε / 2) * (volume unitSquare).toReal := by
    have hr := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      volume_unitSquare_ne_top.lt_top hpt
    simpa [Measure.real, volume_unitSquare_toReal] using hr
  rw [volume_unitSquare_toReal, mul_one] at hnorm_le
  linarith

private lemma mode_bound_exp_decay (M : TrigMode2D) {t : ℝ} (ht : 0 ≤ t)
    (x : Fin 2 → ℝ) (i j : Fin 2) :
    |jacTrigMode t M x i j| ≤
      (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) := by
  by_cases hm0 : M.m0 = 0 ∧ M.m1 = 0
  · have hfreq0 : modeFreq M j = 0 := by
      rcases hm0 with ⟨h0, h1⟩
      by_cases hj : j = 0 <;> simp [modeFreq, modeFreq0, modeFreq1, hj, h0, h1]
    simp [jacTrigMode, hfreq0]
  · have hsq_ge1 : (1 : ℝ) ≤ (M.m0 : ℝ) ^ 2 + (M.m1 : ℝ) ^ 2 := by
      have hz : (1 : ℤ) ≤ M.m0 ^ 2 + M.m1 ^ 2 := by
        rcases not_and_or.mp hm0 with h0 | h1
        · have : 0 < M.m0 ^ 2 := sq_pos_of_ne_zero h0
          linarith [sq_nonneg M.m1]
        · have : 0 < M.m1 ^ 2 := sq_pos_of_ne_zero h1
          linarith [sq_nonneg M.m0]
      exact_mod_cast hz
    have hrate_ge : 4 * Real.pi ^ 2 ≤ modeRate M := by
      dsimp only [modeRate, modeFreq0, modeFreq1]
      have hpi2 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      calc 4 * Real.pi ^ 2 = 4 * Real.pi ^ 2 * 1 := by ring
        _ ≤ 4 * Real.pi ^ 2 * ((M.m0 : ℝ) ^ 2 + (M.m1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_ge1 hpi2
        _ = (2 * Real.pi * (M.m0 : ℝ)) ^ 2 + (2 * Real.pi * (M.m1 : ℝ)) ^ 2 := by ring
    have hexp_le : Real.exp (-modeRate M * t) ≤ Real.exp (-(4 * Real.pi ^ 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htrig_le : |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)| ≤
        |M.b i| + |M.a i| := by
      calc |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)|
          ≤ |M.b i * Real.cos (modePhase M x)| + |M.a i * Real.sin (modePhase M x)| :=
            abs_sub _ _
        _ = |M.b i| * |Real.cos (modePhase M x)| + |M.a i| * |Real.sin (modePhase M x)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |M.b i| * 1 + |M.a i| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |M.b i| + |M.a i| := by ring
    simp only [jacTrigMode, Matrix.of_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-modeRate M * t) * |modeFreq M j| *
          |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)|
        ≤ Real.exp (-(4 * Real.pi ^ 2) * t) * |modeFreq M j| * (|M.b i| + |M.a i|) := by
          have h1 : Real.exp (-modeRate M * t) * |modeFreq M j| ≤
              Real.exp (-(4 * Real.pi ^ 2) * t) * |modeFreq M j| :=
            mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          exact mul_le_mul h1 htrig_le (abs_nonneg _) (by positivity)
      _ = (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) := by ring

private lemma le_genTrigEnergy_zero
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) :
    f A ≤ genTrigEnergy f A L 0 := by
  let C : ℝ := (L.map (fun M =>
    (|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|))).sum
  have hbound_L : ∀ {t : ℝ}, 0 ≤ t → ∀ x : Fin 2 → ℝ, ∀ i j : Fin 2,
      |jacTrigPoly t L x i j| ≤ C * Real.exp (-(4 * Real.pi ^ 2) * t) := by
    intro t ht x i j
    dsimp only [jacTrigPoly, C]
    rw [sumMatModes_apply]
    induction L with
    | nil => simp
    | cons M rest ih =>
      simp only [List.map_cons, List.sum_cons]
      calc |jacTrigMode t M x i j + (rest.map (fun M' => jacTrigMode t M' x i j)).sum|
          ≤ |jacTrigMode t M x i j| + |(rest.map (fun M' => jacTrigMode t M' x i j)).sum| :=
            abs_add_le _ _
        _ ≤ (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum *
                Real.exp (-(4 * Real.pi ^ 2) * t) :=
            add_le_add (mode_bound_exp_decay M ht x i j) ih
        _ ≤ ((|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|)) *
              Real.exp (-(4 * Real.pi ^ 2) * t) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum *
                Real.exp (-(4 * Real.pi ^ 2) * t) := by
            refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (le_refl _)
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · fin_cases j <;> simp [abs_nonneg]
            · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
                linarith [abs_nonneg (M.b 0), abs_nonneg (M.a 0),
                  abs_nonneg (M.b 1), abs_nonneg (M.a 1)]
        _ = (((|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|)) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum) *
                Real.exp (-(4 * Real.pi ^ 2) * t) := by ring
  have htend_exp : Tendsto (fun n : ℕ => C * Real.exp (-(4 * Real.pi ^ 2) * (n : ℝ)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      refine List.sum_nonneg ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨M, _, rfl⟩
      positivity
    set a : ℝ := 4 * Real.pi ^ 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|C| + 1) / (a * ε))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ( Nat.lt_of_lt_of_le Nat.zero_lt_one hn1 )
    have hexp_ge : a * (n : ℝ) < Real.exp (a * (n : ℝ)) := by
      have := Real.add_one_le_exp (a * (n : ℝ))
      linarith
    have hexp_le : Real.exp (-a * (n : ℝ)) ≤ 1 / (a * (n : ℝ)) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (mul_pos ha_pos hn_pos) hexp_ge.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)]
    have h1 : C * Real.exp (-a * (n : ℝ)) ≤ (|C| + 1) / (a * (n : ℝ)) := by
      calc C * Real.exp (-a * (n : ℝ))
          ≤ C * (1 / (a * (n : ℝ))) := mul_le_mul_of_nonneg_left hexp_le hC_nn
        _ ≤ (|C| + 1) * (1 / (a * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
        _ = (|C| + 1) / (a * (n : ℝ)) := by ring
    have h2 : (|C| + 1) / (a * (n : ℝ)) < ε := by
      rw [div_lt_iff₀ (mul_pos ha_pos hn_pos)]
      have h3 : (|C| + 1) / (a * ε) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn0)
      rw [div_lt_iff₀ (mul_pos ha_pos hε)] at h3
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hunif : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |jacTrigPoly (n : ℝ) L x i j - (0 : Mat2) i j| ≤ δ := by
    intro δ hδ
    have hev := (Metric.tendsto_nhds.mp htend_exp) δ hδ
    filter_upwards [hev] with n hn x _ i j
    rw [Real.dist_eq, sub_zero] at hn
    simp only [Matrix.zero_apply, sub_zero]
    exact (hbound_L (Nat.cast_nonneg n) x i j).trans ((le_abs_self _).trans hn.le)
  have htendE : Tendsto (fun n : ℕ => genTrigEnergy f A L (n : ℝ)) atTop
      (𝓝 (∫ x in unitSquare, f (A + 0))) :=
    tendsto_unitSquare_of_unif hf_cont A continuous_const
      (fun n => continuous_mat_of_entries fun i j => (continuous_trigPoly_entries (n : ℝ) L i j).1)
      hunif
  have hconst_int : (∫ x in unitSquare, f (A + 0)) = f A := by
    simp [add_zero, Measure.real, volume_unitSquare_toReal]
  rw [hconst_int] at htendE
  exact le_of_tendsto htendE (Eventually.of_forall fun n =>
    genTrigEnergy_le_zero coeff hf_cont hdf_cont hdf_add hdf_chain hhfq_cont hdf_self hcal
      A L (Nat.cast_nonneg n))

/-! ### 4. Cosine-power trigonometric convolution and uniform `C¹` Jacobian approximation -/

private def cosKernel (N : ℕ) (s : ℝ) : ℝ :=
  ((1 + Real.cos (2 * Real.pi * s)) / 2) ^ N

private def cosKernelNorm (N : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, cosKernel N s

private lemma cosKernel_nonneg (N : ℕ) (s : ℝ) : 0 ≤ cosKernel N s := by
  unfold cosKernel
  refine pow_nonneg ?_ N
  linarith [Real.neg_one_le_cos (2 * Real.pi * s)]

private lemma cosKernel_periodic (N : ℕ) : Function.Periodic (cosKernel N) 1 := by
  intro s
  unfold cosKernel
  have h1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, Real.cos_add_int_mul_two_pi]

private lemma continuous_cosKernel (N : ℕ) : Continuous (cosKernel N) := by
  unfold cosKernel; continuity

private lemma integral_cosKernel_shift (N : ℕ) (x₀ : ℝ) :
    (∫ u in (0 : ℝ)..1, cosKernel N (x₀ - u)) = cosKernelNorm N := by
  rw [intervalIntegral.integral_comp_sub_left (cosKernel N) x₀, sub_zero]
  have hper := (cosKernel_periodic N).intervalIntegral_add_eq (x₀ - 1) 0
  have h1 : x₀ - 1 + 1 = x₀ := by ring
  have h2 : (0 : ℝ) + 1 = 1 := by ring
  rw [h1, h2] at hper
  exact hper

private lemma one_sub_le_cos {θ : ℝ} (hθ : 0 ≤ θ) : 1 - θ ≤ Real.cos θ := by
  have hftc : ∫ t in (0 : ℝ)..θ, (-Real.sin t) = Real.cos θ - Real.cos 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_cos t)
      (Real.continuous_sin.neg.intervalIntegrable 0 θ)
  rw [Real.cos_zero] at hftc
  have hle : ∫ t in (0 : ℝ)..θ, (-1 : ℝ) ≤ ∫ t in (0 : ℝ)..θ, (-Real.sin t) :=
    intervalIntegral.integral_mono_on hθ (intervalIntegrable_const)
      (Real.continuous_sin.neg.intervalIntegrable 0 θ)
      (fun t _ => neg_le_neg (Real.sin_le_one t))
  have hc : (∫ t in (0 : ℝ)..θ, (-1 : ℝ)) = -θ := by simp
  linarith

private lemma bernoulli_sub_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have ih := bernoulli_sub_le_pow ha0 ha1 n
    have h1ma : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1ma
    have hna : 0 ≤ (n : ℝ) * a ^ 2 := by positivity
    nlinarith

private lemma cosKernelNorm_ge (N : ℕ) :
    3 / (16 * Real.pi * ((N : ℝ) + 1)) ≤ cosKernelNorm N := by
  set r : ℝ := 1 / (4 * Real.pi * ((N : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * Real.pi * ((N : ℝ) + 1) := by
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    exact div_le_one_of_le₀ hden (by positivity)
  have hge_on : ∀ s ∈ Set.Icc (0 : ℝ) r, (3 / 4 : ℝ) ≤ cosKernel N s := by
    intro s ⟨hs0, hsr⟩
    unfold cosKernel
    have h2pi_s : 2 * Real.pi * s ≤ 1 / (2 * ((N : ℝ) + 1)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 2 * Real.pi * s ≤ 2 * Real.pi * r :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
        _ = 1 / (2 * ((N : ℝ) + 1)) := by
            dsimp only [r]; field_simp; ring
    have hcos : 1 - 1 / (2 * ((N : ℝ) + 1)) ≤ Real.cos (2 * Real.pi * s) := by
      have h1 := one_sub_le_cos (by positivity : 0 ≤ 2 * Real.pi * s)
      linarith
    have hbase : 1 - 1 / (4 * ((N : ℝ) + 1)) ≤ (1 + Real.cos (2 * Real.pi * s)) / 2 := by
      have hrew : 1 - 1 / (2 * ((N : ℝ) + 1)) = 1 - 2 * (1 / (4 * ((N : ℝ) + 1))) := by
        field_simp; ring
      rw [hrew] at hcos
      linarith
    have ha0 : 0 ≤ 1 / (4 * ((N : ℝ) + 1)) := by positivity
    have ha1 : 1 / (4 * ((N : ℝ) + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hbern := bernoulli_sub_le_pow ha0 ha1 N
    have hpow : (1 - 1 / (4 * ((N : ℝ) + 1))) ^ N ≤
        ((1 + Real.cos (2 * Real.pi * s)) / 2) ^ N :=
      pow_le_pow_left₀ (by linarith) hbase N
    have hN_frac : (N : ℝ) * (1 / (4 * ((N : ℝ) + 1))) ≤ 1 / 4 := by
      have hd : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
      rw [mul_one_div, div_le_iff₀ hd]
      linarith
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cosKernel N).intervalIntegrable (μ := volume) 0 r)
    ((continuous_cosKernel N).intervalIntegrable (μ := volume) r 1)).symm
  unfold cosKernelNorm
  rw [hsplit]
  have htail_nn : 0 ≤ ∫ s in r..1, cosKernel N s :=
    intervalIntegral.integral_nonneg hr_le1 (fun s _ => cosKernel_nonneg N s)
  have hhead_ge : ∫ s in (0 : ℝ)..r, (3 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..r, cosKernel N s :=
    intervalIntegral.integral_mono_on hr_pos.le intervalIntegrable_const
      ((continuous_cosKernel N).intervalIntegrable 0 r) hge_on
  have hhead_val : (∫ s in (0 : ℝ)..r, (3 / 4 : ℝ)) = 3 / (16 * Real.pi * ((N : ℝ) + 1)) := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, r]
    field_simp; ring
  linarith

private lemma cosKernelNorm_pos (N : ℕ) : 0 < cosKernelNorm N :=
  lt_of_lt_of_le (by positivity) (cosKernelNorm_ge N)

private lemma cosKernel_le_on_away {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (N : ℕ) {s : ℝ}, δ ≤ |s| → |s| ≤ 1 - δ → cosKernel N s ≤ q ^ N := by
  set q : ℝ := (1 + Real.cos (2 * Real.pi * δ)) / 2
  have h2pi_δ_pos : 0 < 2 * Real.pi * δ := by positivity
  have h2pi_δ_lt_pi : 2 * Real.pi * δ < Real.pi := by nlinarith [Real.pi_pos]
  have hq0 : 0 ≤ q := by
    dsimp only [q]; linarith [Real.neg_one_le_cos (2 * Real.pi * δ)]
  have hq1 : q < 1 := by
    have hlt : Real.cos (2 * Real.pi * δ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ h2pi_δ_pos
    rw [Real.cos_zero] at hlt
    dsimp only [q]; linarith
  refine ⟨q, hq0, hq1, fun N s hs1 hs2 => ?_⟩
  unfold cosKernel
  refine pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos (2 * Real.pi * s)]) ?_ N
  have hcos_abs : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * |s|) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, mul_neg, Real.cos_neg]
  rw [hcos_abs]
  set u := 2 * Real.pi * |s|
  have hu_ge : 2 * Real.pi * δ ≤ u :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hu_le : u ≤ 2 * Real.pi - 2 * Real.pi * δ := by
    calc u ≤ 2 * Real.pi * (1 - δ) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 2 * Real.pi - 2 * Real.pi * δ := by ring
  have hcos_le : Real.cos u ≤ Real.cos (2 * Real.pi * δ) := by
    rcases le_total u Real.pi with hupi | hpiu
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ ⟨by linarith, hupi⟩ hu_ge
    · rw [← Real.cos_two_pi_sub u]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  dsimp only [q]; linarith

private lemma tendsto_pow_div_cosKernelNorm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ => q ^ N / cosKernelNorm N) atTop (𝓝 0) := by
  by_cases hqz : q = 0
  · subst hqz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hN), hε]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    set a : ℝ := (1 - q) / q
    have ha_pos : 0 < a := div_pos (by linarith) hq_pos
    have h1pa : 1 + a = 1 / q := by dsimp only [a]; field_simp; ring
    have hquad : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : 2 ≤ m
        · rw [pow_succ (1 + a) m]
          push_cast
          have h1 := ih hm2
          have hlin : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := by
            have hsub : ∀ k : ℕ, 1 + (k : ℝ) * a ≤ (1 + a) ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k' ihk =>
                rw [pow_succ (1 + a) k']
                push_cast
                have : (1 + (k' : ℝ) * a) * (1 + a) ≤ (1 + a) ^ k' * (1 + a) :=
                  mul_le_mul_of_nonneg_right ihk (by positivity)
                nlinarith [sq_nonneg a]
            exact hsub m
          have hstep : (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) * a ^ 2 =
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * a ^ 2 + ((m : ℝ) * a) * a := by ring
          rw [hstep]
          have hmul : ((1 + a) ^ m) * (1 + a) = (1 + a) ^ m + (1 + a) ^ m * a := by ring
          rw [hmul]
          have h2 : ((m : ℝ) * a) * a ≤ (1 + a) ^ m * a :=
            mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
          linarith
        · have hm1 : m = 1 := by omega
          subst hm1
          norm_num
          nlinarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := 32 * Real.pi / a ^ 2
    have hK_pos : 0 < K := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / ε)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_gt : K / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hNN0)
    have hN_real2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hq_pow : q ^ N ≤ 2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) := by
      have h1 : ((N : ℝ) * ((N : ℝ) - 1) / 2) * a ^ 2 ≤ (1 / q) ^ N := by
        rw [← h1pa]; exact hquad N hN2
      have hqN_pos : 0 < q ^ N := pow_pos hq_pos N
      have hd_pos : 0 < a ^ 2 * (N : ℝ) * ((N : ℝ) - 1) := by positivity
      rw [one_div_pow] at h1
      rw [le_div_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hqN_pos.le
      rw [one_div_mul_cancel (ne_of_gt hqN_pos)] at hmul
      linarith
    have hZ := cosKernelNorm_ge N
    have hZ_pos := cosKernelNorm_pos N
    have hratio : q ^ N / cosKernelNorm N ≤ K / (N : ℝ) := by
      have h1 : q ^ N / cosKernelNorm N ≤
          (2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1))) /
            (3 / (16 * Real.pi * ((N : ℝ) + 1))) := by
        refine div_le_div₀ (by positivity) hq_pow (by positivity) hZ
      refine h1.trans ?_
      dsimp only [K]
      have hd1 : 0 < 3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1) := by positivity
      have hsimp : (2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1))) /
          (3 / (16 * Real.pi * ((N : ℝ) + 1))) =
          (32 * Real.pi * ((N : ℝ) + 1)) / (3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) := by
        field_simp; norm_num
      rw [hsimp, div_le_div_iff₀ hd1 hN_pos]
      have hpoly : 32 * Real.pi * ((N : ℝ) + 1) * (N : ℝ) ≤
          32 * Real.pi * (3 * (N : ℝ) * ((N : ℝ) - 1)) := by
        have hquad_N : ((N : ℝ) + 1) * (N : ℝ) ≤ 3 * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
        have hpi_nn : (0 : ℝ) ≤ 32 * Real.pi := by positivity
        calc 32 * Real.pi * ((N : ℝ) + 1) * (N : ℝ)
            = (32 * Real.pi) * (((N : ℝ) + 1) * (N : ℝ)) := by ring
          _ ≤ (32 * Real.pi) * (3 * (N : ℝ) * ((N : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hquad_N hpi_nn
      have hrew : 32 * Real.pi / a ^ 2 * (3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) =
          32 * Real.pi * (3 * (N : ℝ) * ((N : ℝ) - 1)) := by
        have ha_ne : a ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha_pos)
        field_simp
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hq0 N) hZ_pos.le)]
    have hKN_lt : K / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hN_gt
      linarith
    exact lt_of_le_of_lt hratio hKN_lt

private def evalCos1D (C : List (ℤ × ℝ)) (s : ℝ) : ℝ :=
  (C.map (fun p => p.2 * Real.cos (2 * Real.pi * (p.1 : ℝ) * s))).sum

private def stepCosModes : List (ℤ × ℝ) → List (ℤ × ℝ)
  | [] => []
  | (m, w) :: rest =>
    (m, w / 2) :: (m + 1, w / 4) :: (m - 1, w / 4) :: stepCosModes rest

private def cosPowModes : ℕ → List (ℤ × ℝ)
  | 0 => [(0, 1)]
  | n + 1 => stepCosModes (cosPowModes n)

private lemma evalCos1D_stepCosModes (C : List (ℤ × ℝ)) (s : ℝ) :
    evalCos1D (stepCosModes C) s =
      evalCos1D C s * ((1 + Real.cos (2 * Real.pi * s)) / 2) := by
  induction C with
  | nil => simp [stepCosModes, evalCos1D]
  | cons p rest ih =>
    rcases p with ⟨m, w⟩
    simp only [stepCosModes, evalCos1D, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hp1 : 2 * Real.pi * ((m + 1 : ℤ) : ℝ) * s =
        2 * Real.pi * (m : ℝ) * s + 2 * Real.pi * s := by push_cast; ring
    have hm1 : 2 * Real.pi * ((m - 1 : ℤ) : ℝ) * s =
        2 * Real.pi * (m : ℝ) * s - 2 * Real.pi * s := by push_cast; ring
    rw [hp1, hm1, Real.cos_add, Real.cos_sub]
    ring

private lemma evalCos1D_cosPowModes (N : ℕ) (s : ℝ) :
    evalCos1D (cosPowModes N) s = cosKernel N s := by
  induction N with
  | zero => simp [cosPowModes, evalCos1D, cosKernel]
  | succ n ih =>
    simp only [cosPowModes, evalCos1D_stepCosModes, ih, cosKernel, pow_succ]

private def mkFourierMode (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (c : ℝ) (m0 m1 : ℤ) :
    TrigMode2D where
  m0 := m0
  m1 := m1
  a := fun i => c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
    φ ![u₀, u₁] i * Real.cos (2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁))
  b := fun i => c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
    φ ![u₀, u₁] i * Real.sin (2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁))

private def convTrigModes (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (N : ℕ) : List TrigMode2D :=
  let z2 := cosKernelNorm N ^ 2
  (cosPowModes N).flatMap fun p0 =>
    (cosPowModes N).flatMap fun p1 =>
      let c := p0.2 * p1.2 / (2 * z2)
      [mkFourierMode φ c p0.1 p1.1, mkFourierMode φ c p0.1 (-p1.1)]

private lemma hasDerivAt_φ_coord0 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (u₀ u₁ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => φ ![s, u₁] i) (jac φ ![u₀, u₁] i 0) u₀ := by
  have hline : HasDerivAt (fun s : ℝ => (![s, u₁] : Fin 2 → ℝ)) (Pi.single 0 1) u₀ := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using hasDerivAt_id' u₀
    · simpa using hasDerivAt_const u₀ u₁
  have hf : HasFDerivAt φ (fderiv ℝ φ ![u₀, u₁]) ![u₀, u₁] :=
    (hφ.differentiable one_ne_zero ![u₀, u₁]).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt u₀ hline
  exact (hasDerivAt_pi.mp hcomp) i

private lemma hasDerivAt_φ_coord1 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (u₀ u₁ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => φ ![u₀, s] i) (jac φ ![u₀, u₁] i 1) u₁ := by
  have hline : HasDerivAt (fun s : ℝ => (![u₀, s] : Fin 2 → ℝ)) (Pi.single 1 1) u₁ := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using hasDerivAt_const u₁ u₀
    · simpa using hasDerivAt_id' u₁
  have hf : HasFDerivAt φ (fderiv ℝ φ ![u₀, u₁]) ![u₀, u₁] :=
    (hφ.differentiable one_ne_zero ![u₀, u₁]).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt u₁ hline
  exact (hasDerivAt_pi.mp hcomp) i

private lemma continuous_jac_entry {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (i j : Fin 2) :
    Continuous (fun x => jac φ x i j) := by
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hev : Continuous (fun x => fderiv ℝ φ x (Pi.single j 1)) :=
    hfd.clm_apply continuous_const
  exact (continuous_apply i).comp hev

private lemma φ_boundary_zero {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) (u : ℝ) :
    φ ![0, u] = 0 ∧ φ ![1, u] = 0 ∧ φ ![u, 0] = 0 ∧ φ ![u, 1] = 0 := by
  have h0 : (![0, u] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 0 (mem_univ 0); simp at this
  have h1 : (![1, u] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 0 (mem_univ 0); simp at this
  have h2 : (![u, 0] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 1 (mem_univ 1); simp at this
  have h3 : (![u, 1] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 1 (mem_univ 1); simp at this
  exact ⟨image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2, image_eq_zero_of_notMem_tsupport h3⟩

private lemma jacTrigMode_mkFourierMode_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare)
    (c : ℝ) (m0 m1 : ℤ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    jacTrigMode 0 (mkFourierMode φ c m0 m1) x i j =
      c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j *
          Real.cos (2 * Real.pi * ((m0 : ℝ) * (x 0 - u₀) + (m1 : ℝ) * (x 1 - u₁))) := by
  have hφ_c : Continuous (fun y => φ y i) := (continuous_apply i).comp hφ.continuous
  let θu : ℝ → ℝ → ℝ := fun u₀ u₁ => 2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁)
  have hθu_c : Continuous (fun p : ℝ × ℝ => θu p.1 p.2) := by dsimp only [θu]; continuity
  let θx : ℝ := 2 * Real.pi * ((m0 : ℝ) * x 0 + (m1 : ℝ) * x 1)
  have hfreq_ibp :
      modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
        (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) ∧
      -(modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
        (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) := by
    fin_cases j
    · -- j = 0: swap u₀ and u₁, integrate by parts in u₀, swap back
      simp only [Fin.zero_eta, Fin.isValue]
      have hsw_fs : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hφ_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c))
      have hsw_fc : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hφ_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c))
      have hjac0_c := continuous_jac_entry hφ i 0
      have hsw_jc : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hjac0_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c))
      have hsw_js : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hjac0_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c))
      have hibp1 : ∀ u₁ : ℝ,
          (2 * Real.pi * (m0 : ℝ)) * (∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
            ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁) := by
        intro u₁
        let g : ℝ → ℝ := fun s => -φ ![s, u₁] i * Real.cos (θu s u₁)
        let f1 : ℝ → ℝ := fun s => -(jac φ ![s, u₁] i 0 * Real.cos (θu s u₁))
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m0 : ℝ)) * (φ ![s, u₁] i * Real.sin (θu s u₁))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf0 := (hasDerivAt_φ_coord0 hφ s u₁ i).neg
          have hth : HasDerivAt (fun r => θu r u₁) (2 * Real.pi * (m0 : ℝ)) s :=
            hasDerivAt_congr
              (((hasDerivAt_id' s).const_mul (2 * Real.pi * (m0 : ℝ))).add
                (hasDerivAt_const s (2 * Real.pi * (m1 : ℝ) * u₁)))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf0.mul hth.cos)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; simp; ring)
        have hc1 : Continuous (fun s => jac φ ![s, u₁] i 0 * Real.cos (θu s u₁)) :=
          (hjac0_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hc2 : Continuous (fun s => φ ![s, u₁] i * Real.sin (θu s u₁)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hf1 : Continuous f1 := hc1.neg
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨hb0, hb1, _, _⟩ := φ_boundary_zero hsupp u₁
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb0, hb1]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
        linarith
      have hibp2 : ∀ u₁ : ℝ,
          -((2 * Real.pi * (m0 : ℝ)) * (∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
            ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁) := by
        intro u₁
        let g : ℝ → ℝ := fun s => φ ![s, u₁] i * Real.sin (θu s u₁)
        let f1 : ℝ → ℝ := fun s => jac φ ![s, u₁] i 0 * Real.sin (θu s u₁)
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m0 : ℝ)) * (φ ![s, u₁] i * Real.cos (θu s u₁))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf0 := hasDerivAt_φ_coord0 hφ s u₁ i
          have hth : HasDerivAt (fun r => θu r u₁) (2 * Real.pi * (m0 : ℝ)) s :=
            hasDerivAt_congr
              (((hasDerivAt_id' s).const_mul (2 * Real.pi * (m0 : ℝ))).add
                (hasDerivAt_const s (2 * Real.pi * (m1 : ℝ) * u₁)))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf0.mul hth.sin)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; ring)
        have hf1 : Continuous f1 :=
          (hjac0_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hc2 : Continuous (fun s => φ ![s, u₁] i * Real.cos (θu s u₁)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨hb0, hb1, _, _⟩ := φ_boundary_zero hsupp u₁
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb0, hb1]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        linarith
      have hmf0 : modeFreq (mkFourierMode φ c m0 m1) 0 = 2 * Real.pi * (m0 : ℝ) := rfl
      rw [hmf0, hsw_fs, hsw_fc, hsw_jc, hsw_js, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact ⟨intervalIntegral.integral_congr fun u₁ _ => hibp1 u₁,
        intervalIntegral.integral_congr fun u₁ _ => hibp2 u₁⟩
    · -- j = 1: integrate by parts directly in the inner u₁ integral
      simp only [Fin.mk_one, Fin.isValue]
      have hjac1_c := continuous_jac_entry hφ i 1
      have hibp1 : ∀ u₀ : ℝ,
          (2 * Real.pi * (m1 : ℝ)) * (∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
            ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 1 * Real.cos (θu u₀ u₁) := by
        intro u₀
        let g : ℝ → ℝ := fun s => -φ ![u₀, s] i * Real.cos (θu u₀ s)
        let f1 : ℝ → ℝ := fun s => -(jac φ ![u₀, s] i 1 * Real.cos (θu u₀ s))
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m1 : ℝ)) * (φ ![u₀, s] i * Real.sin (θu u₀ s))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf1 := (hasDerivAt_φ_coord1 hφ u₀ s i).neg
          have hth : HasDerivAt (fun r => θu u₀ r) (2 * Real.pi * (m1 : ℝ)) s :=
            hasDerivAt_congr
              ((hasDerivAt_const s (2 * Real.pi * (m0 : ℝ) * u₀)).add
                ((hasDerivAt_id' s).const_mul (2 * Real.pi * (m1 : ℝ))))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf1.mul hth.cos)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; simp; ring)
        have hc1 : Continuous (fun s => jac φ ![u₀, s] i 1 * Real.cos (θu u₀ s)) :=
          (hjac1_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hc2 : Continuous (fun s => φ ![u₀, s] i * Real.sin (θu u₀ s)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hf1 : Continuous f1 := hc1.neg
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨_, _, hb2, hb3⟩ := φ_boundary_zero hsupp u₀
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb2, hb3]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
        linarith
      have hibp2 : ∀ u₀ : ℝ,
          -((2 * Real.pi * (m1 : ℝ)) * (∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
            ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 1 * Real.sin (θu u₀ u₁) := by
        intro u₀
        let g : ℝ → ℝ := fun s => φ ![u₀, s] i * Real.sin (θu u₀ s)
        let f1 : ℝ → ℝ := fun s => jac φ ![u₀, s] i 1 * Real.sin (θu u₀ s)
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m1 : ℝ)) * (φ ![u₀, s] i * Real.cos (θu u₀ s))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf1 := hasDerivAt_φ_coord1 hφ u₀ s i
          have hth : HasDerivAt (fun r => θu u₀ r) (2 * Real.pi * (m1 : ℝ)) s :=
            hasDerivAt_congr
              ((hasDerivAt_const s (2 * Real.pi * (m0 : ℝ) * u₀)).add
                ((hasDerivAt_id' s).const_mul (2 * Real.pi * (m1 : ℝ))))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf1.mul hth.sin)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; ring)
        have hf1 : Continuous f1 :=
          (hjac1_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hc2 : Continuous (fun s => φ ![u₀, s] i * Real.cos (θu u₀ s)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨_, _, hb2, hb3⟩ := φ_boundary_zero hsupp u₀
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb2, hb3]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        linarith
      have hmf1 : modeFreq (mkFourierMode φ c m0 m1) 1 = 2 * Real.pi * (m1 : ℝ) := rfl
      rw [hmf1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      exact ⟨intervalIntegral.integral_congr fun u₀ _ => hibp1 u₀,
        intervalIntegral.integral_congr fun u₀ _ => hibp2 u₀⟩
  obtain ⟨hibp_cos, hibp_sin⟩ := hfreq_ibp
  have hjac_c : Continuous (fun y => jac φ y i j) := continuous_jac_entry hφ i j
  have hph_x : modePhase (mkFourierMode φ c m0 m1) x = θx := by
    simp [modePhase, mkFourierMode, modeFreq0, modeFreq1, θx]; ring
  simp only [jacTrigMode, Matrix.of_apply, mul_zero, Real.exp_zero, one_mul, hph_x]
  have hlin : modeFreq (mkFourierMode φ c m0 m1) j *
      ((mkFourierMode φ c m0 m1).b i * Real.cos θx -
        (mkFourierMode φ c m0 m1).a i * Real.sin θx) =
      c * ((modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁))) *
            Real.cos θx +
        (-(modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁)))) *
            Real.sin θx) := by
    dsimp only [mkFourierMode, θu]; ring
  rw [hlin, hibp_cos, hibp_sin]
  congr 1
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have hint_c : Continuous (fun u₀ : ℝ =>
      (∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) * Real.cos θx) := by
    have h1 : Continuous (fun p : ℝ × ℝ => jac φ ![p.1, p.2] i j * Real.cos (θu p.1 p.2)) :=
      (hjac_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) h1 0 1).mul
      continuous_const
  have hint_s : Continuous (fun u₀ : ℝ =>
      (∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) * Real.sin θx) := by
    have h1 : Continuous (fun p : ℝ × ℝ => jac φ ![p.1, p.2] i j * Real.sin (θu p.1 p.2)) :=
      (hjac_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) h1 0 1).mul
      continuous_const
  rw [← intervalIntegral.integral_add (hint_c.intervalIntegrable 0 1)
    (hint_s.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u₀ _ => ?_
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have huc : Continuous (fun u₁ : ℝ => jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁) * Real.cos θx) :=
    ((hjac_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))).mul
      continuous_const
  have hus : Continuous (fun u₁ : ℝ => jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁) * Real.sin θx) :=
    ((hjac_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))).mul
      continuous_const
  rw [← intervalIntegral.integral_add (huc.intervalIntegrable 0 1) (hus.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u₁ _ => ?_
  have hsub : 2 * Real.pi * ((m0 : ℝ) * (x 0 - u₀) + (m1 : ℝ) * (x 1 - u₁)) =
      θx - θu u₀ u₁ := by dsimp only [θx, θu]; ring
  rw [hsub, Real.cos_sub]
  ring

private lemma list_sum_flatMap {α' β' : Type*} (xs : List α') (f : α' → List β') (g : β' → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma continuous_list_map_sum {α' : Type*} (xs : List α') (f : α' → ℝ → ℝ)
    (hf : ∀ a ∈ xs, Continuous (f a)) :
    Continuous (fun s => (xs.map (fun a => f a s)).sum) := by
  induction xs with
  | nil => simpa using continuous_const
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (by simp)).add (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private lemma intervalIntegral_list_sum {α' : Type*} (xs : List α') (f : α' → ℝ → ℝ)
    (hf : ∀ a ∈ xs, Continuous (f a)) :
    (xs.map (fun a => ∫ s in (0 : ℝ)..1, f a s)).sum =
      ∫ s in (0 : ℝ)..1, (xs.map (fun a => f a s)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hrest_c := continuous_list_map_sum rest f (fun b hb => hf b (List.mem_cons_of_mem a hb))
    rw [ih (fun b hb => hf b (List.mem_cons_of_mem a hb)),
      ← intervalIntegral.integral_add ((hf a (by simp)).intervalIntegrable 0 1)
        (hrest_c.intervalIntegrable 0 1)]

private lemma jacTrigPoly_convTrigModes_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare)
    (N : ℕ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    jacTrigPoly 0 (convTrigModes φ N) x i j =
      (1 / cosKernelNorm N ^ 2) * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
  have hjac_c := continuous_jac_entry hφ i j
  dsimp only [jacTrigPoly, convTrigModes]
  rw [sumMatModes_apply, list_sum_flatMap]
  have hinner1 : ∀ p0 : ℤ × ℝ,
      (((cosPowModes N).flatMap fun p1 =>
        [mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 p1.1,
         mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 (-p1.1)]).map
          (fun M => jacTrigMode 0 M x i j)).sum =
      (1 / cosKernelNorm N ^ 2) * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
          cosKernel N (x 1 - u₁) := by
    intro p0
    rw [list_sum_flatMap]
    have hpair : ∀ p1 : ℤ × ℝ,
        (([mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 p1.1,
           mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 (-p1.1)].map
            (fun M => jacTrigMode 0 M x i j)).sum) =
        ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
          (1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
            (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁))) := by
      intro p1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [jacTrigMode_mkFourierMode_eq hφ hsupp _ p0.1 p1.1 x i j,
          jacTrigMode_mkFourierMode_eq hφ hsupp _ p0.1 (-p1.1) x i j,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hc_pos : Continuous (fun u₀ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁)))) := by
        have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - q.1) + (p1.1 : ℝ) * (x 1 - q.2)))) :=
          (hjac_c.comp continuous_vec2).mul (by continuity)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
              Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁))))
            h1 0 1)
      have hc_neg : Continuous (fun u₀ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁)))) := by
        have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - q.1) + ((-p1.1 : ℤ) : ℝ) * (x 1 - q.2)))) :=
          (hjac_c.comp continuous_vec2).mul (by continuity)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
              Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁))))
            h1 0 1)
      rw [← intervalIntegral.integral_add (hc_pos.intervalIntegrable 0 1)
        (hc_neg.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u₀ _ => ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h1 : Continuous (fun u₁ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          (jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁))))) :=
        continuous_const.mul ((hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id))).mul (by continuity))
      have h2 : Continuous (fun u₁ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          (jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁))))) :=
        continuous_const.mul ((hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id))).mul (by continuity))
      rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u₁ _ => ?_
      have ha1 : 2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁)) =
          (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)) + (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)) := by
        ring
      have ha2 : 2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁)) =
          (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)) - (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)) := by
        push_cast; ring
      rw [ha1, ha2, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [hpair]
    rw [intervalIntegral_list_sum (cosPowModes N)]
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u₀ _ => ?_
      rw [intervalIntegral_list_sum (cosPowModes N)]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u₁ _ => ?_
        rw [← evalCos1D_cosPowModes N (x 1 - u₁)]
        dsimp only [evalCos1D]
        have hmul : ∀ (xs : List (ℤ × ℝ)) (A_c : ℝ),
            (xs.map (fun p1 => A_c * (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁))))).sum =
              A_c * (xs.map (fun p1 => p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)))).sum := by
          intro xs A_c
          induction xs with
          | nil => simp
          | cons q rs ihr => simp [ihr]; ring
        have := hmul (cosPowModes N)
          ((1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))))
        linarith
      · intro p1 _
        exact ((continuous_const.mul (hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id)))).mul continuous_const).mul (by continuity)
    · intro p1 _
      have h1 : Continuous (fun q : ℝ × ℝ => (1 / cosKernelNorm N ^ 2) * jac φ ![q.1, q.2] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - q.1))) *
          (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - q.2)))) :=
        ((continuous_const.mul (hjac_c.comp continuous_vec2)).mul (by continuity)).mul
          (by continuity)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u₀ u₁ => (1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
          (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)))) h1 0 1
  simp_rw [hinner1]
  have hpull : ∀ (xs : List (ℤ × ℝ)) (f : ℤ × ℝ → ℝ),
      (xs.map (fun p => (1 / cosKernelNorm N ^ 2) * f p)).sum =
        (1 / cosKernelNorm N ^ 2) * (xs.map f).sum := by
    intro xs f
    induction xs with
    | nil => simp
    | cons q rs ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
  rw [hpull, intervalIntegral_list_sum (cosPowModes N)]
  · congr 1
    refine intervalIntegral.integral_congr fun u₀ _ => ?_
    rw [intervalIntegral_list_sum (cosPowModes N)]
    · refine intervalIntegral.integral_congr fun u₁ _ => ?_
      rw [← evalCos1D_cosPowModes N (x 0 - u₀)]
      dsimp only [evalCos1D]
      have hmul0 : ∀ xs : List (ℤ × ℝ),
          (xs.map (fun p0 => jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
            cosKernel N (x 1 - u₁))).sum =
          jac φ ![u₀, u₁] i j *
            (xs.map (fun p0 => p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)))).sum *
            cosKernel N (x 1 - u₁) := by
        intro xs
        induction xs with
        | nil => simp
        | cons q rs ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      exact hmul0 (cosPowModes N)
    · intro p0 _
      exact ((hjac_c.comp (continuous_vec2.comp
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul
        ((continuous_cosKernel N).comp (continuous_const.sub continuous_id))
  · intro p0 _
    have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
        (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - q.1))) *
        cosKernel N (x 1 - q.2)) :=
      ((hjac_c.comp continuous_vec2).mul (by continuity)).mul
        ((continuous_cosKernel N).comp (continuous_const.sub continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
        (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
        cosKernel N (x 1 - u₁)) h1 0 1

private lemma exists_margin_tsupport_unitSquare {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ y : Fin 2 → ℝ, (y 0 < η ∨ 1 - η < y 0 ∨ y 1 < η ∨ 1 - η < y 1) → jac φ y = 0 := by
  have hK : IsCompact (tsupport φ) :=
    isCompact_closedUnitSquare.of_isClosed_subset (isClosed_tsupport φ)
      (hsupp.trans unitSquare_subset_closedUnitSquare)
  have hzero_outside : ∀ y ∉ tsupport φ, jac φ y = 0 := by
    intro y hy
    ext i j
    unfold jac
    rw [fderiv_of_notMem_tsupport ℝ hy]
    simp
  by_cases hne : (tsupport φ).Nonempty
  · let d : (Fin 2 → ℝ) → ℝ := fun y =>
      min (min (y 0) (1 - y 0)) (min (y 1) (1 - y 1))
    have hd_c : Continuous d :=
      ((continuous_apply 0).min (continuous_const.sub (continuous_apply 0))).min
        ((continuous_apply 1).min (continuous_const.sub (continuous_apply 1)))
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK.exists_isMinOn hne hd_c.continuousOn
    have hy₀_sq := hsupp hy₀_mem
    have hy00 := hy₀_sq 0 (mem_univ 0)
    have hy01 := hy₀_sq 1 (mem_univ 1)
    have hd_pos : 0 < d y₀ := by
      dsimp only [d]
      refine lt_min (lt_min hy00.1 (by linarith [hy00.2]))
        (lt_min hy01.1 (by linarith [hy01.2]))
    set η := min (d y₀ / 2) (1 / 8)
    refine ⟨η, lt_min (half_pos hd_pos) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun y hy => ?_⟩
    refine hzero_outside y fun hmem => ?_
    have hle : d y₀ ≤ d y := hy₀_min hmem
    have hη_lt : η < d y := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hd_pos) hle)
    dsimp only [d] at hη_lt
    rcases hy with h | h | h | h
    · linarith [lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (min_le_left _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (min_le_right _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_left _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_right _ _))]
  · refine ⟨1 / 8, by norm_num, by norm_num, fun y _ => hzero_outside y ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma conv_cosKernel_approx_bound
    {g : (Fin 2 → ℝ) → ℝ} (hg_c : Continuous g)
    {ε Mg q : ℝ} (hMg_pos : 0 < Mg)
    (N : ℕ) (x : Fin 2 → ℝ)
    (hN : q ^ N / cosKernelNorm N < ε / (8 * Mg))
    (hpt_bound : ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1,
      |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
        (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
        2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
        2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) :
    |(1 / cosKernelNorm N ^ 2) *
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) - g x| ≤ ε := by
  have hZ_pos := cosKernelNorm_pos N
  have hZ_ne : cosKernelNorm N ≠ 0 := ne_of_gt hZ_pos
  have hgx_id : g x = (1 / cosKernelNorm N ^ 2) *
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    have h1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1, g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) =
          (g x * cosKernel N (x 0 - u₀)) * cosKernelNorm N := by
      intro u₀
      rw [intervalIntegral.integral_const_mul, integral_cosKernel_shift]
    simp_rw [h1]
    have h2 : (∫ u₀ in (0 : ℝ)..1, g x * cosKernel N (x 0 - u₀) * cosKernelNorm N) =
        (g x * cosKernelNorm N) * ∫ u₀ in (0 : ℝ)..1, cosKernel N (x 0 - u₀) := by
      have hrw : (fun u₀ => g x * cosKernel N (x 0 - u₀) * cosKernelNorm N) =
          fun u₀ => (g x * cosKernelNorm N) * cosKernel N (x 0 - u₀) := by
        ext u₀; ring
      rw [hrw, intervalIntegral.integral_const_mul]
    rw [h2, integral_cosKernel_shift]
    field_simp
  have k1 : Continuous (fun p : ℝ × ℝ => cosKernel N (x 0 - p.1)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_fst)
  have k2 : Continuous (fun p : ℝ × ℝ => cosKernel N (x 1 - p.2)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_snd)
  have k2_u1 : Continuous (fun u₁ : ℝ => cosKernel N (x 1 - u₁)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_id)
  have hsub_eq : (1 / cosKernelNorm N ^ 2) *
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) - g x =
      (1 / cosKernelNorm N ^ 2) *
        ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
          (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    conv_lhs => rw [hgx_id]
    rw [← mul_sub]
    congr 1
    have hcA : Continuous (fun p : ℝ × ℝ =>
        g ![p.1, p.2] * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
      ((hg_c.comp continuous_vec2).mul k1).mul k2
    have hcB : Continuous (fun p : ℝ × ℝ =>
        g x * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
      (continuous_const.mul k1).mul k2
    have hoA := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun u₀ u₁ => g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) hcA 0 1
    have hoB := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun u₀ u₁ => g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) hcB 0 1
    rw [← intervalIntegral.integral_sub (hoA.intervalIntegrable 0 1)
      (hoB.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₀ _ => ?_
    have g_u1 : Continuous (fun u₁ : ℝ => g ![u₀, u₁]) :=
      hg_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    have hiA : Continuous (fun u₁ => g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      (g_u1.mul continuous_const).mul k2_u1
    have hiB : Continuous (fun u₁ => g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      continuous_const.mul k2_u1
    rw [← intervalIntegral.integral_sub (hiA.intervalIntegrable 0 1)
      (hiB.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₁ _ => by ring
  rw [hsub_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / cosKernelNorm N ^ 2)]
  have hcDiff : Continuous (fun p : ℝ × ℝ =>
      (g ![p.1, p.2] - g x) * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
    (((hg_c.comp continuous_vec2).sub continuous_const).mul k1).mul k2
  have hcAbs : Continuous (fun p : ℝ × ℝ =>
      |g ![p.1, p.2] - g x| * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
    (((hg_c.comp continuous_vec2).sub continuous_const).abs.mul k1).mul k2
  have hcRHS : Continuous (fun p : ℝ × ℝ =>
      (ε / 2) * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2) +
      2 * Mg * q ^ N * cosKernel N (x 1 - p.2) +
      2 * Mg * cosKernel N (x 0 - p.1) * q ^ N) :=
    (((continuous_const.mul k1).mul k2).add (continuous_const.mul k2)).add
      ((continuous_const.mul k1).mul continuous_const)
  have hoDiff := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ => (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁))
    hcDiff 0 1
  have hoAbs := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ => |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁))
    hcAbs 0 1
  have hoRHS := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ =>
      (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
      2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
      2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) hcRHS 0 1
  have habs_int :
      |∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)| ≤
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    calc |∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
            (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)|
        ≤ ∫ u₀ in (0 : ℝ)..1,
            |∫ u₁ in (0 : ℝ)..1,
              (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
            |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hoDiff.abs.intervalIntegrable 0 1) (hoAbs.intervalIntegrable 0 1) fun u₀ _ => ?_
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          refine le_of_eq (intervalIntegral.integral_congr fun u₁ _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (cosKernel_nonneg N _),
            abs_of_nonneg (cosKernel_nonneg N _)]
  have hmono_int :
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) ≤
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
         2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
         2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hoAbs.intervalIntegrable 0 1) (hoRHS.intervalIntegrable 0 1) fun u₀ hu₀ => ?_
    have g_u1 : Continuous (fun u₁ : ℝ => g ![u₀, u₁]) :=
      hg_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    have hiAbs : Continuous (fun u₁ : ℝ =>
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      (((g_u1.sub continuous_const).abs).mul continuous_const).mul k2_u1
    have hiRHS : Continuous (fun u₁ : ℝ =>
        (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
        2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
        2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) :=
      ((continuous_const.mul k2_u1).add (continuous_const.mul k2_u1)).add continuous_const
    exact intervalIntegral.integral_mono_on zero_le_one
      (hiAbs.intervalIntegrable 0 1) (hiRHS.intervalIntegrable 0 1)
      fun u₁ hu₁ => hpt_bound u₀ hu₀ u₁ hu₁
  have hrhs_eval :
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
         2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
         2 * Mg * cosKernel N (x 0 - u₀) * q ^ N)) =
      (ε / 2) * cosKernelNorm N ^ 2 + 4 * Mg * q ^ N * cosKernelNorm N := by
    have hinner_u1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1,
          ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
           2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
           2 * Mg * cosKernel N (x 0 - u₀) * q ^ N)) =
        ((ε / 2) * cosKernelNorm N + 2 * Mg * q ^ N) * cosKernel N (x 0 - u₀) +
          2 * Mg * q ^ N * cosKernelNorm N := by
      intro u₀
      have t1 : Continuous (fun u₁ : ℝ =>
          (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
        continuous_const.mul k2_u1
      have t2 : Continuous (fun u₁ : ℝ => 2 * Mg * q ^ N * cosKernel N (x 1 - u₁)) :=
        continuous_const.mul k2_u1
      have t12 : Continuous (fun u₁ : ℝ =>
          (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
            2 * Mg * q ^ N * cosKernel N (x 1 - u₁)) :=
        t1.add t2
      rw [intervalIntegral.integral_add (t12.intervalIntegrable 0 1)
          intervalIntegrable_const,
        intervalIntegral.integral_add (t1.intervalIntegrable 0 1) (t2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cosKernel_shift, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner_u1]
    have k1_c : Continuous (fun u₀ : ℝ =>
        ((ε / 2) * cosKernelNorm N + 2 * Mg * q ^ N) * cosKernel N (x 0 - u₀)) :=
      continuous_const.mul ((continuous_cosKernel N).comp (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_add (k1_c.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cosKernel_shift,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have htot := habs_int.trans (hmono_int.trans (le_of_eq hrhs_eval))
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / cosKernelNorm N ^ 2)
  have hsimp : (1 / cosKernelNorm N ^ 2) *
      ((ε / 2) * cosKernelNorm N ^ 2 + 4 * Mg * q ^ N * cosKernelNorm N) =
      ε / 2 + 4 * Mg * (q ^ N / cosKernelNorm N) := by
    field_simp
  rw [hsimp] at hmul
  have htail_lt : 4 * Mg * (q ^ N / cosKernelNorm N) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hN (by positivity : 0 < 4 * Mg)
    have h2 : 4 * Mg * (ε / (8 * Mg)) = ε / 2 := by
      have : Mg ≠ 0 := ne_of_gt hMg_pos
      field_simp; ring
    rwa [h2] at h1
  linarith

private lemma tendsto_unif_jacTrigPoly_convTrigModes {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |jacTrigPoly 0 (convTrigModes φ N) x i j - jac φ x i j| ≤ ε := by
  obtain ⟨η, hη_pos, hη_lt4, hjac_zero⟩ := exists_margin_tsupport_unitSquare hsupp
  intro ε hε
  have hunif_ij : ∀ i j : Fin 2, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedUnitSquare,
      |jacTrigPoly 0 (convTrigModes φ N) x i j - jac φ x i j| ≤ ε := by
    intro i j
    let g : (Fin 2 → ℝ) → ℝ := fun y => jac φ y i j
    have hg_c : Continuous g := continuous_jac_entry hφ i j
    have hg_zero : ∀ y : Fin 2 → ℝ,
        (y 0 < η ∨ 1 - η < y 0 ∨ y 1 < η ∨ 1 - η < y 1) → g y = 0 := by
      intro y hy; simp [g, hjac_zero y hy]
    obtain ⟨M, hM⟩ := isCompact_closedUnitSquare.exists_bound_of_continuousOn hg_c.continuousOn
    set Mg : ℝ := max M 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hg_bound : ∀ y ∈ closedUnitSquare, |g y| ≤ Mg := fun y hy => by
      have h1 := hM y hy
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_closedUnitSquare.uniformContinuousOn_of_continuous hg_c.continuousOn)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
    set δ := min (δ₀ / 2) (η / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hη_pos)
    have hδ_lt4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨q, hq0, hq1, hq_ker⟩ := cosKernel_le_on_away hδ_pos hδ_lt4
    have htend := (Metric.tendsto_nhds.mp (tendsto_pow_div_cosKernelNorm hq0 hq1))
      (ε / (8 * Mg)) (div_pos hε (by positivity))
    filter_upwards [htend] with N hN x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (pow_nonneg hq0 N) (cosKernelNorm_pos N).le)] at hN
    rw [jacTrigPoly_convTrigModes_eq hφ hsupp N x i j]
    refine conv_cosKernel_approx_bound hg_c hMg_pos N x hN ?_
    intro u₀ hu₀ u₁ hu₁
    have hu_mem : ![u₀, u₁] ∈ closedUnitSquare := vec2_mem_closedUnitSquare hu₀ hu₁
    have hk0_nn := cosKernel_nonneg N (x 0 - u₀)
    have hk1_nn := cosKernel_nonneg N (x 1 - u₁)
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (mem_univ 0)
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (mem_univ 1)
    by_cases hfar0 : 1 - η < |x 0 - u₀|
    · have hgx0 : g x = 0 := by
        refine hg_zero x ?_
        by_contra hc
        push Not at hc
        rcases hc with ⟨h1, h2, _, _⟩
        have : |x 0 - u₀| ≤ 1 - η := abs_le.mpr ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
        linarith
      have hgu0 : g ![u₀, u₁] = 0 := by
        refine hg_zero ![u₀, u₁] ?_
        by_contra hc
        push Not at hc
        rcases hc with ⟨h1, h2, _, _⟩
        simp only [Matrix.cons_val_zero] at h1 h2
        have : |x 0 - u₀| ≤ 1 - η := abs_le.mpr ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
        linarith
      rw [hgx0, hgu0, sub_self, abs_zero, zero_mul, zero_mul]
      positivity
    · by_cases hfar1 : 1 - η < |x 1 - u₁|
      · have hgx0 : g x = 0 := by
          refine hg_zero x ?_
          by_contra hc
          push Not at hc
          rcases hc with ⟨_, _, h3, h4⟩
          have : |x 1 - u₁| ≤ 1 - η := abs_le.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
          linarith
        have hgu0 : g ![u₀, u₁] = 0 := by
          refine hg_zero ![u₀, u₁] ?_
          by_contra hc
          push Not at hc
          rcases hc with ⟨_, _, h3, h4⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3 h4
          have : |x 1 - u₁| ≤ 1 - η := abs_le.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
          linarith
        rw [hgx0, hgu0, sub_self, abs_zero, zero_mul, zero_mul]
        positivity
      · push Not at hfar0 hfar1
        have h1mδ : 1 - η ≤ 1 - δ := by
          have : δ ≤ η := (min_le_right _ _).trans (by linarith)
          linarith
        by_cases hd0 : δ ≤ |x 0 - u₀|
        · have hk0_q : cosKernel N (x 0 - u₀) ≤ q ^ N :=
            hq_ker N hd0 (hfar0.trans h1mδ)
          have hdiff_2M : |g ![u₀, u₁] - g x| ≤ 2 * Mg :=
            (abs_sub _ _).trans (by linarith [hg_bound ![u₀, u₁] hu_mem, hg_bound x hx])
          have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
              2 * Mg * q ^ N * cosKernel N (x 1 - u₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hdiff_2M hk0_q hk0_nn (by positivity)) hk1_nn
          have hnn_a : 0 ≤ (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
            positivity
          have hnn_b : 0 ≤ 2 * Mg * cosKernel N (x 0 - u₀) * q ^ N := by positivity
          linarith
        · by_cases hd1 : δ ≤ |x 1 - u₁|
          · have hk1_q : cosKernel N (x 1 - u₁) ≤ q ^ N :=
              hq_ker N hd1 (hfar1.trans h1mδ)
            have hdiff_2M : |g ![u₀, u₁] - g x| ≤ 2 * Mg :=
              (abs_sub _ _).trans (by linarith [hg_bound ![u₀, u₁] hu_mem, hg_bound x hx])
            have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
                2 * Mg * cosKernel N (x 0 - u₀) * q ^ N :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdiff_2M hk0_nn) hk1_q hk1_nn
                (by positivity)
            have hnn_a : 0 ≤ (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
              positivity
            have hnn_b : 0 ≤ 2 * Mg * q ^ N * cosKernel N (x 1 - u₁) := by positivity
            linarith
          · push Not at hd0 hd1
            have hdist : dist (![u₀, u₁] : Fin 2 → ℝ) x < δ₀ := by
              have hle : dist (![u₀, u₁] : Fin 2 → ℝ) x ≤ δ := by
                rw [dist_pi_le_iff hδ_pos.le]
                intro k
                fin_cases k
                · simpa [Real.dist_eq, abs_sub_comm] using hd0.le
                · simpa [Real.dist_eq, abs_sub_comm] using hd1.le
              exact lt_of_le_of_lt hle
                (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
            have hclose := hδ₀ ![u₀, u₁] hu_mem x hx hdist
            rw [Real.dist_eq] at hclose
            have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
                (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hclose.le hk0_nn) hk1_nn
            have hextra_nn : 0 ≤ 2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
                2 * Mg * cosKernel N (x 0 - u₀) * q ^ N := by positivity
            linarith
  filter_upwards [hunif_ij 0 0, hunif_ij 0 1, hunif_ij 1 0, hunif_ij 1 1] with
    N h00 h01 h10 h11 x hx i j
  fin_cases i <;> fin_cases j
  · exact h00 x hx
  · exact h01 x hx
  · exact h10 x hx
  · exact h11 x hx

/-- General periodic heat-flow and null-Lagrangian calibration bridge to Morrey quasiconvexity on
`ℝ^{2×2}`: any continuous integrand `f : Mat2 → ℝ` with continuous first and second directional
derivatives `df, hfq` whose heat-flow dissipation `hfq X D₁ + hfq X D₂` is nonnegative on curl-free
1-jets modulo a linear combination of the 11 cubic-linear Jacobian null Lagrangians `anisoNullPair`
is Morrey quasiconvex on `ℝ^{2×2}`. -/
public theorem quasiconvex_of_anisoNullPair_heatFlow
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂) :
    Quasiconvex f := by
  intro A φ hφ hsupp
  have htend : Tendsto (fun N : ℕ => genTrigEnergy f A (convTrigModes φ N) 0) atTop
      (𝓝 (∫ x in unitSquare, f (A + jac φ x))) :=
    tendsto_unitSquare_of_unif hf_cont A
      (continuous_mat_of_entries fun i j => continuous_jac_entry hφ i j)
      (fun N => continuous_mat_of_entries fun i j =>
        (continuous_trigPoly_entries 0 (convTrigModes φ N) i j).1)
      (tendsto_unif_jacTrigPoly_convTrigModes hφ hsupp)
  exact ge_of_tendsto htend (Eventually.of_forall fun N =>
    le_genTrigEnergy_zero coeff hf_cont hdf_cont hdf_add hdf_chain hhfq_cont hdf_self hcal
      A (convTrigModes φ N))

private lemma threshold_imp_quasiconvex_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0) :
    Quasiconvex (anisoDM α γ) := by
  refine quasiconvex_of_anisoNullPair_heatFlow (pairCoeff α γ)
    (continuous_anisoDM α γ)
    (continuous_anisoDMDeriv α γ)
    (fun X V₁ V₂ => by
      simp only [anisoDMDeriv, anisoQuadBilin, detBilin, divTrace, curlSkew, shearDiag, shearOff,
        Matrix.add_apply]
      ring)
    (fun hY => hasDerivAt_anisoDM α γ hY)
    (continuous_anisoDMHessQuad α γ)
    (fun hY hW => hasDerivAt_anisoDMDeriv_self α γ hY hW)
    (fun X D₁ D₂ hcf => ?_)
  rw [← sum_nullGen_eq_sum_nullPair α γ X D₁ D₂]
  exact pointwise_calibrated_dissipation_nonneg hα0 hα1 hbd X D₁ D₂ hcf

/-! ### 5. Sign-flip reduction from `0 ≤ α ≤ 1` to all `|α| ≤ 1` -/

private def rotMap90 (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -φ x 1 else φ x 0

private lemma contDiff_rotMap90 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (rotMap90 φ) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    change ContDiff ℝ 1 (fun x => -((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) (φ x)))
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).contDiff.comp hφ).neg
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    change ContDiff ℝ 1 ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) ∘ φ)
    exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).contDiff.comp hφ

private lemma tsupport_rotMap90_subset {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) :
    tsupport (rotMap90 φ) ⊆ unitSquare := by
  refine (closure_mono ?_).trans hsupp
  intro x hx hφx
  apply hx
  ext i
  by_cases hi : i = 0 <;> simp [rotMap90, hi, hφx]

private lemma jac_rotMap90_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hφ : ContDiff ℝ 1 φ)
    (x : Fin 2 → ℝ) :
    jac (rotMap90 φ) x = rot90 * jac φ x := by
  have hrot := contDiff_rotMap90 hφ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have h1 := hasDerivAt_φ_coord0 hrot (x 0) (x 1) 0
    have h2 := (hasDerivAt_φ_coord0 hφ (x 0) (x 1) 1).neg
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord1 hrot (x 0) (x 1) 0
    have h2 := (hasDerivAt_φ_coord1 hφ (x 0) (x 1) 1).neg
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord0 hrot (x 0) (x 1) 1
    have h2 := hasDerivAt_φ_coord0 hφ (x 0) (x 1) 0
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, h10, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord1 hrot (x 0) (x 1) 1
    have h2 := hasDerivAt_φ_coord1 hφ (x 0) (x 1) 0
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, h10, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Sufficient Condition (`threshold → Quasiconvex`)**:
For all `|α| ≤ 1` and `γ ∈ ℝ` satisfying `3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`, the
divergence/curl-anisotropic Dacorogna–Marcellini quartic energy `anisoDM α γ` is Morrey
quasiconvex on `ℝ^{2×2}`. -/
theorem threshold_imp_quasiconvex_anisoDM
    {α γ : ℝ} (hα : |α| ≤ 1) (hbd : 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0) :
    Quasiconvex (anisoDM α γ) := by
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0] at hα hbd
    exact threshold_imp_quasiconvex_nonneg hα0 hα hbd
  · have hα_neg : α < 0 := lt_of_not_ge hα0
    set β := -α
    have hβ0 : 0 ≤ β := by linarith
    have hα_abs : |α| = β := abs_of_neg hα_neg
    rw [hα_abs] at hα hbd
    have hqc_β := threshold_imp_quasiconvex_nonneg hβ0 hα hbd
    intro A φ hφ hsupp
    have hα_eq : α = -β := by dsimp only [β]; ring
    rw [hα_eq, anisoDM_neg_alpha β γ A]
    have hstep := hqc_β (rot90 * A) (rotMap90 φ) (contDiff_rotMap90 hφ)
      (tsupport_rotMap90_subset hsupp)
    refine hstep.trans (le_of_eq ?_)
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [jac_rotMap90_eq hφ x, ← Matrix.mul_add, ← anisoDM_neg_alpha β γ (A + jac φ x)]
end HeatFlow

section ConeSeparation
/-- The `SO(2) × SO(2)`-invariant homogeneous quartic `P_iso(α, γ)` matching `anisoDM α γ` on all
trace-free matrices `{divTrace X = 0}`. -/
def anisoBoundaryIso (α γ : ℝ) (X : Mat2) : ℝ :=
  isotropicQuartic ((2 - α) ^ 2 / 4) (-(2 - α) * (α + γ)) (α * (α + 2 * γ)) X

/-- Exact algebraic decomposition of `anisoDM α γ` into the `SO(2) × SO(2)`-invariant quartic
`anisoBoundaryIso α γ` plus a remainder divisible by `divTrace X ^ 2`. -/
theorem anisoDM_eq_anisoBoundaryIso_add_rem (α γ : ℝ) (X : Mat2) :
    anisoDM α γ X = anisoBoundaryIso α γ X +
      (α / 2) * divTrace X ^ 2 *
        ((2 - γ) * divTrace X ^ 2 + (2 - 2 * α - γ) * curlSkew X ^ 2 +
          (2 + γ) * shearNormSq X) := by
  simp only [anisoDM, anisoBoundaryIso, isotropicQuartic, anisoQuad, divTrace, curlSkew,
    shearNormSq, frobNormSq, Matrix.det_fin_two]
  ring

private lemma quartic_coeffs_zero_of_forall {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (h : ∀ u : ℝ, c₄ * u ^ 4 + c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀ = 0) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def critAu (γ u : ℝ) : Mat2 :=
  !![γ ^ 2 * (1 - u ^ 2),
     γ ^ 2 * (2 * u) - (γ + 2) ^ 2 * (1 + u ^ 2) / 2;
     γ ^ 2 * (2 * u) + (γ + 2) ^ 2 * (1 + u ^ 2) / 2,
     -γ ^ 2 * (1 - u ^ 2)]

private def critQ4 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -(2 * a₀₀ * b₀₀ * γ ^ 2 - a₀₀ * b₀₁ * γ ^ 2 + 4 * a₀₀ * b₀₁ * γ +
    4 * a₀₀ * b₀₁ - a₀₀ * b₁₁ * γ ^ 2 - 4 * a₀₀ * b₁₁ * γ - 4 * a₀₀ * b₁₁ +
    a₀₁ * b₀₀ * γ ^ 2 - 4 * a₀₁ * b₀₀ * γ - 4 * a₀₁ * b₀₀ - 2 * a₀₁ * b₀₁ * γ ^ 2 +
    8 * a₀₁ * b₀₁ * γ + 8 * a₀₁ * b₀₁ + a₀₁ * b₁₁ * γ ^ 2 - 4 * a₀₁ * b₁₁ * γ -
    4 * a₀₁ * b₁₁ - a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ -
    a₁₁ * b₀₁ * γ ^ 2 + 4 * a₁₁ * b₀₁ * γ + 4 * a₁₁ * b₀₁ + 2 * a₁₁ * b₁₁ * γ ^ 2) / 2

private def critQ3 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  4 * a₀₀ * b₀₁ * γ ^ 2 - a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ + 4 * a₀₁ * b₀₀ * γ ^ 2 - 4 * a₀₁ * b₁₁ * γ ^ 2 +
    a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ - 4 * a₁₁ * b₀₁ * γ ^ 2

private def critQ2 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  2 * a₀₀ * b₀₀ * γ ^ 2 - 3 * a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ - 14 * a₀₁ * b₀₁ * γ ^ 2 - 8 * a₀₁ * b₀₁ * γ - 8 * a₀₁ * b₀₁ -
    3 * a₁₁ * b₀₀ * γ ^ 2 + 4 * a₁₁ * b₀₀ * γ + 4 * a₁₁ * b₀₀ + 2 * a₁₁ * b₁₁ * γ ^ 2

private def critQ1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -4 * a₀₀ * b₀₁ * γ ^ 2 - a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ - 4 * a₀₁ * b₀₀ * γ ^ 2 + 4 * a₀₁ * b₁₁ * γ ^ 2 +
    a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ + 4 * a₁₁ * b₀₁ * γ ^ 2

private def critQ0 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -(2 * a₀₀ * b₀₀ * γ ^ 2 + a₀₀ * b₀₁ * γ ^ 2 - 4 * a₀₀ * b₀₁ * γ -
    4 * a₀₀ * b₀₁ - a₀₀ * b₁₁ * γ ^ 2 - 4 * a₀₀ * b₁₁ * γ - 4 * a₀₀ * b₁₁ -
    a₀₁ * b₀₀ * γ ^ 2 + 4 * a₀₁ * b₀₀ * γ + 4 * a₀₁ * b₀₀ - 2 * a₀₁ * b₀₁ * γ ^ 2 +
    8 * a₀₁ * b₀₁ * γ + 8 * a₀₁ * b₀₁ - a₀₁ * b₁₁ * γ ^ 2 + 4 * a₀₁ * b₁₁ * γ +
    4 * a₀₁ * b₁₁ - a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ +
    a₁₁ * b₀₁ * γ ^ 2 - 4 * a₁₁ * b₀₁ * γ - 4 * a₁₁ * b₀₁ + 2 * a₁₁ * b₁₁ * γ ^ 2) / 2

private lemma critQ3_add_Q1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ + critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      2 * (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₁₁ - a₁₁ * b₀₀) := by
  simp only [critQ3, critQ1]; ring

private lemma critQ3_sub_Q1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ - critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      8 * γ ^ 2 * (a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁) := by
  simp only [critQ3, critQ1]; ring

private lemma critQ0_sub_Q4 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ0 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ - critQ4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ04_mu (a₀₀ a₀₁ a₁₁ μ γ : ℝ) :
    -(critQ0 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ +
      critQ4 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ) =
      2 * μ * γ ^ 2 * (a₀₀ - a₁₁) ^ 2 +
        2 * μ * (4 + 4 * γ - γ ^ 2) * (a₀₁ ^ 2 - a₀₀ * a₁₁) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ2_mu_diag (a₁₁ a₀₁ μ γ : ℝ) :
    critQ2 a₁₁ a₀₁ a₁₁ (μ * a₁₁) (μ * a₀₁) (μ * a₁₁) γ =
      -16 * μ * γ ^ 2 * a₁₁ ^ 2 -
        2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * (a₀₁ ^ 2 - a₁₁ ^ 2) := by
  simp only [critQ2]; ring

private lemma critQ04_half_sub_mu (a₀₀ a₀₁ a₁₁ μ γ : ℝ) :
    (critQ0 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ +
      critQ4 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ) / 2 -
      μ * (a₀₀ * a₁₁ - a₀₁ ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) =
      -γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ0_iso (a₀₀ b₀₀ γ : ℝ) :
    critQ0 a₀₀ 0 a₀₀ b₀₀ 0 b₀₀ γ = a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) := by
  simp only [critQ0]; ring

private def critVecA (u : ℝ) : Fin 2 → ℝ := ![-1 - u, 1 - u]

private def critVecB (u : ℝ) : Fin 2 → ℝ := ![1 - u, 1 + u]

private def matBilin (Y : Mat2) (v w : Fin 2 → ℝ) : ℝ :=
  v 0 * (Y 0 0 * w 0 + Y 0 1 * w 1) + v 1 * (Y 1 0 * w 0 + Y 1 1 * w 1)

private def vecPerp (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

private def mulVecL (L : Mat2) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![L 0 0 * a 0 + L 0 1 * a 1, L 1 0 * a 0 + L 1 1 * a 1]

private def mulVecRT (R : Mat2) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![R 0 0 * b 0 + R 1 0 * b 1, R 0 1 * b 0 + R 1 1 * b 1]

private lemma rankOne_comp_mul (L R : Mat2) (a b : Fin 2 → ℝ) :
    L * rankOne a b * R = rankOne (mulVecL L a) (mulVecRT R b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rankOne, mulVecL, mulVecRT, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring

private lemma polyconvex_comp_rot90 {g : Mat2 → ℝ} (hg : Polyconvex g) :
    Polyconvex (fun X => g (rot90 * X)) := by
  rcases hg with ⟨G, hG, hgG⟩
  refine ⟨fun p => G (rot90 * p.1, p.2), ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro p₁ _ p₂ _ w₁ w₂ hw₁ hw₂ hw
    have hstep := hG.2 (Set.mem_univ (rot90 * p₁.1, p₁.2))
      (Set.mem_univ (rot90 * p₂.1, p₂.2)) hw₁ hw₂ hw
    have hlin : (rot90 * (w₁ • p₁.1 + w₂ • p₂.1), w₁ * p₁.2 + w₂ * p₂.2) =
        (w₁ • (rot90 * p₁.1, p₁.2) + w₂ • (rot90 * p₂.1, p₂.2)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Matrix.mul_add, Matrix.mul_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    simpa only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hlin]
      using hstep
  · intro X
    dsimp
    have hdet : (rot90 * X).det = X.det := by
      rw [Matrix.det_mul]
      have hr : rot90.det = 1 := by simp [rot90, Matrix.det_fin_two]
      rw [hr, one_mul]
    rw [hgG (rot90 * X), hdet]

private lemma isotropicQuartic_blocks_nonneg {c₁ c₂ c₃ : ℝ}
    (hq : RankOneConvex (isotropicQuartic c₁ c₂ c₃)) :
    (0 ≤ c₁) ∧
    (∀ p₀₁ p₁₀ : ℝ, 0 ≤ 2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀) ∧
    (∀ p₀₀ p₁₁ : ℝ, 0 ≤ 6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2) := by
  have hgen : ∀ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ,
      0 ≤ (2 * c₁ * (y₀₁ ^ 2 + y₁₀ ^ 2) - c₂ * y₀₁ * y₁₀) +
        (6 * c₁ * y₀₀ ^ 2 + 3 * c₂ * y₀₀ * y₁₁ + (2 * c₁ + c₃) * y₁₁ ^ 2) := by
    intro y₀₀ y₀₁ y₁₀ y₁₁
    let Y : Mat2 := !![y₀₀, y₀₁; y₁₀, y₁₁]
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have hcvx := hq Y e₀ e₀
    set d₄ : ℝ := c₁
    set d₃ : ℝ := 4 * c₁ * y₀₀ + c₂ * y₁₁
    set d₂ : ℝ := (2 * c₁ * (y₀₁ ^ 2 + y₁₀ ^ 2) - c₂ * y₀₁ * y₁₀) +
      (6 * c₁ * y₀₀ ^ 2 + 3 * c₂ * y₀₀ * y₁₁ + (2 * c₁ + c₃) * y₁₁ ^ 2)
    set d₁ : ℝ := 4 * c₁ * y₀₀ * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2) +
      2 * c₂ * y₀₀ * (y₀₀ * y₁₁ - y₀₁ * y₁₀) +
      c₂ * y₁₁ * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2) +
      2 * c₃ * y₁₁ * (y₀₀ * y₁₁ - y₀₁ * y₁₀)
    set d₀ : ℝ := isotropicQuartic c₁ c₂ c₃ Y
    have hexp : (fun t : ℝ => isotropicQuartic c₁ c₂ c₃ (Y + t • rankOne e₀ e₀)) =
        (fun t : ℝ => d₄ * t ^ 4 + d₃ * t ^ 3 + d₂ * t ^ 2 + d₁ * t + d₀) := by
      ext t
      simp only [isotropicQuartic, frobNormSq, Y, e₀, rankOne, d₄, d₃, d₂, d₁, d₀,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hcvx
    have h0 := hcvx 0
    dsimp [d₂] at h0
    linarith
  have hB1 : ∀ p₀₁ p₁₀ : ℝ, 0 ≤ 2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀ := by
    intro p₀₁ p₁₀; linarith [hgen 0 p₀₁ p₁₀ 0]
  have hB2 : ∀ p₀₀ p₁₁ : ℝ,
      0 ≤ 6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2 := by
    intro p₀₀ p₁₁; linarith [hgen p₀₀ 0 0 p₁₁]
  exact ⟨by linarith [hB1 1 0], hB1, hB2⟩

private def isoC2Orth (c₁ c₂ c₃ : ℝ) (Y : Mat2) (v w : Fin 2 → ℝ) : ℝ :=
  let p₀₀ := matBilin Y v w
  let p₁₁ := matBilin Y (vecPerp v) (vecPerp w)
  let p₀₁ := matBilin Y v (vecPerp w)
  let p₁₀ := matBilin Y (vecPerp v) w
  (2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀) +
    (6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2)

private lemma isotropicQuartic_even_diff (c₁ c₂ c₃ : ℝ) (Y : Mat2) (v w : Fin 2 → ℝ) (ε : ℝ) :
    (1 / 2 : ℝ) * (isotropicQuartic c₁ c₂ c₃ (Y + ε • rankOne v w) +
        isotropicQuartic c₁ c₂ c₃ (Y + (-ε) • rankOne v w)) -
      isotropicQuartic c₁ c₂ c₃ Y =
      isoC2Orth c₁ c₂ c₃ Y v w * ε ^ 2 + c₁ * frobNormSq (rankOne v w) ^ 2 * ε ^ 4 := by
  simp only [isotropicQuartic, frobNormSq, isoC2Orth, matBilin, vecPerp, rankOne,
    Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma anisoDM_crit_even_diff {α γ : ℝ}
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 = 0) (u ε : ℝ) :
    (1 / 2 : ℝ) * (anisoDM α γ (critAu γ u + ε • rankOne (critVecA u) (critVecB u)) +
        anisoDM α γ (critAu γ u + (-ε) • rankOne (critVecA u) (critVecB u))) -
      anisoDM α γ (critAu γ u) =
      4 * (α - 2) ^ 2 * (u ^ 2 + 1) ^ 4 * ε ^ 4 := by
  simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, critAu,
    critVecA, critVecB, rankOne, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination
    (u ^ 2 + 1) ^ 4 *
      (3 * α * γ ^ 3 + 18 * α * γ ^ 2 + 36 * α * γ + 24 * α +
        6 * γ ^ 3 - 8 * γ ^ 2 - 40 * γ - 32) * ε ^ 2 * hbd

private lemma matBilin_mul_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (mulVecL L a) (mulVecRT R b) =
      ((L 0 0 ^ 2 + L 1 0 ^ 2) * a 0 + (L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 1) *
        (A 0 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
         A 0 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) +
      ((L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 0 + (L 0 1 ^ 2 + L 1 1 ^ 2) * a 1) *
        (A 1 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
         A 1 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) := by
  simp only [matBilin, mulVecL, mulVecRT, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_perp_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (vecPerp (mulVecL L a)) (vecPerp (mulVecRT R b)) =
      L.det * R.det * matBilin A (vecPerp a) (vecPerp b) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_right_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (mulVecL L a) (vecPerp (mulVecRT R b)) =
      R.det *
        (((L 0 0 ^ 2 + L 1 0 ^ 2) * a 0 + (L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 1) *
          (A 0 0 * (-b 1) + A 0 1 * b 0) +
         ((L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 0 + (L 0 1 ^ 2 + L 1 1 ^ 2) * a 1) *
          (A 1 0 * (-b 1) + A 1 1 * b 0)) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_left_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (vecPerp (mulVecL L a)) (mulVecRT R b) =
      L.det *
        ((-a 1) *
          (A 0 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
           A 0 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) +
         a 0 *
          (A 1 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
           A 1 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1))) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma isotropicQuartic_comp_eq_smul_boundaryIso {α γ c₁ c₂ c₃ : ℝ} (L R : Mat2)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 = 0)
    (hq : RankOneConvex (isotropicQuartic c₁ c₂ c₃))
    (hvan : ∀ u : ℝ,
      isoC2Orth c₁ c₂ c₃ (L * critAu γ u * R)
        (mulVecL L (critVecA u)) (mulVecRT R (critVecB u)) = 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      ∀ X : Mat2, isotropicQuartic c₁ c₂ c₃ (L * X * R) = lam * anisoBoundaryIso α γ X := by
  obtain ⟨hc1_nn, hB1_nn, hB2_nn⟩ := isotropicQuartic_blocks_nonneg hq
  have h3g : 0 < 3 * γ ^ 2 + 4 * γ + 4 := by nlinarith
  have h4mg : 0 < 4 + 4 * γ - γ ^ 2 := by nlinarith
  obtain ⟨a₀₀, ha₀₀_def⟩ : ∃ x : ℝ, L 0 0 ^ 2 + L 1 0 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨a₀₁, ha₀₁_def⟩ : ∃ x : ℝ, L 0 0 * L 0 1 + L 1 0 * L 1 1 = x := ⟨_, rfl⟩
  obtain ⟨a₁₁, ha₁₁_def⟩ : ∃ x : ℝ, L 0 1 ^ 2 + L 1 1 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨b₀₀, hb₀₀_def⟩ : ∃ x : ℝ, R 0 0 ^ 2 + R 0 1 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨b₀₁, hb₀₁_def⟩ : ∃ x : ℝ, R 0 0 * R 1 0 + R 0 1 * R 1 1 = x := ⟨_, rfl⟩
  obtain ⟨b₁₁, hb₁₁_def⟩ : ∃ x : ℝ, R 1 0 ^ 2 + R 1 1 ^ 2 = x := ⟨_, rfl⟩
  have ha₀₀_nn : 0 ≤ a₀₀ := by rw [← ha₀₀_def]; positivity
  have ha₁₁_nn : 0 ≤ a₁₁ := by rw [← ha₁₁_def]; positivity
  have hb₀₀_nn : 0 ≤ b₀₀ := by rw [← hb₀₀_def]; positivity
  have hb₁₁_nn : 0 ≤ b₁₁ := by rw [← hb₁₁_def]; positivity
  have hdetL_sq : L.det ^ 2 = a₀₀ * a₁₁ - a₀₁ ^ 2 := by
    rw [← ha₀₀_def, ← ha₀₁_def, ← ha₁₁_def]; simp [Matrix.det_fin_two]; ring
  have hdetR_sq : R.det ^ 2 = b₀₀ * b₁₁ - b₀₁ ^ 2 := by
    rw [← hb₀₀_def, ← hb₀₁_def, ← hb₁₁_def]; simp [Matrix.det_fin_two]; ring
  let p₀₀_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (mulVecL L (critVecA u)) (mulVecRT R (critVecB u))
  let p₁₁_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (vecPerp (mulVecL L (critVecA u)))
      (vecPerp (mulVecRT R (critVecB u)))
  let p₀₁_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (mulVecL L (critVecA u)) (vecPerp (mulVecRT R (critVecB u)))
  let p₁₀_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (vecPerp (mulVecL L (critVecA u))) (mulVecRT R (critVecB u))
  have hB1_zero : ∀ u : ℝ, 2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u = 0 := by
    intro u
    have hv : (2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u) +
        (6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2) = 0 :=
      hvan u
    linarith [hB1_nn (p₀₁_fn u) (p₁₀_fn u), hB2_nn (p₀₀_fn u) (p₁₁_fn u)]
  have hB2_zero : ∀ u : ℝ,
      6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2 = 0 := by
    intro u
    have hv : (2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u) +
        (6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2) = 0 :=
      hvan u
    linarith [hB1_nn (p₀₁_fn u) (p₁₀_fn u), hB2_nn (p₀₀_fn u) (p₁₁_fn u)]
  have hp11_eq : ∀ u : ℝ,
      p₁₁_fn u = (u ^ 2 + 1) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) := by
    intro u
    dsimp [p₁₁_fn]
    rw [matBilin_perp_perp_LR]
    simp only [matBilin, vecPerp, critAu, critVecA, critVecB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp01_eq : ∀ u : ℝ,
      p₀₁_fn u = -(1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det *
        ((a₀₀ - a₁₁) * (u ^ 2 - 1) - 4 * a₀₁ * u) := by
    intro u
    dsimp [p₀₁_fn]
    rw [matBilin_right_perp_LR, ha₀₀_def, ha₀₁_def, ha₁₁_def]
    simp only [critAu, critVecA, critVecB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp10_eq : ∀ u : ℝ,
      p₁₀_fn u = (1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * L.det *
        ((b₀₀ - b₁₁) * (u ^ 2 - 1) - 4 * b₀₁ * u) := by
    intro u
    dsimp [p₁₀_fn]
    rw [matBilin_left_perp_LR, hb₀₀_def, hb₀₁_def, hb₁₁_def]
    simp only [critAu, critVecA, critVecB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  obtain ⟨q₄, hq₄_def⟩ : ∃ x : ℝ, critQ4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃_def⟩ : ∃ x : ℝ, critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂_def⟩ : ∃ x : ℝ, critQ2 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁_def⟩ : ∃ x : ℝ, critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀_def⟩ : ∃ x : ℝ, critQ0 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  have hp00_eq : ∀ u : ℝ, p₀₀_fn u = q₄ * u ^ 4 + q₃ * u ^ 3 + q₂ * u ^ 2 + q₁ * u + q₀ := by
    intro u
    dsimp [p₀₀_fn]
    rw [matBilin_mul_LR, ha₀₀_def, ha₀₁_def, ha₁₁_def, hb₀₀_def, hb₀₁_def, hb₁₁_def]
    rw [← hq₄_def, ← hq₃_def, ← hq₂_def, ← hq₁_def, ← hq₀_def]
    simp only [critQ4, critQ3, critQ2, critQ1, critQ0, critAu, critVecA, critVecB,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  by_cases hc1_eq : c₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hc2_eq : c₂ = 0 := by
      have h1 := hB1_nn 1 1
      have h2 := hB1_nn 1 (-1)
      rw [hc1_eq] at h1 h2
      linarith
    have hb20 := hB2_zero 0
    rw [hc1_eq, hc2_eq, hp11_eq 0] at hb20
    have hc3_dLR : c₃ * (L.det * R.det) ^ 2 = 0 := by
      have hsq_pos : 0 < (3 * γ ^ 2 + 4 * γ + 4) ^ 2 := sq_pos_of_pos h3g
      have hprod : (c₃ * (L.det * R.det) ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) ^ 2 = 0 := by
        linear_combination hb20
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsq_pos)
    have hdet3 : (L * X * R).det = L.det * R.det * X.det := by
      rw [Matrix.det_mul, Matrix.det_mul]; ring
    simp only [isotropicQuartic, hc1_eq, hc2_eq, hdet3]
    linear_combination X.det ^ 2 * hc3_dLR
  have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1_nn (Ne.symm hc1_eq)
  have hB2_disc : 0 ≤ 2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁) := by
    have htest := hB2_nn (-c₂) (4 * c₁)
    have hid : 6 * c₁ * (-c₂) ^ 2 + 3 * c₂ * (-c₂) * (4 * c₁) + (2 * c₁ + c₃) * (4 * c₁) ^ 2 =
        (16 * c₁ ^ 2) * (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at htest
    exact nonneg_of_mul_nonneg_right htest (by positivity : (0 : ℝ) < 16 * c₁ ^ 2)
  have hp00_prop : ∀ u : ℝ, p₀₀_fn u = -(c₂ / (4 * c₁)) * p₁₁_fn u := by
    intro u
    have hz := hB2_zero u
    have hid : 6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u +
        (2 * c₁ + c₃) * p₁₁_fn u ^ 2 =
        (6 * c₁) * (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 +
          (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn u ^ 2 := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at hz
    have hsq0 : (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 = 0 := by
      have hnn1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * c₁)
        (sq_nonneg (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u))
      have hnn2 := mul_nonneg hB2_disc (sq_nonneg (p₁₁_fn u))
      have hprod0 : (6 * c₁) * (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (by positivity : (0 : ℝ) < 6 * c₁))
    linarith [sq_eq_zero_iff.mp hsq0]
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ,
      x = -(c₂ / (4 * c₁)) * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) := ⟨_, rfl⟩
  have hpoly_zero : ∀ u : ℝ,
      (q₄ - κ) * u ^ 4 + q₃ * u ^ 3 + (q₂ - 2 * κ) * u ^ 2 + q₁ * u + (q₀ - κ) = 0 := by
    intro u
    have hp := hp00_prop u
    rw [hp00_eq u, hp11_eq u] at hp
    have hκ : -(c₂ / (4 * c₁)) * ((u ^ 2 + 1) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4)) =
        κ * u ^ 4 + 2 * κ * u ^ 2 + κ := by
      rw [hκ_def]; ring
    linarith
  obtain ⟨hq4, hq3, hq2, hq1, hq0⟩ := quartic_coeffs_zero_of_forall hpoly_zero
  by_cases hL0 : a₀₀ + a₁₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hL_entries : L 0 0 = 0 ∧ L 1 0 = 0 ∧ L 0 1 = 0 ∧ L 1 1 = 0 := by
      have hsum_sq : L 0 0 ^ 2 + L 1 0 ^ 2 + (L 0 1 ^ 2 + L 1 1 ^ 2) = 0 := by rw [ha₀₀_def, ha₁₁_def]; exact hL0
      have s1 := sq_nonneg (L 0 0)
      have s2 := sq_nonneg (L 1 0)
      have s3 := sq_nonneg (L 0 1)
      have s4 := sq_nonneg (L 1 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    have hLXR : L * X * R = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hL_entries.1, hL_entries.2.1,
          hL_entries.2.2.1, hL_entries.2.2.2]
    rw [hLXR]
    simp [isotropicQuartic, frobNormSq]
  by_cases hR0 : b₀₀ + b₁₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hR_entries : R 0 0 = 0 ∧ R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 1 1 = 0 := by
      have hsum_sq : R 0 0 ^ 2 + R 0 1 ^ 2 + (R 1 0 ^ 2 + R 1 1 ^ 2) = 0 := by rw [hb₀₀_def, hb₁₁_def]; exact hR0
      have s1 := sq_nonneg (R 0 0)
      have s2 := sq_nonneg (R 0 1)
      have s3 := sq_nonneg (R 1 0)
      have s4 := sq_nonneg (R 1 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    have hLXR : L * X * R = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hR_entries.1, hR_entries.2.1,
          hR_entries.2.2.1, hR_entries.2.2.2]
    rw [hLXR]
    simp [isotropicQuartic, frobNormSq]
  have ha_tr_pos : 0 < a₀₀ + a₁₁ :=
    lt_of_le_of_ne (add_nonneg ha₀₀_nn ha₁₁_nn) (Ne.symm hL0)
  have hb_tr_pos : 0 < b₀₀ + b₁₁ :=
    lt_of_le_of_ne (add_nonneg hb₀₀_nn hb₁₁_nn) (Ne.symm hR0)
  have he_diag : a₀₀ * b₁₁ = a₁₁ * b₀₀ := by
    have hsum : q₃ + q₁ = 2 * (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₁₁ - a₁₁ * b₀₀) :=
      by rw [← hq₃_def, ← hq₁_def]; exact critQ3_add_Q1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    rw [hq3, hq1, add_zero] at hsum
    have hne : 2 * (4 + 4 * γ - γ ^ 2) ≠ 0 := ne_of_gt (by linarith)
    linarith [(mul_eq_zero.mp hsum.symm).resolve_left hne]
  have he_off1 : a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁ = 0 := by
    have hdiff : q₃ - q₁ = 8 * γ ^ 2 * (a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁) :=
      by rw [← hq₃_def, ← hq₁_def]; exact critQ3_sub_Q1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    rw [hq3, hq1, sub_zero] at hdiff
    have hne : 8 * γ ^ 2 ≠ 0 := ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hγ0))
    exact (mul_eq_zero.mp hdiff.symm).resolve_left hne
  have he_off2 : a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁ = 0 := by
    have hdiff : q₀ - q₄ =
        (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁) :=
      by rw [← hq₀_def, ← hq₄_def]; exact critQ0_sub_Q4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    have h04 : q₀ - q₄ = 0 := by linarith
    rw [h04] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (ne_of_gt h4mg)
  obtain ⟨μ, hμ_def⟩ : ∃ x : ℝ, x = (b₀₀ + b₁₁) / (a₀₀ + a₁₁) := ⟨_, rfl⟩
  have hμ_pos : 0 < μ := by rw [hμ_def]; exact div_pos hb_tr_pos ha_tr_pos
  have hb00_μ : b₀₀ = μ * a₀₀ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hb11_μ : b₁₁ = μ * a₁₁ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hb01_μ : b₀₁ = μ * a₀₁ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hdLR_ne : L.det * R.det ≠ 0 := by
    intro hd0
    have hκ0 : κ = 0 := by
      rw [hκ_def]
      have : -(c₂ / (4 * c₁)) * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) =
          -(c₂ / (4 * c₁)) * (L.det * R.det) * (3 * γ ^ 2 + 4 * γ + 4) := by ring
      rw [this, hd0]; ring
    have hadet0 : a₀₀ * a₁₁ - a₀₁ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hd0 with hLd | hRd
      · linarith [hdetL_sq, sq_eq_zero_iff.mpr hLd]
      · have hbd0 : b₀₀ * b₁₁ - b₀₁ ^ 2 = 0 := by linarith [hdetR_sq, sq_eq_zero_iff.mpr hRd]
        rw [hb00_μ, hb11_μ, hb01_μ] at hbd0
        have hfac : μ ^ 2 * (a₀₀ * a₁₁ - a₀₁ ^ 2) = 0 := by linear_combination hbd0
        exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt (sq_pos_of_pos hμ_pos))
    have hsum04 : -(q₀ + q₄) = 2 * μ * γ ^ 2 * (a₀₀ - a₁₁) ^ 2 +
        2 * μ * (4 + 4 * γ - γ ^ 2) * (a₀₁ ^ 2 - a₀₀ * a₁₁) := by
      rw [← hq₀_def, ← hq₄_def]
      rw [hb00_μ, hb11_μ, hb01_μ]
      exact critQ04_mu a₀₀ a₀₁ a₁₁ μ γ
    have hq0_z : q₀ = 0 := by linarith
    have hq4_z : q₄ = 0 := by linarith
    have hq2_z : q₂ = 0 := by linarith
    rw [hq0_z, hq4_z] at hsum04
    have h2μγ_ne : 2 * μ * γ ^ 2 ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (by norm_num) hμ_pos) (sq_pos_of_pos hγ0))
    have ha_eq : a₀₀ = a₁₁ := by
      have hprod : (2 * μ * γ ^ 2) * (a₀₀ - a₁₁) ^ 2 = 0 := by
        linear_combination -hsum04 + 2 * μ * (4 + 4 * γ - γ ^ 2) * hadet0
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left h2μγ_ne)]
    have hc2_id : q₂ = -16 * μ * γ ^ 2 * a₁₁ ^ 2 -
        2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * (a₀₁ ^ 2 - a₁₁ ^ 2) := by
      rw [← hq₂_def, hb00_μ, hb11_μ, hb01_μ, ha_eq]
      exact critQ2_mu_diag a₁₁ a₀₁ μ γ
    rw [hq2_z] at hc2_id
    have ha11_0 : a₁₁ = 0 := by
      have hprod : (8 * (2 * μ * γ ^ 2)) * a₁₁ ^ 2 = 0 := by
        rw [ha_eq] at hadet0
        linear_combination hc2_id + 2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * hadet0
      have hne16 : 8 * (2 * μ * γ ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h2μγ_ne
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hne16)
    linarith [ha_tr_pos, ha_eq, ha11_0]
  have hLd_ne : L.det ≠ 0 := left_ne_zero_of_mul hdLR_ne
  have hRd_ne : R.det ≠ 0 := right_ne_zero_of_mul hdLR_ne
  have hadet_pos : 0 < a₀₀ * a₁₁ - a₀₁ ^ 2 := by
    rw [← hdetL_sq]; exact sq_pos_of_ne_zero hLd_ne
  obtain ⟨σ, hσ_def⟩ : ∃ x : ℝ, x = R.det / (μ * L.det) := ⟨_, rfl⟩
  have hσ_sq : σ ^ 2 = 1 := by
    rw [hσ_def]
    have hR2 : R.det ^ 2 = (μ * L.det) ^ 2 := by
      rw [hdetR_sq, mul_pow, hdetL_sq, hb00_μ, hb11_μ, hb01_μ]; ring
    have hden_ne : (μ * L.det) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (ne_of_gt hμ_pos) hLd_ne)
    rw [div_pow, hR2, div_self hden_ne]
  have hRd_σ : R.det = σ * μ * L.det := by
    rw [hσ_def]
    have hne : μ * L.det ≠ 0 := mul_ne_zero (ne_of_gt hμ_pos) hLd_ne
    field_simp
  have hp10_σ : ∀ u : ℝ, p₁₀_fn u = -σ * p₀₁_fn u := by
    intro u
    have hid : p₁₀_fn u - (-σ * p₀₁_fn u) =
        (1 - σ ^ 2) * ((1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * μ * L.det *
          ((a₀₀ - a₁₁) * (u ^ 2 - 1) - 4 * a₀₁ * u)) := by
      rw [hp10_eq u, hp01_eq u, hb00_μ, hb11_μ, hb01_μ, hRd_σ]; ring
    have h1mσ : 1 - σ ^ 2 = 0 := by linarith [hσ_sq]
    rw [h1mσ, zero_mul] at hid
    linarith
  have h4c1_ne : 4 * c₁ + σ * c₂ ≠ 0 := by
    intro h4eq
    have hc2_σ : c₂ = -4 * σ * c₁ := by
      have : σ * (4 * c₁ + σ * c₂) = 4 * σ * c₁ + σ ^ 2 * c₂ := by ring
      rw [h4eq, hσ_sq] at this; linarith
    have hκ_val : κ = μ * (a₀₀ * a₁₁ - a₀₁ ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) := by
      rw [hκ_def, hc2_σ, hRd_σ]
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      have h1 : -(-4 * σ * c₁ / (4 * c₁)) * L.det * (σ * μ * L.det) * (3 * γ ^ 2 + 4 * γ + 4) =
          σ ^ 2 * μ * L.det ^ 2 * (3 * γ ^ 2 + 4 * γ + 4) := by
        field_simp
      rw [h1, hσ_sq, hdetL_sq]; ring
    have hsum_neg : (q₀ + q₄) / 2 - κ =
        -γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) := by
      rw [hκ_val]
      rw [← hq₀_def, ← hq₄_def]
      rw [hb00_μ, hb11_μ, hb01_μ]
      exact critQ04_half_sub_mu a₀₀ a₀₁ a₁₁ μ γ
    have h0lhs : (q₀ + q₄) / 2 - κ = 0 := by linarith
    rw [h0lhs] at hsum_neg
    have hpos_rhs : 0 < γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) :=
      mul_pos (mul_pos (sq_pos_of_pos hγ0) hμ_pos)
        (by linarith [sq_nonneg (a₀₀ - a₁₁), hadet_pos])
    linarith
  have hp01_all0 : ∀ u : ℝ, p₀₁_fn u = 0 := by
    intro u
    have hb1u := hB1_zero u
    rw [hp10_σ u] at hb1u
    have hfac : 2 * c₁ * (p₀₁_fn u ^ 2 + (-σ * p₀₁_fn u) ^ 2) -
        c₂ * p₀₁_fn u * (-σ * p₀₁_fn u) =
        (2 * c₁ * (1 + σ ^ 2) + σ * c₂) * p₀₁_fn u ^ 2 := by ring
    rw [hfac, hσ_sq] at hb1u
    have hcoef_ne : 2 * c₁ * (1 + 1) + σ * c₂ ≠ 0 := by
      intro hc; apply h4c1_ne; linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hb1u).resolve_left hcoef_ne)
  have ha_eq : a₀₀ = a₁₁ := by
    have h0 := hp01_all0 0
    rw [hp01_eq 0] at h0
    have hfac_ne : -(1 / 2 : ℝ) * (0 ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det ≠ 0 :=
      mul_ne_zero (ne_of_lt (by linarith)) hRd_ne
    linarith [(mul_eq_zero.mp h0).resolve_left hfac_ne]
  have ha01_0 : a₀₁ = 0 := by
    have h1 := hp01_all0 1
    rw [hp01_eq 1, ha_eq] at h1
    have hfac_ne : -(1 / 2 : ℝ) * (1 ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det ≠ 0 :=
      mul_ne_zero (ne_of_lt (by linarith)) hRd_ne
    linarith [(mul_eq_zero.mp h1).resolve_left hfac_ne]
  have ha00_pos : 0 < a₀₀ := by linarith [ha_tr_pos, ha_eq]
  have hb00_pos : 0 < b₀₀ := by rw [hb00_μ]; exact mul_pos hμ_pos ha00_pos
  have hb_eq : b₀₀ = b₁₁ := by rw [hb00_μ, hb11_μ, ha_eq]
  have hb01_0 : b₀₁ = 0 := by rw [hb01_μ, ha01_0, mul_zero]
  have hdLR_val : L.det * R.det = σ * a₀₀ * b₀₀ := by
    rw [hRd_σ, hb00_μ]
    have hL2 : L.det ^ 2 = a₀₀ ^ 2 := by rw [hdetL_sq, ha_eq, ha01_0]; ring
    linear_combination σ * μ * hL2
  have hp00_0 : p₀₀_fn 0 = a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) := by
    have h0q : p₀₀_fn 0 = q₀ := by rw [hp00_eq 0]; ring
    rw [h0q]
    rw [← hq₀_def]
    rw [← ha_eq, ha01_0, ← hb_eq, hb01_0]
    exact critQ0_iso a₀₀ b₀₀ γ
  have hp11_0 : p₁₁_fn 0 = σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4) := by
    rw [hp11_eq 0]
    have : (0 ^ 2 + 1 : ℝ) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) =
        (L.det * R.det) * (3 * γ ^ 2 + 4 * γ + 4) := by ring
    rw [this, hdLR_val]
  have hp11_0_ne : p₁₁_fn 0 ≠ 0 := by
    rw [hp11_0]
    have hσ_ne : σ ≠ 0 := by intro hs; rw [hs] at hσ_sq; norm_num at hσ_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ_ne (ne_of_gt ha00_pos)) (ne_of_gt hb00_pos))
      (ne_of_gt h3g)
  have hc3_rel : 2 * c₁ + c₃ = 3 * c₂ ^ 2 / (8 * c₁) := by
    have hB2_at0 := hB2_zero 0
    have hid : 6 * c₁ * p₀₀_fn 0 ^ 2 + 3 * c₂ * p₀₀_fn 0 * p₁₁_fn 0 +
        (2 * c₁ + c₃) * p₁₁_fn 0 ^ 2 =
        6 * c₁ * (p₀₀_fn 0 + c₂ / (4 * c₁) * p₁₁_fn 0) ^ 2 +
          (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn 0 ^ 2 := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at hB2_at0
    have hrem0 : (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn 0 ^ 2 = 0 := by
      have hnn1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * c₁)
        (sq_nonneg (p₀₀_fn 0 + c₂ / (4 * c₁) * p₁₁_fn 0))
      have hnn2 := mul_nonneg hB2_disc (sq_nonneg (p₁₁_fn 0))
      linarith
    linarith [(mul_eq_zero.mp hrem0).resolve_right (pow_ne_zero 2 hp11_0_ne)]
  have hσc2_rel : σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4) = 4 * c₁ * (γ ^ 2 - 4 * γ - 4) := by
    have hp0 := hp00_prop 0
    rw [hp00_0, hp11_0] at hp0
    have hne_ab : a₀₀ * b₀₀ ≠ 0 := mul_ne_zero (ne_of_gt ha00_pos) (ne_of_gt hb00_pos)
    have hne_c1 : c₁ ≠ 0 := ne_of_gt hc1_pos
    have hp0' : 4 * c₁ * (-γ ^ 2 + 4 * γ + 4) + σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4) = 0 := by
      have hdiv : a₀₀ * b₀₀ * (4 * c₁ * (-γ ^ 2 + 4 * γ + 4) +
          σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4)) =
          4 * c₁ * (a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) -
            (-(c₂ / (4 * c₁)) * (σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4)))) := by
        field_simp; ring
      have hzero : 4 * c₁ * (a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) -
          (-(c₂ / (4 * c₁)) * (σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4)))) = 0 := by
        rw [← hp0]; ring
      rw [hzero] at hdiv
      exact (mul_eq_zero.mp hdiv).resolve_left hne_ab
    linarith
  have h2mα_pos : 0 < 2 - α := by linarith
  obtain ⟨lam, hlam_def⟩ : ∃ x : ℝ, x = 4 * c₁ * (a₀₀ * b₀₀) ^ 2 / (2 - α) ^ 2 := ⟨_, rfl⟩
  refine ⟨lam, by rw [hlam_def]; positivity, ?_⟩
  intro X
  have hfrob_LXR : frobNormSq (L * X * R) = a₀₀ * b₀₀ * frobNormSq X := by
    have hL : ∀ Y : Mat2, frobNormSq (L * Y) = a₀₀ * frobNormSq Y := by
      intro Y
      have h0 : L 0 0 ^ 2 + L 1 0 ^ 2 = a₀₀ := ha₀₀_def
      have h1 : L 0 1 ^ 2 + L 1 1 ^ 2 = a₀₀ := ha₁₁_def.trans ha_eq.symm
      have h2 : L 0 0 * L 0 1 + L 1 0 * L 1 1 = 0 := ha₀₁_def.trans ha01_0
      simp only [frobNormSq, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Y 0 0 ^ 2 + Y 0 1 ^ 2) * h0 + (Y 1 0 ^ 2 + Y 1 1 ^ 2) * h1 +
        2 * (Y 0 0 * Y 1 0 + Y 0 1 * Y 1 1) * h2
    have hR : ∀ Z : Mat2, frobNormSq (Z * R) = b₀₀ * frobNormSq Z := by
      intro Z
      have h0 : R 0 0 ^ 2 + R 0 1 ^ 2 = b₀₀ := hb₀₀_def
      have h1 : R 1 0 ^ 2 + R 1 1 ^ 2 = b₀₀ := hb₁₁_def.trans hb_eq.symm
      have h2 : R 0 0 * R 1 0 + R 0 1 * R 1 1 = 0 := hb₀₁_def.trans hb01_0
      simp only [frobNormSq, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Z 0 0 ^ 2 + Z 1 0 ^ 2) * h0 + (Z 0 1 ^ 2 + Z 1 1 ^ 2) * h1 +
        2 * (Z 0 0 * Z 0 1 + Z 1 0 * Z 1 1) * h2
    rw [hR (L * X), hL X]; ring
  have hdet_LXR : (L * X * R).det = σ * a₀₀ * b₀₀ * X.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have : L.det * X.det * R.det = (L.det * R.det) * X.det := by ring
    rw [this, hdLR_val]
  have h2mα_rel : 2 * (2 - α) * (γ + 2) = 3 * γ ^ 2 + 4 * γ + 4 := by
    linear_combination -hbd
  have hc2_match : σ * c₂ * (2 - α) = -4 * c₁ * (α + γ) := by
    have hgp2_ne : γ + 2 ≠ 0 := by linarith
    have hmul : (γ + 2) * (σ * c₂ * (2 - α) + 4 * c₁ * (α + γ)) = 0 := by
      linear_combination (1 / 2 : ℝ) * hσc2_rel +
        (σ * c₂ / 2) * h2mα_rel + 2 * c₁ * hbd
    linarith [(mul_eq_zero.mp hmul).resolve_left hgp2_ne]
  have hc3_match : c₃ * (2 - α) ^ 2 = 4 * c₁ * α * (α + 2 * γ) := by
    have hc1_ne : c₁ ≠ 0 := ne_of_gt hc1_pos
    have hc3_8 : 8 * c₁ * (2 * c₁ + c₃) = 3 * c₂ ^ 2 := by
      rw [hc3_rel]; field_simp
    have hsq_c2 : (σ * c₂ * (2 - α)) ^ 2 = (-4 * c₁ * (α + γ)) ^ 2 := by rw [hc2_match]
    have hmul : 8 * c₁ * (c₃ * (2 - α) ^ 2 - 4 * c₁ * α * (α + 2 * γ)) = 0 := by
      linear_combination (2 - α) ^ 2 * hc3_8 + 3 * hsq_c2 -
        3 * c₂ ^ 2 * (2 - α) ^ 2 * hσ_sq + 16 * c₁ ^ 2 * hbd
    have h8_ne : 8 * c₁ ≠ 0 := mul_ne_zero (by norm_num) hc1_ne
    linarith [(mul_eq_zero.mp hmul).resolve_left h8_ne]
  simp only [isotropicQuartic, anisoBoundaryIso, hfrob_LXR, hdet_LXR]
  rw [hlam_def]
  have h2m_ne : (2 - α) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h2mα_pos)
  have hscaled : (2 - α) ^ 2 * (c₁ * (a₀₀ * b₀₀ * frobNormSq X) ^ 2 +
      c₂ * (a₀₀ * b₀₀ * frobNormSq X) * (σ * a₀₀ * b₀₀ * X.det) +
      c₃ * (σ * a₀₀ * b₀₀ * X.det) ^ 2) =
      4 * c₁ * (a₀₀ * b₀₀) ^ 2 * ((2 - α) ^ 2 / 4 * frobNormSq X ^ 2 -
        (2 - α) * (α + γ) * frobNormSq X * X.det +
        α * (α + 2 * γ) * X.det ^ 2) := by
    linear_combination
      (a₀₀ * b₀₀) ^ 2 * (2 - α) * frobNormSq X * X.det * hc2_match +
      (a₀₀ * b₀₀) ^ 2 * X.det ^ 2 * hc3_match +
      c₃ * (a₀₀ * b₀₀) ^ 2 * (2 - α) ^ 2 * X.det ^ 2 * hσ_sq
  rw [div_mul_eq_mul_div, eq_div_iff h2m_ne, mul_comm _ ((2 - α) ^ 2)]
  linarith [hscaled]

/-- Cone Separation Theorem for Linear Matrix Pullbacks of Bi-Isotropic Quartics: for every
non-zero anisotropy `α ∈ (-1, 1) \ {0}`, the upper-boundary energy `anisoDM α (sharpGammaPlus α)`
cannot be written as any finite sum of linear matrix pullbacks `X ↦ L k * X * R k`
(`L k, R k ∈ ℝ^{2×2}`, singular or nonsingular) of rank-one convex `SO(2) × SO(2)`-invariant
homogeneous quartics plus a polyconvex function `g : ℝ^{2×2} → ℝ`. -/
theorem not_in_biGL2_isotropic_plus_polyconvex_cone_proof {α : ℝ} (hα : |α| < 1) (hα0 : α ≠ 0) :
    ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, anisoDM α (sharpGammaPlus α) X =
        (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X := by
  suffices hpos : ∀ {β : ℝ}, 0 < β → β < 1 →
      ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
        (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
        Polyconvex g ∧
        ∀ X : Mat2, anisoDM β (sharpGammaPlus β) X =
          (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X by
    rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · rintro ⟨m, c₁, c₂, c₃, L, R, g, hq, hg, hdecomp⟩
      have hβ0 : 0 < -α := by linarith
      have hβ1 : -α < 1 := by rw [abs_of_neg hlt] at hα; exact hα
      have hsg : sharpGammaPlus (-α) = sharpGammaPlus α := by
        simp only [sharpGammaPlus, abs_neg, neg_sq]
      refine hpos hβ0 hβ1 ⟨m, c₁, c₂, c₃, fun k => L k * rot90, R,
        fun X => g (rot90 * X), hq, polyconvex_comp_rot90 hg, ?_⟩
      intro X
      rw [hsg, anisoDM_neg_alpha, hdecomp (rot90 * X)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_assoc (L k) rot90 X]
    · exact False.elim (hα0 rfl)
    · have hα1 : α < 1 := by rw [abs_of_pos hgt] at hα; exact hα
      exact hpos hgt hα1
  intro β hβ0 hβ1 ⟨m, c₁, c₂, c₃, L, R, g, hq, hg, hdecomp⟩
  set γ : ℝ := sharpGammaPlus β
  obtain ⟨hgt_pc, hbd_abs⟩ :=
    one_sub_abs_lt_sharpGammaPlus (by rw [abs_of_pos hβ0]; exact hβ1 : |β| < 1)
  rw [abs_of_pos hβ0] at hgt_pc hbd_abs
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hvan_each : ∀ (k : Fin m) (u : ℝ),
      isoC2Orth (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
        (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) = 0 := by
    intro k₀ u
    let c2_k (k : Fin m) : ℝ :=
      isoC2Orth (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
        (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u))
    have hc2_nn : ∀ k : Fin m, 0 ≤ c2_k k := by
      intro k
      obtain ⟨_, hb1, hb2⟩ := isotropicQuartic_blocks_nonneg (hq k)
      dsimp [c2_k, isoC2Orth]
      linarith [hb1 (matBilin (L k * critAu γ u * R k) (mulVecL (L k) (critVecA u))
          (vecPerp (mulVecRT (R k) (critVecB u))))
        (matBilin (L k * critAu γ u * R k) (vecPerp (mulVecL (L k) (critVecA u)))
          (mulVecRT (R k) (critVecB u))),
        hb2 (matBilin (L k * critAu γ u * R k) (mulVecL (L k) (critVecA u))
          (mulVecRT (R k) (critVecB u)))
        (matBilin (L k * critAu γ u * R k) (vecPerp (mulVecL (L k) (critVecA u)))
          (vecPerp (mulVecRT (R k) (critVecB u))))]
    let d4_k (k : Fin m) : ℝ :=
      c₁ k * frobNormSq (rankOne (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u))) ^ 2
    have hsum_eps : ∀ ε : ℝ, 0 < ε →
        (∑ k : Fin m, c2_k k) * ε ^ 2 + (∑ k : Fin m, d4_k k) * ε ^ 4 ≤
          4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 * ε ^ 4 := by
      intro ε hε
      let X0 := critAu γ u
      let Xp := X0 + ε • rankOne (critVecA u) (critVecB u)
      let Xm := X0 + (-ε) • rankOne (critVecA u) (critVecB u)
      have han := anisoDM_crit_even_diff hbd_abs u ε
      have hg_rc := (Polyconvex.rankOneConvex hg) X0 (critVecA u) (critVecB u)
      have hg_mid := hg_rc.2 (Set.mem_univ ε) (Set.mem_univ (-ε))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hg_mid
      have hmid0 : (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * (-ε) = 0 := by ring
      rw [hmid0, zero_smul, add_zero] at hg_mid
      have hfk : ∀ k : Fin m,
          (1 / 2 : ℝ) * (isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k) +
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) -
            isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k) =
          c2_k k * ε ^ 2 + d4_k k * ε ^ 4 := by
        intro k
        have hlin : ∀ t : ℝ, L k * (X0 + t • rankOne (critVecA u) (critVecB u)) * R k =
            L k * X0 * R k +
              t • rankOne (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) := by
          intro t
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rankOne_comp_mul]
        dsimp [Xp, Xm, c2_k, d4_k, X0]
        rw [hlin ε, hlin (-ε)]
        exact isotropicQuartic_even_diff (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
          (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) ε
      have htot : (1 / 2 : ℝ) * (anisoDM β γ Xp + anisoDM β γ Xm) - anisoDM β γ X0 =
          (∑ k : Fin m, (c2_k k * ε ^ 2 + d4_k k * ε ^ 4)) +
            ((1 / 2 : ℝ) * (g Xp + g Xm) - g X0) := by
        rw [hdecomp Xp, hdecomp Xm, hdecomp X0]
        have hsum_lin : (1 / 2 : ℝ) *
            (((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k)) + g Xp) +
             ((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) + g Xm)) -
            ((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k)) + g X0) =
            (∑ k : Fin m, ((1 / 2 : ℝ) * (isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k) +
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) -
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k))) +
            ((1 / 2 : ℝ) * (g Xp + g Xm) - g X0) := by
          have halg : ∀ (S₁ S₂ S₀ g₁ g₂ g₀ : ℝ),
              (1 / 2 : ℝ) * ((S₁ + g₁) + (S₂ + g₂)) - (S₀ + g₀) =
                ((1 / 2 : ℝ) * (S₁ + S₂) - S₀) + ((1 / 2 : ℝ) * (g₁ + g₂) - g₀) := by
            intros; ring
          rw [halg, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hsum_lin]
        congr 1
        exact Finset.sum_congr rfl fun k _ => hfk k
      have hdistrib : (∑ k : Fin m, (c2_k k * ε ^ 2 + d4_k k * ε ^ 4)) =
          (∑ k : Fin m, c2_k k) * ε ^ 2 + (∑ k : Fin m, d4_k k) * ε ^ 4 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change (1 / 2 : ℝ) * (anisoDM β γ Xp + anisoDM β γ Xm) - anisoDM β γ X0 = _ at han
      change g X0 ≤ (1 / 2 : ℝ) * g Xp + (1 / 2 : ℝ) * g Xm at hg_mid
      linarith
    have hsum_zero : (∑ k : Fin m, c2_k k) = 0 := by
      have hsum_nn : 0 ≤ ∑ k : Fin m, c2_k k := Finset.sum_nonneg fun k _ => hc2_nn k
      by_contra hne
      have hgt0 : 0 < ∑ k : Fin m, c2_k k := lt_of_le_of_ne hsum_nn (Ne.symm hne)
      set M : ℝ := |4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k| + 1
      have hMp : 0 < M := by dsimp [M]; positivity
      set ε : ℝ := Real.sqrt ((∑ k : Fin m, c2_k k) / (2 * M))
      have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hgt0 (by positivity))
      have hε2 : ε ^ 2 = (∑ k : Fin m, c2_k k) / (2 * M) :=
        Real.sq_sqrt (le_of_lt (div_pos hgt0 (by positivity)))
      have hbd_e := hsum_eps ε hε
      have hle_M : 4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - (∑ k : Fin m, d4_k k) ≤ M := by
        dsimp [M]
        linarith [le_abs_self (4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k)]
      have hdiv_e2 : (∑ k : Fin m, c2_k k) ≤
          (4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k) * ε ^ 2 := by
        have h1 : 0 ≤ ((4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k) * ε ^ 2 -
            (∑ k : Fin m, c2_k k)) * ε ^ 2 := by linarith
        linarith [nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hε)]
      have hMe : M * ε ^ 2 = (∑ k : Fin m, c2_k k) / 2 := by
        rw [hε2]
        have hMne : M ≠ 0 := ne_of_gt hMp
        field_simp
      nlinarith [sq_pos_of_pos hε]
    have hk_le : c2_k k₀ ≤ ∑ k : Fin m, c2_k k :=
      Finset.single_le_sum (fun k _ => hc2_nn k) (Finset.mem_univ k₀)
    linarith [hc2_nn k₀]
  have hrig : ∀ k : Fin m, ∃ lam : ℝ, 0 ≤ lam ∧
      ∀ X : Mat2, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) =
        lam * anisoBoundaryIso β γ X := fun k =>
    isotropicQuartic_comp_eq_smul_boundaryIso (L k) (R k) hβ0 hβ1 hγ0 hbd_abs (hq k) (hvan_each k)
  choose lam hlam_nn hlam_eq using hrig
  set Λ : ℝ := ∑ k : Fin m, lam k
  have hg_eq : ∀ X : Mat2, g X = anisoDM β γ X - Λ * anisoBoundaryIso β γ X := by
    intro X
    have hd := hdecomp X
    have hsum_lam : (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) =
        Λ * anisoBoundaryIso β γ X := by
      simp_rw [hlam_eq]
      rw [← Finset.sum_mul]
    linarith
  have hg_tf : ∀ X : Mat2, divTrace X = 0 → g X = (1 - Λ) * anisoDM β γ X := by
    intro X htf
    rw [hg_eq X, anisoDM_eq_anisoBoundaryIso_add_rem β γ X, htf]
    ring
  rcases lt_trichotomy Λ 1 with hlt1 | hΛ1 | hgt1
  · rcases hg with ⟨G, hG, hgG⟩
    have hg0 : G (0, 0) = 0 := by
      have h0 := hgG 0
      have hd0 : (0 : Mat2).det = 0 := by simp
      have htf0 : divTrace 0 = 0 := by simp [divTrace]
      have han0 : anisoDM β γ 0 = 0 := by simp [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq]
      rw [hd0, hg_tf 0 htf0, han0, mul_zero] at h0
      exact h0.symm
    have hG_pair : ∀ Z : Mat2, divTrace Z = 0 → G (0, Z.det) ≤ (1 - Λ) * anisoDM β γ Z := by
      intro Z htfZ
      have htf_neg : divTrace (-Z) = 0 := by
        simp only [divTrace, Matrix.neg_apply] at htfZ ⊢; linarith
      have han_ev : anisoDM β γ (-Z) = anisoDM β γ Z := by
        simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, Matrix.det_fin_two,
          Matrix.neg_apply]; ring
      have hdet_ev : (-Z).det = Z.det := by simp [Matrix.det_fin_two]
      have hmid := hG.2 (Set.mem_univ (Z, Z.det)) (Set.mem_univ (-Z, (-Z).det))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpt : (1 / 2 : ℝ) • (Z, Z.det) + (1 / 2 : ℝ) • (-Z, (-Z).det) = (0, Z.det) := by
        rw [hdet_ev]
        refine Prod.ext ?_ ?_
        · ext i j; simp
        · simp; ring
      rw [hpt, ← hgG Z, ← hgG (-Z), hg_tf Z htfZ, hg_tf (-Z) htf_neg, han_ev] at hmid
      simp only [smul_eq_mul] at hmid
      linarith
    have hZp_tf : divTrace rot90 = 0 := by simp [divTrace, rot90]
    have hZp_det : rot90.det = 1 := by simp [rot90, Matrix.det_fin_two]
    have hZp_val : (1 - Λ) * anisoDM β γ rot90 < 0 := by
      have hfJ : anisoDM β γ rot90 = 4 * (1 - β) * (1 - β - γ) := by
        simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      rw [hfJ]
      have h1 : 0 < 1 - Λ := by linarith
      have h2 : 0 < 4 * (1 - β) := by linarith
      have h3 : 1 - β - γ < 0 := by linarith
      have h12 : 0 < (1 - Λ) * (4 * (1 - β)) := mul_pos h1 h2
      linarith [mul_neg_of_pos_of_neg h12 h3]
    set vJ : ℝ := (1 - Λ) * anisoDM β γ rot90
    set M : ℝ := |(1 - Λ) * 4 * (1 + γ)| + 1
    have hMp : 0 < M := by dsimp [M]; positivity
    set t : ℝ := Real.sqrt (-vJ / (2 * M))
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by dsimp [vJ]; linarith) (by positivity))
    have ht2 : t ^ 2 = -vJ / (2 * M) :=
      Real.sq_sqrt (le_of_lt (div_pos (by dsimp [vJ]; linarith) (by positivity)))
    have hZn_tf : divTrace (t • diagRefl) = 0 := by simp [divTrace, diagRefl]
    have hZn_det : (t • diagRefl).det = -(t ^ 2) := by
      simp [diagRefl, Matrix.det_fin_two]; ring
    have hZn_val : (1 - Λ) * anisoDM β γ (t • diagRefl) = (1 - Λ) * 4 * (1 + γ) * t ^ 4 := by
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, diagRefl,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    set w₁ : ℝ := t ^ 2 / (1 + t ^ 2)
    set w₂ : ℝ := 1 / (1 + t ^ 2)
    have hcvx := hG.2 (Set.mem_univ ((0 : Mat2), rot90.det))
      (Set.mem_univ ((0 : Mat2), (t • diagRefl).det)) (by positivity : 0 ≤ w₁)
      (by positivity : 0 ≤ w₂) (by dsimp [w₁, w₂]; field_simp; ring)
    have hzero : w₁ • ((0 : Mat2), rot90.det) + w₂ • ((0 : Mat2), (t • diagRefl).det) = (0, 0) := by
      rw [hZp_det, hZn_det]
      refine Prod.ext (by simp) ?_
      dsimp [w₁, w₂]; simp; field_simp; ring
    rw [hzero, hg0] at hcvx
    simp only [smul_eq_mul] at hcvx
    have hle1 : 0 ≤ w₁ * vJ + w₂ * ((1 - Λ) * 4 * (1 + γ) * t ^ 4) := by
      have hp1 := hG_pair rot90 hZp_tf
      have hp2 := hG_pair (t • diagRefl) hZn_tf
      rw [hZn_val] at hp2
      dsimp [vJ]
      nlinarith [show 0 ≤ w₁ by positivity, show 0 ≤ w₂ by positivity]
    have hmul := mul_nonneg hle1 (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
    have hsimp : (w₁ * vJ + w₂ * ((1 - Λ) * 4 * (1 + γ) * t ^ 4)) * (1 + t ^ 2) =
        t ^ 2 * (vJ + (1 - Λ) * 4 * (1 + γ) * t ^ 2) := by
      dsimp [w₁, w₂]; field_simp
    rw [hsimp] at hmul
    have hinner : 0 ≤ vJ + (1 - Λ) * 4 * (1 + γ) * t ^ 2 :=
      nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos ht)
    have hbdM : (1 - Λ) * 4 * (1 + γ) ≤ M := by
      dsimp [M]; linarith [le_abs_self ((1 - Λ) * 4 * (1 + γ))]
    have hMt2 : M * t ^ 2 = -vJ / 2 := by
      rw [ht2]
      have hMne : M ≠ 0 := ne_of_gt hMp
      field_simp
    nlinarith [sq_pos_of_pos ht, hZp_val]
  · have hg_rc := Polyconvex.rankOneConvex hg
    let A_st : Mat2 := !![(-4 : ℝ), -6; 6, 9]
    let a_st : Fin 2 → ℝ := ![3, -2]
    let b_st : Fin 2 → ℝ := ![3, 2]
    have hline := hg_rc A_st a_st b_st
    set r₄ : ℝ := 50 * β * (169 - 72 * β)
    set r₃ : ℝ := 1250 * β * (2 - γ)
    set r₂ : ℝ := 100 * β * (72 * β - 25 * γ - 119)
    set r₁ : ℝ := 1250 * β * (2 - γ)
    set r₀ : ℝ := 50 * β * (169 - 72 * β)
    have hexp : (fun t : ℝ => g (A_st + t • rankOne a_st b_st)) =
        (fun t : ℝ => r₄ * t ^ 4 + r₃ * t ^ 3 + r₂ * t ^ 2 + r₁ * t + r₀) := by
      ext t
      rw [hg_eq, hΛ1, one_mul, anisoDM_eq_anisoBoundaryIso_add_rem]
      simp only [A_st, a_st, b_st, rankOne, divTrace, curlSkew, shearNormSq,
        r₄, r₃, r₂, r₁, r₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hline
    have h0 := hline 0
    dsimp [r₂] at h0
    nlinarith [hβ0, hβ1, hγ0]
  · have hg_rc := Polyconvex.rankOneConvex hg
    let a₀ : Fin 2 → ℝ := ![-1, 1]
    let b₀ : Fin 2 → ℝ := ![1, 1]
    have hline := hg_rc 0 a₀ b₀
    have hmid := hline.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, zero_add] at hmid
    have h0_comb : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0 := by ring
    rw [h0_comb, zero_smul] at hmid
    have htf_t : ∀ t : ℝ, divTrace (t • rankOne a₀ b₀) = 0 := by
      intro t
      simp only [divTrace, a₀, b₀, rankOne, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hg_0 : g 0 = 0 := by
      rw [hg_tf 0 (by simp [divTrace])]
      simp [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq]
    have hg_1 : g ((1 : ℝ) • rankOne a₀ b₀) = (1 - Λ) * 4 * (2 - β) ^ 2 := by
      rw [hg_tf _ (htf_t 1)]
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, a₀, b₀, rankOne,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hg_m1 : g ((-1 : ℝ) • rankOne a₀ b₀) = (1 - Λ) * 4 * (2 - β) ^ 2 := by
      rw [hg_tf _ (htf_t (-1))]
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, a₀, b₀, rankOne,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hg_0, hg_1, hg_m1] at hmid
    have h2mb : 0 < (2 - β) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
end ConeSeparation

section AnisotropicClaims

public theorem rankOneConvex_anisoDM_iff_proof : Claim.rankOneConvex_anisoDM_iff :=
  fun {_} hα γ =>
    ⟨rankOneConvex_anisoDM_imp_threshold hα, fun hbd =>
      Quasiconvex.rankOneConvex (continuous_anisoDM _ γ)
        (threshold_imp_quasiconvex_anisoDM hα hbd)⟩

public theorem quasiconvex_anisoDM_iff_proof : Claim.quasiconvex_anisoDM_iff :=
  fun {_} hα γ =>
    ⟨fun hqc => rankOneConvex_anisoDM_imp_threshold hα
      (Quasiconvex.rankOneConvex (continuous_anisoDM _ γ) hqc),
     threshold_imp_quasiconvex_anisoDM hα⟩

public theorem quasiconvex_anisoDM_iff_rankOneConvex_proof :
    Claim.quasiconvex_anisoDM_iff_rankOneConvex :=
  fun {_} hα γ =>
    (quasiconvex_anisoDM_iff_proof hα γ).trans (rankOneConvex_anisoDM_iff_proof hα γ).symm

public theorem quasiconvex_not_polyconvex_at_sharp_boundary_proof :
    Claim.quasiconvex_not_polyconvex_at_sharp_boundary := by
  intro α hα
  obtain ⟨hgt, heq⟩ := one_sub_abs_lt_sharpGammaPlus hα
  have hle : |α| ≤ 1 := le_of_lt hα
  exact ⟨(quasiconvex_anisoDM_iff_proof hle _).mpr (le_of_eq heq),
    (rankOneConvex_anisoDM_iff_proof hle _).mpr (le_of_eq heq),
    not_polyconvex_anisoDM hle (Or.inl hgt)⟩

public theorem not_in_biGL2_isotropic_plus_polyconvex_cone_claim_proof :
    Claim.not_in_biGL2_isotropic_plus_polyconvex_cone :=
  fun {_} hα hα0 => not_in_biGL2_isotropic_plus_polyconvex_cone_proof hα hα0

end AnisotropicClaims

end TruthMines.Analysis.PlanarQuasiconvexQuartics
