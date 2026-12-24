module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Rank-One Convexity and Quasiconvexity Equivalence for the Two-Parameter Anisotropic Chiral Dacorogna–Marcellini Energy on `ℝ^{2×2}`

This module extends the classical one-parameter isotropic Dacorogna–Marcellini / Alibert–Dacorogna /
Bruno–Pasqualotto theorem (`arXiv:2608.06367`, Theorem 1) from `SO(2) × SO(2)`-invariant planar
quartics (`α = 0`) to the two-parameter physical-`O(2)`-isotropic, chiral/divergence-curl
anisotropic quartic family on `ℝ^{2×2}`:
`P_{α, γ}(X) = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`,
where `Q_α(X) = (1 + α) (X₀₀ + X₁₁)² + (1 - α) (X₁₀ - X₀₁)² + (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`.

For `α ≠ 0`, `P_{α, γ}` is invariant under simultaneous planar `O(2)` conjugation `X ↦ Q X Qᵀ`
(physical frame isotropy for planar vector fields `u : ℝ² → ℝ²`, weighting `(div u)²` and
`(curl u)²` asymmetrically by `1 ± α`), while strictly breaking independent two-sided
`SO(2) × SO(2)` invariance (`anisoDM_not_biSO2_invariant`, proved below).

## Main Theorems

1. **Sharp Two-Parameter Equivalence (`quasiconvex_anisoDM_iff_rankOneConvex` and
   `quasiconvex_anisoDM_iff`):**
   For every `α ∈ [-1, 1]` and every `γ ∈ ℝ`,
   `Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) ↔ 3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`.
   At `α = 0` (`anisoDM_zero`, proved below), `anisoDM 0 γ X = ‖X‖_F² (‖X‖_F² - 2 γ det X)` and the
   criterion reduces to `3 γ² ≤ 4` (`|γ| ≤ 2 / √3`, `arXiv:2608.06367` Theorem 1). For `α ≠ 0`, the
   sharp rank-one convexity and quasiconvexity interval `γ ∈ [γ_RC⁻(α), γ_RC⁺(α)]` with
   `γ_RC^±(α) = (-|α| ± √(α² - 12 |α| + 12)) / 3` is strictly asymmetric in `±γ`.

2. **Sharp Non-Polyconvex Quasiconvex Regime (`not_polyconvex_anisoDM`, proved unconditionally
   below, and `quasiconvex_not_polyconvex_at_sharp_boundary`):**
   Whenever `|α| ≤ 1` and either `1 - |α| < γ` or `γ < -1`, `anisoDM α γ` is not polyconvex. Since
   `1 - |α| < γ_RC⁺(α)` strictly for every `α ∈ (-1, 1)`, every anisotropy `α ∈ (-1, 1)` admits a
   non-empty interval `(1 - |α|, γ_RC⁺(α)]` of quasiconvex, non-polyconvex energies reaching the
   exact rank-one convexity boundary.

3. **Strict Separation from the `GL(2) × GL(2)`-Orbit Cone of Isotropic Quartics Plus Polyconvex
   Functions (`not_in_biGL2_isotropic_plus_polyconvex_cone`):**
   For every `α ∈ (-1, 1)` with `α ≠ 0`, at the sharp boundary `γ = γ_RC⁺(α)`, `anisoDM α γ` cannot
   be decomposed as `∑ k, q_k (L_k * X * R_k) + g X` for any finite family of rank-one convex
   `SO(2) × SO(2)`-invariant homogeneous quartics `q_k`, matrices `L_k, R_k ∈ ℝ^{2×2}`, and
   polyconvex `g : ℝ^{2×2} → ℝ`.

Note on definitions: `Quasiconvex` is Morrey's integral condition (1952) against `C¹` test maps
compactly supported in the open unit square `(0, 1)²` (equivalent to Lipschitz test maps for
continuous integrands, and unrelated to Mathlib's `QuasiconvexOn` sublevel-set predicate).
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory Set

namespace TruthMines.MorreyAnisotropicDM

/-- Real `2 × 2` matrices `ℝ^{2×2}`. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The open unit square `(0, 1)² ⊆ ℝ²`. -/
def unitSquare : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1

/-- Spatial Jacobian matrix `(∂ⱼ φᵢ(x))` of a planar map `φ : ℝ² → ℝ²`. -/
def jac (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i

/-- Rank-one matrix `a ⊗ b` with `(i, j)`-entry `a i * b j`. -/
def rankOne (a b : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j => a i * b j

/-- Morrey quasiconvexity on `ℝ^{2×2}`, tested against `C¹` maps `φ : ℝ² → ℝ²` whose topological
support lies in `(0, 1)²` (note `tsupport φ ⊆ unitSquare` implies compact support). -/
def Quasiconvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → tsupport φ ⊆ unitSquare →
      f A ≤ ∫ x in unitSquare, f (A + jac φ x)

/-- Rank-one convexity on `ℝ^{2×2}`: convexity along every rank-one line `t ↦ A + t (a ⊗ b)`. -/
def RankOneConvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ (fun t : ℝ => f (A + t • rankOne a b))

/-- Ball polyconvexity on `ℝ^{2×2}`: representation as a convex function of `(X, det X)` on
`ℝ^{2×2} × ℝ` (note `conv {(X, det X)} = ℝ^{2×2} × ℝ`). -/
def Polyconvex (f : Mat2 → ℝ) : Prop :=
  ∃ g : Mat2 × ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ X : Mat2, f X = g (X, X.det)

/-- Planar divergence coordinate `d(X) = Tr X = X₀₀ + X₁₁`. -/
def divTrace (X : Mat2) : ℝ := X 0 0 + X 1 1

/-- Planar curl coordinate `ω(X) = X₁₀ - X₀₁`. -/
def curlSkew (X : Mat2) : ℝ := X 1 0 - X 0 1

/-- Traceless symmetric shear squared norm `|ζ(X)|² = (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`. -/
def shearNormSq (X : Mat2) : ℝ := (X 0 0 - X 1 1) ^ 2 + (X 0 1 + X 1 0) ^ 2

/-- Squared Frobenius norm `‖X‖_F² = ∑_{i, j} X_{i j}²`. -/
def frobNormSq (X : Mat2) : ℝ := X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2

/-- Anisotropic physical-`O(2)`-invariant quadratic form
`Q_α(X) = (1 + α) d(X)² + (1 - α) ω(X)² + |ζ(X)|²`. -/
def anisoQuad (α : ℝ) (X : Mat2) : ℝ :=
  (1 + α) * divTrace X ^ 2 + (1 - α) * curlSkew X ^ 2 + shearNormSq X

/-- The two-parameter anisotropic chiral Dacorogna–Marcellini quartic energy on `ℝ^{2×2}`:
`P_{α, γ}(X) = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`. -/
def anisoDM (α γ : ℝ) (X : Mat2) : ℝ :=
  (1 / 4 : ℝ) * anisoQuad α X * (anisoQuad α X - 4 * γ * X.det)

/-- Sharp upper rank-one convexity and quasiconvexity threshold
`γ_RC⁺(α) = (-|α| + √(α² - 12 |α| + 12)) / 3` for `|α| ≤ 1`. -/
def sharpGammaPlus (α : ℝ) : ℝ :=
  (-|α| + Real.sqrt (α ^ 2 - 12 * |α| + 12)) / 3

/-- Quarter-turn planar rotation matrix `J ∈ SO(2)`. -/
def rot90 : Mat2 := !![(0 : ℝ), -1; 1, 0]

/-- Explicit `2 × 2` identity matrix `I₂`. -/
def idMat : Mat2 := !![(1 : ℝ), 0; 0, 1]

/-- Traceless reflection matrix `diag(1, -1)`. -/
def diagRefl : Mat2 := !![(1 : ℝ), 0; 0, -1]

/-- At `α = 0`, `anisoDM 0 γ` coincides identically with the classical isotropic
Dacorogna–Marcellini energy `‖X‖_F² (‖X‖_F² - 2 γ det X)`. -/
theorem anisoDM_zero (γ : ℝ) (X : Mat2) :
    anisoDM 0 γ X = frobNormSq X * (frobNormSq X - 2 * γ * X.det) := by
  simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, frobNormSq, Matrix.det_fin_two]
  ring

/-- Exact chiral duality: flipping `α ↦ -α` is induced by left multiplication by `rot90 ∈ SO(2)`,
which swaps `divTrace` and `curlSkew` while preserving `det`. -/
theorem anisoDM_neg_alpha (α γ : ℝ) (X : Mat2) :
    anisoDM (-α) γ X = anisoDM α γ (rot90 * X) := by
  simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Physical planar `O(2)`-isotropy: for every orthogonal matrix `Q ∈ O(2)`, `anisoDM α γ` is
invariant under simultaneous frame conjugation `X ↦ Q X Qᵀ`. -/
theorem anisoDM_conj_orthogonal (α γ : ℝ) (Q X : Mat2)
    (hQ₁ : Q * Q.transpose = 1) (hQ₂ : Q.transpose * Q = 1) :
    anisoDM α γ (Q * X * Q.transpose) = anisoDM α γ X := by
  have h1 : Q 0 0 ^ 2 + Q 0 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ₁ 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h2 : Q 1 0 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ₁ 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h3 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
    have h := congr_fun (congr_fun hQ₁ 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h4 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ₂ 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h5 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hQ₂ 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have h6 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
    have h := congr_fun (congr_fun hQ₂ 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
  have hdet : (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2 = 1 := by
    calc (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) ^ 2
        = (Q 0 0 ^ 2 + Q 0 1 ^ 2) * (Q 1 0 ^ 2 + Q 1 1 ^ 2) -
            (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1) ^ 2 := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  have hd : divTrace (Q * X * Q.transpose) = divTrace X := by
    simp only [divTrace, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    linear_combination (X 0 0) * h4 + (X 1 1) * h5 + (X 0 1 + X 1 0) * h6
  have hw : curlSkew (Q * X * Q.transpose) ^ 2 = curlSkew X ^ 2 := by
    have hcw : curlSkew (Q * X * Q.transpose) =
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * curlSkew X := by
      simp only [curlSkew, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [hcw, mul_pow, hdet, one_mul]
  have hfl : ∀ Y : Mat2, frobNormSq (Q * Y) = frobNormSq Y := by
    intro Y
    simp only [frobNormSq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Y 0 0 ^ 2 + Y 0 1 ^ 2) * h4 + (Y 1 0 ^ 2 + Y 1 1 ^ 2) * h5 +
      2 * (Y 0 0 * Y 1 0 + Y 0 1 * Y 1 1) * h6
  have hfr : ∀ Z : Mat2, frobNormSq (Z * Q.transpose) = frobNormSq Z := by
    intro Z
    simp only [frobNormSq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    linear_combination (Z 0 0 ^ 2 + Z 1 0 ^ 2) * h4 + (Z 0 1 ^ 2 + Z 1 1 ^ 2) * h5 +
      2 * (Z 0 0 * Z 0 1 + Z 1 0 * Z 1 1) * h6
  have hdecomp : ∀ M : Mat2,
      divTrace M ^ 2 + curlSkew M ^ 2 + shearNormSq M = 2 * frobNormSq M := by
    intro M; simp only [divTrace, curlSkew, shearNormSq, frobNormSq]; ring
  have hs : shearNormSq (Q * X * Q.transpose) = shearNormSq X := by
    have hfn : frobNormSq (Q * X * Q.transpose) = frobNormSq X :=
      (hfr (Q * X)).trans (hfl X)
    linarith [hdecomp (Q * X * Q.transpose), hdecomp X, congrArg (· ^ 2) hd, hw, hfn]
  have hdt : (Q * X * Q.transpose).det = X.det := by
    have hqd : Q.det ^ 2 = 1 := by simpa [Matrix.det_fin_two] using hdet
    calc (Q * X * Q.transpose).det
        = Q.det * X.det * Q.transpose.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = Q.det ^ 2 * X.det := by rw [Matrix.det_transpose]; ring
      _ = X.det := by rw [hqd]; ring
  simp only [anisoDM, anisoQuad, hd, hw, hs, hdt]

/-- For every `α ≠ 0` and every `γ ∈ ℝ`, `anisoDM α γ` strictly breaks two-sided
`SO(2) × SO(2)` invariance (witnessed at the rank-one matrix `E₀₀` under left multiplication by
`rot90 ∈ SO(2)`). -/
theorem anisoDM_not_biSO2_invariant {α : ℝ} (hα : α ≠ 0) (γ : ℝ) :
    ∃ X : Mat2, anisoDM α γ (rot90 * X) ≠ anisoDM α γ X := by
  refine ⟨!![(1 : ℝ), 0; 0, 0], ?_⟩
  intro h
  have hdiff : anisoDM α γ (rot90 * !![(1 : ℝ), 0; 0, 0]) -
      anisoDM α γ !![(1 : ℝ), 0; 0, 0] = -2 * α := by
    simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h, sub_self] at hdiff
  exact hα (by linarith)

/-- Exact sharp non-polyconvexity theorem: whenever `|α| ≤ 1` and either `1 - |α| < γ` or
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
      ext <;> simp <;> ring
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
strictly above the polyconvexity cutoff `1 - |α|` and satisfies the sharp boundary equation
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

/-- Sharp rank-one convexity criterion for `anisoDM α γ` across `α ∈ [-1, 1]` and `γ ∈ ℝ`. -/
theorem rankOneConvex_anisoDM_iff {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    RankOneConvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 := by
  sorry

/-- Main Headline Theorem 1: Sharp Morrey Quasiconvexity `↔` Rank-One Convexity equivalence for the
two-parameter anisotropic chiral Dacorogna–Marcellini family `anisoDM α γ` (`|α| ≤ 1`, `γ ∈ ℝ`). -/
theorem quasiconvex_anisoDM_iff_rankOneConvex {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ) := by
  sorry

/-- Main Headline Theorem 2: Explicit algebraic characterization of Morrey quasiconvexity for
`anisoDM α γ` across the entire two-parameter continuum `α ∈ [-1, 1]`, `γ ∈ ℝ`. -/
theorem quasiconvex_anisoDM_iff {α : ℝ} (hα : |α| ≤ 1) (γ : ℝ) :
    Quasiconvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 :=
  (quasiconvex_anisoDM_iff_rankOneConvex hα γ).trans (rankOneConvex_anisoDM_iff hα γ)

/-- Corollary: For every anisotropy `α ∈ (-1, 1)`, at the exact sharp rank-one convexity boundary
`γ = sharpGammaPlus α`, `anisoDM α γ` is Morrey quasiconvex and rank-one convex yet strictly not
polyconvex. -/
theorem quasiconvex_not_polyconvex_at_sharp_boundary {α : ℝ} (hα : |α| < 1) :
    Quasiconvex (anisoDM α (sharpGammaPlus α)) ∧
      RankOneConvex (anisoDM α (sharpGammaPlus α)) ∧
      ¬ Polyconvex (anisoDM α (sharpGammaPlus α)) := by
  obtain ⟨hgt, heq⟩ := one_sub_abs_lt_sharpGammaPlus hα
  have hle : |α| ≤ 1 := le_of_lt hα
  refine ⟨(quasiconvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    (rankOneConvex_anisoDM_iff hle _).mpr (le_of_eq heq),
    not_polyconvex_anisoDM hle (Or.inl hgt)⟩

/-- An `SO(2) × SO(2)`-invariant homogeneous quartic polynomial on `ℝ^{2×2}`:
`c₁ ‖X‖_F⁴ + c₂ ‖X‖_F² det X + c₃ (det X)²` (the three-dimensional isotropic space of
`arXiv:2608.06367`, Theorem 2). -/
def isotropicQuartic (c₁ c₂ c₃ : ℝ) (X : Mat2) : ℝ :=
  c₁ * frobNormSq X ^ 2 + c₂ * frobNormSq X * X.det + c₃ * X.det ^ 2

/-- Strict `GL(2) × GL(2)`-Orbit Cone Separation Theorem: for every non-zero anisotropy
`α ∈ (-1, 1) \ {0}`, the sharp boundary energy `anisoDM α (sharpGammaPlus α)` cannot be written as
any finite sum of `GL(2) × GL(2)`-transformed rank-one convex `SO(2) × SO(2)`-invariant homogeneous
quartics plus a polyconvex function `g : ℝ^{2×2} → ℝ`. -/
theorem not_in_biGL2_isotropic_plus_polyconvex_cone {α : ℝ} (hα : |α| < 1) (hα0 : α ≠ 0) :
    ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, anisoDM α (sharpGammaPlus α) X =
        (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X := by
  sorry

end TruthMines.MorreyAnisotropicDM
