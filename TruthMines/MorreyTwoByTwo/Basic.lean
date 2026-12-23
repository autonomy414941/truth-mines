module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Foundational Definitions for Morrey's $2 \times 2$ Quasiconvexity Problem

This module develops the clean-room foundational definitions and algebraic closure laws for
rank-one convexity, polyconvexity, $SO(2) \times SO(2)$ invariance, and Morrey quasiconvexity on
$2 \times 2$ real matrices `Mat2 := Matrix (Fin 2) (Fin 2) ℝ`:

* Rank-one $2 \times 2$ matrices `rankOne u v` and the exact characterization
  `isRankOne_iff_det_eq_zero : IsRankOne M ↔ M.det = 0`.
* Rank-one affinity of the $2 \times 2$ determinant along every rank-one line and segment
  (`det_add_smul_rankOne`, `det_segment_of_isRankOne`).
* `IsRankOneConvex` and `IsPolyconvex`, proving `IsPolyconvex.isRankOneConvex` and closure under
  arbitrary two-sided matrix multiplication `A ↦ f (L * A * R)`.
* Squared Frobenius norm `frobNormSq`, special orthogonal matrices `IsSO2`, and two-sided
  `IsSO2xSO2Invariant` functions.
* Smooth unit-periodic and compactly supported planar test fields, the $2 \times 2$ Jacobian
  matrix `jacMat2`, and periodic (`IsPeriodicQuasiconvex`) and zero-boundary
  (`IsMorreyQuasiconvex`) formulations of Morrey's 1952 quasiconvexity condition.
-/

@[expose] public section

namespace TruthMines.MorreyTwoByTwo

open MeasureTheory Matrix

/-- Real 2-vectors `ℝ²` indexed by `Fin 2`. -/
abbrev Vec2 : Type := Fin 2 → ℝ

/-- Real `2 × 2` matrices `ℝ^{2×2}` indexed by `Fin 2`. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The outer-product matrix `u ⊗ v` with `(i, j)`-entry `u i * v j`. -/
def rankOne (u v : Vec2) : Mat2 :=
  Matrix.of fun i j => u i * v j

@[simp]
theorem rankOne_apply (u v : Vec2) (i j : Fin 2) :
    rankOne u v i j = u i * v j := rfl

/-- A `2 × 2` matrix `M` has rank at most one (including the zero matrix) if `M = u ⊗ v` for some
`u, v ∈ ℝ²`. -/
def IsRankOne (M : Mat2) : Prop :=
  ∃ u v : Vec2, M = rankOne u v

theorem isRankOne_zero : IsRankOne (0 : Mat2) :=
  ⟨0, 0, by ext i j; simp [rankOne]⟩

theorem isRankOne_neg {M : Mat2} (hM : IsRankOne M) : IsRankOne (-M) := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨-u, v, ?_⟩
  ext i j
  simp [rankOne]

theorem isRankOne_smul (c : ℝ) {M : Mat2} (hM : IsRankOne M) : IsRankOne (c • M) := by
  rcases hM with ⟨u, v, rfl⟩
  refine ⟨c • u, v, ?_⟩
  ext i j
  simp [rankOne, mul_assoc]

/-- Explicit `2 × 2` determinant formula in `Fin 2` coordinates. -/
theorem det_mat2 (A : Mat2) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

theorem det_rankOne (u v : Vec2) : (rankOne u v).det = 0 := by
  rw [det_mat2]
  simp only [rankOne_apply]
  ring

/-- A `2 × 2` real matrix is an outer product `u ⊗ v` if and only if its determinant vanishes. -/
theorem isRankOne_iff_det_eq_zero (M : Mat2) : IsRankOne M ↔ M.det = 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact det_rankOne u v
  · intro hdet
    rw [det_mat2] at hdet
    by_cases h00 : M 0 0 = 0
    · have hprod : M 0 1 * M 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact hdet
      by_cases h01 : M 0 1 = 0
      · refine ⟨fun i => if i = 0 then 0 else 1,
                fun j => if j = 0 then M 1 0 else M 1 1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankOne, h00, h01]
      · have h10 : M 1 0 = 0 := (mul_eq_zero.mp hprod).resolve_left h01
        refine ⟨fun i => if i = 0 then M 0 1 else M 1 1,
                fun j => if j = 0 then 0 else 1, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankOne, h00, h10]
    · refine ⟨fun i => if i = 0 then 1 else M 1 0 / M 0 0,
              fun j => if j = 0 then M 0 0 else M 0 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rankOne]
      · exact (div_mul_cancel₀ (M 1 0) h00).symm
      · apply mul_left_cancel₀ h00
        calc M 0 0 * M 1 1
            = M 0 1 * M 1 0 := sub_eq_zero.mp hdet
          _ = M 0 0 * (M 1 0 / M 0 0 * M 0 1) := by
              field_simp [h00]

/-- Two-sided `2 × 2` matrix multiplication preserves outer products:
`L * (u ⊗ v) * R = (L u) ⊗ (Rᵀ v)`. -/
theorem mul_rankOne_mul (L R : Mat2) (u v : Vec2) :
    L * rankOne u v * R = rankOne (L.mulVec u) (Rᵀ.mulVec v) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankOne]
  ring

theorem IsRankOne.mul_left_right (L R : Mat2) {M : Mat2} (hM : IsRankOne M) :
    IsRankOne (L * M * R) := by
  rcases hM with ⟨u, v, rfl⟩
  exact ⟨L.mulVec u, Rᵀ.mulVec v, mul_rankOne_mul L R u v⟩

/-- The `2 × 2` determinant is affine along every rank-one line `t ↦ A + t • (u ⊗ v)`. -/
theorem det_add_smul_rankOne (A : Mat2) (u v : Vec2) (t : ℝ) :
    (A + t • rankOne u v).det =
      A.det + t * (A 0 0 * (u 1 * v 1) + u 0 * v 0 * A 1 1 -
        A 0 1 * (u 1 * v 0) - u 0 * v 1 * A 1 0) := by
  rw [det_mat2, det_mat2]
  simp only [Matrix.add_apply, Matrix.smul_apply, rankOne_apply, smul_eq_mul]
  ring

/-- Along any rank-one segment `t • A + (1 - t) • B` (with `IsRankOne (A - B)`), `det` is affine. -/
theorem det_segment_of_isRankOne {A B : Mat2} (hAB : IsRankOne (A - B)) (t : ℝ) :
    (t • A + (1 - t) • B).det = t * A.det + (1 - t) * B.det := by
  rcases hAB with ⟨u, v, huv⟩
  have hA : A = B + (1 : ℝ) • rankOne u v := by
    rw [one_smul, ← huv, add_sub_cancel]
  have hseg : t • A + (1 - t) • B = B + t • rankOne u v := by
    rw [hA, one_smul]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [hseg, hA, det_add_smul_rankOne, det_add_smul_rankOne]
  ring

/-- A function `f : ℝ^{2×2} → ℝ` is rank-one convex if it is convex along every line segment
whose endpoint difference has rank at most one. -/
def IsRankOneConvex (f : Mat2 → ℝ) : Prop :=
  ∀ ⦃A B : Mat2⦄ ⦃t : ℝ⦄, IsRankOne (A - B) → 0 ≤ t → t ≤ 1 →
    f (t • A + (1 - t) • B) ≤ t * f A + (1 - t) * f B

/-- Ball's polyconvexity condition (1977) on `ℝ^{2×2}`: `f(A) = g(A, det A)` for some globally
convex function `g : ℝ^{2×2} × ℝ → ℝ` (requiring no polynomiality, homogeneity, or sum-of-squares
structure on `g`). -/
def IsPolyconvex (f : Mat2 → ℝ) : Prop :=
  ∃ g : Mat2 × ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ A : Mat2, f A = g (A, A.det)

theorem IsPolyconvex.isRankOneConvex {f : Mat2 → ℝ} (hf : IsPolyconvex f) :
    IsRankOneConvex f := by
  rcases hf with ⟨g, hg, hfg⟩
  intro A B t hAB ht0 ht1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [hfg (t • A + (1 - t) • B), hfg A, hfg B, det_segment_of_isRankOne hAB t]
  have hpair : ((t • A + (1 - t) • B, t * A.det + (1 - t) * B.det) : Mat2 × ℝ) =
      t • (A, A.det) + (1 - t) • (B, B.det) := by
    ext <;> simp [smul_eq_mul]
  rw [hpair]
  exact hg.2 trivial trivial ht0 h1 (by ring)

theorem IsPolyconvex.comp_mul_left_right {f : Mat2 → ℝ} (hf : IsPolyconvex f) (L R : Mat2) :
    IsPolyconvex (fun A => f (L * A * R)) := by
  rcases hf with ⟨g, hg, hfg⟩
  let Φ : Mat2 × ℝ →ₗ[ℝ] Mat2 × ℝ :=
    { toFun := fun p => (L * p.1 * R, L.det * p.2 * R.det)
      map_add' := fun p q => by
        ext
        · simp [Matrix.mul_add, Matrix.add_mul]
        · dsimp; ring
      map_smul' := fun c p => by
        ext
        · simp
        · dsimp; ring }
  refine ⟨fun p => g (Φ p), hg.comp_linearMap Φ, fun A => ?_⟩
  dsimp only
  rw [hfg (L * A * R)]
  simp [Φ, Matrix.det_mul]

theorem IsRankOneConvex.of_convexOn {f : Mat2 → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsRankOneConvex f := by
  intro A B t _ ht0 ht1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  exact hf.2 trivial trivial ht0 h1 (by ring)

theorem isRankOneConvex_const (c : ℝ) : IsRankOneConvex (fun _ : Mat2 => c) := by
  intro _ _ _ _ _ _
  linarith

theorem isRankOneConvex_det : IsRankOneConvex Matrix.det := by
  intro A B t hAB _ _
  rw [det_segment_of_isRankOne hAB]

theorem isRankOneConvex_neg_det : IsRankOneConvex (fun A : Mat2 => -A.det) := by
  intro A B t hAB _ _
  dsimp only
  rw [det_segment_of_isRankOne hAB]
  linarith

theorem IsRankOneConvex.add {f g : Mat2 → ℝ}
    (hf : IsRankOneConvex f) (hg : IsRankOneConvex g) :
    IsRankOneConvex (fun A => f A + g A) := by
  intro A B t hAB ht0 ht1
  have h1 := hf hAB ht0 ht1
  have h2 := hg hAB ht0 ht1
  linarith

theorem IsRankOneConvex.smul {f : Mat2 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : IsRankOneConvex f) :
    IsRankOneConvex (fun A => c * f A) := by
  intro A B t hAB ht0 ht1
  have h := mul_le_mul_of_nonneg_left (hf hAB ht0 ht1) hc
  linarith

theorem IsRankOneConvex.comp_mul_left_right {f : Mat2 → ℝ} (hf : IsRankOneConvex f)
    (L R : Mat2) :
    IsRankOneConvex (fun A => f (L * A * R)) := by
  intro A B t hAB ht0 ht1
  dsimp only
  have hdiff : L * A * R - L * B * R = L * (A - B) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hseg : L * (t • A + (1 - t) • B) * R =
      t • (L * A * R) + (1 - t) • (L * B * R) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
  rw [hseg]
  exact hf (hdiff ▸ hAB.mul_left_right L R) ht0 ht1

/-- Squared Frobenius norm `|A|² = A₀₀² + A₀₁² + A₁₀² + A₁₁²` on `ℝ^{2×2}`. -/
def frobNormSq (A : Mat2) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

/-- Membership in `SO(2)`: `Qᵀ Q = I₂` and `det Q = 1`. -/
def IsSO2 (Q : Mat2) : Prop :=
  Qᵀ * Q = 1 ∧ Q.det = 1

/-- Two-sided `SO(2) × SO(2)` invariance `f(L A R) = f(A)` for all `L, R ∈ SO(2)`. -/
def IsSO2xSO2Invariant (f : Mat2 → ℝ) : Prop :=
  ∀ ⦃L R : Mat2⦄, IsSO2 L → IsSO2 R → ∀ A : Mat2, f (L * A * R) = f A

/-- The `2 × 2` Jacobian matrix `Dφ(x)` of a planar vector field `φ : ℝ² → ℝ²`, with `(i, j)`-entry
`∂_j φ_i(x)`. -/
noncomputable def jacMat2 (φ : Vec2 → Vec2) (x : Vec2) : Mat2 :=
  Matrix.of fun i j => fderiv ℝ (fun y : Vec2 => φ y i) x (Pi.single j 1)

/-- The unit square `[0, 1]² ⊆ ℝ²`. -/
def unitSquare : Set Vec2 :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A planar map `φ : ℝ² → ℝ²` is `ℤ²`-periodic with period `1` in each coordinate. -/
def IsUnitPeriodic (φ : Vec2 → Vec2) : Prop :=
  ∀ (x : Vec2) (j : Fin 2), φ (x + Pi.single j 1) = φ x

/-- Periodic formulation of Morrey quasiconvexity on `ℝ^{2×2}`. -/
def IsPeriodicQuasiconvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (φ : Vec2 → Vec2),
    ContDiff ℝ 1 φ → IsUnitPeriodic φ →
      f A ≤ ∫ x in unitSquare, f (A + jacMat2 φ x)

/-- Morrey's original zero-boundary quasiconvexity condition (1952) on `ℝ^{2×2}`. -/
def IsMorreyQuasiconvex (f : Mat2 → ℝ) : Prop :=
  ∀ (Ω : Set Vec2) (A : Mat2) (φ : Vec2 → Vec2),
    IsOpen Ω → volume Ω ≠ 0 → volume Ω ≠ ⊤ →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (volume Ω).toReal * f A ≤ ∫ x in Ω, f (A + jacMat2 φ x)

end TruthMines.MorreyTwoByTwo
