module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.HarmonicArea
public import TruthMines.Results.WeylBlackLens.Statement.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Invariant Tensor Factorizations, Open Axis Rods, and Nondegenerate Horizon Rods

This module formalizes §§6.1, 6.2, 6.3, and the linear-algebraic rank test of §11.5:

1. **Smooth invariant tensor factorizations (§6.1)**: Hadamard smooth division via
   `intervalIntegral` (`f(p) = p ∫₀¹ f'(tp) dt` and `f(p) = p² ∫₀¹ (1-t) f''(tp) dt`),
   smooth radial divisibility of `SO(2)`-invariant one-forms `α(Φ) = p² α̃(p)`,
   invariant symmetric 2-tensors `g(Φ, Φ) = p² g_{YY}(p, 0)`, and mixed two-plane
   components `g(Φ₁, Φ₂) = p₁² p₂² g̃(p₁, p₂)`.
2. **Open rod factorization and `SimpleKernel` (§6.2 & §11.5)**:
   For any smooth symmetric Gram field factoring as
   `G(y, x) = B(y, x) (1 - E + y² E)` with `E = n cᵀ` (`c = dualVector n`) and
   `det B(0, x₀) ≠ 0`, we prove:
   - Exact rank-2 kernel test `det(G(0, x₀) + c cᵀ) ≠ 0` (`SimpleKernel`),
   - Coordinate transfer from `(p, z)` to `(y, x)` when `p = y α(y, x)`,
   - Smooth extension of the right logarithmic currents
     `U = y B_y B⁻¹ + 2 B E B⁻¹`, `V = y B_x B⁻¹` across `y = 0` (`Ujet`, `Vjet`, `regular`).
3. **Nondegenerate open horizon rod (§6.3)**:
   - Frame invariance of the Schur complement lapse `s = -G₀₀ + G₀ₐ λᵃᵇ G_{b0}` under
     passing between stationary and corotating frames,
   - Gaussian null collar relation `∂_σ x(0, σ) = 2κ` from `dx = *_q dy` and doubled
     Weyl horizon length `h = 2κ (σ1 - σ0) > 0`,
   - Discharge of `Weyl.PolarBounds w n 0` (`K = 0`) for nondegenerate horizons `h > 0`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

noncomputable section

open Filter Finset Matrix Set Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Analysis.MatrixSmoothness
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-! ## §6.1 Hadamard smooth division and `SO(2)`-invariant tensor factorizations -/

/-- Hadamard's first division lemma: any `C¹` function vanishing at `0` satisfies
`f p = p * ∫ t in 0..1, deriv f (t * p)`. -/
theorem hadamard_div_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) (p : ℝ) :
    f p = p * ∫ t in (0 : ℝ)..1, deriv f (t * p) := by
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ f (t * p) :=
    fun t => (hf.differentiable one_ne_zero).differentiableAt
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => f (s * p)) (p * deriv f (t * p)) t := by
    intro t _
    have hmul : HasDerivAt (fun s => s * p) p t := by
      simpa using (hasDerivAt_id t).mul_const p
    have hcomp := (hdiff t).hasDerivAt.comp t hmul
    rw [mul_comm] at hcomp
    exact hcomp
  have hcont : Continuous (fun t => p * deriv f (t * p)) := by
    have hdcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
    exact continuous_const.mul (hdcont.comp (continuous_id.mul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [one_mul, zero_mul, h0, sub_zero] at hint
  exact hint.symm

/-- Hadamard's second division lemma: any `C²` function with `f 0 = 0` and `deriv f 0 = 0`
satisfies `f p = p ^ 2 * ∫ t in 0..1, (1 - t) * deriv (deriv f) (t * p)`. -/
theorem hadamard_div_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (hd0 : deriv f 0 = 0) (p : ℝ) :
    f p = p ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) (t * p) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (deriv f) := by
    have h2 := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := (1 : ℝ)))
    have heq : (fun x => fderiv ℝ f x 1) = deriv f := by
      funext x
      rfl
    rwa [heq] at h2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => f (s * p) + (1 - s) * p * deriv f (s * p))
        (p ^ 2 * ((1 - t) * deriv (deriv f) (t * p))) t := by
    intro t _
    have hmul : HasDerivAt (fun s => s * p) p t := by
      simpa using (hasDerivAt_id t).mul_const p
    have h1 : HasDerivAt (fun s => f (s * p)) (deriv f (t * p) * p) t :=
      (hf1.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp t hmul
    have h2a : HasDerivAt (fun s => (1 - s) * p) (-p) t := by
      have hsub : HasDerivAt (fun s => (1 : ℝ) - s) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        norm_num at h
        exact h
      have h := hsub.mul_const p
      rw [neg_one_mul] at h
      exact h
    have h2b : HasDerivAt (fun s => deriv f (s * p)) (deriv (deriv f) (t * p) * p) t :=
      (hfd.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp t hmul
    have h2 := h2a.fun_mul h2b
    convert h1.fun_add h2 using 1
    ring
  have hcont : Continuous (fun t => p ^ 2 * ((1 - t) * deriv (deriv f) (t * p))) := by
    have hd2cont : Continuous (deriv (deriv f)) := hfd.continuous_deriv le_rfl
    exact continuous_const.mul ((continuous_const.sub continuous_id).mul
      (hd2cont.comp (continuous_id.mul continuous_const)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [sub_self, zero_mul, add_zero, one_mul, sub_zero, h0, hd0, mul_zero] at hint
  exact hint.symm

lemma odd_eval_zero {f : ℝ → ℝ} (hodd : ∀ p, f (-p) = -f p) : f 0 = 0 := by
  have h := hodd 0
  simp only [neg_zero] at h
  linarith

lemma even_deriv_zero {f : ℝ → ℝ} (heven : ∀ p, f (-p) = f p)
    (hdiff : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have hcomp : HasDerivAt (fun p => f (-p)) (deriv f 0 * (-1)) 0 := by
    have hd0 : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact hdiff.hasDerivAt
    exact hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hfun : (fun p => f (-p)) = f := funext heven
  rw [hfun] at hcomp
  have heq := hcomp.deriv
  linarith

/-- An even `C²` function vanishing at `0` is divisible by `p²`. -/
theorem even_vanish_div_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (heven : ∀ p, f (-p) = f p) (h0 : f 0 = 0) (p : ℝ) :
    f p = p ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv f) (t * p) :=
  hadamard_div_two hf h0
    (even_deriv_zero heven ((hf.of_le (by norm_num)).differentiable one_ne_zero).differentiableAt) p

/-- Rotation generator `Φ = -Y ∂_X + X ∂_Y` in a Cartesian plane `ℝ × ℝ`. -/
def rotField (X Y : ℝ) : ℝ × ℝ := (-Y, X)

/-- Smooth `SO(2)`-invariant one-form contraction (§6.1): if `α = (α_X, α_Y)` is `C¹`
and invariant under `π`-rotation `(-X, -Y)` (so `α_Y(-X, -Y) = -α_Y(X, Y)`), then along
the radial ray `(p, 0)` its contraction `α(Φ)(p, 0) = p α_Y(p, 0)` is divisible by `p²`. -/
theorem so2_invariant_oneform_div_sq {αX αY : ℝ × ℝ → ℝ}
    (hY : ContDiff ℝ 1 (fun p => αY (p, 0)))
    (hπ : ∀ p, αY (-p, 0) = -αY (p, 0)) (p : ℝ) :
    (-(0 : ℝ) * αX (p, 0) + p * αY (p, 0)) =
      p ^ 2 * ∫ t in (0 : ℝ)..1, deriv (fun s => αY (s, 0)) (t * p) := by
  have h0 : αY (0, 0) = 0 := odd_eval_zero (f := fun s => αY (s, 0)) hπ
  have hdiv := hadamard_div_one hY h0 p
  simp only [neg_zero, zero_mul, zero_add]
  rw [hdiv]
  ring

/-- Smooth `SO(2)`-invariant symmetric two-tensor contraction (§6.1): along the radial
ray `(p, 0)`, `g(Φ, Φ)(p, 0) = p² g_{YY}(p, 0)`. -/
theorem so2_invariant_sym2_div_sq (gXX gXY gYY : ℝ × ℝ → ℝ) (p : ℝ) :
    (0 : ℝ) ^ 2 * gXX (p, 0) - 2 * p * 0 * gXY (p, 0) + p ^ 2 * gYY (p, 0) =
      p ^ 2 * gYY (p, 0) := by
  ring

/-- Two independent rotation planes (§6.1): if `g_{Y₁ Y₂}(p₁, p₂)` is `C¹` in each
variable and odd under each individual `π`-rotation, then the mixed angular component
`p₁ p₂ g_{Y₁ Y₂}(p₁, p₂)` is divisible by `p₁² p₂²`. -/
theorem two_plane_mixed_div_sq_sq {gY1Y2 : ℝ → ℝ → ℝ}
    (hC1 : ∀ p₂, ContDiff ℝ 1 (fun p₁ => gY1Y2 p₁ p₂))
    (hC2 : ∀ p₁, ContDiff ℝ 1 (fun p₂ => deriv (fun s₁ => gY1Y2 s₁ p₂) p₁))
    (hodd1 : ∀ p₁ p₂, gY1Y2 (-p₁) p₂ = -gY1Y2 p₁ p₂)
    (hodd2 : ∀ p₁ p₂, gY1Y2 p₁ (-p₂) = -gY1Y2 p₁ p₂) (p₁ p₂ : ℝ) :
    p₁ * p₂ * gY1Y2 p₁ p₂ =
      p₁ ^ 2 * p₂ ^ 2 * ∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..1,
        deriv (fun s₂ => deriv (fun s₁ => gY1Y2 s₁ s₂) (t₁ * p₁)) (t₂ * p₂) := by
  have h1 := hadamard_div_one (hC1 p₂) (odd_eval_zero (f := fun s => gY1Y2 s p₂) (fun s => hodd1 s p₂)) p₁
  have hodd_d1 : ∀ s₁ s₂, deriv (fun u => gY1Y2 u (-s₂)) s₁ = -deriv (fun u => gY1Y2 u s₂) s₁ := by
    intro s₁ s₂
    have hfun : (fun u => gY1Y2 u (-s₂)) = fun u => -gY1Y2 u s₂ := funext fun u => hodd2 u s₂
    rw [hfun, deriv.fun_neg]
  have h2 : ∀ t₁ : ℝ,
      deriv (fun s₁ => gY1Y2 s₁ p₂) (t₁ * p₁) =
        p₂ * ∫ t₂ in (0 : ℝ)..1,
          deriv (fun s₂ => deriv (fun s₁ => gY1Y2 s₁ s₂) (t₁ * p₁)) (t₂ * p₂) := by
    intro t₁
    exact hadamard_div_one (hC2 (t₁ * p₁))
      (odd_eval_zero (f := fun s₂ => deriv (fun s₁ => gY1Y2 s₁ s₂) (t₁ * p₁)) (fun s₂ => hodd_d1 (t₁ * p₁) s₂)) p₂
  rw [h1]
  simp_rw [h2, intervalIntegral.integral_const_mul]
  ring

/-! ## §11.5 Linear-algebraic rank test and §6.2 open rod factorization -/

/-- Dual pairing `n ⬝ᵥ dualVector n = 1` for nonzero `n : Vec`. -/
lemma dot_dualVector {n : Vec} (hn : n ≠ 0) : n ⬝ᵥ dualVector n = 1 := by
  have hp : 0 < n ⬝ᵥ n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [dualVector, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']

lemma dualVector_dot {n : Vec} (hn : n ≠ 0) : dualVector n ⬝ᵥ n = 1 := by
  rw [dotProduct_comm, dot_dualVector hn]

/-- Rank-1 idempotent projector `E = n (dualVector n)ᵀ` onto `ℝ n`. -/
def rodProj (n : Vec) : Mat :=
  Matrix.vecMulVec n (dualVector n)

/-- Diagonal-in-adapted-basis rod scaling factor `D(y) = 1 - E + y² E`. -/
def rodDiag (n : Vec) (y : ℝ) : Mat :=
  1 - rodProj n + (y ^ 2) • rodProj n

lemma rodProj_mul_self {n : Vec} (hn : n ≠ 0) : rodProj n * rodProj n = rodProj n := by
  unfold rodProj
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have h : (∑ k : Fin 3, n i * dualVector n k * (n k * dualVector n j)) =
      n i * dualVector n j * (dualVector n ⬝ᵥ n) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h, dualVector_dot hn, mul_one]

lemma rodProj_mulVec_self {n : Vec} (hn : n ≠ 0) : rodProj n *ᵥ n = n := by
  unfold rodProj
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_comm, dot_dualVector hn, one_smul]

lemma rodDiag_mul_rodDiag {n : Vec} (hn : n ≠ 0) (a b : ℝ) :
    rodDiag n a * rodDiag n b = rodDiag n (a * b) := by
  unfold rodDiag
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, rodProj_mul_self hn, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma rodDiag_one (n : Vec) : rodDiag n 1 = 1 := by
  unfold rodDiag
  simp

lemma rodDiag_mul_inv {n : Vec} (hn : n ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    rodDiag n y * rodDiag n y⁻¹ = 1 := by
  rw [rodDiag_mul_rodDiag hn, mul_inv_cancel₀ hy, rodDiag_one]

lemma rodDiag_inv_eq {n : Vec} (hn : n ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    (rodDiag n y)⁻¹ = rodDiag n y⁻¹ :=
  Matrix.inv_eq_right_inv (rodDiag_mul_inv hn hy)

/-- Sylvester's determinant identity for `3×3` rank-1 updates:
`det(1 + s • u vᵀ) = 1 + s * (v ⬝ᵥ u)`. -/
theorem det_one_add_smul_vecMulVec (s : ℝ) (u v : Vec) :
    (1 + s • Matrix.vecMulVec u v).det = 1 + s * (v ⬝ᵥ u) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, dotProduct, Fin.sum_univ_three]
  norm_num
  ring

/-- Determinant of the rod scaling factor: `det(1 - E + y² E) = y²`. -/
theorem rodDiag_det {n : Vec} (hn : n ≠ 0) (y : ℝ) : (rodDiag n y).det = y ^ 2 := by
  have heq : rodDiag n y = 1 + (y ^ 2 - 1) • Matrix.vecMulVec n (dualVector n) := by
    unfold rodDiag rodProj
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq, det_one_add_smul_vecMulVec, dualVector_dot hn]
  ring

/-- Exact §11.5 linear-algebraic rank test: for any symmetric `3×3` matrix `G` with
1-dimensional kernel `ℝ n` (`n ≠ 0`), adding the dual dyad `(dualVector n)(dualVector n)ᵀ`
produces a nonsingular matrix. -/
theorem simpleKernel_det_nonzero {G : Mat} {n : Vec}
    (hsym : Gᵀ = G) (hn : n ≠ 0) (hker : G *ᵥ n = 0)
    (huniq : ∀ v : Vec, G *ᵥ v = 0 → ∃ t : ℝ, v = t • n) :
    (G + Matrix.vecMulVec (dualVector n) (dualVector n)).det ≠ 0 := by
  let M : Mat := G + Matrix.vecMulVec (dualVector n) (dualVector n)
  suffices hunit : IsUnit M.det from isUnit_iff_ne_zero.mp hunit
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have hsub : M *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  let u := v - w
  have hu : G *ᵥ u + (dualVector n ⬝ᵥ u) • dualVector n = 0 := by
    simpa only [M, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul] using hsub
  have hdot : n ⬝ᵥ (G *ᵥ u) + (dualVector n ⬝ᵥ u) * (n ⬝ᵥ dualVector n) = 0 := by
    have h0 := congrArg (fun x => n ⬝ᵥ x) hu
    simpa only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] using h0
  have hGn : n ⬝ᵥ (G *ᵥ u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hker, zero_dotProduct]
  rw [hGn, zero_add, dot_dualVector hn, mul_one] at hdot
  have hGu : G *ᵥ u = 0 := by
    rw [hdot, zero_smul, add_zero] at hu
    exact hu
  obtain ⟨t, ht⟩ := huniq u hGu
  have ht0 : t = 0 := by
    rw [ht, dotProduct_smul, smul_eq_mul, dualVector_dot hn, mul_one] at hdot
    exact hdot
  have hu0 : v - w = 0 := by
    change u = 0
    rw [ht, ht0, zero_smul]
  exact sub_eq_zero.mp hu0

/-- Smooth open-rod matrix factorization (§6.2 and §6.3):
near an open rod point `(0, x₀)` with generator `n ≠ 0`, the symmetric Gram matrix
factors as `G(y, x) = B(y, x) (1 - E + y² E)` where `B` is `C²` and invertible at `(0, x₀)`. -/
structure RodFactorization (G : Plane → Mat) (n : Vec) (x₀ : ℝ) : Prop where
  nonzero : n ≠ 0
  symm : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), (G p)ᵀ = G p
  exists_factor : ∃ B : Plane → Mat,
    (∀ i j, ContDiffAt ℝ 2 (fun p => B p i j) (0, x₀)) ∧
    (B (0, x₀)).det ≠ 0 ∧
    (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), G p = B p * rodDiag n p.1)

/-- Coordinate change stability of `RodFactorization` (§6.2):
if `G(y, x) = B₀(y, x) * rodDiag n (y * α(y, x))` with `B₀, α` smooth (`C²`) and
nonsingular at `(0, x₀)`, absorbing `α` yields `RodFactorization G n x₀`. -/
theorem rodFactorization_of_scaled {G B₀ : Plane → Mat} {α : Plane → ℝ} {n : Vec} {x₀ : ℝ}
    (hn : n ≠ 0)
    (hsym : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), (G p)ᵀ = G p)
    (hB₀ : ∀ i j, ContDiffAt ℝ 2 (fun p => B₀ p i j) (0, x₀))
    (hB₀_det : (B₀ (0, x₀)).det ≠ 0)
    (hα : ContDiffAt ℝ 2 α (0, x₀))
    (hα_ne : α (0, x₀) ≠ 0)
    (hfac : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), G p = B₀ p * rodDiag n (p.1 * α p)) :
    RodFactorization G n x₀ where
  nonzero := hn
  symm := hsym
  exists_factor := by
    refine ⟨fun p => B₀ p * rodDiag n (α p), ?_, ?_, ?_⟩
    · intro i j
      have hmul : (fun p => (B₀ p * rodDiag n (α p)) i j) =
          fun p => ∑ k : Fin 3, B₀ p i k *
            ((1 - rodProj n) k j + (α p) ^ 2 * rodProj n k j) := by
        funext p
        simp [Matrix.mul_apply, rodDiag]
      rw [hmul]
      exact ContDiffAt.sum fun k _ =>
        (hB₀ i k).mul (contDiffAt_const.add ((hα.pow 2).mul contDiffAt_const))
    · rw [Matrix.det_mul, rodDiag_det hn]
      exact mul_ne_zero hB₀_det (pow_ne_zero 2 hα_ne)
    · filter_upwards [hfac] with p hp
      rw [hp, Matrix.mul_assoc, rodDiag_mul_rodDiag hn, mul_comm (α p) p.1]

/-- `RodFactorization` directly discharges `WeylBlackLens.SimpleKernel` (§6.2 & §11.5). -/
theorem simpleKernel_of_rodFactorization {w : Weyl} {n : Vec} {x₀ : ℝ}
    (h : RodFactorization w.g n x₀) : SimpleKernel w n x₀ := by
  obtain ⟨B, hB_smooth, hB_det, hfac⟩ := h.exists_factor
  have hB_cont : ContinuousAt B (0, x₀) :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hB_smooth i j).continuousAt
  have hD_cont : ContinuousAt (fun p : Plane => rodDiag n p.1) (0, x₀) := by
    unfold rodDiag
    exact continuousAt_const.add ((continuousAt_fst.pow 2).smul continuousAt_const)
  have hG_cont : ContinuousAt w.g (0, x₀) :=
    (hB_cont.mul hD_cont).congr (hfac.mono fun _ hp => hp.symm)
  have hG0 : w.g (0, x₀) = B (0, x₀) * (1 - rodProj n) := by
    have := hfac.self_of_nhds
    simpa [rodDiag] using this
  have hker : w.g (0, x₀) *ᵥ n = 0 := by
    rw [hG0, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      rodProj_mulVec_self h.nonzero, sub_self, Matrix.mulVec_zero]
  have huniq : ∀ v : Vec, w.g (0, x₀) *ᵥ v = 0 → ∃ t : ℝ, v = t • n := by
    intro v hv
    rw [hG0, ← Matrix.mulVec_mulVec] at hv
    have hunit : IsUnit (B (0, x₀)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB_det)
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hsub : (1 - rodProj n) *ᵥ v = 0 := hinj (by simpa [Matrix.mulVec_zero] using hv)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    refine ⟨dualVector n ⬝ᵥ v, ?_⟩
    simpa [rodProj, Matrix.vecMulVec_mulVec] using hsub
  exact ⟨h.nonzero, hG_cont, hker,
    simpleKernel_det_nonzero h.symm.self_of_nhds h.nonzero hker huniq⟩

/-- Partial derivative matrix of a planar matrix field along direction `a : Fin 2`. -/
def partialMat (a : Fin 2) (B : Plane → Mat) (p : Plane) : Mat :=
  fun i j => partialP a (fun q => B q i j) p

lemma hasFDerivAt_mat_of_entries {B : Plane → Mat} {p : Plane}
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) p) :
    HasFDerivAt B (jet (partialMat 0 B p) (partialMat 1 B p)) p := by
  have hB_diff : DifferentiableAt ℝ B p :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => hB i j
  have hjet : fderiv ℝ B p = jet (partialMat 0 B p) (partialMat 1 B p) := by
    apply ContinuousLinearMap.ext
    intro v
    ext i j
    have hlin : fderiv ℝ B p v = v.1 • fderiv ℝ B p (dir 0) + v.2 • fderiv ℝ B p (dir 1) := by
      have hv : v = v.1 • dir 0 + v.2 • dir 1 := by
        ext <;> simp [dir]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    have hentry : ∀ a : Fin 2, fderiv ℝ B p (dir a) i j = partialMat a B p i j := by
      intro a
      let e : Mat →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M : Mat => M i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have hcomp := (e.hasFDerivAt.comp p hB_diff.hasFDerivAt).fderiv
      have := congr_arg (fun L => L (dir a)) hcomp
      exact this.symm
    rw [hlin]
    simp only [jet, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hentry 0, hentry 1]
  rw [← hjet]
  exact hB_diff.hasFDerivAt

/-- Open-rod current formulas and `C¹` regularity (§6.2):
under `G(y, x) = B(y, x) (1 - E + y² E)` with `B` of class `C²` and invertible at `(0, x₀)`,
the canonical right logarithmic currents
`U(p) = p.1 • (B_y p * (B p)⁻¹) + 2 • (B p * E * (B p)⁻¹)` and
`V(p) = p.1 • (B_x p * (B p)⁻¹)` satisfy:
1. `HasFDerivAt G (jet (p.1⁻¹ • (U p * G p)) (p.1⁻¹ • (V p * G p))) p` for `p` near `(0, x₀)`
   with `0 < p.1`,
2. `U` and `V` are `C¹` at `(0, x₀)` with continuous partial derivatives `Uy, Ux, Vy, Vx`. -/
theorem open_rod_currents_smooth {G B : Plane → Mat} {n : Vec} {x₀ : ℝ}
    (hn : n ≠ 0)
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun p => B p i j) (0, x₀))
    (hB_det : (B (0, x₀)).det ≠ 0)
    (hfac : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), G p = B p * rodDiag n p.1) :
    let U : Plane → Mat :=
      fun p => p.1 • (partialMat 0 B p * (B p)⁻¹) + (2 : ℝ) • (B p * rodProj n * (B p)⁻¹)
    let V : Plane → Mat :=
      fun p => p.1 • (partialMat 1 B p * (B p)⁻¹)
    (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), 0 < p.1 →
      HasFDerivAt G (jet (p.1⁻¹ • (U p * G p)) (p.1⁻¹ • (V p * G p))) p) ∧
    (∃ Uy Ux Vy Vx : Plane → Mat,
      HasFDerivAt U (jet (Uy (0, x₀)) (Ux (0, x₀))) (0, x₀) ∧
      HasFDerivAt V (jet (Vy (0, x₀)) (Vx (0, x₀))) (0, x₀) ∧
      ContinuousAt Uy (0, x₀) ∧ ContinuousAt Ux (0, x₀) ∧
      ContinuousAt Vy (0, x₀) ∧ ContinuousAt Vx (0, x₀)) := by
  intro U V
  have hB_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀),
      (∀ i j, ContDiffAt ℝ 2 (fun q => B q i j) p) ∧ (B p).det ≠ 0 := by
    have h1 : ∀ i j, ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ 2 (fun q => B q i j) p :=
      fun i j => (hB i j).eventually (by simp)
    have h1all : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ∀ i j, ContDiffAt ℝ 2 (fun q => B q i j) p := by
      simp only [eventually_all]
      exact h1
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), (B p).det ≠ 0 :=
      (contDiffAt_det hB).continuousAt.eventually (isOpen_ne.mem_nhds hB_det)
    exact h1all.and h2
  constructor
  · filter_upwards [hfac.eventually_nhds, hB_ev] with p hfac_p ⟨hBp, hBp_det⟩ hp_pos
    have hG_p : G p = B p * rodDiag n p.1 := hfac_p.self_of_nhds
    have hBp_diff : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) p :=
      fun i j => (hBp i j).differentiableAt (by norm_num)
    have hD_diff : ∀ i j, DifferentiableAt ℝ (fun q : Plane => rodDiag n q.1 i j) p := by
      intro i j
      have hfn : (fun q : Plane => rodDiag n q.1 i j) =
          fun q => (1 - rodProj n) i j + q.1 ^ 2 * rodProj n i j := by
        funext q; simp [rodDiag]
      rw [hfn]
      exact (differentiableAt_const _).fun_add ((differentiableAt_fst.pow 2).fun_mul (differentiableAt_const _))
    have hD_p0 : ∀ i j, partialP 0 (fun q : Plane => rodDiag n q.1 i j) p =
        (2 * p.1) * rodProj n i j := by
      intro i j
      have hsq : HasFDerivAt (fun q : Plane => q.1 ^ 2)
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have h1 := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
        rw [Nat.cast_ofNat, pow_one] at h1
        exact h1
      have hfn : (fun q : Plane => rodDiag n q.1 i j) =
          fun q => (1 - rodProj n) i j + q.1 ^ 2 * rodProj n i j := by
        funext q; simp [rodDiag]
      rw [hfn]
      have hfd := (hasFDerivAt_const ((1 - rodProj n) i j) p).fun_add (hsq.mul_const (rodProj n i j))
      unfold partialP
      rw [hfd.fderiv]
      simp [dir]
      ring
    have hD_p1 : ∀ i j, partialP 1 (fun q : Plane => rodDiag n q.1 i j) p = 0 := by
      intro i j
      have hsq : HasFDerivAt (fun q : Plane => q.1 ^ 2)
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have h1 := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
        rw [Nat.cast_ofNat, pow_one] at h1
        exact h1
      have hfn : (fun q : Plane => rodDiag n q.1 i j) =
          fun q => (1 - rodProj n) i j + q.1 ^ 2 * rodProj n i j := by
        funext q; simp [rodDiag]
      rw [hfn]
      have hfd := (hasFDerivAt_const ((1 - rodProj n) i j) p).fun_add (hsq.mul_const (rodProj n i j))
      unfold partialP
      rw [hfd.fderiv]
      simp [dir]
    have hBD_diff : ∀ i j, DifferentiableAt ℝ (fun q : Plane => (B q * rodDiag n q.1) i j) p := by
      intro i j
      have hfn : (fun q : Plane => (B q * rodDiag n q.1) i j) =
          fun q => ∑ k : Fin 3, B q i k * rodDiag n q.1 k j := by
        funext q; simp [Matrix.mul_apply]
      rw [hfn]
      exact DifferentiableAt.fun_sum fun k _ => (hBp_diff i k).fun_mul (hD_diff k j)
    have hmul : HasFDerivAt (fun q => B q * rodDiag n q.1)
        (jet (partialMat 0 B p * rodDiag n p.1 + B p * ((2 * p.1) • rodProj n))
             (partialMat 1 B p * rodDiag n p.1)) p := by
      have h0 := hasFDerivAt_mat_of_entries hBD_diff
      have hp0 : partialMat 0 (fun q => B q * rodDiag n q.1) p =
          partialMat 0 B p * rodDiag n p.1 + B p * ((2 * p.1) • rodProj n) := by
        ext i j
        unfold partialMat
        have hfn : (fun q : Plane => (B q * rodDiag n q.1) i j) =
            fun q => ∑ k : Fin 3, B q i k * rodDiag n q.1 k j := by
          funext q; simp [Matrix.mul_apply]
        rw [hfn, partialP_sum 0 Finset.univ (fun k _ => (hBp_diff i k).fun_mul (hD_diff k j))]
        simp_rw [partialP_mul 0 (hBp_diff i _) (hD_diff _ j), hD_p0]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib]
        rfl
      have hp1 : partialMat 1 (fun q => B q * rodDiag n q.1) p =
          partialMat 1 B p * rodDiag n p.1 := by
        ext i j
        unfold partialMat
        have hfn : (fun q : Plane => (B q * rodDiag n q.1) i j) =
            fun q => ∑ k : Fin 3, B q i k * rodDiag n q.1 k j := by
          funext q; simp [Matrix.mul_apply]
        rw [hfn, partialP_sum 1 Finset.univ (fun k _ => (hBp_diff i k).fun_mul (hD_diff k j))]
        simp_rw [partialP_mul 1 (hBp_diff i _) (hD_diff _ j), hD_p1, mul_zero, add_zero]
        rfl
      rwa [hp0, hp1] at h0
    have hBinv : (B p)⁻¹ * B p = 1 :=
      Matrix.nonsing_inv_mul (B p) (isUnit_iff_ne_zero.mpr hBp_det)
    have hEr : rodProj n * rodDiag n p.1 = (p.1 ^ 2) • rodProj n := by
      unfold rodDiag
      rw [mul_add, mul_sub, mul_one, rodProj_mul_self hn, sub_self, zero_add,
        Matrix.mul_smul, rodProj_mul_self hn]
    have hU_eq : p.1⁻¹ • (U p * G p) =
        partialMat 0 B p * rodDiag n p.1 + B p * ((2 * p.1) • rodProj n) := by
      rw [hG_p]
      simp only [U, add_mul, Matrix.smul_mul, smul_add, smul_smul]
      have h1 : (partialMat 0 B p * (B p)⁻¹) * (B p * rodDiag n p.1) =
          partialMat 0 B p * rodDiag n p.1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B p)⁻¹, hBinv, Matrix.one_mul]
      have h2 : (B p * rodProj n * (B p)⁻¹) * (B p * rodDiag n p.1) =
          (p.1 ^ 2) • (B p * rodProj n) := by
        rw [Matrix.mul_assoc (B p * rodProj n), ← Matrix.mul_assoc (B p)⁻¹, hBinv,
          Matrix.one_mul, Matrix.mul_assoc, hEr, Matrix.mul_smul]
      rw [h1, h2, inv_mul_cancel₀ hp_pos.ne', one_smul, smul_smul, Matrix.mul_smul]
      congr 1
      rw [show p.1⁻¹ * 2 * p.1 ^ 2 = 2 * p.1 by field_simp [hp_pos.ne']]
    have hV_eq : p.1⁻¹ • (V p * G p) = partialMat 1 B p * rodDiag n p.1 := by
      rw [hG_p]
      simp only [V, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hp_pos.ne', one_smul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B p)⁻¹, hBinv, Matrix.one_mul]
    rw [hU_eq, hV_eq]
    exact hmul.congr_of_eventuallyEq hfac_p
  · have hB1 : ∀ i j, ContDiffAt ℝ 1 (fun p => B p i j) (0, x₀) :=
      fun i j => (hB i j).of_le (by norm_num)
    have hBinv1 : ∀ i j, ContDiffAt ℝ 1 (fun p => (B p)⁻¹ i j) (0, x₀) :=
      fun i j => contDiffAt_inv_entry hB1 hB_det i j
    have hdB1 : ∀ a : Fin 2, ∀ i j, ContDiffAt ℝ 1 (fun p => partialMat a B p i j) (0, x₀) := by
      intro a i j
      exact ((hB i j).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hU1 : ∀ i j, ContDiffAt ℝ 1 (fun p => U p i j) (0, x₀) := by
      intro i j
      have hfn : (fun p => U p i j) =
          fun p => p.1 * (∑ k : Fin 3, partialMat 0 B p i k * (B p)⁻¹ k j) +
            2 * (∑ k : Fin 3, (∑ m : Fin 3, B p i m * rodProj n m k) * (B p)⁻¹ k j) := by
        funext p
        simp [U, Matrix.mul_apply]
      rw [hfn]
      refine (contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdB1 0 i k).mul (hBinv1 k j))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
          (ContDiffAt.sum fun m _ => (hB1 i m).mul contDiffAt_const).mul (hBinv1 k j)))
    have hV1 : ∀ i j, ContDiffAt ℝ 1 (fun p => V p i j) (0, x₀) := by
      intro i j
      have hfn : (fun p => V p i j) =
          fun p => p.1 * (∑ k : Fin 3, partialMat 1 B p i k * (B p)⁻¹ k j) := by
        funext p
        simp [V, Matrix.mul_apply]
      rw [hfn]
      exact contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdB1 1 i k).mul (hBinv1 k j))
    have hcont_partial : ∀ {M : Plane → Mat},
        (∀ i j, ContDiffAt ℝ 1 (fun p => M p i j) (0, x₀)) →
        ∀ a : Fin 2, ContinuousAt (partialMat a M) (0, x₀) := by
      intro M hM a
      exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        (((hM i j).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    refine ⟨partialMat 0 U, partialMat 1 U, partialMat 0 V, partialMat 1 V,
      hasFDerivAt_mat_of_entries (fun i j => (hU1 i j).differentiableAt one_ne_zero),
      hasFDerivAt_mat_of_entries (fun i j => (hV1 i j).differentiableAt one_ne_zero),
      hcont_partial hU1 0, hcont_partial hU1 1, hcont_partial hV1 0, hcont_partial hV1 1⟩

/-! ## §6.3 Nondegenerate open horizon rod -/

/-- Determinant of the `2×2` angular subblock of a `3×3` Gram matrix. -/
def angularDet (G : Mat) : ℝ :=
  G 1 1 * G 2 2 - G 1 2 * G 2 1

/-- Schur complement lapse `s = -G₀₀ + G₀ₐ λᵃᵇ G_{b0}` for a symmetric `3×3` Gram matrix. -/
def schurLapse (G : Mat) : ℝ :=
  -G 0 0 + (G 2 2 * (G 0 1) ^ 2 - 2 * G 1 2 * G 0 1 * G 0 2 + G 1 1 * (G 0 2) ^ 2) / angularDet G

/-- Exact cofactor identity: for any symmetric `3×3` Gram matrix `G` with `angularDet G ≠ 0`,
`schurLapse G = -G.det / angularDet G`. -/
theorem schurLapse_eq_neg_det_div {G : Mat} (hsym : Gᵀ = G) (hdet_ang : angularDet G ≠ 0) :
    schurLapse G = -G.det / angularDet G := by
  have h10 : G 1 0 = G 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 1) 2
  unfold schurLapse
  unfold angularDet at hdet_ang ⊢
  rw [Matrix.det_fin_three, h10, h20, h21]
  rw [h21] at hdet_ang
  apply mul_right_cancel₀ hdet_ang
  rw [add_mul, div_mul_cancel₀ _ hdet_ang, div_mul_cancel₀ _ hdet_ang]
  ring

/-- Basis change matrix from stationary frame `(T, Φ₁, Φ₂)` to corotating frame
`(T + Ω₁ Φ₁ + Ω₂ Φ₂, Φ₁, Φ₂)`. -/
def corotatingChange (Ω₁ Ω₂ : ℝ) : Mat :=
  Matrix.of ![![1, 0, 0], ![Ω₁, 1, 0], ![Ω₂, 0, 1]]

lemma corotatingChange_det (Ω₁ Ω₂ : ℝ) : (corotatingChange Ω₁ Ω₂).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [corotatingChange]

/-- Frame invariance of the Schur complement lapse (§6.3): passing from stationary to
corotating frame leaves `det G`, `angularDet G`, and `schurLapse G` unchanged. -/
theorem schurLapse_corotating_invariant {G : Mat} (hsym : Gᵀ = G) (hdet_ang : angularDet G ≠ 0)
    (Ω₁ Ω₂ : ℝ) :
    let Gc := (corotatingChange Ω₁ Ω₂)ᵀ * G * corotatingChange Ω₁ Ω₂
    Gc.det = G.det ∧ angularDet Gc = angularDet G ∧ schurLapse Gc = schurLapse G := by
  intro Gc
  have hdet : Gc.det = G.det := by
    simp [Gc, Matrix.det_mul, Matrix.det_transpose, corotatingChange_det]
  have hang : angularDet Gc = angularDet G := by
    unfold angularDet Gc corotatingChange
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hcsym : Gcᵀ = Gc := by
    simp [Gc, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  refine ⟨hdet, hang, ?_⟩
  rw [schurLapse_eq_neg_det_div hcsym (by rwa [hang]),
    schurLapse_eq_neg_det_div hsym hdet_ang, hdet, hang]

/-- Nondegenerate open horizon collar relation (§6.3):
at `p = 0`, where the reflected Gaussian null orbit metric has
`q(0, σ) = diag(1, 1 / D(σ))` (`D(σ) > 0`) and the doubled area coordinate satisfies
`∂_p y(0, σ) = 2 κ √(D(σ))`, `∂_σ y(0, σ) = 0`,
the Hodge conjugacy `dx = *_q dy` gives `∂_p x(0, σ) = 0` and `∂_σ x(0, σ) = 2 κ`. -/
theorem horizon_collar_dx_eq_two_kappa {q : Plane → BaseMat} {y x : Plane → ℝ}
    {κ D σ : ℝ} (hD : 0 < D)
    (hq : q (0, σ) = Matrix.of ![![1, 0], ![0, D⁻¹]])
    (hy0 : partialP 0 y (0, σ) = 2 * κ * Real.sqrt D)
    (hy1 : partialP 1 y (0, σ) = 0)
    (hconj : ∀ a : Fin 2, partialP a x (0, σ) = hodgeStar q y (0, σ) a) :
    partialP 0 x (0, σ) = 0 ∧ partialP 1 x (0, σ) = 2 * κ := by
  have hdet : (q (0, σ)).det = D⁻¹ := by
    rw [hq, Matrix.det_fin_two]
    simp
  have hinv : (q (0, σ))⁻¹ = Matrix.of ![![1, 0], ![0, D]] := by
    have hmul : q (0, σ) * Matrix.of ![![1, 0], ![0, D]] = 1 := by
      rw [hq]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD.ne']
    exact Matrix.inv_eq_right_inv hmul
  have hsqrt : Real.sqrt (q (0, σ)).det = (Real.sqrt D)⁻¹ := by
    rw [hdet, Real.sqrt_inv]
  constructor
  · rw [hconj 0, hodgeStar, hinv, hy0, hy1]
    simp
  · rw [hconj 1, hodgeStar, hsqrt, hinv, hy0, hy1]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
      one_mul]
    have hsne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    field_simp [hsne]

/-- Doubled Weyl length of a nondegenerate horizon (§6.3):
integrating `∂_σ x(0, σ) = 2κ` over `[σ0, σ1]` gives `x(0, σ1) - x(0, σ0) = 2κ (σ1 - σ0) > 0`. -/
theorem horizon_weyl_length {x : Plane → ℝ} {κ σ0 σ1 : ℝ}
    (hκ : 0 < κ) (hσ : σ0 < σ1)
    (hderiv : ∀ σ ∈ uIcc σ0 σ1, HasDerivAt (fun s => x (0, s)) (2 * κ) σ) :
    x (0, σ1) - x (0, σ0) = 2 * κ * (σ1 - σ0) ∧ 0 < x (0, σ1) - x (0, σ0) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_const.intervalIntegrable σ0 σ1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have heq : x (0, σ1) - x (0, σ0) = 2 * κ * (σ1 - σ0) := by linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos (mul_pos two_pos hκ) (sub_pos.mpr hσ)

/-- Discharge of `Weyl.PolarBounds w n 0` (`K = 0`) for a nondegenerate horizon `h > 0` (§6.3):
local boundedness of the physical currents `U, V` on bounded subsets of the closed half-plane
directly yields `PolarBounds` with zero polar profile `K = 0`. -/
theorem polarBounds_zero_of_local_bound {w : Weyl} {n : Vec}
    (hb : ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
      ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M) :
    w.PolarBounds n 0 where
  regular := continuous_const
  transverse _ := by simp
  bounded C := by
    obtain ⟨M, hM⟩ := hb C
    refine ⟨M, fun p hp0 hp1 hp2 => ?_⟩
    have h0 : ∀ c : ℝ, Matrix.of (c • fun (_ _ : Fin 3) => (0 : ℝ)) = 0 := fun c => by
      ext i j; simp
    simpa [Matrix.vecMulVec, h0] using hM p hp0 hp1 hp2

end

end TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
