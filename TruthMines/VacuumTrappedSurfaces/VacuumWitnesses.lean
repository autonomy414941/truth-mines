module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.VacuumTrappedSurfaces.CompensatedIdentities

/-!
# Explicit non-flat 3D Einstein vacuum witnesses and trapped 2-sphere regime separation

This module constructs the global smooth 1-parameter family of non-flat, non-Einstein,
non-spherically-symmetric 3D Einstein vacuum initial data sets `(horoVacuumMetric3 α,
horoVacuumExtrinsic3 α)` (`α : ℝ`) on `ℝ³`:

* `g_α(x) = diag(exp(2 α x₁), 1, 1)`, `k_α(x) = - (α / √3) g_α(x)`,
* `R(g_α) ≡ - 2 α²`, `Ric(g_α)(0) = diag(-α², -α², 0) ≠ 0` (for `α ≠ 0`),
* `(g_α, k_α)` satisfies both exact nonlinear 3D Einstein vacuum constraint equations
  `SatisfiesVacuumConstraints3` globally on `ℝ³` (`Set.univ`) for every `α : ℝ`,
* **Small-data non-vacuity (`horoVacuum_small_on_ball`)**: on every bounded ball `B(0, R) ⊂ ℝ³`,
  `g_α → e` in `C²(B(0, R))` (hence in `L^∞ ∩ H^{3/2}`) and `k_α → 0` in `C¹(B(0, R))`
  (hence in `H^{1/2}`) as `α → 0`, providing an explicit non-flat vacuum witness in the small-data
  trapped-surface-free regime,
* **Large-data trapped 2-sphere (`isTrappedSurface3_horoTrappedSphere3`)**: at `α = 1`, the level
  set `horoTrappedSphere3` of `(1/2)(e^{x₁} + e^{-x₁} + x₀² e^{x₁}) - 1 + x₂² / 64 - 256 = 0` is a
  smooth compact embedded closed `2`-surface on which both outgoing and ingoing null expansions are
  strictly negative (`|H_{g₁}| < 2 / √3 = - tr_{S, g₁} k₁`), proving that the smallness threshold
  cannot be dropped even within this single global 3D vacuum family.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-! ### Coordinate and exponential partial-derivative helpers on `Vec3` -/

lemma hasFDerivAt_coord3 (j : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y j) (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt

lemma differentiableAt_coord3 (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 => y j) x :=
  (hasFDerivAt_coord3 j x).differentiableAt

lemma contDiff_coord3 {n : ℕ∞ω} (j : Fin 3) :
    ContDiff ℝ n (fun y : Vec3 => y j) :=
  (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff

lemma pderiv3_coord3 (i j : Fin 3) (x : Vec3) :
    pderiv3 i (fun y : Vec3 => y j) x = if i = j then 1 else 0 := by
  unfold pderiv3
  rw [(hasFDerivAt_coord3 j x).fderiv]
  simp [basisVec3, EuclideanSpace.single, eq_comm]

lemma pderiv3_const_mul (i : Fin 3) (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (_hf : DifferentiableAt ℝ f x) :
    pderiv3 i (fun y => c * f y) x = c * pderiv3 i f x := by
  unfold pderiv3
  rw [fderiv_const_mul _hf]
  rfl

lemma pderiv3_neg (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    pderiv3 i (fun y => - f y) x = - pderiv3 i f x := by
  change fderiv ℝ (-f) x (basisVec3 i) = - pderiv3 i f x
  rw [fderiv_neg]
  rfl

lemma pderiv3_exp (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x) :
    pderiv3 i (fun y => Real.exp (f y)) x = Real.exp (f x) * pderiv3 i f x := by
  have hcomp := (Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change (fderiv ℝ (Real.exp ∘ f) x) (basisVec3 i) = _
  rw [hcomp.fderiv]
  simp [pderiv3]

lemma pderiv3_sq (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x) :
    pderiv3 i (fun y => (f y) ^ 2) x = 2 * f x * pderiv3 i f x := by
  have hsq : (fun y => (f y) ^ 2) = fun y => f y * f y := by ext y; ring
  rw [hsq, pderiv3_mul i hf hf]
  ring

/-! ### Global non-flat 3D Einstein vacuum family `(horoVacuumMetric3 α, horoVacuumExtrinsic3 α)` -/

/-- Global smooth Riemannian metric `g_α(x) = diag(exp(2 α x₁), 1, 1)` on `ℝ³`. -/
def horoVacuumMetric3 (α : ℝ) : Sym2Field3 :=
  fun x => Matrix.diagonal ![Real.exp (2 * α * x 1), (1 : ℝ), (1 : ℝ)]

/-- Extrinsic curvature `k_α(x) = - (α / √3) g_α(x)` paired with `horoVacuumMetric3 α`. -/
def horoVacuumExtrinsic3 (α : ℝ) : Sym2Field3 :=
  fun x => - (α / Real.sqrt 3) • horoVacuumMetric3 α x

/-- Explicit diagonal matrix inverse `diag(exp(-2 α x₁), 1, 1)` of `horoVacuumMetric3 α x`. -/
def horoVacuumInv3 (α : ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.exp (- (2 * α * x 1)), (1 : ℝ), (1 : ℝ)]

lemma horoVacuumMetric3_mul_inv (α : ℝ) (x : Vec3) :
    horoVacuumMetric3 α x * horoVacuumInv3 α x = 1 := by
  unfold horoVacuumMetric3 horoVacuumInv3
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Real.exp_add]

lemma horoVacuumMetric3_inv (α : ℝ) (x : Vec3) :
    (horoVacuumMetric3 α x)⁻¹ = horoVacuumInv3 α x := by
  refine Matrix.inv_eq_right_inv (horoVacuumMetric3_mul_inv α x)

lemma horoVacuumMetric3_isSymm (α : ℝ) (x : Vec3) :
    (horoVacuumMetric3 α x).IsSymm := by
  unfold horoVacuumMetric3
  exact Matrix.isSymm_diagonal _

lemma horoVacuumExtrinsic3_isSymm (α : ℝ) (x : Vec3) :
    (horoVacuumExtrinsic3 α x).IsSymm := by
  unfold Matrix.IsSymm horoVacuumExtrinsic3
  rw [Matrix.transpose_smul, (horoVacuumMetric3_isSymm α x).eq]

lemma horoVacuumMetric3_posDef (α : ℝ) (x : Vec3) :
    (horoVacuumMetric3 α x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (horoVacuumMetric3 α x).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using
      congr_arg (fun M => M i j) (horoVacuumMetric3_isSymm α x)
  refine ⟨hherm, fun v hv => ?_⟩
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    ext i
    fin_cases i <;> simp [h0]
  have hexp : 0 < Real.exp (2 * α * x 1) := Real.exp_pos _
  have hval : star v ⬝ᵥ (horoVacuumMetric3 α x).mulVec v =
      Real.exp (2 * α * x 1) * (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    simp [horoVacuumMetric3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.diagonal_apply]
    ring
  rw [hval]
  rcases hne with h0 | h1 | h2
  · have : 0 < Real.exp (2 * α * x 1) * (v 0) ^ 2 := mul_pos hexp (sq_pos_of_ne_zero h0)
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [mul_nonneg (le_of_lt hexp) (sq_nonneg (v 0)), sq_nonneg (v 2)]
  · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [mul_nonneg (le_of_lt hexp) (sq_nonneg (v 0)), sq_nonneg (v 1)]

lemma pderiv3_horoVacuumMetric3 (α : ℝ) (x : Vec3) (k a b : Fin 3) :
    pderiv3 k (fun y => horoVacuumMetric3 α y a b) x =
      if k = 1 ∧ a = 0 ∧ b = 0 then 2 * α * Real.exp (2 * α * x 1) else 0 := by
  have hd_lin : ∀ y : Vec3, DifferentiableAt ℝ (fun z : Vec3 => 2 * α * z 1) y :=
    fun y => (differentiableAt_coord3 1 y).const_mul (2 * α)
  have hp_lin : ∀ m : Fin 3, pderiv3 m (fun z : Vec3 => 2 * α * z 1) x =
      if m = 1 then 2 * α else 0 := by
    intro m
    have h1 : (fun z : Vec3 => 2 * α * z 1) = fun z : Vec3 => (2 * α) * z 1 := rfl
    rw [h1, pderiv3_const_mul m (2 * α) (differentiableAt_coord3 1 x), pderiv3_coord3 m 1 x]
    split_ifs <;> ring
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    have h00 : (fun y => horoVacuumMetric3 α y 0 0) = fun y => Real.exp (2 * α * y 1) := by
      ext y; simp [horoVacuumMetric3]
    rw [h00, pderiv3_exp k (hd_lin x), hp_lin k]
    fin_cases k <;> (simp; try ring)
  · have hconst : (fun y => horoVacuumMetric3 α y a b) =
        fun _ => horoVacuumMetric3 α 0 a b := by
      ext y
      fin_cases a <;> fin_cases b <;>
        simp [horoVacuumMetric3] at hab ⊢
    rw [hconst, pderiv3_const, ite_eq_right_iff.mpr (fun h => False.elim (hab h.2))]
lemma christoffel3_horoVacuumMetric3 (α : ℝ) (x : Vec3) (c a b : Fin 3) :
    christoffel3 (horoVacuumMetric3 α) x c a b =
      if c = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then α
      else if c = 1 ∧ a = 0 ∧ b = 0 then - α * Real.exp (2 * α * x 1)
      else 0 := by
  unfold christoffel3
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, pderiv3_horoVacuumMetric3, horoVacuumInv3]
  have hexp_cancel : Real.exp (- (2 * α * x 1)) * (2 * α * Real.exp (2 * α * x 1)) = 2 * α := by
    calc
      Real.exp (- (2 * α * x 1)) * (2 * α * Real.exp (2 * α * x 1))
          = 2 * α * (Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1)) := by ring
      _ = 2 * α * Real.exp (- (2 * α * x 1) + (2 * α * x 1)) := by rw [← Real.exp_add]
      _ = 2 * α := by simp
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp <;>
    try (nlinarith [hexp_cancel])

lemma ricci3_horoVacuumMetric3 (α : ℝ) (x : Vec3) (i j : Fin 3) :
    ricci3 (horoVacuumMetric3 α) x i j =
      if i = 0 ∧ j = 0 then - α ^ 2 * Real.exp (2 * α * x 1)
      else if i = 1 ∧ j = 1 then - α ^ 2
      else 0 := by
  have hd_lin : DifferentiableAt ℝ (fun z : Vec3 => 2 * α * z 1) x :=
    (differentiableAt_coord3 1 x).const_mul (2 * α)
  have hd_exp : DifferentiableAt ℝ (fun y : Vec3 => Real.exp (2 * α * y 1)) x := by
    change DifferentiableAt ℝ (Real.exp ∘ fun z : Vec3 => 2 * α * z 1) x
    exact Real.differentiable_exp.differentiableAt.comp x hd_lin
  have hp_chr100 : ∀ m : Fin 3,
      pderiv3 m (fun y => christoffel3 (horoVacuumMetric3 α) y 1 0 0) x =
        if m = 1 then - 2 * α ^ 2 * Real.exp (2 * α * x 1) else 0 := by
    intro m
    have hfun : (fun y => christoffel3 (horoVacuumMetric3 α) y 1 0 0) =
        fun y => (- α) * Real.exp (2 * α * y 1) := by
      ext y; rw [christoffel3_horoVacuumMetric3]; simp
    rw [hfun, pderiv3_const_mul m (- α) hd_exp, pderiv3_exp m hd_lin]
    have h1 : (fun z : Vec3 => 2 * α * z 1) = fun z : Vec3 => (2 * α) * z 1 := rfl
    rw [h1, pderiv3_const_mul m (2 * α) (differentiableAt_coord3 1 x), pderiv3_coord3 m 1 x]
    fin_cases m <;> (simp; try ring)
  have hp_chr_const : ∀ (m c a b : Fin 3), ¬(c = 1 ∧ a = 0 ∧ b = 0) →
      pderiv3 m (fun y => christoffel3 (horoVacuumMetric3 α) y c a b) x = 0 := by
    intro m c a b hne
    have hconst : (fun y => christoffel3 (horoVacuumMetric3 α) y c a b) =
        fun _ => christoffel3 (horoVacuumMetric3 α) 0 c a b := by
      ext y
      fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp [christoffel3_horoVacuumMetric3] at hne ⊢
    rw [hconst, pderiv3_const]
  unfold ricci3
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
  · repeat rw [hp_chr100]
    repeat rw [hp_chr_const _ _ _ _ (by decide)]
    simp only [christoffel3_horoVacuumMetric3]
    norm_num
    try ring

/-- For every `α ≠ 0`, `horoVacuumMetric3 α` has non-vanishing, anisotropic Ricci curvature
(`Ric₁₁(0) = -α² ≠ 0` while `Ric₂₂(0) = 0`), certifying that it is neither flat nor Einstein. -/
theorem ricci3_horoVacuumMetric3_nonflat {α : ℝ} (hα : α ≠ 0) :
    ricci3 (horoVacuumMetric3 α) 0 1 1 = - α ^ 2 ∧
    ricci3 (horoVacuumMetric3 α) 0 1 1 ≠ 0 ∧
    ricci3 (horoVacuumMetric3 α) 0 2 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ricci3_horoVacuumMetric3]; simp
  · rw [ricci3_horoVacuumMetric3]; simp [hα]
  · rw [ricci3_horoVacuumMetric3]; simp

theorem scalarCurvature3_horoVacuumMetric3 (α : ℝ) (x : Vec3) :
    scalarCurvature3 (horoVacuumMetric3 α) x = - 2 * α ^ 2 := by
  unfold scalarCurvature3
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, ricci3_horoVacuumMetric3, horoVacuumInv3, Matrix.diagonal_apply]
  norm_num
  have hexp : Real.exp (- (2 * α * x 1)) * (- α ^ 2 * Real.exp (2 * α * x 1)) = - α ^ 2 := by
    calc
      Real.exp (- (2 * α * x 1)) * (- α ^ 2 * Real.exp (2 * α * x 1))
          = - α ^ 2 * (Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1)) := by ring
      _ = - α ^ 2 * Real.exp (- (2 * α * x 1) + 2 * α * x 1) := by rw [← Real.exp_add]
      _ = - α ^ 2 := by simp
  linarith

lemma covTrace3_horoVacuum (α : ℝ) (x : Vec3) :
    covTrace3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) x = - Real.sqrt 3 * α := by
  unfold covTrace3 horoVacuumExtrinsic3
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, horoVacuumInv3, horoVacuumMetric3, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  norm_num
  have hexp : Real.exp (- (2 * α * x 1)) * (α / Real.sqrt 3 * Real.exp (2 * α * x 1)) =
      α / Real.sqrt 3 := by
    calc
      Real.exp (- (2 * α * x 1)) * (α / Real.sqrt 3 * Real.exp (2 * α * x 1))
          = (α / Real.sqrt 3) * (Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1)) := by ring
      _ = (α / Real.sqrt 3) * Real.exp (- (2 * α * x 1) + 2 * α * x 1) := by rw [← Real.exp_add]
      _ = α / Real.sqrt 3 := by simp
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [hexp]
  field_simp [h3ne]
  rw [hsq3]
  ring

lemma covNormSq3_horoVacuum (α : ℝ) (x : Vec3) :
    covNormSq3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) x = α ^ 2 := by
  unfold covNormSq3 horoVacuumExtrinsic3
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, horoVacuumInv3, horoVacuumMetric3, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  norm_num
  have hexp : Real.exp (- (2 * α * x 1)) * Real.exp (- (2 * α * x 1)) *
      (α / Real.sqrt 3 * Real.exp (2 * α * x 1)) *
      (α / Real.sqrt 3 * Real.exp (2 * α * x 1)) = (α / Real.sqrt 3) ^ 2 := by
    calc
      Real.exp (- (2 * α * x 1)) * Real.exp (- (2 * α * x 1)) *
          (α / Real.sqrt 3 * Real.exp (2 * α * x 1)) *
          (α / Real.sqrt 3 * Real.exp (2 * α * x 1))
          = (α / Real.sqrt 3) ^ 2 *
              ((Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1)) *
               (Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1))) := by ring
      _ = (α / Real.sqrt 3) ^ 2 *
              (Real.exp (- (2 * α * x 1) + 2 * α * x 1) *
               Real.exp (- (2 * α * x 1) + 2 * α * x 1)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = (α / Real.sqrt 3) ^ 2 := by simp
  rw [hexp]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h3ne]
  nlinarith [hsq3]

lemma covDiv3_horoVacuum (α : ℝ) (x : Vec3) (i : Fin 3) :
    covDiv3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) x i = 0 := by
  have hp_k : ∀ a b c : Fin 3,
      pderiv3 a (fun y => horoVacuumExtrinsic3 α y b c) x =
        - (α / Real.sqrt 3) * pderiv3 a (fun y => horoVacuumMetric3 α y b c) x := by
    intro a b c
    have hfun : (fun y => horoVacuumExtrinsic3 α y b c) =
        fun y => (- (α / Real.sqrt 3)) * horoVacuumMetric3 α y b c := by
      ext y; simp [horoVacuumExtrinsic3]
    have hd : DifferentiableAt ℝ (fun y => horoVacuumMetric3 α y b c) x := by
      by_cases hbc : b = 0 ∧ c = 0
      · rcases hbc with ⟨rfl, rfl⟩
        have h00 : (fun y => horoVacuumMetric3 α y 0 0) = fun y => Real.exp (2 * α * y 1) := by
          ext y; simp [horoVacuumMetric3]
        rw [h00]
        change DifferentiableAt ℝ (Real.exp ∘ fun z : Vec3 => 2 * α * z 1) x
        exact Real.differentiable_exp.differentiableAt.comp x
          ((differentiableAt_coord3 1 x).const_mul (2 * α))
      · have hc : (fun y => horoVacuumMetric3 α y b c) =
            fun _ => horoVacuumMetric3 α 0 b c := by
          ext y
          fin_cases b <;> fin_cases c <;>
            simp [horoVacuumMetric3] at hbc ⊢
        rw [hc]
        exact differentiableAt_const _
    rw [hfun, pderiv3_const_mul a (- (α / Real.sqrt 3)) hd]
  unfold covDiv3
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, hp_k, pderiv3_horoVacuumMetric3]
  simp only [christoffel3_horoVacuumMetric3, horoVacuumInv3, horoVacuumExtrinsic3, horoVacuumMetric3,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  have hexp : Real.exp (- (2 * α * x 1)) * Real.exp (2 * α * x 1) = 1 := by
    rw [← Real.exp_add]; simp
  fin_cases i <;> (dsimp only; norm_num; try (nlinarith [hexp]))

/-- Global exact nonlinear 3D Einstein vacuum constraint satisfaction on `ℝ³` (`Set.univ`)
for the 1-parameter family `(horoVacuumMetric3 α, horoVacuumExtrinsic3 α)` (`α : ℝ`). -/
theorem satisfiesVacuumConstraints3_horoVacuum (α : ℝ) :
    SatisfiesVacuumConstraints3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) Set.univ := by
  refine
    { riemannian := fun x _ => horoVacuumMetric3_posDef α x
      symExtrinsic := fun x _ => horoVacuumExtrinsic3_isSymm α x
      hamiltonian := fun x _ => ?_
      momentum := fun x _ i => ?_ }
  · rw [scalarCurvature3_horoVacuumMetric3, covTrace3_horoVacuum, covNormSq3_horoVacuum]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq3]
  · rw [covDiv3_horoVacuum]
    have htr_const : covTrace3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) =
        fun _ => - Real.sqrt 3 * α := by
      ext y; exact covTrace3_horoVacuum α y
    rw [htr_const, pderiv3_const]
    ring

/-- Small-data non-vacuity on bounded domains: for every radius `R > 0` and tolerance `ε > 0`,
there exists `α > 0` such that `(horoVacuumMetric3 α, horoVacuumExtrinsic3 α)` is a smooth,
non-flat exact 3D vacuum solution on `ℝ³` whose metric perturbation `g_α - e`, metric gradient
`∇g_α`, and extrinsic curvature `k_α` are uniformly `< ε` on `Metric.closedBall 0 R`. -/
theorem horoVacuum_small_on_ball (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ α > 0,
      SatisfiesVacuumConstraints3 (horoVacuumMetric3 α) (horoVacuumExtrinsic3 α) Set.univ ∧
      ricci3 (horoVacuumMetric3 α) 0 1 1 ≠ 0 ∧
      (∀ x ∈ Metric.closedBall (0 : Vec3) R,
        frobNormSq3 (horoVacuumMetric3 α x - euclidMetric3 x) < ε ^ 2 ∧
        gradFrobNormSq3 (horoVacuumMetric3 α) x < ε ^ 2 ∧
        frobNormSq3 (horoVacuumExtrinsic3 α x) < ε ^ 2) := by
  let δ : ℝ := min (1 / (4 * R)) (ε / (16 * (R + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (div_pos one_pos (by linarith)) (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, satisfiesVacuumConstraints3_horoVacuum δ,
    (ricci3_horoVacuumMetric3_nonflat (ne_of_gt hδ_pos)).2.1, fun x hx => ?_⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hx1_abs : |x 1| ≤ R := by
    have hsq : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have h1 : |x 1| ≤ |‖x‖| := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg x)] at h1
    exact h1.trans hx_norm
  have h2δx : |2 * δ * x 1| ≤ 2 * δ * R := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hδ_pos]
    exact mul_le_mul_of_nonneg_left hx1_abs (by positivity)
  have h2δR_le1 : 2 * δ * R ≤ 1 / 2 := by
    have : δ ≤ 1 / (4 * R) := min_le_left _ _
    have hRne : R ≠ 0 := ne_of_gt hR
    have : 2 * δ * R ≤ 2 * (1 / (4 * R)) * R := by nlinarith
    have hcancel : 2 * (1 / (4 * R)) * R = 1 / 2 := by field_simp [hRne]; ring
    linarith
  -- Using Mathlib's `Real.abs_exp_sub_one_le` (`|t| ≤ 1 → |exp t - 1| ≤ 2 * |t|`)
  -- proved directly from `Real.add_one_le_exp` on `t` and `-t`:
  have hexp_le_2 : Real.exp (2 * δ * x 1) ≤ 2 := by
    have h1 : 2 * δ * x 1 ≤ 1 / 2 := (le_abs_self _).trans h2δx |>.trans h2δR_le1
    have hhalf : Real.exp (2 * δ * x 1) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (- (1 / 2 : ℝ))]
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (- (1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_le_e : Real.exp (2 * δ * x 1) ≤ 4 := by linarith
  have hexp_diff : |Real.exp (2 * δ * x 1) - 1| ≤ 4 * δ * R := by
    by_cases hnonneg : 0 ≤ 2 * δ * x 1
    · have hge1 : 1 ≤ Real.exp (2 * δ * x 1) := Real.one_le_exp hnonneg
      have hneg : 1 - 2 * δ * x 1 ≤ Real.exp (- (2 * δ * x 1)) := by
        linarith [Real.add_one_le_exp (- (2 * δ * x 1))]
      have hprod : Real.exp (2 * δ * x 1) * Real.exp (- (2 * δ * x 1)) = 1 := by
        rw [← Real.exp_add]; simp
      have hub : Real.exp (2 * δ * x 1) - 1 ≤ 2 * δ * x 1 * Real.exp (2 * δ * x 1) := by
        nlinarith [Real.exp_pos (2 * δ * x 1)]
      rw [abs_of_nonneg (by linarith)]
      have h2δx_le : 2 * δ * x 1 ≤ 2 * δ * R := (le_abs_self _).trans h2δx
      have hmul2 : 2 * δ * x 1 * Real.exp (2 * δ * x 1) ≤ 2 * δ * x 1 * 2 :=
        mul_le_mul_of_nonneg_left hexp_le_2 hnonneg
      linarith
    · push Not at hnonneg
      have hle1 : Real.exp (2 * δ * x 1) ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hnonneg)
      have hlb : 1 + 2 * δ * x 1 ≤ Real.exp (2 * δ * x 1) := by
        linarith [Real.add_one_le_exp (2 * δ * x 1)]
      rw [abs_of_nonpos (by linarith)]
      have hx1_ge : - R ≤ x 1 := neg_le_of_abs_le hx1_abs
      nlinarith
  have hδ_eps : δ ≤ ε / (16 * (R + 1)) := min_le_right _ _
  have h4δR_lt : 4 * δ * R < ε := by
    have : 4 * δ * R ≤ 4 * (ε / (16 * (R + 1))) * R := by nlinarith
    have hpos_den : 0 < 16 * (R + 1) := by linarith
    have hfrac : 4 * (ε / (16 * (R + 1))) * R < ε := by
      rw [div_eq_mul_inv]
      have : 4 * R < 16 * (R + 1) := by linarith
      have hmul : 4 * R * (16 * (R + 1))⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ hpos_den]; linarith
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hfrob : frobNormSq3 (horoVacuumMetric3 δ x - euclidMetric3 x) =
        (Real.exp (2 * δ * x 1) - 1) ^ 2 := by
      unfold frobNormSq3 horoVacuumMetric3 euclidMetric3
      simp [Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hfrob, ← sq_abs]
    exact sq_lt_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_pos hε]; linarith)
  · have hgfrob : gradFrobNormSq3 (horoVacuumMetric3 δ) x =
        (2 * δ * Real.exp (2 * δ * x 1)) ^ 2 := by
      unfold gradFrobNormSq3
      simp [Fin.sum_univ_three, pderiv3_horoVacuumMetric3]
    rw [hgfrob]
    have h2δe : 2 * δ * Real.exp (2 * δ * x 1) < ε := by
      have h1 : 2 * δ * Real.exp (2 * δ * x 1) ≤ 8 * δ := by nlinarith
      have h2 : 8 * δ ≤ 8 * (ε / (16 * (R + 1))) := by linarith
      have hpos_den : 0 < 16 * (R + 1) := by linarith
      have h3 : 8 * (ε / (16 * (R + 1))) < ε := by
        rw [div_eq_mul_inv]
        have : (8 : ℝ) * (16 * (R + 1))⁻¹ < 1 := by
          rw [mul_inv_lt_iff₀ hpos_den]; linarith
        nlinarith
      linarith
    have h2δe_pos : 0 < 2 * δ * Real.exp (2 * δ * x 1) :=
      mul_pos (mul_pos two_pos hδ_pos) (Real.exp_pos _)
    nlinarith
  · have hkfrob : frobNormSq3 (horoVacuumExtrinsic3 δ x) =
        (δ ^ 2 / 3) * ((Real.exp (2 * δ * x 1)) ^ 2 + 2) := by
      unfold frobNormSq3 horoVacuumExtrinsic3 horoVacuumMetric3
      simp only [Fin.sum_univ_three, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      norm_num
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3ne]
      rw [hsq3]
      ring
    rw [hkfrob]
    have hexp_sq : (Real.exp (2 * δ * x 1)) ^ 2 + 2 ≤ 18 := by
      nlinarith [Real.exp_pos (2 * δ * x 1)]
    have h6δ2 : (δ ^ 2 / 3) * ((Real.exp (2 * δ * x 1)) ^ 2 + 2) ≤ 6 * δ ^ 2 := by nlinarith
    have hδ_lt : δ < ε / 16 := by
      have hpos_den : 0 < 16 * (R + 1) := by linarith
      have : ε / (16 * (R + 1)) < ε / 16 :=
        div_lt_div_of_pos_left hε (by norm_num) (by linarith)
      linarith
    nlinarith

/-! ### Explicit compact embedded trapped `2`-sphere in `(horoVacuumMetric3 1, horoVacuumExtrinsic3 1)` -/

/-- Exact hyperbolic geodesic cosine `w(x) = cosh d_{ℍ²}((0, 0), (x₀, x₁))` in horospherical
coordinates `e^{2 x₁} dx₀² + dx₁²`:
`w(x) = (1/2) (exp(x₁) + exp(-x₁) + x₀² exp(x₁))`. -/
def horoDistCosh3 (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1))

/-- Defining function `F_*(x) = (w(x) - 1) + (1/64) x₂² - 256` of the compact embedded
strictly trapped `2`-sphere `horoTrappedSphere3` in `(horoVacuumMetric3 1, horoVacuumExtrinsic3 1)`. -/
def horoTrappedDefiningFn3 (x : Vec3) : ℝ :=
  (horoDistCosh3 x - 1) + (1 / 64 : ℝ) * (x 2) ^ 2 - 256

lemma horoDistCosh3_ge_one (x : Vec3) : 1 ≤ horoDistCosh3 x := by
  unfold horoDistCosh3
  have hprod : Real.exp (x 1) * Real.exp (- x 1) = 1 := by
    rw [← Real.exp_add]; simp
  have hsq : 0 ≤ (Real.exp (x 1) - 1) ^ 2 := sq_nonneg _
  have h1 : 2 ≤ Real.exp (x 1) + Real.exp (- x 1) := by
    nlinarith [Real.exp_pos (- x 1)]
  have h2 : 0 ≤ (x 0) ^ 2 * Real.exp (x 1) :=
    mul_nonneg (sq_nonneg (x 0)) (le_of_lt (Real.exp_pos (x 1)))
  linarith

lemma contDiff_horoTrappedDefiningFn3 {n : ℕ∞ω} :
    ContDiff ℝ n horoTrappedDefiningFn3 := by
  unfold horoTrappedDefiningFn3 horoDistCosh3
  have hc0 : ContDiff ℝ n (fun x : Vec3 => x 0) := contDiff_coord3 0
  have hc1 : ContDiff ℝ n (fun x : Vec3 => x 1) := contDiff_coord3 1
  have hc2 : ContDiff ℝ n (fun x : Vec3 => x 2) := contDiff_coord3 2
  exact (((contDiff_const.mul
    (((Real.contDiff_exp.comp hc1).add (Real.contDiff_exp.comp hc1.neg)).add
      ((hc0.pow 2).mul (Real.contDiff_exp.comp hc1)))).sub contDiff_const).add
    (contDiff_const.mul (hc2.pow 2))).sub contDiff_const

lemma pderiv3_horoTrappedDefiningFn3 (x : Vec3) :
    pderiv3 0 horoTrappedDefiningFn3 x = x 0 * Real.exp (x 1) ∧
    pderiv3 1 horoTrappedDefiningFn3 x =
      (1 / 2 : ℝ) * (Real.exp (x 1) - Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) ∧
    pderiv3 2 horoTrappedDefiningFn3 x = (1 / 32 : ℝ) * x 2 := by
  have hd0 := differentiableAt_coord3 0 x
  have hd1 := differentiableAt_coord3 1 x
  have hd2 := differentiableAt_coord3 2 x
  have hde1 : DifferentiableAt ℝ (fun y : Vec3 => Real.exp (y 1)) x := by
    change DifferentiableAt ℝ (Real.exp ∘ fun y : Vec3 => y 1) x
    exact Real.differentiable_exp.differentiableAt.comp x hd1
  have hden1 : DifferentiableAt ℝ (fun y : Vec3 => Real.exp (- y 1)) x := by
    change DifferentiableAt ℝ (Real.exp ∘ fun y : Vec3 => - y 1) x
    exact Real.differentiable_exp.differentiableAt.comp x hd1.neg
  have hdx0sq : DifferentiableAt ℝ (fun y : Vec3 => (y 0) ^ 2) x := by
    simpa only [sq] using hd0.fun_mul hd0
  have hdx2sq : DifferentiableAt ℝ (fun y : Vec3 => (y 2) ^ 2) x := by
    simpa only [sq] using hd2.fun_mul hd2
  have hp_all : ∀ i : Fin 3,
      pderiv3 i horoTrappedDefiningFn3 x =
        (1 / 2 : ℝ) * (Real.exp (x 1) * pderiv3 i (fun y => y 1) x +
          Real.exp (- x 1) * (- pderiv3 i (fun y => y 1) x) +
          ((2 * x 0 * pderiv3 i (fun y => y 0) x) * Real.exp (x 1) +
           (x 0) ^ 2 * (Real.exp (x 1) * pderiv3 i (fun y => y 1) x))) +
        (1 / 64 : ℝ) * (2 * x 2 * pderiv3 i (fun y => y 2) x) := by
    intro i
    unfold horoTrappedDefiningFn3 horoDistCosh3
    have hA : DifferentiableAt ℝ (fun y : Vec3 =>
        Real.exp (y 1) + Real.exp (- y 1) + (y 0) ^ 2 * Real.exp (y 1)) x :=
      (hde1.fun_add hden1).fun_add (hdx0sq.fun_mul hde1)
    have hB : DifferentiableAt ℝ (fun y : Vec3 =>
        (1 / 2 : ℝ) * (Real.exp (y 1) + Real.exp (- y 1) + (y 0) ^ 2 * Real.exp (y 1)) - 1) x :=
      (hA.const_mul (1 / 2 : ℝ)).fun_sub (differentiableAt_const 1)
    have hC : DifferentiableAt ℝ (fun y : Vec3 => (1 / 64 : ℝ) * (y 2) ^ 2) x :=
      hdx2sq.const_mul (1 / 64 : ℝ)
    rw [pderiv3_sub i (hB.fun_add hC) (differentiableAt_const 256), pderiv3_const, sub_zero,
      pderiv3_add i hB hC,
      pderiv3_sub i (hA.const_mul (1 / 2 : ℝ)) (differentiableAt_const 1), pderiv3_const, sub_zero,
      pderiv3_const_mul i (1 / 2 : ℝ) hA,
      pderiv3_add i (hde1.fun_add hden1) (hdx0sq.fun_mul hde1),
      pderiv3_add i hde1 hden1,
      pderiv3_exp i hd1,
      pderiv3_exp i hd1.fun_neg, pderiv3_neg i (fun y => y 1) x,
      pderiv3_mul i hdx0sq hde1, pderiv3_sq i hd0, pderiv3_exp i hd1,
      pderiv3_const_mul i (1 / 64 : ℝ) hdx2sq, pderiv3_sq i hd2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp_all 0, pderiv3_coord3 0 0, pderiv3_coord3 0 1, pderiv3_coord3 0 2]; norm_num; ring
  · rw [hp_all 1, pderiv3_coord3 1 0, pderiv3_coord3 1 1, pderiv3_coord3 1 2]; norm_num; ring
  · rw [hp_all 2, pderiv3_coord3 2 0, pderiv3_coord3 2 1, pderiv3_coord3 2 2]; norm_num; ring

lemma snd_pderiv3_horoTrappedDefiningFn3 (x : Vec3) :
    pderiv3 0 (pderiv3 0 horoTrappedDefiningFn3) x = Real.exp (x 1) ∧
    pderiv3 0 (pderiv3 1 horoTrappedDefiningFn3) x = x 0 * Real.exp (x 1) ∧
    pderiv3 1 (pderiv3 0 horoTrappedDefiningFn3) x = x 0 * Real.exp (x 1) ∧
    pderiv3 1 (pderiv3 1 horoTrappedDefiningFn3) x = horoDistCosh3 x ∧
    pderiv3 2 (pderiv3 2 horoTrappedDefiningFn3) x = (1 / 32 : ℝ) ∧
    pderiv3 0 (pderiv3 2 horoTrappedDefiningFn3) x = 0 ∧
    pderiv3 2 (pderiv3 0 horoTrappedDefiningFn3) x = 0 ∧
    pderiv3 1 (pderiv3 2 horoTrappedDefiningFn3) x = 0 ∧
    pderiv3 2 (pderiv3 1 horoTrappedDefiningFn3) x = 0 := by
  have hf0 : pderiv3 0 horoTrappedDefiningFn3 = fun y => y 0 * Real.exp (y 1) := by
    ext y; exact (pderiv3_horoTrappedDefiningFn3 y).1
  have hf1 : pderiv3 1 horoTrappedDefiningFn3 =
      fun y => (1 / 2 : ℝ) * (Real.exp (y 1) - Real.exp (- y 1) + (y 0) ^ 2 * Real.exp (y 1)) := by
    ext y; exact (pderiv3_horoTrappedDefiningFn3 y).2.1
  have hf2 : pderiv3 2 horoTrappedDefiningFn3 = fun y => (1 / 32 : ℝ) * y 2 := by
    ext y; exact (pderiv3_horoTrappedDefiningFn3 y).2.2
  have hd0 := differentiableAt_coord3 0 x
  have hd1 := differentiableAt_coord3 1 x
  have hd2 := differentiableAt_coord3 2 x
  have hde1 : DifferentiableAt ℝ (fun y : Vec3 => Real.exp (y 1)) x := by
    change DifferentiableAt ℝ (Real.exp ∘ fun y : Vec3 => y 1) x
    exact Real.differentiable_exp.differentiableAt.comp x hd1
  have hden1 : DifferentiableAt ℝ (fun y : Vec3 => Real.exp (- y 1)) x := by
    change DifferentiableAt ℝ (Real.exp ∘ fun y : Vec3 => - y 1) x
    exact Real.differentiable_exp.differentiableAt.comp x hd1.neg
  have hdx0sq : DifferentiableAt ℝ (fun y : Vec3 => (y 0) ^ 2) x := by
    simpa only [sq] using hd0.fun_mul hd0
  have hp0 : ∀ i : Fin 3, pderiv3 i (pderiv3 0 horoTrappedDefiningFn3) x =
      pderiv3 i (fun y => y 0) x * Real.exp (x 1) +
      x 0 * (Real.exp (x 1) * pderiv3 i (fun y => y 1) x) := by
    intro i
    rw [hf0, pderiv3_mul i hd0 hde1, pderiv3_exp i hd1]
  have hp2 : ∀ i : Fin 3, pderiv3 i (pderiv3 2 horoTrappedDefiningFn3) x =
      (1 / 32 : ℝ) * pderiv3 i (fun y => y 2) x := by
    intro i
    rw [hf2, pderiv3_const_mul i (1 / 32 : ℝ) hd2]
  have hp1 : ∀ i : Fin 3, pderiv3 i (pderiv3 1 horoTrappedDefiningFn3) x =
      (1 / 2 : ℝ) * (Real.exp (x 1) * pderiv3 i (fun y => y 1) x -
        Real.exp (- x 1) * (- pderiv3 i (fun y => y 1) x) +
        ((2 * x 0 * pderiv3 i (fun y => y 0) x) * Real.exp (x 1) +
         (x 0) ^ 2 * (Real.exp (x 1) * pderiv3 i (fun y => y 1) x))) := by
    intro i
    rw [hf1,
      pderiv3_const_mul i (1 / 2 : ℝ) ((hde1.fun_sub hden1).fun_add (hdx0sq.fun_mul hde1)),
      pderiv3_add i (hde1.fun_sub hden1) (hdx0sq.fun_mul hde1),
      pderiv3_sub i hde1 hden1, pderiv3_exp i hd1, pderiv3_exp i hd1.fun_neg,
      pderiv3_neg i (fun y => y 1) x, pderiv3_mul i hdx0sq hde1, pderiv3_sq i hd0,
      pderiv3_exp i hd1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp0 0, pderiv3_coord3 0 0, pderiv3_coord3 0 1]; norm_num
  · rw [hp1 0, pderiv3_coord3 0 0, pderiv3_coord3 0 1]; norm_num; ring
  · rw [hp0 1, pderiv3_coord3 1 0, pderiv3_coord3 1 1]; norm_num
  · rw [hp1 1, pderiv3_coord3 1 0, pderiv3_coord3 1 1]; unfold horoDistCosh3; norm_num
  · rw [hp2 2, pderiv3_coord3 2 2]; norm_num
  · rw [hp2 0, pderiv3_coord3 0 2]; norm_num
  · rw [hp0 2, pderiv3_coord3 2 0, pderiv3_coord3 2 1]; norm_num
  · rw [hp2 1, pderiv3_coord3 1 2]; norm_num
  · rw [hp1 2, pderiv3_coord3 2 0, pderiv3_coord3 2 1]; norm_num

lemma gradNormSq_horoTrappedDefiningFn3 {x : Vec3} (hx : horoTrappedDefiningFn3 x = 0) :
    let u : ℝ := horoDistCosh3 x - 1
    (∑ a : Fin 3, ∑ b : Fin 3,
      (horoVacuumMetric3 1 x)⁻¹ a b *
        pderiv3 a horoTrappedDefiningFn3 x * pderiv3 b horoTrappedDefiningFn3 x) =
      u ^ 2 + (31 / 16 : ℝ) * u + 16 := by
  intro u
  obtain ⟨hp0, hp1, hp2⟩ := pderiv3_horoTrappedDefiningFn3 x
  have hz2 : (x 2) ^ 2 = 64 * (256 - u) := by
    dsimp only [u]
    unfold horoTrappedDefiningFn3 at hx
    linarith
  have hexp_pm : Real.exp (x 1) * Real.exp (- x 1) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_2 : Real.exp (- (2 * x 1)) * (Real.exp (x 1)) ^ 2 = 1 := by
    calc
      Real.exp (- (2 * x 1)) * (Real.exp (x 1)) ^ 2
          = Real.exp (- (2 * x 1)) * (Real.exp (x 1) * Real.exp (x 1)) := by ring
      _ = Real.exp (- (2 * x 1) + (x 1 + x 1)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = 1 := by
          have : - (2 * x 1) + (x 1 + x 1) = 0 := by ring
          rw [this, Real.exp_zero]
  rw [horoVacuumMetric3_inv]
  simp only [Fin.sum_univ_three, horoVacuumInv3, Matrix.diagonal_apply, hp0, hp1, hp2]
  norm_num
  dsimp only [u]
  unfold horoDistCosh3
  calc
    Real.exp (- (2 * x 1)) * (x 0 * Real.exp (x 1)) * (x 0 * Real.exp (x 1)) +
        1 / 2 * (Real.exp (x 1) - Real.exp (- x 1) + x 0 ^ 2 * Real.exp (x 1)) *
          (1 / 2 * (Real.exp (x 1) - Real.exp (- x 1) + x 0 ^ 2 * Real.exp (x 1))) +
        1 / 32 * x 2 * (1 / 32 * x 2)
        = (x 0) ^ 2 * (Real.exp (- (2 * x 1)) * (Real.exp (x 1)) ^ 2) +
          (1 / 4 : ℝ) * (Real.exp (x 1) - Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) ^ 2 +
          (1 / 1024 : ℝ) * (x 2) ^ 2 := by ring
    _ = (x 0) ^ 2 +
          (1 / 4 : ℝ) * (Real.exp (x 1) - Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) ^ 2 +
          (1 / 1024 : ℝ) * (64 * (256 - ((1 / 2 : ℝ) *
            (Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) - 1))) := by
          rw [hexp_2, hz2, mul_one]; dsimp only [u, horoDistCosh3]
    _ = ((1 / 2 : ℝ) * (Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) - 1) ^ 2 +
          (31 / 16 : ℝ) * ((1 / 2 : ℝ) *
            (Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) - 1) + 16 -
          (1 + (x 0) ^ 2) * (Real.exp (x 1) * Real.exp (- x 1) - 1) := by ring
    _ = _ := by rw [hexp_pm]; ring

/-- Compact embedded smooth `2`-sphere `{x ∈ ℝ³ | horoTrappedDefiningFn3 x = 0}`. -/
def horoTrappedSphere3 : ClosedSurface3 where
  definingFn := horoTrappedDefiningFn3
  contDiff_definingFn := contDiff_horoTrappedDefiningFn3
  compact_carrier := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (contDiff_horoTrappedDefiningFn3 (n := 2)).continuous continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec3)]
    refine ⟨1000, fun x hx => ?_⟩
    change horoTrappedDefiningFn3 x = 0 at hx
    have hu_nonneg : 0 ≤ horoDistCosh3 x - 1 := by linarith [horoDistCosh3_ge_one x]
    have hz2_nonneg : 0 ≤ (x 2) ^ 2 := sq_nonneg (x 2)
    have hu_le : horoDistCosh3 x - 1 ≤ 256 := by
      unfold horoTrappedDefiningFn3 at hx
      linarith
    have hz2_le : (x 2) ^ 2 ≤ 16384 := by
      unfold horoTrappedDefiningFn3 at hx
      linarith
    have hw_le : Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1) ≤ 514 := by
      unfold horoDistCosh3 at hu_le
      linarith
    have he1_pos : 0 < Real.exp (x 1) := Real.exp_pos (x 1)
    have hen1_pos : 0 < Real.exp (- x 1) := Real.exp_pos (- x 1)
    have hx0e_nonneg : 0 ≤ (x 0) ^ 2 * Real.exp (x 1) := mul_nonneg (sq_nonneg _) (le_of_lt he1_pos)
    have he1_le : Real.exp (x 1) ≤ 514 := by linarith
    have hen1_le : Real.exp (- x 1) ≤ 514 := by linarith
    have hx1_le : x 1 ≤ 514 := by linarith [Real.add_one_le_exp (x 1)]
    have hnx1_le : - x 1 ≤ 514 := by linarith [Real.add_one_le_exp (- x 1)]
    have hx1_sq : (x 1) ^ 2 ≤ 514 ^ 2 := by nlinarith
    have hx0_sq : (x 0) ^ 2 ≤ 514 ^ 2 := by
      have hprod : Real.exp (x 1) * Real.exp (- x 1) = 1 := by rw [← Real.exp_add]; simp
      have h1 : (x 0) ^ 2 * Real.exp (x 1) ≤ 514 := by linarith
      have h2 : (x 0) ^ 2 = ((x 0) ^ 2 * Real.exp (x 1)) * Real.exp (- x 1) := by
        calc
          (x 0) ^ 2 = (x 0) ^ 2 * (Real.exp (x 1) * Real.exp (- x 1)) := by rw [hprod]; ring
          _ = ((x 0) ^ 2 * Real.exp (x 1)) * Real.exp (- x 1) := by ring
      rw [h2]
      nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 ≤ (1000 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      linarith
    have habs := sq_le_sq.mp hnorm_sq
    rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (by norm_num)] at habs
  nonempty_carrier := by
    refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 128], ?_⟩
    simp [horoTrappedDefiningFn3, horoDistCosh3]
    norm_num
  regular_carrier := by
    intro x hx hzero
    have hgn := gradNormSq_horoTrappedDefiningFn3 hx
    have hu : 0 ≤ horoDistCosh3 x - 1 := by linarith [horoDistCosh3_ge_one x]
    have hpos : 0 < (horoDistCosh3 x - 1) ^ 2 + (31 / 16 : ℝ) * (horoDistCosh3 x - 1) + 16 := by
      nlinarith
    have hp0 : pderiv3 0 horoTrappedDefiningFn3 x = 0 ∧
        pderiv3 1 horoTrappedDefiningFn3 x = 0 ∧
        pderiv3 2 horoTrappedDefiningFn3 x = 0 := by
      simp only [Fin.sum_univ_three] at hzero
      exact ⟨by nlinarith [sq_nonneg (pderiv3 0 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 1 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 2 horoTrappedDefiningFn3 x)],
             by nlinarith [sq_nonneg (pderiv3 0 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 1 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 2 horoTrappedDefiningFn3 x)],
             by nlinarith [sq_nonneg (pderiv3 0 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 1 horoTrappedDefiningFn3 x),
                  sq_nonneg (pderiv3 2 horoTrappedDefiningFn3 x)]⟩
    have hzero_gn : (∑ a : Fin 3, ∑ b : Fin 3,
        (horoVacuumMetric3 1 x)⁻¹ a b *
          pderiv3 a horoTrappedDefiningFn3 x * pderiv3 b horoTrappedDefiningFn3 x) = 0 := by
      simp [Fin.sum_univ_three, hp0.1, hp0.2.1, hp0.2.2]
    dsimp only at hgn
    linarith

/-- Explicit trapped `2`-surface theorem in `(horoVacuumMetric3 1, horoVacuumExtrinsic3 1)`:
`horoTrappedSphere3` is a smooth compact embedded strictly trapped `2`-sphere in the global
exact 3D Einstein vacuum data `(horoVacuumMetric3 1, horoVacuumExtrinsic3 1)`. -/
theorem isTrappedSurface3_horoTrappedSphere3 :
    IsTrappedSurface3 (horoVacuumMetric3 1) (horoVacuumExtrinsic3 1)
      horoTrappedSphere3 Set.univ := by
  rw [isTrappedSurface3_iff_abs_meanCurvature_lt]
  refine ⟨subset_univ _, fun x hx => ?_⟩
  change horoTrappedDefiningFn3 x = 0 at hx
  set u : ℝ := horoDistCosh3 x - 1
  have hu_nonneg : 0 ≤ u := by dsimp [u]; linarith [horoDistCosh3_ge_one x]
  set gn2 : ℝ := u ^ 2 + (31 / 16 : ℝ) * u + 16
  have hgn2_pos : 0 < gn2 := by dsimp [gn2]; nlinarith
  have hgn2_eq : (∑ a : Fin 3, ∑ b : Fin 3,
      (horoVacuumMetric3 1 x)⁻¹ a b *
        pderiv3 a horoTrappedDefiningFn3 x * pderiv3 b horoTrappedDefiningFn3 x) = gn2 :=
    gradNormSq_horoTrappedDefiningFn3 hx
  have hgn_pos : 0 < gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x := by
    unfold gradNorm3
    rw [hgn2_eq]
    exact Real.sqrt_pos.mpr hgn2_pos
  have hgn_ne : gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x ≠ 0 := ne_of_gt hgn_pos
  have hgn_sq : (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 2 = gn2 := by
    unfold gradNorm3
    rw [hgn2_eq]
    exact Real.sq_sqrt (le_of_lt hgn2_pos)
  -- 1. Induced surface trace `tr_{S, g₁} k₁ = - 2 / √3`:
  have htr : surfaceTrace3 (horoVacuumMetric3 1) (horoVacuumExtrinsic3 1)
      horoTrappedDefiningFn3 x = - (2 / Real.sqrt 3) := by
    unfold surfaceTrace3 tangentialProj3 unitNormal3 horoVacuumExtrinsic3
    rw [horoVacuumMetric3_inv]
    simp only [Fin.sum_univ_three, horoVacuumInv3, horoVacuumMetric3, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
    norm_num
    have hexp_pm : Real.exp (- (2 * x 1)) * Real.exp (2 * x 1) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp_pm2 : Real.exp (- (2 * x 1)) * Real.exp (- (2 * x 1)) * Real.exp (2 * x 1) =
        Real.exp (- (2 * x 1)) := by
      calc
        Real.exp (- (2 * x 1)) * Real.exp (- (2 * x 1)) * Real.exp (2 * x 1)
            = Real.exp (- (2 * x 1)) * (Real.exp (- (2 * x 1)) * Real.exp (2 * x 1)) := by ring
        _ = Real.exp (- (2 * x 1)) := by rw [hexp_pm, mul_one]
    have hgn2_exp : Real.exp (- (2 * x 1)) * (pderiv3 0 horoTrappedDefiningFn3 x) ^ 2 +
        (pderiv3 1 horoTrappedDefiningFn3 x) ^ 2 + (pderiv3 2 horoTrappedDefiningFn3 x) ^ 2 =
        (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 2 := by
      rw [hgn_sq, ← hgn2_eq, horoVacuumMetric3_inv]
      simp [Fin.sum_univ_three, horoVacuumInv3, Matrix.diagonal_apply]
      ring
    set r : ℝ := gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x
    have hr_ne : r ≠ 0 := hgn_ne
    field_simp [hr_ne]
    nlinarith [hexp_pm, hexp_pm2, hgn2_exp]
  -- 2. Exact polynomial numerator `r^3 * H_{g₁} = numH(u)`:
  set numH : ℝ := gn2 * (2 * (u + 1) + 2 * (1 / 64 : ℝ)) -
    ((u + 1) * ((u + 1) ^ 2 - 1) + 8 * (1 / 64 : ℝ) ^ 2 * (256 - u))
  have hH_num : (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 3 *
      meanCurvature3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x = numH := by
    obtain ⟨hp0, hp1, hp2⟩ := pderiv3_horoTrappedDefiningFn3 x
    obtain ⟨h00, h01, h10, h11, h22, h02, h20, h12, h21⟩ :=
      snd_pderiv3_horoTrappedDefiningFn3 x
    have hz2 : (x 2) ^ 2 = 64 * (256 - u) := by
      dsimp only [u]
      unfold horoTrappedDefiningFn3 at hx
      linarith
    have hexp_pm : Real.exp (x 1) * Real.exp (- x 1) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp_m2 : Real.exp (- (2 * x 1)) = (Real.exp (- x 1)) ^ 2 := by
      calc
        Real.exp (- (2 * x 1)) = Real.exp (- x 1 + (- x 1)) := by ring_nf
        _ = (Real.exp (- x 1)) ^ 2 := by rw [Real.exp_add]; ring
    have hexp_p2 : Real.exp (2 * x 1) = (Real.exp (x 1)) ^ 2 := by
      calc
        Real.exp (2 * x 1) = Real.exp (x 1 + x 1) := by ring_nf
        _ = (Real.exp (x 1)) ^ 2 := by rw [Real.exp_add]; ring
    unfold meanCurvature3 tangentialProj3 unitNormal3
    set r : ℝ := gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x
    have hr_ne : r ≠ 0 := hgn_ne
    have hmul_r : r ^ 3 * (r⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3,
        ((horoVacuumMetric3 1 x)⁻¹ a b -
          ((∑ e : Fin 3, (horoVacuumMetric3 1 x)⁻¹ a e * pderiv3 e horoTrappedDefiningFn3 x) / r) *
          ((∑ f : Fin 3, (horoVacuumMetric3 1 x)⁻¹ b f * pderiv3 f horoTrappedDefiningFn3 x) / r)) *
        (pderiv3 a (pderiv3 b horoTrappedDefiningFn3) x -
          ∑ c : Fin 3, christoffel3 (horoVacuumMetric3 1) x c a b *
            pderiv3 c horoTrappedDefiningFn3 x)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (r ^ 2 * (horoVacuumMetric3 1 x)⁻¹ a b -
            (∑ e : Fin 3, (horoVacuumMetric3 1 x)⁻¹ a e * pderiv3 e horoTrappedDefiningFn3 x) *
            (∑ f : Fin 3, (horoVacuumMetric3 1 x)⁻¹ b f * pderiv3 f horoTrappedDefiningFn3 x)) *
          (pderiv3 a (pderiv3 b horoTrappedDefiningFn3) x -
            ∑ c : Fin 3, christoffel3 (horoVacuumMetric3 1) x c a b *
              pderiv3 c horoTrappedDefiningFn3 x) := by
      rw [← mul_assoc, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      field_simp [hr_ne]
    change r ^ 3 * (r⁻¹ * _) = numH
    rw [hmul_r, hgn_sq, horoVacuumMetric3_inv]
    simp only [Fin.sum_univ_three, horoVacuumInv3, Matrix.diagonal_apply,
      christoffel3_horoVacuumMetric3, hp0, hp1, hp2,
      h00, h01, h10, h11, h22, h02, h20, h12, h21]
    norm_num
    rw [hexp_m2, hexp_p2]
    dsimp only [numH, gn2, u]
    unfold horoDistCosh3
    have hEm : Real.exp (- x 1) = (Real.exp (x 1))⁻¹ :=
      eq_inv_of_mul_eq_one_right hexp_pm
    have hE_ne : Real.exp (x 1) ≠ 0 := Real.exp_ne_zero (x 1)
    have hz2' : (x 2) ^ 2 = 64 * (256 - ((1 / 2 : ℝ) *
        (Real.exp (x 1) + Real.exp (- x 1) + (x 0) ^ 2 * Real.exp (x 1)) - 1)) := hz2
    -- Note `(1 / 32 * x 2) * (1 / 32 * x 2)` appears as `1 / 32 * x 2 * (1 / 32 * x 2)`,
    -- so factor out `(x 2)^2` via `have hx2_mul : ...` or `ring_nf` before `rw [hz2']`:
    have hx2_prod : (1 / 32 : ℝ) * x 2 * ((1 / 32 : ℝ) * x 2) = (1 / 1024 : ℝ) * (x 2) ^ 2 := by
      ring
    simp_rw [hx2_prod, hz2', hEm]
    field_simp [hE_ne]
    ring
  -- 3. Sum-of-squares strict polynomial bound `3 * numH^2 < 4 * gn2^3`:
  have hgap : 0 < 4 * gn2 ^ 3 - 3 * numH ^ 2 := by
    have hsos : 4 * gn2 ^ 3 - 3 * numH ^ 2 =
        (u ^ 3 - 6) ^ 2 + 8 * (u ^ 2 - 15) ^ 2 + 19 * (u - 15) ^ 2 +
        (93 / 16 : ℝ) * u ^ 5 + (85 / 1024 : ℝ) * u ^ 4 + (1339 / 1024 : ℝ) * u ^ 3 +
        (125 / 256 : ℝ) * u ^ 2 + 6 * u + 7201 := by
      dsimp only [gn2, numH]
      ring
    rw [hsos]
    positivity
  -- 4. Deduce `|meanCurvature3| < 2 / √3 = - surfaceTrace3`:
  change |meanCurvature3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x| <
    -surfaceTrace3 (horoVacuumMetric3 1) (horoVacuumExtrinsic3 1) horoTrappedDefiningFn3 x
  rw [htr, neg_neg]
  have hr6_pos : 0 < (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 6 :=
    pow_pos hgn_pos 6
  have hr6_eq : (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 6 = gn2 ^ 3 := by
    calc
      (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 6
          = ((gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 2) ^ 3 := by ring
      _ = gn2 ^ 3 := by rw [hgn_sq]
  have hH_sq : (meanCurvature3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 2 <
      (2 / Real.sqrt 3) ^ 2 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h23 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, hsq3]; norm_num
    rw [h23]
    have hmul_lt : 3 * ((gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 3 *
        meanCurvature3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 2 <
        4 * (gradNorm3 (horoVacuumMetric3 1) horoTrappedDefiningFn3 x) ^ 6 := by
      rw [hH_num, hr6_eq]
      linarith
    nlinarith
  have h23_pos : 0 < 2 / Real.sqrt 3 := div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))
  have habs_lt := sq_lt_sq.mp hH_sq
  rwa [abs_of_pos h23_pos] at habs_lt

end TruthMines.VacuumTrappedSurfaces
