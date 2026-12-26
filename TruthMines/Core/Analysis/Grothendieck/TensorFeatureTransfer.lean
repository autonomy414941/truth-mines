module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.Analysis.Grothendieck.Definitions

/-!
# Tensor-Power Features and Sign-Realizable Correlation Kernels

This module develops the Euclidean tensor-power feature construction and the universal notion of
sign-realizable correlation kernels underlying Krivine's proof of Grothendieck's inequality:

* `tensorPowerVec`, `inner_tensorPowerVec`, `norm_sq_tensorPowerVec`, `norm_tensorPowerVec`, and
  `norm_tensorPowerVec_eq_one`: explicit `k`-fold Euclidean tensor powers on
  `EuclideanSpace ℝ (Fin k → ι)` satisfying `⟪x^{\otimes k}, y^{\otimes k}⟫ = ⟪x, y⟫^k` and
  `‖x^{\otimes k}‖ = ‖x‖^k`.
* `FeatureIndex`, `leftFeatureVec`, `rightFeatureVec`, `inner_leftFeatureVec_rightFeatureVec`,
  `norm_leftFeatureVec`, and `norm_rightFeatureVec`: direct-sum unit-vector feature maps realizing
  any polynomial correlation `∑_{d : Fin D} p_d ⟪x, y⟫^{deg d}` with `∑_d |p_d| ≤ 1` exactly.
* `IsSignRealizableKernel`: universal predicate for kernels `H : ℝ → ℝ` satisfying
  `|∑_{i,j} M_{ij} H(⟪x_i, y_j⟫)| ≤ signOpt M` on all finite matrices and unit vectors, together
  with:
  - `isSignRealizableKernel_of_softRounding`: measure-theoretic transfer from any probability space
    of `[-1, 1]`-valued rounding maps via `abs_sum_le_signOpt_of_abs_le_one`,
  - `isSignRealizableKernel_comp_preprocessor`: closure under arbitrary polynomial correlation
    preprocessors `∑_d p_d t^{deg d}` (`∑_d |p_d| ≤ 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Analysis.Grothendieck

open MeasureTheory

noncomputable section

private lemma real_inner_apply (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

/-! ## Explicit `k`-Fold Euclidean Tensor Powers -/

/-- The `k`-fold tensor power of `x : EuclideanSpace ℝ ι` in `EuclideanSpace ℝ (Fin k → ι)`. -/
def tensorPowerVec {ι : Type} [Fintype ι] (k : ℕ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin k → ι) :=
  WithLp.toLp 2 (fun f : Fin k → ι => ∏ r : Fin k, x.ofLp (f r))

theorem inner_tensorPowerVec {ι : Type} [Fintype ι] (k : ℕ)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ (tensorPowerVec k x) (tensorPowerVec k y) = (inner ℝ x y) ^ k := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hprod : (∑ a : ι, inner ℝ (x.ofLp a) (y.ofLp a)) ^ k =
      ∏ _r : Fin k, ∑ a : ι, (x.ofLp a * y.ofLp a) := by
    have hinner : (∑ a : ι, inner ℝ (x.ofLp a) (y.ofLp a)) =
        ∑ a : ι, (x.ofLp a * y.ofLp a) :=
      Finset.sum_congr rfl fun a _ => real_inner_apply _ _
    rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [real_inner_apply]
  dsimp [tensorPowerVec]
  rw [← Finset.prod_mul_distrib]

theorem norm_sq_tensorPowerVec {ι : Type} [Fintype ι] (k : ℕ)
    (x : EuclideanSpace ℝ ι) :
    ‖tensorPowerVec k x‖ ^ 2 = (‖x‖ ^ 2) ^ k := by
  rw [← real_inner_self_eq_norm_sq, inner_tensorPowerVec, real_inner_self_eq_norm_sq]

theorem norm_tensorPowerVec {ι : Type} [Fintype ι] (k : ℕ)
    (x : EuclideanSpace ℝ ι) :
    ‖tensorPowerVec k x‖ = ‖x‖ ^ k := by
  have hsq : ‖tensorPowerVec k x‖ ^ 2 = (‖x‖ ^ k) ^ 2 := by
    rw [norm_sq_tensorPowerVec]
    ring
  have h1 : 0 ≤ ‖tensorPowerVec k x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg _) k
  nlinarith [sq_nonneg (‖tensorPowerVec k x‖ - ‖x‖ ^ k)]

theorem norm_tensorPowerVec_eq_one {ι : Type} [Fintype ι] (k : ℕ)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    ‖tensorPowerVec k x‖ = 1 := by
  rw [norm_tensorPowerVec, hx, one_pow]

/-! ## Direct-Sum Polynomial Preprocessing Feature Map -/

/-- Index type for direct-sum polynomial feature vectors: `D` tensor-power blocks of prescribed
degrees `deg d`, plus two orthogonal slack coordinates (`Bool`) absorbing `1 - ∑_d |p_d|`. -/
abbrev FeatureIndex (ι : Type) {D : ℕ} (deg : Fin D → ℕ) : Type :=
  (Σ d : Fin D, (Fin (deg d) → ι)) ⊕ Bool

/-- Left unit-vector feature map realizing `L_p(x)` for polynomial weights `p : Fin D → ℝ` with
`∑_d |p_d| ≤ 1`. -/
def leftFeatureVec {ι : Type} [Fintype ι] {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (FeatureIndex ι deg) :=
  WithLp.toLp 2 fun idx =>
    match idx with
    | Sum.inl ⟨d, f⟩ => Real.sqrt |p d| * (tensorPowerVec (deg d) x).ofLp f
    | Sum.inr true => Real.sqrt (1 - ∑ d : Fin D, |p d|)
    | Sum.inr false => 0

/-- Right unit-vector feature map realizing `R_p(y)` for polynomial weights `p : Fin D → ℝ` with
`∑_d |p_d| ≤ 1`. -/
def rightFeatureVec {ι : Type} [Fintype ι] {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (FeatureIndex ι deg) :=
  WithLp.toLp 2 fun idx =>
    match idx with
    | Sum.inl ⟨d, f⟩ =>
        (if 0 ≤ p d then (1 : ℝ) else -1) * Real.sqrt |p d| * (tensorPowerVec (deg d) y).ofLp f
    | Sum.inr true => 0
    | Sum.inr false => Real.sqrt (1 - ∑ d : Fin D, |p d|)

theorem inner_leftFeatureVec_rightFeatureVec {ι : Type} [Fintype ι] {D : ℕ}
    (deg : Fin D → ℕ) (p : Fin D → ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (leftFeatureVec deg p x) (rightFeatureVec deg p y) =
      ∑ d : Fin D, p d * (inner ℝ x y) ^ deg d := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hslack : (∑ b : Bool,
      inner ℝ ((leftFeatureVec deg p x).ofLp (Sum.inr b))
        ((rightFeatureVec deg p y).ofLp (Sum.inr b))) = 0 := by
    simp [leftFeatureVec, rightFeatureVec]
  rw [hslack, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsign : (if 0 ≤ p d then (1 : ℝ) else -1) * (Real.sqrt |p d| * Real.sqrt |p d|) = p d := by
    rw [Real.mul_self_sqrt (abs_nonneg (p d))]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  calc
    ∑ f : Fin (deg d) → ι,
        inner ℝ ((leftFeatureVec deg p x).ofLp (Sum.inl ⟨d, f⟩))
          ((rightFeatureVec deg p y).ofLp (Sum.inl ⟨d, f⟩))
        = ∑ f : Fin (deg d) → ι,
            ((if 0 ≤ p d then (1 : ℝ) else -1) * (Real.sqrt |p d| * Real.sqrt |p d|)) *
              inner ℝ ((tensorPowerVec (deg d) x).ofLp f)
                ((tensorPowerVec (deg d) y).ofLp f) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [real_inner_apply, real_inner_apply]
          dsimp [leftFeatureVec, rightFeatureVec]
          ring
    _ = p d * ∑ f : Fin (deg d) → ι,
          inner ℝ ((tensorPowerVec (deg d) x).ofLp f)
            ((tensorPowerVec (deg d) y).ofLp f) := by
          rw [hsign, ← Finset.mul_sum]
    _ = p d * (inner ℝ x y) ^ deg d := by
          rw [← PiLp.inner_apply, inner_tensorPowerVec]

theorem norm_leftFeatureVec {ι : Type} [Fintype ι] {D : ℕ}
    (deg : Fin D → ℕ) (p : Fin D → ℝ) (hp : ∑ d : Fin D, |p d| ≤ 1)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    ‖leftFeatureVec deg p x‖ = 1 := by
  have hsq : ‖leftFeatureVec deg p x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hslack : (∑ b : Bool,
        inner ℝ ((leftFeatureVec deg p x).ofLp (Sum.inr b))
          ((leftFeatureVec deg p x).ofLp (Sum.inr b))) = 1 - ∑ d : Fin D, |p d| := by
      have hsub : 0 ≤ 1 - ∑ d : Fin D, |p d| := sub_nonneg.mpr hp
      rw [Fintype.sum_bool, real_inner_apply, real_inner_apply]
      dsimp [leftFeatureVec]
      rw [Real.mul_self_sqrt hsub, mul_zero, add_zero]
    have hmain : (∑ d : Fin D, ∑ f : Fin (deg d) → ι,
        inner ℝ ((leftFeatureVec deg p x).ofLp (Sum.inl ⟨d, f⟩))
          ((leftFeatureVec deg p x).ofLp (Sum.inl ⟨d, f⟩))) = ∑ d : Fin D, |p d| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      calc
        ∑ f : Fin (deg d) → ι,
            inner ℝ ((leftFeatureVec deg p x).ofLp (Sum.inl ⟨d, f⟩))
              ((leftFeatureVec deg p x).ofLp (Sum.inl ⟨d, f⟩))
            = (Real.sqrt |p d| * Real.sqrt |p d|) *
                ∑ f : Fin (deg d) → ι,
                  inner ℝ ((tensorPowerVec (deg d) x).ofLp f)
                    ((tensorPowerVec (deg d) x).ofLp f) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [real_inner_apply, real_inner_apply]
              dsimp [leftFeatureVec]
              ring
        _ = |p d| * ‖tensorPowerVec (deg d) x‖ ^ 2 := by
              rw [Real.mul_self_sqrt (abs_nonneg _), ← PiLp.inner_apply,
                real_inner_self_eq_norm_sq]
        _ = |p d| := by
              rw [norm_tensorPowerVec_eq_one (deg d) hx, one_pow, mul_one]
    rw [hmain, hslack]
    ring
  have hnn : 0 ≤ ‖leftFeatureVec deg p x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖leftFeatureVec deg p x‖ - 1)]

theorem norm_rightFeatureVec {ι : Type} [Fintype ι] {D : ℕ}
    (deg : Fin D → ℕ) (p : Fin D → ℝ) (hp : ∑ d : Fin D, |p d| ≤ 1)
    {y : EuclideanSpace ℝ ι} (hy : ‖y‖ = 1) :
    ‖rightFeatureVec deg p y‖ = 1 := by
  have hsq : ‖rightFeatureVec deg p y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hslack : (∑ b : Bool,
        inner ℝ ((rightFeatureVec deg p y).ofLp (Sum.inr b))
          ((rightFeatureVec deg p y).ofLp (Sum.inr b))) = 1 - ∑ d : Fin D, |p d| := by
      have hsub : 0 ≤ 1 - ∑ d : Fin D, |p d| := sub_nonneg.mpr hp
      rw [Fintype.sum_bool, real_inner_apply, real_inner_apply]
      dsimp [rightFeatureVec]
      rw [mul_zero, zero_add, Real.mul_self_sqrt hsub]
    have hmain : (∑ d : Fin D, ∑ f : Fin (deg d) → ι,
        inner ℝ ((rightFeatureVec deg p y).ofLp (Sum.inl ⟨d, f⟩))
          ((rightFeatureVec deg p y).ofLp (Sum.inl ⟨d, f⟩))) = ∑ d : Fin D, |p d| := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hsign_sq : (if 0 ≤ p d then (1 : ℝ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      calc
        ∑ f : Fin (deg d) → ι,
            inner ℝ ((rightFeatureVec deg p y).ofLp (Sum.inl ⟨d, f⟩))
              ((rightFeatureVec deg p y).ofLp (Sum.inl ⟨d, f⟩))
            = ((if 0 ≤ p d then (1 : ℝ) else -1) ^ 2 *
                (Real.sqrt |p d| * Real.sqrt |p d|)) *
                ∑ f : Fin (deg d) → ι,
                  inner ℝ ((tensorPowerVec (deg d) y).ofLp f)
                    ((tensorPowerVec (deg d) y).ofLp f) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [real_inner_apply, real_inner_apply]
              dsimp [rightFeatureVec]
              ring
        _ = |p d| * ‖tensorPowerVec (deg d) y‖ ^ 2 := by
              rw [hsign_sq, one_mul, Real.mul_self_sqrt (abs_nonneg _), ← PiLp.inner_apply,
                real_inner_self_eq_norm_sq]
        _ = |p d| := by
              rw [norm_tensorPowerVec_eq_one (deg d) hy, one_pow, mul_one]
    rw [hmain, hslack]
    ring
  have hnn : 0 ≤ ‖rightFeatureVec deg p y‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖rightFeatureVec deg p y‖ - 1)]

/-! ## Sign-Realizable Kernels, Measure-Theoretic Realization, and Preprocessor Closure -/

/-- A scalar correlation kernel `H : ℝ → ℝ` is **sign-realizable** if evaluating `H` entrywise on
any unit-vector Gram matrix produces a bilinear form bounded by `signOpt M`. -/
def IsSignRealizableKernel (H : ℝ → ℝ) : Prop :=
  ∀ (m n : ℕ) (M : Fin m → Fin n → ℝ) (ι : Type) [Fintype ι]
    (x : Fin m → EuclideanSpace ℝ ι) (y : Fin n → EuclideanSpace ℝ ι),
    (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) →
      |∑ i, ∑ j, M i j * H (inner ℝ (x i) (y j))| ≤ signOpt M

/-- Any probability-space rounding family outputting `[-1, 1]`-valued random coordinates `f_i(ω)`,
`g_j(ω)` with pairwise correlation `H(⟪x_i, y_j⟫)` certifies `IsSignRealizableKernel H`. -/
theorem isSignRealizableKernel_of_softRounding (H : ℝ → ℝ)
    (hround : ∀ {m n : ℕ} {ι : Type} [Fintype ι]
      (x : Fin m → EuclideanSpace ℝ ι) (y : Fin n → EuclideanSpace ℝ ι),
      (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (f : Fin m → Ω → ℝ) (g : Fin n → Ω → ℝ),
        (∀ᵐ ω ∂μ, (∀ i, |f i ω| ≤ 1) ∧ (∀ j, |g j ω| ≤ 1)) ∧
        (∀ i j, Integrable (fun ω => f i ω * g j ω) μ) ∧
        (∀ i j, (∫ ω, f i ω * g j ω ∂μ) = H (inner ℝ (x i) (y j)))) :
    IsSignRealizableKernel H := by
  intro m n M ι _ x y hx hy
  rcases hround x y hx hy with ⟨Ω, mΩ, μ, hprob, f, g, hbounds, hint, hcorr⟩
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure μ := hprob
  have hint_sum : ∀ i, Integrable (fun ω => ∑ j : Fin n, M i j * (f i ω * g j ω)) μ :=
    fun i => integrable_finsetSum _ fun j _ => (hint i j).const_mul (M i j)
  have hrewrite : (∑ i, ∑ j, M i j * H (inner ℝ (x i) (y j))) =
      ∫ ω, (∑ i, ∑ j, M i j * (f i ω * g j ω)) ∂μ := by
    calc
      ∑ i, ∑ j, M i j * H (inner ℝ (x i) (y j))
          = ∑ i, ∑ j, ∫ ω, M i j * (f i ω * g j ω) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← hcorr i j, integral_const_mul]
      _ = ∑ i, ∫ ω, (∑ j, M i j * (f i ω * g j ω)) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← integral_finsetSum _ fun j _ => (hint i j).const_mul (M i j)]
      _ = ∫ ω, (∑ i, ∑ j, M i j * (f i ω * g j ω)) ∂μ := by
            rw [← integral_finsetSum _ fun i _ => hint_sum i]
  rw [hrewrite, ← Real.norm_eq_abs]
  have hae : ∀ᵐ ω ∂μ, ‖∑ i, ∑ j, M i j * (f i ω * g j ω)‖ ≤ signOpt M := by
    filter_upwards [hbounds] with ω ⟨hfω, hgω⟩
    rw [Real.norm_eq_abs]
    exact abs_sum_le_signOpt_of_abs_le_one M (fun i => f i ω) (fun j => g j ω) hfω hgω
  have hle := norm_integral_le_of_norm_le_const hae
  have huniv : μ.real Set.univ = 1 := by simp
  rwa [huniv, mul_one] at hle

/-- **Polynomial Preprocessor Closure**: if `H` is sign-realizable and `∑_d |p_d| ≤ 1`, then
`t ↦ H (∑_d p_d t^{deg d})` is sign-realizable. -/
theorem isSignRealizableKernel_comp_preprocessor {H : ℝ → ℝ} (hH : IsSignRealizableKernel H)
    {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ) (hp : ∑ d : Fin D, |p d| ≤ 1) :
    IsSignRealizableKernel (fun t => H (∑ d : Fin D, p d * t ^ deg d)) := by
  intro m n M ι _ x y hx hy
  have hrew : (∑ i, ∑ j, M i j * H (∑ d : Fin D, p d * (inner ℝ (x i) (y j)) ^ deg d)) =
      ∑ i, ∑ j, M i j *
        H (inner ℝ (leftFeatureVec deg p (x i)) (rightFeatureVec deg p (y j))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_leftFeatureVec_rightFeatureVec]
  rw [hrew]
  exact hH m n M (FeatureIndex ι deg)
    (fun i => leftFeatureVec deg p (x i))
    (fun j => rightFeatureVec deg p (y j))
    (fun i => norm_leftFeatureVec deg p hp (hx i))
    (fun j => norm_rightFeatureVec deg p hp (hy j))

end

end TruthMines.Core.Analysis.Grothendieck
