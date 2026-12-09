import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TruthMines.RealGrothendieckConstant.Definitions

/-!
# Tensor-Power Contraction, Polynomial Feature Preprocessing, and Universal Majorant Transfer

This module establishes the complete dimension-independent transfer pipeline converting any
sign-realizable scalar rounding kernel (or convex mixture of rounding kernels) into a certified
upper bound on `realGrothendieckConstant` (`K_G^ℝ`):

* `tensorPowerVec`, `inner_tensorPowerVec`, `norm_tensorPowerVec`, and
  `abs_sum_inner_pow_le_vectorOpt`: explicit `k`-fold Euclidean tensor powers on
  `EuclideanSpace ℝ (Fin k → ι)`, proving `|∑_{i,j} M_{ij} ⟪x_i, y_j⟫^k| ≤ vectorOpt M`
  for every `k : ℕ` and all unit vectors `x_i, y_j`.
* `leftFeatureVec`, `rightFeatureVec`, `norm_leftFeatureVec`, `norm_rightFeatureVec`, and
  `inner_leftFeatureVec_rightFeatureVec`: direct-sum unit-vector preprocessing realizing any
  polynomial `∑_{d : Fin D} p_d ⟪x, y⟫^{deg d}` with `∑_d |p_d| ≤ 1` without approximation error.
* `IsSignRealizableKernel`: universal predicate for kernels `H : ℝ → ℝ` satisfying
  `|∑_{i,j} M_{ij} H(⟪x_i, y_j⟫)| ≤ signOpt M` on all finite matrices and unit vectors, together
  with:
  - `isSignRealizableKernel_of_softRounding`: measure-theoretic transfer from any probability space
    of `[-1, 1]`-valued rounding pairs via `abs_sum_le_signOpt_of_abs_le_one`,
  - `isSignRealizableKernel_comp_preprocessor`: closure under arbitrary polynomial correlation
    preprocessors `∑_d p_d t^{deg d}` (`∑_d |p_d| ≤ 1`),
  - `isSignRealizableKernel_convexCombination`: closure under finite convex mixtures
    `∑_r w_r H_r` (`w_r ≥ 0`, `∑_r w_r = 1`), licensing multi-channel LP mixtures of cubic
    preprocessors and hyperplane channels.
* `isRealGrothendieckBound_of_powerSeriesMajorant` and
  `isRealGrothendieckBound_pi_div_two_of_scaledMajorant`: if `H(t) = ∑'_{k : ℕ} c_k t^k` on
  `[-1, 1]` with `Summable (|c ·|)` and `Γ = c_1 - (|c_0| + ∑'_{k : ℕ} |c_{k + 2}|) > 0`, then
  `IsRealGrothendieckBound (1 / Γ)` (and `IsRealGrothendieckBound (π / (2 * Γ))` under the `(2 / π)`
  normalization, with `K_G^ℝ ≤ π / (2 * Γ)`).
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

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

/-- **Schur / Tensor-Power Bilinear Contraction**: for every `k : ℕ` (including `k = 0`) and
every family of unit vectors `x_i, y_j`, `|∑_{i,j} M_{ij} ⟪x_i, y_j⟫^k| ≤ vectorOpt M`. -/
theorem abs_sum_inner_pow_le_vectorOpt {m n : ℕ} (M : Fin m → Fin n → ℝ) (k : ℕ)
    {ι : Type} [Fintype ι]
    (x : Fin m → EuclideanSpace ℝ ι) (y : Fin n → EuclideanSpace ℝ ι)
    (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    |∑ i, ∑ j, M i j * (inner ℝ (x i) (y j)) ^ k| ≤ vectorOpt M := by
  have hrew : (∑ i, ∑ j, M i j * (inner ℝ (x i) (y j)) ^ k) =
      ∑ i, ∑ j, M i j * inner ℝ (tensorPowerVec k (x i)) (tensorPowerVec k (y j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_tensorPowerVec]
  rw [hrew]
  exact le_vectorOpt_of_unit_vectors M
    (fun i => tensorPowerVec k (x i))
    (fun j => tensorPowerVec k (y j))
    (fun i => norm_tensorPowerVec_eq_one k (hx i))
    (fun j => norm_tensorPowerVec_eq_one k (hy j))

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

/-! ## Sign-Realizable Kernels, Measure-Theoretic Realization, Preprocessor & Mixture Closure -/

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

/-- **Convex Mixture Closure**: any finite convex combination of sign-realizable kernels is
sign-realizable. This licenses LP mixtures combining multi-variable cubic-preprocessed rounding
channels with closed-form `1`-dimensional hyperplane channels. -/
theorem isSignRealizableKernel_convexCombination {R : ℕ}
    (w : Fin R → ℝ) (H : Fin R → ℝ → ℝ)
    (hw_nn : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin R, w r = 1)
    (hH : ∀ r, IsSignRealizableKernel (H r)) :
    IsSignRealizableKernel (fun t => ∑ r : Fin R, w r * H r t) := by
  intro m n M ι _ x y hx hy
  have hrew : (∑ i, ∑ j, M i j * (∑ r : Fin R, w r * H r (inner ℝ (x i) (y j)))) =
      ∑ r : Fin R, w r * (∑ i, ∑ j, M i j * H r (inner ℝ (x i) (y j))) := by
    calc
      ∑ i, ∑ j, M i j * (∑ r : Fin R, w r * H r (inner ℝ (x i) (y j)))
          = ∑ i, ∑ j, ∑ r : Fin R, w r * (M i j * H r (inner ℝ (x i) (y j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ i, ∑ r : Fin R, ∑ j, w r * (M i j * H r (inner ℝ (x i) (y j))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin R, ∑ i, ∑ j, w r * (M i j * H r (inner ℝ (x i) (y j))) :=
            Finset.sum_comm
      _ = ∑ r : Fin R, w r * (∑ i, ∑ j, M i j * H r (inner ℝ (x i) (y j))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hrew]
  calc
    |∑ r : Fin R, w r * (∑ i, ∑ j, M i j * H r (inner ℝ (x i) (y j)))|
        ≤ ∑ r : Fin R, |w r * (∑ i, ∑ j, M i j * H r (inner ℝ (x i) (y j)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin R, w r * |∑ i, ∑ j, M i j * H r (inner ℝ (x i) (y j))| := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (hw_nn r)]
    _ ≤ ∑ r : Fin R, w r * signOpt M := by
          refine Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hH r m n M ι x y hx hy) (hw_nn r)
    _ = (∑ r : Fin R, w r) * signOpt M := by rw [← Finset.sum_mul]
    _ = signOpt M := by rw [hw_sum, one_mul]

/-! ## Universal Power-Series Majorant Transfer Theorem -/

private lemma tsum_finset_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℕ → ℝ) (hf : ∀ a ∈ S, Summable (f a)) :
    (∑' k : ℕ, ∑ a ∈ S, f a k) = ∑ a ∈ S, ∑' k : ℕ, f a k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a₀ S ha₀ ih =>
    have hf₀ : Summable (f a₀) := hf a₀ (Finset.mem_insert_self a₀ S)
    have hf_S : Summable (fun k => ∑ a ∈ S, f a k) :=
      summable_sum fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have hcongr : (fun k => ∑ a ∈ insert a₀ S, f a k) =
        fun k => f a₀ k + ∑ a ∈ S, f a k := by
      ext k; exact Finset.sum_insert ha₀
    rw [hcongr, hf₀.tsum_add hf_S, Finset.sum_insert ha₀,
      ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))]

/-- Abstract series majorant step on an opaque moment sequence `B : ℕ → ℝ`. Keeping `B` opaque
prevents kernel/elaborator unfolding of Euclidean inner-product sums during index shifts. -/
private lemma powerSeriesMajorant_pointwise (c B : ℕ → ℝ) {S V : ℝ}
    (hsum : Summable (fun k : ℕ => |c k|))
    (hB : ∀ k : ℕ, |B k| ≤ V)
    (hS : |∑' k : ℕ, c k * B k| ≤ S) :
    c 1 * B 1 ≤ S + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * V := by
  let g : ℕ → ℝ := fun k => c k * B k
  have hg : Summable g := by
    refine Summable.of_norm_bounded (g := fun k => |c k| * V) (hsum.mul_right V) ?_
    intro k
    simp only [g, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
  have hg1 : Summable (fun k : ℕ => g (k + 1)) := (summable_nat_add_iff 1).mpr hg
  have hg2 : Summable (fun k : ℕ => g (k + 2)) := (summable_nat_add_iff 2).mpr hg
  have hc2 : Summable (fun k : ℕ => |c (k + 2)|) := (summable_nat_add_iff 2).mpr hsum
  have hsplit : (∑' k : ℕ, g k) = g 0 + g 1 + ∑' k : ℕ, g (k + 2) := by
    have hstep0 : (∑' k : ℕ, g k) = g 0 + ∑' k : ℕ, g (k + 1) := hg.tsum_eq_zero_add
    have hstep1 : (∑' k : ℕ, g (k + 1)) = g 1 + ∑' k : ℕ, g (k + 2) := hg1.tsum_eq_zero_add
    linarith
  have h0 : |g 0| ≤ |c 0| * V := by
    dsimp [g]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB 0) (abs_nonneg _)
  have hg2_norm : Summable (fun k : ℕ => ‖g (k + 2)‖) := hg2.norm
  have h2 : |∑' k : ℕ, g (k + 2)| ≤ (∑' k : ℕ, |c (k + 2)|) * V := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∑' k : ℕ, g (k + 2)‖ ≤ ∑' k : ℕ, ‖g (k + 2)‖ := norm_tsum_le_tsum_norm hg2_norm
      _ ≤ ∑' k : ℕ, |c (k + 2)| * V := by
            refine hg2_norm.tsum_le_tsum ?_ (hc2.mul_right V)
            intro k
            simp only [g, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hB (k + 2)) (abs_nonneg _)
      _ = (∑' k : ℕ, |c (k + 2)|) * V := hc2.tsum_mul_right V
  have hdecomp : g 1 = (∑' k : ℕ, g k) - (g 0 + ∑' k : ℕ, g (k + 2)) := by
    linarith [hsplit]
  calc
    c 1 * B 1 = g 1 := rfl
    _ ≤ |g 1| := le_abs_self _
    _ = |(∑' k : ℕ, g k) - (g 0 + ∑' k : ℕ, g (k + 2))| := by rw [hdecomp]
    _ ≤ |∑' k : ℕ, g k| + |g 0 + ∑' k : ℕ, g (k + 2)| := abs_sub _ _
    _ ≤ S + (|g 0| + |∑' k : ℕ, g (k + 2)|) := add_le_add hS (abs_add_le _ _)
    _ ≤ S + (|c 0| * V + (∑' k : ℕ, |c (k + 2)|) * V) := add_le_add le_rfl (add_le_add h0 h2)
    _ = S + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * V := by ring

/-- **Universal Power-Series Majorant Transfer**: if a sign-realizable kernel `H` admits an
absolutely convergent power-series expansion `H(t) = ∑'_{k : ℕ} c_k t^k` on `[-1, 1]` with
`Γ = c_1 - (|c_0| + ∑'_{k : ℕ} |c_{k + 2}|) > 0`, then `1 / Γ` is a real Grothendieck bound
(`V(M) ≤ (1 / Γ) · S(M)` for every finite real matrix `M`). -/
theorem isRealGrothendieckBound_of_powerSeriesMajorant
    (H : ℝ → ℝ) (c : ℕ → ℝ)
    (hreal : IsSignRealizableKernel H)
    (hsum : Summable (fun k : ℕ => |c k|))
    (hseries : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, c k * t ^ k) = H t)
    (hΓ : 0 < c 1 - (|c 0| + ∑' k : ℕ, |c (k + 2)|)) :
    IsRealGrothendieckBound (1 / (c 1 - (|c 0| + ∑' k : ℕ, |c (k + 2)|))) := by
  set Γ := c 1 - (|c 0| + ∑' k : ℕ, |c (k + 2)|)
  intro m n M
  have htail_nn : 0 ≤ |c 0| + ∑' k : ℕ, |c (k + 2)| :=
    add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
  have hc1_pos : 0 < c 1 := by linarith
  have h_each : ∀ r ∈ vectorValues M,
      r ≤ (signOpt M + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * vectorOpt M) / c 1 := by
    rintro r ⟨ι, hι, x, y, hx, hy, rfl⟩
    let _ : Fintype ι := hι
    set B1 := ∑ i, ∑ j, M i j * inner ℝ (x i) (y j)
    let sgnB : ℝ := if 0 ≤ B1 then 1 else -1
    have hsgnB_abs : |sgnB| = 1 := by
      dsimp [sgnB]; split_ifs <;> norm_num
    let x' : Fin m → EuclideanSpace ℝ ι := fun i => sgnB • x i
    have hx' : ∀ i, ‖x' i‖ = 1 := by
      intro i
      rw [norm_smul, Real.norm_eq_abs, hsgnB_abs, one_mul, hx i]
    let t : Fin m → Fin n → ℝ := fun i j => inner ℝ (x' i) (y j)
    have ht_abs : ∀ i j, |t i j| ≤ 1 := by
      intro i j
      calc
        |t i j| ≤ ‖x' i‖ * ‖y j‖ := abs_real_inner_le_norm (x' i) (y j)
        _ = 1 := by rw [hx' i, hy j, mul_one]
    let B : ℕ → ℝ := fun k => ∑ i, ∑ j, M i j * (t i j) ^ k
    have hB1_eq : B 1 = |B1| := by
      have hlin : B 1 = sgnB * B1 := by
        dsimp [B, B1, t, x']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_one, inner_smul_left]
        simp only [conj_trivial]
        ring
      rw [hlin]
      dsimp [sgnB]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hB_le : ∀ k : ℕ, |B k| ≤ vectorOpt M := fun k =>
      abs_sum_inner_pow_le_vectorOpt M k x' y hx' hy
    have hsum_ij : ∀ i j, Summable (fun k : ℕ => M i j * (c k * (t i j) ^ k)) := by
      intro i j
      refine Summable.of_norm_bounded (g := fun k => |M i j| * |c k|) (hsum.mul_left |M i j|) ?_
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hpow : |t i j| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (ht_abs i j)
      calc
        |M i j| * (|c k| * |t i j| ^ k)
            = (|M i j| * |c k|) * |t i j| ^ k := by ring
        _ ≤ (|M i j| * |c k|) * 1 :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |M i j| * |c k| := mul_one _
    have hsum_i : ∀ i, Summable (fun k : ℕ => ∑ j : Fin n, M i j * (c k * (t i j) ^ k)) :=
      fun i => summable_sum fun j _ => hsum_ij i j
    have hFubini : (∑' k : ℕ, c k * B k) = ∑ i, ∑ j, M i j * H (t i j) := by
      calc
        (∑' k : ℕ, c k * B k)
            = ∑' k : ℕ, ∑ i : Fin m, ∑ j : Fin n, M i j * (c k * (t i j) ^ k) := by
              refine tsum_congr fun k => ?_
              dsimp [B]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ∑' k : ℕ, ∑ j : Fin n, M i j * (c k * (t i j) ^ k) :=
              tsum_finset_sum Finset.univ _ fun i _ => hsum_i i
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑' k : ℕ, M i j * (c k * (t i j) ^ k) := by
              refine Finset.sum_congr rfl fun i _ =>
                tsum_finset_sum Finset.univ _ fun j _ => hsum_ij i j
        _ = ∑ i : Fin m, ∑ j : Fin n, M i j * H (t i j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have hsc : Summable (fun k : ℕ => c k * (t i j) ^ k) := by
                refine Summable.of_norm_bounded (g := fun k => |c k|) hsum fun k => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_pow]
                exact mul_le_of_le_one_right (abs_nonneg _)
                  (pow_le_one₀ (abs_nonneg _) (ht_abs i j))
              rw [hsc.tsum_mul_left, hseries (t i j) (ht_abs i j)]
    have hH_le_S : |∑' k : ℕ, c k * B k| ≤ signOpt M := by
      rw [hFubini]
      exact hreal m n M ι x' y hx' hy
    have hc1B1_le : c 1 * |B1| ≤
        signOpt M + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * vectorOpt M := by
      rw [← hB1_eq]
      exact powerSeriesMajorant_pointwise c B hsum hB_le hH_le_S
    rw [le_div_iff₀ hc1_pos, mul_comm]
    exact hc1B1_le
  have hv_le : vectorOpt M ≤
      (signOpt M + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * vectorOpt M) / c 1 :=
    csSup_le (vectorValues_nonempty M) h_each
  have hmul : vectorOpt M * c 1 ≤
      signOpt M + (|c 0| + ∑' k : ℕ, |c (k + 2)|) * vectorOpt M :=
    (le_div_iff₀ hc1_pos).mp hv_le
  have hΓ_mul : vectorOpt M * Γ ≤ signOpt M := by
    dsimp [Γ]
    linarith
  have hdiv : vectorOpt M ≤ signOpt M / Γ := (le_div_iff₀ hΓ).mpr hΓ_mul
  have heq : signOpt M / Γ = 1 / Γ * signOpt M := by ring
  rwa [← heq]

/-- Odd-series specialization (`c 0 = 0`) under the `(2 / π)` rounding normalization
(`(2 / π) · H` is sign-realizable, as in Sheppard/Krivine/Peng): if
`Γ = c 1 - ∑'_{k : ℕ} |c (k + 2)| > 0`, then `π / (2 * Γ)` is a real Grothendieck bound and
`realGrothendieckConstant ≤ π / (2 * Γ)`. -/
theorem isRealGrothendieckBound_pi_div_two_of_scaledMajorant
    (H : ℝ → ℝ) (c : ℕ → ℝ)
    (hreal : IsSignRealizableKernel (fun t => (2 / Real.pi) * H t))
    (hsum : Summable (fun k : ℕ => |c k|))
    (hc0 : c 0 = 0)
    (hseries : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, c k * t ^ k) = H t)
    (hΓ : 0 < c 1 - ∑' k : ℕ, |c (k + 2)|) :
    IsRealGrothendieckBound (Real.pi / (2 * (c 1 - ∑' k : ℕ, |c (k + 2)|))) := by
  let c' : ℕ → ℝ := fun k => (2 / Real.pi) * c k
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi_pos
  have hsum' : Summable (fun k : ℕ => |c' k|) := by
    have heq : (fun k : ℕ => |c' k|) = fun k : ℕ => (2 / Real.pi) * |c k| := by
      ext k; dsimp [c']; rw [abs_mul, abs_of_pos h2pi_pos]
    rw [heq]
    exact hsum.mul_left (2 / Real.pi)
  have hseries' : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, c' k * t ^ k) = (2 / Real.pi) * H t := by
    intro t ht
    have hsc : Summable (fun k : ℕ => c k * t ^ k) := by
      refine Summable.of_norm_bounded (g := fun k => |c k|) hsum fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
    have hcongr : (fun k : ℕ => c' k * t ^ k) = fun k : ℕ => (2 / Real.pi) * (c k * t ^ k) := by
      ext k; dsimp [c']; ring
    rw [hcongr, hsc.tsum_mul_left, hseries t ht]
  have htail_eq : (|c' 0| + ∑' k : ℕ, |c' (k + 2)|) =
      (2 / Real.pi) * ∑' k : ℕ, |c (k + 2)| := by
    have hc'0 : |c' 0| = 0 := by simp [c', hc0]
    have hshift : Summable (fun k : ℕ => |c (k + 2)|) := (summable_nat_add_iff 2).mpr hsum
    have hcongr2 : (fun k : ℕ => |c' (k + 2)|) = fun k : ℕ => (2 / Real.pi) * |c (k + 2)| := by
      ext k; dsimp [c']; rw [abs_mul, abs_of_pos h2pi_pos]
    rw [hc'0, zero_add, hcongr2, hshift.tsum_mul_left]
  have hΓ'_eq : c' 1 - (|c' 0| + ∑' k : ℕ, |c' (k + 2)|) =
      (2 / Real.pi) * (c 1 - ∑' k : ℕ, |c (k + 2)|) := by
    rw [htail_eq]; dsimp [c']; ring
  have hΓ' : 0 < c' 1 - (|c' 0| + ∑' k : ℕ, |c' (k + 2)|) := by
    rw [hΓ'_eq]; exact mul_pos h2pi_pos hΓ
  have hbound := isRealGrothendieckBound_of_powerSeriesMajorant
    (fun t => (2 / Real.pi) * H t) c' hreal hsum' hseries' hΓ'
  have hval : 1 / (c' 1 - (|c' 0| + ∑' k : ℕ, |c' (k + 2)|)) =
      Real.pi / (2 * (c 1 - ∑' k : ℕ, |c (k + 2)|)) := by
    rw [hΓ'_eq]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    field_simp [hpi_ne]
  rwa [hval] at hbound

theorem realGrothendieckConstant_le_pi_div_two_of_scaledMajorant
    (H : ℝ → ℝ) (c : ℕ → ℝ)
    (hreal : IsSignRealizableKernel (fun t => (2 / Real.pi) * H t))
    (hsum : Summable (fun k : ℕ => |c k|))
    (hc0 : c 0 = 0)
    (hseries : ∀ t : ℝ, |t| ≤ 1 → (∑' k : ℕ, c k * t ^ k) = H t)
    (hΓ : 0 < c 1 - ∑' k : ℕ, |c (k + 2)|) :
    realGrothendieckConstant ≤ Real.pi / (2 * (c 1 - ∑' k : ℕ, |c (k + 2)|)) :=
  realGrothendieckConstant_le_of_isBound
    (isRealGrothendieckBound_pi_div_two_of_scaledMajorant H c hreal hsum hc0 hseries hΓ)

end

end TruthMines.RealGrothendieckConstant
