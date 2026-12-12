import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Curvature Tensors, Constructive Berger Polarization, and Sharp Pinched Four-Dimensional Pfaffian Bounds

This module develops the pure-kernel algebraic curvature machinery underlying
the Cartan-Hadamard isoperimetric conjecture and the Willmore-Saleemi /
Ghomi-Spruck total Gauss-Kronecker curvature program:

1. **General $n$-dimensional algebraic curvature tensors** (`AlgebraicCurvatureTensor n`),
   sectional curvature pinching predicates (`IsPinchedCurvature`), Ricci and scalar
   curvatures, constant-curvature space-form tensors (`constCurvatureTensor`), and
   pullbacks along isometric hyperplane embeddings.
2. **Constructive all-dimension Berger-Karcher polarization bounds**
   (`bergerPolarization_identity`, `explicit_pinched_deviation_entry_bound`,
   `explicit_pinched_frobenius_deviation_bound`), replacing the non-constructive
   finite-dimensional compactness argument in Lemma 2.1 of M. Ghomi,
   *Total curvature and isoperimetric inequalities in pinched negatively curved
   manifolds* (`arXiv:2608.12020`, 2026) with an explicit dimension-uniform
   entrywise bound $|(R - R_{-1})(x, y, z, w)| \le 2 (1 - \lambda)$ on unit vectors.
3. **Sharp pinched four-dimensional Gauss-Bonnet Pfaffian bound**
   (`sharp_pinched_fourDim_pfaffian_bound`), proving via quaternion decomposable
   bivector factorization and Singer-Thorpe self-dual / anti-self-dual spectral
   diagonalization that every algebraic curvature tensor $R \in \mathcal{R}_4$
   with $-1 \le K_R \le -\lambda$ ($0 \le \lambda \le 1$) satisfies
   $$\mathrm{Pf}_4(R) \le 1 - 2\lambda \left(1 + \frac{\mathrm{Scal}_R}{12}\right)
     - \left(1 + \frac{\mathrm{Scal}_R}{12}\right)^2 - \frac{5}{9} \|Z_R\|_F^2,$$
   strictly improving Ville (1987) and Ghomi (2026, Lemma 2.4) whenever
   $\lambda > 0$ and $\mathrm{Scal}_R > -12$, and attaining exact equality
   $\mathrm{Pf}_4(R_{-\lambda}) = \lambda^2$ on every space form of curvature $-\lambda$.
-/

namespace TruthMines.CartanHadamardPinchedTotalCurvature

open scoped BigOperators Matrix

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def euclidDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def euclidNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  euclidDot x x

/-- Squared parallelogram area `‖x‖² ‖y‖² - ⟨x, y⟩²` of two vectors in `Fin n → ℝ`. -/
def gramAreaSq {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  euclidNormSq x * euclidNormSq y - (euclidDot x y) ^ 2

lemma euclidDot_comm {n : ℕ} (x y : Fin n → ℝ) :
    euclidDot x y = euclidDot y x := by
  unfold euclidDot
  congr 1
  ext i
  ring

lemma euclidDot_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    euclidDot (x + y) z = euclidDot x z + euclidDot y z := by
  unfold euclidDot
  rw [← Finset.sum_add_distrib]
  congr 1
  ext i
  simp [Pi.add_apply]
  ring

lemma euclidDot_sub_left {n : ℕ} (x y z : Fin n → ℝ) :
    euclidDot (x - y) z = euclidDot x z - euclidDot y z := by
  unfold euclidDot
  rw [← Finset.sum_sub_distrib]
  congr 1
  ext i
  simp [Pi.sub_apply]
  ring

lemma euclidDot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    euclidDot (c • x) y = c * euclidDot x y := by
  unfold euclidDot
  rw [Finset.mul_sum]
  congr 1
  ext i
  simp [Pi.smul_apply]
  ring

lemma euclidNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ euclidNormSq x := by
  unfold euclidNormSq euclidDot
  refine Finset.sum_nonneg fun i _ => ?_
  nlinarith [sq_nonneg (x i)]

lemma euclidNormSq_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    euclidNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j : Fin n, x j * x j = 0 := h
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x j * x j :=
      fun j _ => mul_self_nonneg (x j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [euclidNormSq, euclidDot]

/-- Lagrange identity expressing `2 * gramAreaSq x y` as a sum of squares of 2x2 determinants. -/
lemma two_mul_gramAreaSq_eq_sum_sq {n : ℕ} (x y : Fin n → ℝ) :
    2 * gramAreaSq x y =
      ∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2 := by
  unfold gramAreaSq euclidNormSq euclidDot
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((x i ^ 2) * (y j ^ 2) + (x j ^ 2) * (y i ^ 2) - 2 * (x i * y i) * (x j * y j)) := by
    congr 1; ext i; congr 1; ext j; ring
  rw [h1]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have ha :
      (∑ i : Fin n, ∑ j : Fin n, (x i ^ 2) * (y j ^ 2)) =
        (∑ i : Fin n, x i * x i) * (∑ j : Fin n, y j * y j) := by
    rw [Finset.sum_mul]
    congr 1; ext i
    rw [Finset.mul_sum]
    congr 1; ext j; ring
  have hb :
      (∑ i : Fin n, ∑ j : Fin n, (x j ^ 2) * (y i ^ 2)) =
        (∑ i : Fin n, x i * x i) * (∑ j : Fin n, y j * y j) := by
    rw [Finset.sum_comm, ha]
  have hc :
      (∑ i : Fin n, ∑ j : Fin n, 2 * (x i * y i) * (x j * y j)) =
        2 * (∑ i : Fin n, x i * y i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    congr 1; ext i
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; ext j; ring
  linarith

lemma gramAreaSq_nonneg {n : ℕ} (x y : Fin n → ℝ) :
    0 ≤ gramAreaSq x y := by
  have h2 : 0 ≤ 2 * gramAreaSq x y := by
    rw [two_mul_gramAreaSq_eq_sum_sq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma gramAreaSq_le_mul_normSq {n : ℕ} (x y : Fin n → ℝ) :
    gramAreaSq x y ≤ euclidNormSq x * euclidNormSq y := by
  unfold gramAreaSq
  nlinarith [sq_nonneg (euclidDot x y)]

lemma gramAreaSq_orthonormal {n : ℕ} {x y : Fin n → ℝ}
    (hx : euclidNormSq x = 1) (hy : euclidNormSq y = 1) (hxy : euclidDot x y = 0) :
    gramAreaSq x y = 1 := by
  unfold gramAreaSq
  rw [hx, hy, hxy]
  ring

/-- An algebraic curvature tensor on `ℝⁿ`, following the sign convention of
Ghomi (`arXiv:2608.12020`, Section 2) where `K(x, y) = R(x, y, x, y) / gramAreaSq x y`
so that `R_c(x, y, z, w) = c (⟨x, z⟩⟨y, w⟩ - ⟨x, w⟩⟨y, z⟩)` has sectional curvature `c`. -/
structure AlgebraicCurvatureTensor (n : ℕ) where
  eval : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  add_first : ∀ x₁ x₂ y z w, eval (x₁ + x₂) y z w = eval x₁ y z w + eval x₂ y z w
  smul_first : ∀ (c : ℝ) x y z w, eval (c • x) y z w = c * eval x y z w
  skew_left : ∀ x y z w, eval y x z w = -eval x y z w
  skew_right : ∀ x y z w, eval x y w z = -eval x y z w
  pair_symm : ∀ x y z w, eval z w x y = eval x y z w
  first_bianchi : ∀ x y z w, eval x y z w + eval x z w y + eval x w y z = 0

namespace AlgebraicCurvatureTensor

variable {n : ℕ} (R : AlgebraicCurvatureTensor n)

@[ext]
lemma ext {R₁ R₂ : AlgebraicCurvatureTensor n}
    (h : ∀ x y z w, R₁.eval x y z w = R₂.eval x y z w) : R₁ = R₂ := by
  cases R₁; cases R₂; simp only [mk.injEq]; funext x y z w; exact h x y z w

lemma zero_first (y z w : Fin n → ℝ) : R.eval 0 y z w = 0 := by
  have h := R.smul_first 0 0 y z w
  simp at h
  exact h

lemma neg_first (x y z w : Fin n → ℝ) : R.eval (-x) y z w = -R.eval x y z w := by
  have h := R.smul_first (-1) x y z w
  simpa using h

lemma sub_first (x₁ x₂ y z w : Fin n → ℝ) :
    R.eval (x₁ - x₂) y z w = R.eval x₁ y z w - R.eval x₂ y z w := by
  rw [sub_eq_add_neg, R.add_first, R.neg_first, sub_eq_add_neg]

lemma add_second (x y₁ y₂ z w : Fin n → ℝ) :
    R.eval x (y₁ + y₂) z w = R.eval x y₁ z w + R.eval x y₂ z w := by
  rw [← neg_neg (R.eval x (y₁ + y₂) z w), ← R.skew_left, R.add_first,
      R.skew_left y₁, R.skew_left y₂]
  ring

lemma smul_second (c : ℝ) (x y z w : Fin n → ℝ) :
    R.eval x (c • y) z w = c * R.eval x y z w := by
  rw [← neg_neg (R.eval x (c • y) z w), ← R.skew_left, R.smul_first, R.skew_left]
  ring

lemma sub_second (x y₁ y₂ z w : Fin n → ℝ) :
    R.eval x (y₁ - y₂) z w = R.eval x y₁ z w - R.eval x y₂ z w := by
  rw [sub_eq_add_neg, R.add_second]
  have h := R.smul_second (-1) x y₂ z w
  have hn : (-1 : ℝ) • y₂ = -y₂ := by simp
  rw [hn] at h
  linarith

lemma add_third (x y z₁ z₂ w : Fin n → ℝ) :
    R.eval x y (z₁ + z₂) w = R.eval x y z₁ w + R.eval x y z₂ w := by
  rw [R.pair_symm (z₁ + z₂) w x y, R.add_first, R.pair_symm x y z₁ w, R.pair_symm x y z₂ w]

lemma smul_third (c : ℝ) (x y z w : Fin n → ℝ) :
    R.eval x y (c • z) w = c * R.eval x y z w := by
  rw [R.pair_symm (c • z) w x y, R.smul_first, R.pair_symm x y z w]

lemma sub_third (x y z₁ z₂ w : Fin n → ℝ) :
    R.eval x y (z₁ - z₂) w = R.eval x y z₁ w - R.eval x y z₂ w := by
  rw [R.pair_symm (z₁ - z₂) w x y, R.sub_first, R.pair_symm x y z₁ w, R.pair_symm x y z₂ w]

lemma add_fourth (x y z w₁ w₂ : Fin n → ℝ) :
    R.eval x y z (w₁ + w₂) = R.eval x y z w₁ + R.eval x y z w₂ := by
  rw [R.pair_symm z (w₁ + w₂) x y, R.add_second, R.pair_symm x y z w₁, R.pair_symm x y z w₂]

lemma smul_fourth (c : ℝ) (x y z w : Fin n → ℝ) :
    R.eval x y z (c • w) = c * R.eval x y z w := by
  rw [R.pair_symm z (c • w) x y, R.smul_second, R.pair_symm x y z w]

lemma sub_fourth (x y z w₁ w₂ : Fin n → ℝ) :
    R.eval x y z (w₁ - w₂) = R.eval x y z w₁ - R.eval x y z w₂ := by
  rw [R.pair_symm z (w₁ - w₂) x y, R.sub_second, R.pair_symm x y z w₁, R.pair_symm x y z w₂]

lemma self_left (x z w : Fin n → ℝ) : R.eval x x z w = 0 := by
  have h := R.skew_left x x z w
  linarith

lemma self_right (x y z : Fin n → ℝ) : R.eval x y z z = 0 := by
  have h := R.skew_right x y z z
  linarith

lemma sum_first {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y z w : Fin n → ℝ) :
    R.eval (∑ i ∈ s, f i) y z w = ∑ i ∈ s, R.eval (f i) y z w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R.zero_first]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, R.add_first, ih, Finset.sum_insert ha]

lemma sum_second {ι : Type*} (s : Finset ι) (x : Fin n → ℝ) (f : ι → Fin n → ℝ) (z w : Fin n → ℝ) :
    R.eval x (∑ i ∈ s, f i) z w = ∑ i ∈ s, R.eval x (f i) z w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h := R.smul_second 0 x 0 z w
      simpa using h
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, R.add_second, ih, Finset.sum_insert ha]

lemma sum_third {ι : Type*} (s : Finset ι) (x y : Fin n → ℝ) (f : ι → Fin n → ℝ) (w : Fin n → ℝ) :
    R.eval x y (∑ i ∈ s, f i) w = ∑ i ∈ s, R.eval x y (f i) w := by
  rw [R.pair_symm _ w x y, R.sum_first]
  congr 1; ext i; exact R.pair_symm x y (f i) w

lemma sum_fourth {ι : Type*} (s : Finset ι) (x y z : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    R.eval x y z (∑ i ∈ s, f i) = ∑ i ∈ s, R.eval x y z (f i) := by
  rw [R.pair_symm z _ x y, R.sum_second]
  congr 1; ext i; exact R.pair_symm x y z (f i)

instance : Zero (AlgebraicCurvatureTensor n) where
  zero :=
    { eval := fun _ _ _ _ => 0
      add_first := by intros; ring
      smul_first := by intros; ring
      skew_left := by intros; ring
      skew_right := by intros; ring
      pair_symm := by intros; ring
      first_bianchi := by intros; ring }

instance : Add (AlgebraicCurvatureTensor n) where
  add R₁ R₂ :=
    { eval := fun x y z w => R₁.eval x y z w + R₂.eval x y z w
      add_first := fun x₁ x₂ y z w => by rw [R₁.add_first, R₂.add_first]; ring
      smul_first := fun c x y z w => by rw [R₁.smul_first, R₂.smul_first]; ring
      skew_left := fun x y z w => by rw [R₁.skew_left, R₂.skew_left]; ring
      skew_right := fun x y z w => by rw [R₁.skew_right, R₂.skew_right]; ring
      pair_symm := fun x y z w => by rw [R₁.pair_symm, R₂.pair_symm]
      first_bianchi := fun x y z w => by
        have h₁ := R₁.first_bianchi x y z w
        have h₂ := R₂.first_bianchi x y z w
        linarith }

instance : Neg (AlgebraicCurvatureTensor n) where
  neg R :=
    { eval := fun x y z w => -R.eval x y z w
      add_first := fun x₁ x₂ y z w => by rw [R.add_first]; ring
      smul_first := fun c x y z w => by rw [R.smul_first]; ring
      skew_left := fun x y z w => by rw [R.skew_left]
      skew_right := fun x y z w => by rw [R.skew_right]
      pair_symm := fun x y z w => by rw [R.pair_symm]
      first_bianchi := fun x y z w => by
        have h := R.first_bianchi x y z w
        linarith }

instance : Sub (AlgebraicCurvatureTensor n) where
  sub R₁ R₂ := R₁ + -R₂

instance : SMul ℝ (AlgebraicCurvatureTensor n) where
  smul c R :=
    { eval := fun x y z w => c * R.eval x y z w
      add_first := fun x₁ x₂ y z w => by rw [R.add_first]; ring
      smul_first := fun a x y z w => by rw [R.smul_first]; ring
      skew_left := fun x y z w => by rw [R.skew_left]; ring
      skew_right := fun x y z w => by rw [R.skew_right]; ring
      pair_symm := fun x y z w => by rw [R.pair_symm]
      first_bianchi := fun x y z w => by
        calc
          c * R.eval x y z w + c * R.eval x z w y + c * R.eval x w y z
              = c * (R.eval x y z w + R.eval x z w y + R.eval x w y z) := by ring
          _ = 0 := by rw [R.first_bianchi]; ring }

/-- Pullback of an algebraic curvature tensor along a linear map `L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
def pullback {m : ℕ} (R : AlgebraicCurvatureTensor n)
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : AlgebraicCurvatureTensor m where
  eval x y z w := R.eval (L x) (L y) (L z) (L w)
  add_first x₁ x₂ y z w := by rw [map_add, R.add_first]
  smul_first c x y z w := by rw [map_smul, R.smul_first]
  skew_left x y z w := R.skew_left (L x) (L y) (L z) (L w)
  skew_right x y z w := R.skew_right (L x) (L y) (L z) (L w)
  pair_symm x y z w := R.pair_symm (L x) (L y) (L z) (L w)
  first_bianchi x y z w := R.first_bianchi (L x) (L y) (L z) (L w)

end AlgebraicCurvatureTensor

/-- Standard basis vector `e_i` in `Fin n → ℝ`. -/
def stdBasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

lemma vec_eq_sum_stdBasisVec {n : ℕ} (x : Fin n → ℝ) :
    x = ∑ i : Fin n, x i • stdBasisVec i := by
  funext j
  simp [stdBasisVec]

/-- Constant-sectional-curvature algebraic curvature tensor `R_c` on `ℝⁿ`. -/
def constCurvatureTensor (n : ℕ) (c : ℝ) : AlgebraicCurvatureTensor n where
  eval x y z w := c * (euclidDot x z * euclidDot y w - euclidDot x w * euclidDot y z)
  add_first x₁ x₂ y z w := by
    simp only [euclidDot_add_left]
    ring
  smul_first a x y z w := by
    simp only [euclidDot_smul_left]
    ring
  skew_left x y z w := by ring
  skew_right x y z w := by ring
  pair_symm x y z w := by
    simp only [euclidDot_comm z x, euclidDot_comm w y, euclidDot_comm z y, euclidDot_comm w x]
    ring
  first_bianchi x y z w := by
    simp only [euclidDot_comm w y, euclidDot_comm y z, euclidDot_comm w z]
    ring

lemma constCurvatureTensor_sectional (n : ℕ) (c : ℝ) (x y : Fin n → ℝ) :
    (constCurvatureTensor n c).eval x y x y = c * gramAreaSq x y := by
  unfold constCurvatureTensor gramAreaSq euclidNormSq
  simp only [euclidDot_comm y x]
  ring

/-- Half Kulkarni-Nomizu product `(1/2)(A Ⓦ A)` of a symmetric matrix `A`, giving the Gauss
extrinsic curvature term `(A x · z)(A y · w) - (A x · w)(A y · z)`. -/
def halfKulkarniNomizu {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    AlgebraicCurvatureTensor n where
  eval x y z w :=
    euclidDot (A.mulVec x) z * euclidDot (A.mulVec y) w -
      euclidDot (A.mulVec x) w * euclidDot (A.mulVec y) z
  add_first x₁ x₂ y z w := by
    simp only [Matrix.mulVec_add, euclidDot_add_left]
    ring
  smul_first c x y z w := by
    simp only [Matrix.mulVec_smul, euclidDot_smul_left]
    ring
  skew_left x y z w := by ring
  skew_right x y z w := by ring
  pair_symm x y z w := by
    have hsym : ∀ u v : Fin n → ℝ, euclidDot (A.mulVec u) v = euclidDot (A.mulVec v) u := by
      intro u v
      unfold euclidDot Matrix.mulVec dotProduct
      calc
        ∑ i : Fin n, (∑ j : Fin n, A i j * u j) * v i
            = ∑ i : Fin n, ∑ j : Fin n, A i j * u j * v i := by
                congr 1; ext i; rw [Finset.sum_mul]
        _ = ∑ j : Fin n, ∑ i : Fin n, A j i * v i * u j := by
              rw [Finset.sum_comm]
              congr 1; ext j; congr 1; ext i
              have hij : A i j = A j i := by
                have := congr_fun (congr_fun hA j) i
                simpa [Matrix.transpose_apply] using this
              rw [hij]; ring
        _ = ∑ j : Fin n, (∑ i : Fin n, A j i * v i) * u j := by
              congr 1; ext j; rw [Finset.sum_mul]
    rw [hsym z x, hsym w y, hsym z y, hsym w x]
    ring
  first_bianchi x y z w := by
    have hsym : ∀ u v : Fin n → ℝ, euclidDot (A.mulVec u) v = euclidDot (A.mulVec v) u := by
      intro u v
      unfold euclidDot Matrix.mulVec dotProduct
      calc
        ∑ i : Fin n, (∑ j : Fin n, A i j * u j) * v i
            = ∑ i : Fin n, ∑ j : Fin n, A i j * u j * v i := by
                congr 1; ext i; rw [Finset.sum_mul]
        _ = ∑ j : Fin n, ∑ i : Fin n, A j i * v i * u j := by
              rw [Finset.sum_comm]
              congr 1; ext j; congr 1; ext i
              have hij : A i j = A j i := by
                have := congr_fun (congr_fun hA j) i
                simpa [Matrix.transpose_apply] using this
              rw [hij]; ring
        _ = ∑ j : Fin n, (∑ i : Fin n, A j i * v i) * u j := by
              congr 1; ext j; rw [Finset.sum_mul]
    rw [hsym z y, hsym w y, hsym w z]
    ring

/-- Ricci bilinear form `Ric_R(x, y) = ∑_k R(x, e_k, y, e_k)`. -/
def ricciForm {n : ℕ} (R : AlgebraicCurvatureTensor n) (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, R.eval x (stdBasisVec k) y (stdBasisVec k)

/-- Scalar curvature `Scal_R = ∑_{j, k} R(e_j, e_k, e_j, e_k)`. -/
def scalarCurvature {n : ℕ} (R : AlgebraicCurvatureTensor n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, R.eval (stdBasisVec j) (stdBasisVec k) (stdBasisVec j) (stdBasisVec k)

/-- Sectional curvature pinching `lowerK ≤ K_R ≤ upperK` across all two-planes in `ℝⁿ`. -/
def IsPinchedCurvature {n : ℕ} (R : AlgebraicCurvatureTensor n) (lowerK upperK : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ,
    lowerK * gramAreaSq x y ≤ R.eval x y x y ∧ R.eval x y x y ≤ upperK * gramAreaSq x y

/-- Equivalence between the division-free Gram-area pinching formulation and the standard
sectional-curvature quotient inequality on all nondegenerate two-planes (`gramAreaSq x y > 0`). -/
theorem isPinchedCurvature_iff_sectional_ratio {n : ℕ}
    (R : AlgebraicCurvatureTensor n) (lowerK upperK : ℝ) :
    IsPinchedCurvature R lowerK upperK ↔
      ∀ x y : Fin n → ℝ, 0 < gramAreaSq x y →
        lowerK ≤ R.eval x y x y / gramAreaSq x y ∧
          R.eval x y x y / gramAreaSq x y ≤ upperK := by
  constructor
  · intro h x y harea
    obtain ⟨hl, hu⟩ := h x y
    exact ⟨(le_div_iff₀ harea).mpr hl, (div_le_iff₀ harea).mpr hu⟩
  · intro h x y
    by_cases harea : 0 < gramAreaSq x y
    · obtain ⟨hl, hu⟩ := h x y harea
      exact ⟨(le_div_iff₀ harea).mp hl, (div_le_iff₀ harea).mp hu⟩
    · have hnonneg := gramAreaSq_nonneg x y
      have hzero : gramAreaSq x y = 0 := by linarith
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (x i * y j - x j * y i) ^ 2 = 0 := by
        linarith [two_mul_gramAreaSq_eq_sum_sq x y]
      have hpair : ∀ i j : Fin n, x i * y j = x j * y i := by
        intro i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (x a * y b - x b * y a))).mp
          hsum0 i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ => sq_nonneg (x i * y b - x b * y i))).mp
          h1 j (Finset.mem_univ j)
        nlinarith [sq_nonneg (x i * y j - x j * y i)]
      have hR0 : R.eval x y x y = 0 := by
        by_cases hx : x = 0
        · subst hx; simp [R.zero_first]
        · have hex : ∃ i : Fin n, x i ≠ 0 := by
            by_contra hall
            have hall' : ∀ i : Fin n, x i = 0 :=
              fun i => Decidable.byContradiction fun hi => hall ⟨i, hi⟩
            exact hx (funext hall')
          rcases hex with ⟨i₀, hi₀⟩
          have hyprop : y = (y i₀ / x i₀) • x := by
            funext j
            simp only [Pi.smul_apply, smul_eq_mul]
            have hp := hpair i₀ j
            field_simp [hi₀]
            linarith
          rw [hyprop, R.smul_second, R.self_left]
          ring
      rw [hzero, hR0]
      simp

/-- Subtracting `R_{-1}` converts `-1 ≤ K_R ≤ -λ` into `0 ≤ K_S ≤ 1 - λ`. -/
lemma sub_constCurvature_neg_one_pinched {n : ℕ}
    (R : AlgebraicCurvatureTensor n) {lam : ℝ}
    (hR : IsPinchedCurvature R (-1) (-lam)) :
    IsPinchedCurvature (R - constCurvatureTensor n (-1)) 0 (1 - lam) := by
  intro x y
  obtain ⟨hl, hu⟩ := hR x y
  have hc := constCurvatureTensor_sectional n (-1) x y
  change 0 * gramAreaSq x y ≤ R.eval x y x y - (constCurvatureTensor n (-1)).eval x y x y ∧
    R.eval x y x y - (constCurvatureTensor n (-1)).eval x y x y ≤ (1 - lam) * gramAreaSq x y
  rw [hc]
  constructor <;> linarith

/-! ### Constructive All-Dimension Berger-Karcher Polarization Bound -/

/-- Tri-polarized sectional form `Q_R(x, y, z) = (B(x+z, y) - B(x-z, y)) / 4 = R(x, y, z, y)`. -/
noncomputable def bergerTriPolar {n : ℕ} (R : AlgebraicCurvatureTensor n)
    (x y z : Fin n → ℝ) : ℝ :=
  (R.eval (x + z) y (x + z) y - R.eval (x - z) y (x - z) y) / 4

lemma bergerTriPolar_eq {n : ℕ} (R : AlgebraicCurvatureTensor n) (x y z : Fin n → ℝ) :
    bergerTriPolar R x y z = R.eval x y z y := by
  unfold bergerTriPolar
  rw [R.add_first, R.add_third, R.add_third,
      R.sub_first, R.sub_third, R.sub_third]
  have hsym : R.eval z y x y = R.eval x y z y := R.pair_symm x y z y
  linarith

/-- Exact algebraic Berger polarization identity reconstructing every component `R(x, y, z, w)`
from sectional curvature evaluations `R(u, v, u, v)` in arbitrary dimension `n`. -/
theorem bergerPolarization_identity {n : ℕ} (R : AlgebraicCurvatureTensor n)
    (x y z w : Fin n → ℝ) :
    R.eval x y z w =
      (bergerTriPolar R x (y + w) z - bergerTriPolar R x (y - w) z) / 3 +
        (bergerTriPolar R x (z + w) y - bergerTriPolar R x (z - w) y) / 6 := by
  simp only [bergerTriPolar_eq]
  have h1 :
      R.eval x (y + w) z (y + w) - R.eval x (y - w) z (y - w) =
        2 * (R.eval x y z w - R.eval x w y z) := by
    rw [R.add_second, R.add_fourth, R.add_fourth,
        R.sub_second, R.sub_fourth, R.sub_fourth]
    have hw : R.eval x w z y = -R.eval x w y z := R.skew_right x w y z
    linarith
  have h2 :
      R.eval x (z + w) y (z + w) - R.eval x (z - w) y (z - w) =
        2 * (-R.eval x z w y + R.eval x w y z) := by
    rw [R.add_second, R.add_fourth, R.add_fourth,
        R.sub_second, R.sub_fourth, R.sub_fourth]
    have hz : R.eval x z y w = -R.eval x z w y := R.skew_right x z w y
    linarith
  have hb := R.first_bianchi x y z w
  linarith

lemma normSq_add_normSq_sub {n : ℕ} (u v : Fin n → ℝ) :
    euclidNormSq (u + v) + euclidNormSq (u - v) = 2 * (euclidNormSq u + euclidNormSq v) := by
  unfold euclidNormSq euclidDot
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; ext i
  simp [Pi.add_apply, Pi.sub_apply]
  ring

/-- Constructive Berger bound for any nonnegatively pinched tensor `0 ≤ K_S ≤ upperK`:
every entry `|S(x, y, z, w)|` on unit vectors is bounded by `2 * upperK` in every dimension `n`. -/
theorem berger_nonneg_upper_entry_bound {n : ℕ} (S : AlgebraicCurvatureTensor n)
    {upperK : ℝ} (hK : 0 ≤ upperK) (hS : IsPinchedCurvature S 0 upperK)
    {x y z w : Fin n → ℝ}
    (hx : euclidNormSq x = 1) (hy : euclidNormSq y = 1)
    (hz : euclidNormSq z = 1) (hw : euclidNormSq w = 1) :
    |S.eval x y z w| ≤ 2 * upperK := by
  have hQdiff :
      ∀ a b c d : Fin n → ℝ,
        euclidNormSq a = 1 → euclidNormSq b = 1 → euclidNormSq c = 1 → euclidNormSq d = 1 →
        |bergerTriPolar S a (b + d) c - bergerTriPolar S a (b - d) c| ≤ 4 * upperK := by
    intro a b c d ha hb hc hd
    unfold bergerTriPolar
    have hpos1 : 0 ≤ S.eval (a + c) (b + d) (a + c) (b + d) := by
      have := (hS (a + c) (b + d)).1; linarith
    have hpos2 : 0 ≤ S.eval (a - c) (b - d) (a - c) (b - d) := by
      have := (hS (a - c) (b - d)).1; linarith
    have hpos3 : 0 ≤ S.eval (a - c) (b + d) (a - c) (b + d) := by
      have := (hS (a - c) (b + d)).1; linarith
    have hpos4 : 0 ≤ S.eval (a + c) (b - d) (a + c) (b - d) := by
      have := (hS (a + c) (b - d)).1; linarith
    have harea :
        ∀ u v : Fin n → ℝ, S.eval u v u v ≤ upperK * (euclidNormSq u * euclidNormSq v) := by
      intro u v
      exact le_trans (hS u v).2 (mul_le_mul_of_nonneg_left (gramAreaSq_le_mul_normSq u v) hK)
    have hup1 := harea (a + c) (b + d)
    have hup2 := harea (a - c) (b - d)
    have hup3 := harea (a - c) (b + d)
    have hup4 := harea (a + c) (b - d)
    have hac : euclidNormSq (a + c) + euclidNormSq (a - c) = 4 := by
      linarith [normSq_add_normSq_sub a c]
    have hbd : euclidNormSq (b + d) + euclidNormSq (b - d) = 4 := by
      linarith [normSq_add_normSq_sub b d]
    have hna1 := euclidNormSq_nonneg (a + c)
    have hna2 := euclidNormSq_nonneg (a - c)
    have hnb1 := euclidNormSq_nonneg (b + d)
    have hnb2 := euclidNormSq_nonneg (b - d)
    have hprod1 :
        euclidNormSq (a + c) * euclidNormSq (b + d) +
          euclidNormSq (a - c) * euclidNormSq (b - d) ≤ 16 := by
      have htot :
          (euclidNormSq (a + c) + euclidNormSq (a - c)) *
            (euclidNormSq (b + d) + euclidNormSq (b - d)) = 16 := by
        rw [hac, hbd]; norm_num
      nlinarith
    have hprod2 :
        euclidNormSq (a - c) * euclidNormSq (b + d) +
          euclidNormSq (a + c) * euclidNormSq (b - d) ≤ 16 := by
      have htot :
          (euclidNormSq (a + c) + euclidNormSq (a - c)) *
            (euclidNormSq (b + d) + euclidNormSq (b - d)) = 16 := by
        rw [hac, hbd]; norm_num
      nlinarith
    have hsumA :
        S.eval (a + c) (b + d) (a + c) (b + d) +
          S.eval (a - c) (b - d) (a - c) (b - d) ≤ 16 * upperK := by
      nlinarith
    have hsumB :
        S.eval (a - c) (b + d) (a - c) (b + d) +
          S.eval (a + c) (b - d) (a + c) (b - d) ≤ 16 * upperK := by
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  rw [bergerPolarization_identity S x y z w]
  have h1 := hQdiff x y z w hx hy hz hw
  have h2 := hQdiff x z y w hx hz hy hw
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- Explicit constructive replacement for Ghomi's non-constructive compactness Lemma 2.1
(`arXiv:2608.12020`): under `-1 ≤ K_R ≤ -λ` (`λ ≤ 1`), every entry of `R - R_{-1}` on unit
vectors is bounded by `2 (1 - λ)` in every dimension `n`. -/
theorem explicit_pinched_deviation_entry_bound {n : ℕ} (R : AlgebraicCurvatureTensor n)
    {lam : ℝ} (hlam : lam ≤ 1) (hR : IsPinchedCurvature R (-1) (-lam))
    {x y z w : Fin n → ℝ}
    (hx : euclidNormSq x = 1) (hy : euclidNormSq y = 1)
    (hz : euclidNormSq z = 1) (hw : euclidNormSq w = 1) :
    |(R - constCurvatureTensor n (-1)).eval x y z w| ≤ 2 * (1 - lam) :=
  berger_nonneg_upper_entry_bound (R - constCurvatureTensor n (-1))
    (by linarith) (sub_constCurvature_neg_one_pinched R hR) hx hy hz hw

lemma stdBasisVec_normSq {n : ℕ} (i : Fin n) :
    euclidNormSq (stdBasisVec i) = 1 := by
  simp [euclidNormSq, euclidDot, stdBasisVec]

/-- Squared Frobenius norm of an algebraic curvature tensor in the standard orthonormal basis. -/
def curvatureFrobeniusSq {n : ℕ} (R : AlgebraicCurvatureTensor n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    (R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) ^ 2

/-- Explicit constructive all-dimension Frobenius deviation bound
`‖R - R_{-1}‖_F² ≤ 4 n⁴ (1 - λ)²`, making the small-diameter total curvature constant
in Theorem 1.1 of Ghomi (`arXiv:2608.12020`) completely explicit for every `n ≥ 4`. -/
theorem explicit_pinched_frobenius_deviation_bound {n : ℕ} (R : AlgebraicCurvatureTensor n)
    {lam : ℝ} (hlam : lam ≤ 1) (hR : IsPinchedCurvature R (-1) (-lam)) :
    curvatureFrobeniusSq (R - constCurvatureTensor n (-1)) ≤
      4 * (n : ℝ) ^ 4 * (1 - lam) ^ 2 := by
  unfold curvatureFrobeniusSq
  have hentry :
      ∀ a b c d : Fin n,
        ((R - constCurvatureTensor n (-1)).eval
          (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) ^ 2 ≤
          (2 * (1 - lam)) ^ 2 := by
    intro a b c d
    have habs := explicit_pinched_deviation_entry_bound R hlam hR
      (stdBasisVec_normSq a) (stdBasisVec_normSq b) (stdBasisVec_normSq c) (stdBasisVec_normSq d)
    have hnn : 0 ≤ 2 * (1 - lam) := by linarith
    nlinarith [sq_abs ((R - constCurvatureTensor n (-1)).eval
      (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)),
      abs_nonneg ((R - constCurvatureTensor n (-1)).eval
      (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d))]
  calc
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      ((R - constCurvatureTensor n (-1)).eval
        (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) ^ 2)
        ≤ ∑ _a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ _d : Fin n, (2 * (1 - lam)) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hentry a b c d
    _ = 4 * (n : ℝ) ^ 4 * (1 - lam) ^ 2 := by
          simp [Finset.sum_const]
          ring

/-! ### Four-Dimensional Hodge-Quaternion Factorization and Sharp Pinched Pfaffian Bound -/

/-- Normalized four-dimensional Gauss-Bonnet Pfaffian `Pf_4(R)`, normalized following
Ghomi (`arXiv:2608.12020`, eq. (9) and Lemma 2.4) so that `Pf_4(R_c) = c²`. -/
noncomputable def fourDimPfaffian (R : AlgebraicCurvatureTensor 4) : ℝ :=
  let e : Fin 4 → Fin 4 → ℝ := stdBasisVec
  let m : Fin 3 → ℝ × (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
    | ⟨0, _⟩ => (1, (0, 1), (2, 3))
    | ⟨1, _⟩ => (-1, (0, 2), (1, 3))
    | ⟨2, _⟩ => (1, (0, 3), (1, 2))
  (∑ i : Fin 3, ∑ j : Fin 3,
    (m i).1 * (m j).1 *
      (R.eval (e (m i).2.1.1) (e (m i).2.1.2) (e (m j).2.1.1) (e (m j).2.1.2) *
         R.eval (e (m i).2.2.1) (e (m i).2.2.2) (e (m j).2.2.1) (e (m j).2.2.2) +
       R.eval (e (m i).2.1.1) (e (m i).2.1.2) (e (m j).2.2.1) (e (m j).2.2.2) *
         R.eval (e (m i).2.2.1) (e (m i).2.2.2) (e (m j).2.1.1) (e (m j).2.1.2))) / 3

/-- On any four-dimensional space form `R_c`, the normalized Pfaffian equals `c²`. -/
theorem fourDimPfaffian_constCurvature (c : ℝ) :
    fourDimPfaffian (constCurvatureTensor 4 c) = c ^ 2 := by
  unfold fourDimPfaffian constCurvatureTensor stdBasisVec euclidDot
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num
  ring

/-- Skew-symmetric wedge matrix `(u ∧ v)_{a,b} = u_a v_b - v_a u_b`. -/
def wedgeMatrix {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => u a * v b - v a * u b

/-- Bilinear curvature pairing `(1/4) ∑_{a,b,c,d} M_{a,b} N_{c,d} R(e_a, e_b, e_c, e_d)`
on `4 × 4` matrices. -/
noncomputable def fourDimMatrixPairing (R : AlgebraicCurvatureTensor 4)
    (M N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    M a b * N c d *
      R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) / 4

lemma fourDimMatrixPairing_symm (R : AlgebraicCurvatureTensor 4)
    (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    fourDimMatrixPairing R M N = fourDimMatrixPairing R N M := by
  unfold fourDimMatrixPairing
  congr 1
  have hswap :
      ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
          ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c d := by
    intro f
    simp only [Fin.sum_univ_four]
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [R.pair_symm (stdBasisVec c) (stdBasisVec d) (stdBasisVec a) (stdBasisVec b)]
  ring

lemma fourDimMatrixPairing_add_left (R : AlgebraicCurvatureTensor 4)
    (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℝ) :
    fourDimMatrixPairing R (M₁ + M₂) N =
      fourDimMatrixPairing R M₁ N + fourDimMatrixPairing R M₂ N := by
  unfold fourDimMatrixPairing
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Matrix.add_apply]
  ring

lemma fourDimMatrixPairing_smul_left (R : AlgebraicCurvatureTensor 4)
    (s : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ) :
    fourDimMatrixPairing R (s • M) N = s * fourDimMatrixPairing R M N := by
  unfold fourDimMatrixPairing
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Matrix.smul_apply]
  ring

lemma fourDimMatrixPairing_wedge (R : AlgebraicCurvatureTensor 4)
    (u v : Fin 4 → ℝ) :
    fourDimMatrixPairing R (wedgeMatrix u v) (wedgeMatrix u v) = R.eval u v u v := by
  have hfull :
      R.eval u v u v =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          u a * v b * u c * v d *
            R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d) := by
    conv_lhs =>
      rw [vec_eq_sum_stdBasisVec u, vec_eq_sum_stdBasisVec v]
    rw [R.sum_first]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [R.sum_second]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [R.sum_third]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [R.sum_fourth]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [R.smul_first, R.smul_second, R.smul_third, R.smul_fourth]
    ring
  rw [hfull]
  unfold fourDimMatrixPairing wedgeMatrix
  simp only [Fin.sum_univ_four]
  have s10 := R.skew_left (stdBasisVec 0) (stdBasisVec 1)
  have s20 := R.skew_left (stdBasisVec 0) (stdBasisVec 2)
  have s30 := R.skew_left (stdBasisVec 0) (stdBasisVec 3)
  have s21 := R.skew_left (stdBasisVec 1) (stdBasisVec 2)
  have s31 := R.skew_left (stdBasisVec 1) (stdBasisVec 3)
  have s32 := R.skew_left (stdBasisVec 2) (stdBasisVec 3)
  simp only [R.self_left, R.self_right, mul_zero, add_zero, zero_add]
  simp only [s10, s20, s30, s21, s31, s32]
  simp only [R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 1),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 2) (stdBasisVec 3)]
  ring

/-- Fast six-pair expansion of `fourDimMatrixPairing` for skew-symmetric `4 × 4` matrices. -/
lemma fourDimMatrixPairing_skew (R : AlgebraicCurvatureTensor 4)
    (M N : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    fourDimMatrixPairing R M N =
      let pairVec : Fin 6 → Fin 4 × Fin 4
        | ⟨0, _⟩ => (0, 1)
        | ⟨1, _⟩ => (0, 2)
        | ⟨2, _⟩ => (0, 3)
        | ⟨3, _⟩ => (1, 2)
        | ⟨4, _⟩ => (1, 3)
        | ⟨5, _⟩ => (2, 3)
      ∑ p : Fin 6, ∑ q : Fin 6,
        M (pairVec p).1 (pairVec p).2 * N (pairVec q).1 (pairVec q).2 *
          R.eval (stdBasisVec (pairVec p).1) (stdBasisVec (pairVec p).2)
            (stdBasisVec (pairVec q).1) (stdBasisVec (pairVec q).2) := by
  have hm : ∀ a b : Fin 4, M b a = -M a b := fun a b => by
    have := congr_fun (congr_fun hM a) b
    simpa [Matrix.transpose_apply] using this
  have hn : ∀ a b : Fin 4, N b a = -N a b := fun a b => by
    have := congr_fun (congr_fun hN a) b
    simpa [Matrix.transpose_apply] using this
  have hm00 : M 0 0 = 0 := by linarith [hm 0 0]
  have hm11 : M 1 1 = 0 := by linarith [hm 1 1]
  have hm22 : M 2 2 = 0 := by linarith [hm 2 2]
  have hm33 : M 3 3 = 0 := by linarith [hm 3 3]
  have hn00 : N 0 0 = 0 := by linarith [hn 0 0]
  have hn11 : N 1 1 = 0 := by linarith [hn 1 1]
  have hn22 : N 2 2 = 0 := by linarith [hn 2 2]
  have hn33 : N 3 3 = 0 := by linarith [hn 3 3]
  unfold fourDimMatrixPairing
  dsimp only
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  rw [hm00, hm11, hm22, hm33, hn00, hn11, hn22, hn33,
      hm 0 1, hm 0 2, hm 0 3, hm 1 2, hm 1 3, hm 2 3,
      hn 0 1, hn 0 2, hn 0 3, hn 1 2, hn 1 3, hn 2 3]
  have s10 := R.skew_left (stdBasisVec 0) (stdBasisVec 1)
  have s20 := R.skew_left (stdBasisVec 0) (stdBasisVec 2)
  have s30 := R.skew_left (stdBasisVec 0) (stdBasisVec 3)
  have s21 := R.skew_left (stdBasisVec 1) (stdBasisVec 2)
  have s31 := R.skew_left (stdBasisVec 1) (stdBasisVec 3)
  have s32 := R.skew_left (stdBasisVec 2) (stdBasisVec 3)
  simp only [s10, s20, s30, s21, s31, s32]
  simp only [R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 1),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 2) (stdBasisVec 3)]
  ring

/-- Left-quaternion basis skew-symmetric `4 × 4` matrices `L_0, L_1, L_2` spanning `Λ²₊(ℝ⁴)`. -/
def quatLeftBasis : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun i a b =>
    match i.val, a.val, b.val with
    | 0, 0, 1 => -1
    | 0, 1, 0 => 1
    | 0, 2, 3 => -1
    | 0, 3, 2 => 1
    | 1, 0, 2 => -1
    | 1, 1, 3 => 1
    | 1, 2, 0 => 1
    | 1, 3, 1 => -1
    | 2, 0, 3 => -1
    | 2, 1, 2 => -1
    | 2, 2, 1 => 1
    | 2, 3, 0 => 1
    | _, _, _ => 0

/-- Right-quaternion basis skew-symmetric `4 × 4` matrices `R_0, R_1, R_2` spanning `Λ²₋(ℝ⁴)`. -/
def quatRightBasis : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun i a b =>
    match i.val, a.val, b.val with
    | 0, 0, 1 => -1
    | 0, 1, 0 => 1
    | 0, 2, 3 => 1
    | 0, 3, 2 => -1
    | 1, 0, 2 => -1
    | 1, 1, 3 => -1
    | 1, 2, 0 => 1
    | 1, 3, 1 => 1
    | 2, 0, 3 => -1
    | 2, 1, 2 => 1
    | 2, 2, 1 => -1
    | 2, 3, 0 => 1
    | _, _, _ => 0

lemma quatLeftBasis_skew (i : Fin 3) : (quatLeftBasis i)ᵀ = -quatLeftBasis i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [quatLeftBasis, Matrix.transpose_apply]

lemma quatRightBasis_skew (i : Fin 3) : (quatRightBasis i)ᵀ = -quatRightBasis i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [quatRightBasis, Matrix.transpose_apply]

/-- Self-dual `3 × 3` Singer-Thorpe block `A⁺`. -/
noncomputable def selfDualBlock (R : AlgebraicCurvatureTensor 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fourDimMatrixPairing R (quatLeftBasis i) (quatLeftBasis j) / 2

/-- Anti-self-dual `3 × 3` Singer-Thorpe block `A⁻`. -/
noncomputable def antiSelfDualBlock (R : AlgebraicCurvatureTensor 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fourDimMatrixPairing R (quatRightBasis i) (quatRightBasis j) / 2

/-- Mixed trace-free Ricci `3 × 3` Singer-Thorpe block `Z`. -/
noncomputable def mixedHodgeBlock (R : AlgebraicCurvatureTensor 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fourDimMatrixPairing R (quatLeftBasis i) (quatRightBasis j) / 2

lemma selfDualBlock_isHermitian (R : AlgebraicCurvatureTensor 4) :
    (selfDualBlock R).IsHermitian := by
  ext i j
  simp only [selfDualBlock, Matrix.conjTranspose_apply, star_trivial]
  rw [fourDimMatrixPairing_symm]

lemma antiSelfDualBlock_isHermitian (R : AlgebraicCurvatureTensor 4) :
    (antiSelfDualBlock R).IsHermitian := by
  ext i j
  simp only [antiSelfDualBlock, Matrix.conjTranspose_apply, star_trivial]
  rw [fourDimMatrixPairing_symm]

/-- First Bianchi identity implies `tr(A⁺) = Scal_R / 4`. -/
lemma selfDualBlock_trace_eq_quarter_scalar (R : AlgebraicCurvatureTensor 4) :
  (selfDualBlock R).trace = scalarCurvature R / 4 := by
  unfold selfDualBlock Matrix.trace Matrix.diag scalarCurvature
  simp only [Fin.sum_univ_three]
  rw [fourDimMatrixPairing_skew R _ _ (quatLeftBasis_skew 0) (quatLeftBasis_skew 0),
      fourDimMatrixPairing_skew R _ _ (quatLeftBasis_skew 1) (quatLeftBasis_skew 1),
      fourDimMatrixPairing_skew R _ _ (quatLeftBasis_skew 2) (quatLeftBasis_skew 2)]
  dsimp only
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  norm_num [quatLeftBasis]
  simp only [R.self_left]
  have s10 := R.skew_left (stdBasisVec 0) (stdBasisVec 1)
  have s20 := R.skew_left (stdBasisVec 0) (stdBasisVec 2)
  have s30 := R.skew_left (stdBasisVec 0) (stdBasisVec 3)
  have s21 := R.skew_left (stdBasisVec 1) (stdBasisVec 2)
  have s31 := R.skew_left (stdBasisVec 1) (stdBasisVec 3)
  have s32 := R.skew_left (stdBasisVec 2) (stdBasisVec 3)
  simp only [s10, s20, s30, s21, s31, s32]
  simp only [R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 1),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 2) (stdBasisVec 3)]
  have p1 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
  have p2 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  have p3 := R.pair_symm (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 1) (stdBasisVec 2)
  have hb := R.first_bianchi (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
  have h23 := R.skew_right (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  linarith

/-- First Bianchi identity implies `tr(A⁻) = Scal_R / 4`. -/
lemma antiSelfDualBlock_trace_eq_quarter_scalar (R : AlgebraicCurvatureTensor 4) :
    (antiSelfDualBlock R).trace = scalarCurvature R / 4 := by
  unfold antiSelfDualBlock Matrix.trace Matrix.diag scalarCurvature
  simp only [Fin.sum_univ_three]
  rw [fourDimMatrixPairing_skew R _ _ (quatRightBasis_skew 0) (quatRightBasis_skew 0),
      fourDimMatrixPairing_skew R _ _ (quatRightBasis_skew 1) (quatRightBasis_skew 1),
      fourDimMatrixPairing_skew R _ _ (quatRightBasis_skew 2) (quatRightBasis_skew 2)]
  dsimp only
  simp only [Fin.sum_univ_six, Fin.sum_univ_four]
  norm_num [quatRightBasis]
  simp only [R.self_left]
  have s10 := R.skew_left (stdBasisVec 0) (stdBasisVec 1)
  have s20 := R.skew_left (stdBasisVec 0) (stdBasisVec 2)
  have s30 := R.skew_left (stdBasisVec 0) (stdBasisVec 3)
  have s21 := R.skew_left (stdBasisVec 1) (stdBasisVec 2)
  have s31 := R.skew_left (stdBasisVec 1) (stdBasisVec 3)
  have s32 := R.skew_left (stdBasisVec 2) (stdBasisVec 3)
  simp only [s10, s20, s30, s21, s31, s32]
  simp only [R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 1),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 0) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 2),
    R.skew_right _ _ (stdBasisVec 1) (stdBasisVec 3),
    R.skew_right _ _ (stdBasisVec 2) (stdBasisVec 3)]
  have p1 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
  have p2 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  have p3 := R.pair_symm (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 1) (stdBasisVec 2)
  have hb := R.first_bianchi (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
  have h23 := R.skew_right (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  linarith

/-- Squared Frobenius norm of a `3 × 3` real matrix. -/
def matThreeFrobSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2

/-- Exact Singer-Thorpe identity `Pf_4(R) = (‖A⁺‖_F² + ‖A⁻‖_F² - 2 ‖Z‖_F²) / 6`
for every four-dimensional algebraic curvature tensor `R`. -/
theorem fourDimPfaffian_singer_thorpe_identity (R : AlgebraicCurvatureTensor 4) :
    fourDimPfaffian R =
      (matThreeFrobSq (selfDualBlock R) + matThreeFrobSq (antiSelfDualBlock R) -
        2 * matThreeFrobSq (mixedHodgeBlock R)) / 6 := by
  unfold fourDimPfaffian matThreeFrobSq selfDualBlock antiSelfDualBlock mixedHodgeBlock
  have hLL : ∀ i j : Fin 3,
      fourDimMatrixPairing R (quatLeftBasis i) (quatLeftBasis j) =
        let pairVec : Fin 6 → Fin 4 × Fin 4
          | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
          | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | ⟨5, _⟩ => (2, 3)
        ∑ p : Fin 6, ∑ q : Fin 6,
          quatLeftBasis i (pairVec p).1 (pairVec p).2 *
            quatLeftBasis j (pairVec q).1 (pairVec q).2 *
            R.eval (stdBasisVec (pairVec p).1) (stdBasisVec (pairVec p).2)
              (stdBasisVec (pairVec q).1) (stdBasisVec (pairVec q).2) :=
    fun i j => fourDimMatrixPairing_skew R _ _ (quatLeftBasis_skew i) (quatLeftBasis_skew j)
  have hRR : ∀ i j : Fin 3,
      fourDimMatrixPairing R (quatRightBasis i) (quatRightBasis j) =
        let pairVec : Fin 6 → Fin 4 × Fin 4
          | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
          | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | ⟨5, _⟩ => (2, 3)
        ∑ p : Fin 6, ∑ q : Fin 6,
          quatRightBasis i (pairVec p).1 (pairVec p).2 *
            quatRightBasis j (pairVec q).1 (pairVec q).2 *
            R.eval (stdBasisVec (pairVec p).1) (stdBasisVec (pairVec p).2)
              (stdBasisVec (pairVec q).1) (stdBasisVec (pairVec q).2) :=
    fun i j => fourDimMatrixPairing_skew R _ _ (quatRightBasis_skew i) (quatRightBasis_skew j)
  have hLR : ∀ i j : Fin 3,
      fourDimMatrixPairing R (quatLeftBasis i) (quatRightBasis j) =
        let pairVec : Fin 6 → Fin 4 × Fin 4
          | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3)
          | ⟨3, _⟩ => (1, 2) | ⟨4, _⟩ => (1, 3) | ⟨5, _⟩ => (2, 3)
        ∑ p : Fin 6, ∑ q : Fin 6,
          quatLeftBasis i (pairVec p).1 (pairVec p).2 *
            quatRightBasis j (pairVec q).1 (pairVec q).2 *
            R.eval (stdBasisVec (pairVec p).1) (stdBasisVec (pairVec p).2)
              (stdBasisVec (pairVec q).1) (stdBasisVec (pairVec q).2) :=
    fun i j => fourDimMatrixPairing_skew R _ _ (quatLeftBasis_skew i) (quatRightBasis_skew j)
  simp only [hLL, hRR, hLR, Fin.sum_univ_three, Fin.sum_univ_six]
  norm_num [quatLeftBasis, quatRightBasis]
  have p01_02 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 0) (stdBasisVec 2)
  have p01_03 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 0) (stdBasisVec 3)
  have p01_12 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 1) (stdBasisVec 2)
  have p01_13 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 1) (stdBasisVec 3)
  have p01_23 := R.pair_symm (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
  have p02_03 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 0) (stdBasisVec 3)
  have p02_12 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 2)
  have p02_13 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  have p02_23 := R.pair_symm (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 2) (stdBasisVec 3)
  have p03_12 := R.pair_symm (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 1) (stdBasisVec 2)
  have p03_13 := R.pair_symm (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 1) (stdBasisVec 3)
  have p03_23 := R.pair_symm (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 2) (stdBasisVec 3)
  have p12_13 := R.pair_symm (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
  have p12_23 := R.pair_symm (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 2) (stdBasisVec 3)
  have p13_23 := R.pair_symm (stdBasisVec 1) (stdBasisVec 3) (stdBasisVec 2) (stdBasisVec 3)
  rw [p01_02, p01_03, p01_12, p01_13, p01_23, p02_03, p02_12, p02_13, p02_23,
      p03_12, p03_13, p03_23, p12_13, p12_23, p13_23]
  have hb' :
      R.eval (stdBasisVec 0) (stdBasisVec 3) (stdBasisVec 1) (stdBasisVec 2) =
        R.eval (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3) -
          R.eval (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3) := by
    have hb := R.first_bianchi (stdBasisVec 0) (stdBasisVec 1) (stdBasisVec 2) (stdBasisVec 3)
    have h23 := R.skew_right (stdBasisVec 0) (stdBasisVec 2) (stdBasisVec 1) (stdBasisVec 3)
    linarith
  rw [hb']
  ring

/-- Linear combination `∑_i p_i L_i` of self-dual quaternion matrices, written explicitly
for fast componentwise reduction. -/
def quatLeftCombo (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    match a.val, b.val with
    | 0, 1 => -p 0
    | 0, 2 => -p 1
    | 0, 3 => -p 2
    | 1, 0 => p 0
    | 1, 2 => -p 2
    | 1, 3 => p 1
    | 2, 0 => p 1
    | 2, 1 => p 2
    | 2, 3 => -p 0
    | 3, 0 => p 2
    | 3, 1 => -p 1
    | 3, 2 => p 0
    | _, _ => 0

/-- Linear combination `∑_j q_j R_j` of anti-self-dual quaternion matrices, written explicitly
for fast componentwise reduction. -/
def quatRightCombo (q : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    match a.val, b.val with
    | 0, 1 => -q 0
    | 0, 2 => -q 1
    | 0, 3 => -q 2
    | 1, 0 => q 0
    | 1, 2 => q 2
    | 1, 3 => -q 1
    | 2, 0 => q 1
    | 2, 1 => -q 2
    | 2, 3 => q 0
    | 3, 0 => q 2
    | 3, 1 => q 1
    | 3, 2 => -q 0
    | _, _ => 0

lemma quatLeftCombo_eq_sum (p : Fin 3 → ℝ) :
    quatLeftCombo p = ∑ i : Fin 3, p i • quatLeftBasis i := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [quatLeftCombo, quatLeftBasis, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply]

lemma quatRightCombo_eq_sum (q : Fin 3 → ℝ) :
    quatRightCombo q = ∑ j : Fin 3, q j • quatRightBasis j := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [quatRightCombo, quatRightBasis, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply]

lemma quatLeftCombo_skew (p : Fin 3 → ℝ) :
    (quatLeftCombo p)ᵀ = -quatLeftCombo p := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.transpose_apply, Matrix.neg_apply, quatLeftCombo]; try ring)

lemma quatRightCombo_skew (q : Fin 3 → ℝ) :
    (quatRightCombo q)ᵀ = -quatRightCombo q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.transpose_apply, Matrix.neg_apply, quatRightCombo]; try ring)

lemma quatLeftRight_comm (p q : Fin 3 → ℝ) :
    quatLeftCombo p * quatRightCombo q = quatRightCombo q * quatLeftCombo p := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, quatLeftCombo, quatRightCombo];
      norm_num; try ring)

lemma quatLeftCombo_sq (p : Fin 3 → ℝ) (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    quatLeftCombo p * quatLeftCombo p = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply, Matrix.one_apply,
      quatLeftCombo]; norm_num; nlinarith [hp])

lemma quatRightCombo_sq (q : Fin 3 → ℝ) (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) :
    quatRightCombo q * quatRightCombo q = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply, Matrix.one_apply,
      quatRightCombo]; norm_num; nlinarith [hq])

lemma quatLeftRight_trace_zero (p q : Fin 3 → ℝ) :
    (1 - quatLeftCombo p * quatRightCombo q) 0 0 +
      (1 - quatLeftCombo p * quatRightCombo q) 1 1 +
      (1 - quatLeftCombo p * quatRightCombo q) 2 2 +
      (1 - quatLeftCombo p * quatRightCombo q) 3 3 = 4 := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four,
    quatLeftCombo, quatRightCombo]
  norm_num
  nlinarith

lemma quatLeftRight_frob_eight (p q : Fin 3 → ℝ)
    (hp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) :
    ∑ a : Fin 4, ∑ b : Fin 4, (quatLeftCombo p a b + quatRightCombo q a b) ^ 2 = 8 := by
  simp only [Fin.sum_univ_four, quatLeftCombo, quatRightCombo]
  norm_num
  linear_combination 4 * hp + 4 * hq

lemma skewFour_dot_mulVec_swap (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = -M)
    (u v : Fin 4 → ℝ) :
    (∑ b : Fin 4, u b * (∑ a : Fin 4, M a b * v a)) = -euclidDot u (M.mulVec v) := by
  have h : ∀ a b : Fin 4, M b a = -M a b := fun a b => by
    have := congr_fun (congr_fun hM a) b
    simpa [Matrix.transpose_apply] using this
  have h0 : M 0 0 = 0 := by linarith [h 0 0]
  have h1 : M 1 1 = 0 := by linarith [h 1 1]
  have h2 : M 2 2 = 0 := by linarith [h 2 2]
  have h3 : M 3 3 = 0 := by linarith [h 3 3]
  unfold euclidDot Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four]
  rw [h0, h1, h2, h3, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

/-- Quaternion decomposable two-plane realization without square roots:
for every unit `p, q ∈ ℝ³`, there exist `u, v ∈ ℝ⁴` with `gramAreaSq u v > 0` and
`(1/2)(pᵀ A⁺ p + 2 pᵀ Z q + qᵀ A⁻ q) * gramAreaSq u v = R(u, v, u, v)`. -/
lemma quaternion_decomposable_sectional_realization (R : AlgebraicCurvatureTensor 4)
    (p q : Fin 3 → ℝ) (hp : euclidNormSq p = 1) (hq : euclidNormSq q = 1) :
    ∃ u v : Fin 4 → ℝ,
      0 < gramAreaSq u v ∧
        ((∑ i : Fin 3, ∑ j : Fin 3, p i * selfDualBlock R i j * p j) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3, p i * mixedHodgeBlock R i j * q j) +
          (∑ i : Fin 3, ∑ j : Fin 3, q i * antiSelfDualBlock R i j * q j)) / 2 *
            gramAreaSq u v = R.eval u v u v := by
  let Lp : Matrix (Fin 4) (Fin 4) ℝ := quatLeftCombo p
  let Rq : Matrix (Fin 4) (Fin 4) ℝ := quatRightCombo q
  let P : Matrix (Fin 4) (Fin 4) ℝ := 1 - Lp * Rq
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    simpa [euclidNormSq, euclidDot, Fin.sum_univ_three, sq] using hp
  have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    simpa [euclidNormSq, euclidDot, Fin.sum_univ_three, sq] using hq
  have hLp_skew : Lpᵀ = -Lp := quatLeftCombo_skew p
  have hRq_skew : Rqᵀ = -Rq := quatRightCombo_skew q
  have hcomm : Lp * Rq = Rq * Lp := quatLeftRight_comm p q
  have hLp_sq : Lp * Lp = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := quatLeftCombo_sq p hp'
  have hRq_sq : Rq * Rq = -(1 : Matrix (Fin 4) (Fin 4) ℝ) := quatRightCombo_sq q hq'
  have hP_symm : Pᵀ = P := by
    dsimp only [P]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        hLp_skew, hRq_skew, neg_mul_neg, ← hcomm]
  have hLR_sq : (Lp * Rq) * (Lp * Rq) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    calc
      (Lp * Rq) * (Lp * Rq) = Lp * (Rq * Lp) * Rq := by simp [Matrix.mul_assoc]
      _ = (Lp * Lp) * (Rq * Rq) := by rw [← hcomm]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hLp_sq, hRq_sq, neg_mul_neg, mul_one]
  have hP_sq : P * P = (2 : ℝ) • P := by
    dsimp only [P]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hLR_sq]
    ext a b
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  let w : Fin 4 → Fin 4 → ℝ := fun k a => P a k
  have hw_norm : ∀ k : Fin 4, euclidNormSq (w k) = 2 * P k k := by
    intro k
    have h1 : (Pᵀ * P) k k = 2 * P k k := by
      rw [hP_symm, hP_sq]; simp [Matrix.smul_apply]
    have h2 : (Pᵀ * P) k k = euclidNormSq (w k) := by
      simp [euclidNormSq, euclidDot, w, Matrix.mul_apply]
    linarith
  have hP_tr : P 0 0 + P 1 1 + P 2 2 + P 3 3 = 4 := quatLeftRight_trace_zero p q
  have hex_k : ∃ k : Fin 4, 0 < euclidNormSq (w k) := by
    by_contra hall
    have hall' : ∀ k : Fin 4, euclidNormSq (w k) ≤ 0 :=
      fun k => le_of_not_gt fun hk => hall ⟨k, hk⟩
    have h0 := le_antisymm (hall' 0) (euclidNormSq_nonneg (w 0))
    have h1 := le_antisymm (hall' 1) (euclidNormSq_nonneg (w 1))
    have h2 := le_antisymm (hall' 2) (euclidNormSq_nonneg (w 2))
    have h3 := le_antisymm (hall' 3) (euclidNormSq_nonneg (w 3))
    linarith [hw_norm 0, hw_norm 1, hw_norm 2, hw_norm 3, hP_tr]
  rcases hex_k with ⟨k, hk_pos⟩
  let v : Fin 4 → ℝ := w k
  let u : Fin 4 → ℝ := Lp.mulVec v
  let sk : ℝ := euclidNormSq v
  have hPv : P.mulVec v = (2 : ℝ) • v := by
    funext a
    have := congr_fun (congr_fun hP_sq a) k
    simpa [v, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply] using this
  have hLRv : (Lp * Rq).mulVec v = -v := by
    funext a
    have ha := congr_fun hPv a
    have hsub : P.mulVec v a = v a - (Lp * Rq).mulVec v a := by
      simp [P, Matrix.sub_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul] at ha
    simp only [Pi.neg_apply]
    linarith
  have hRqv : Rq.mulVec v = u := by
    have h1 : (Lp * (Lp * Rq)).mulVec v = Lp.mulVec (-v) := by
      rw [← Matrix.mulVec_mulVec, hLRv]
    have h2 : Lp * (Lp * Rq) = -Rq := by
      rw [← Matrix.mul_assoc, hLp_sq, neg_mul, one_mul]
    rw [h2, Matrix.neg_mulVec, Matrix.mulVec_neg] at h1
    funext a
    have ha := congr_fun h1 a
    dsimp only [u]
    simp only [Pi.neg_apply] at ha
    linarith
  have hu_norm : euclidNormSq u = sk := by
    have hLtL : Lpᵀ * Lp = 1 := by rw [hLp_skew, neg_mul, hLp_sq, neg_neg]
    calc
      euclidNormSq u
          = ∑ a : Fin 4, (∑ b : Fin 4, Lp a b * v b) * (∑ c : Fin 4, Lp a c * v c) := rfl
      _ = ∑ b : Fin 4, ∑ c : Fin 4, v b * (Lpᵀ * Lp) b c * v c := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
            ring
      _ = sk := by
            rw [hLtL]
            simp [sk, euclidNormSq, euclidDot, Matrix.one_apply, Fin.sum_univ_four]
  have huv_orth : euclidDot u v = 0 := by
    have hswap := skewFour_dot_mulVec_swap Lp hLp_skew v v
    have hlhs : (∑ b : Fin 4, v b * (∑ a : Fin 4, Lp a b * v a)) = euclidDot (Lp.mulVec v) v := by
      unfold euclidDot Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_four]
      ring
    have hrhs : euclidDot v (Lp.mulVec v) = euclidDot (Lp.mulVec v) v := by
      unfold euclidDot
      simp only [Fin.sum_univ_four]
      ring
    dsimp only [u]
    linarith
  have harea : gramAreaSq u v = sk ^ 2 := by
    unfold gramAreaSq
    rw [hu_norm, huv_orth]
    ring
  have hLR_frob : ∑ a : Fin 4, ∑ b : Fin 4, (Lp a b + Rq a b) ^ 2 = 8 :=
    quatLeftRight_frob_eight p q hp' hq'
  have hcross_frob :
      ∑ a : Fin 4, ∑ b : Fin 4, (Lp a b + Rq a b) * wedgeMatrix u v a b = 4 * sk := by
    have hL_cross : ∑ a : Fin 4, ∑ b : Fin 4, Lp a b * (u a * v b - v a * u b) = 2 * sk := by
      calc
        ∑ a : Fin 4, ∑ b : Fin 4, Lp a b * (u a * v b - v a * u b)
            = (∑ a : Fin 4, u a * (Lp.mulVec v a)) -
                ∑ b : Fin 4, u b * (∑ a : Fin 4, Lp a b * v a) := by
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
              ring
        _ = euclidNormSq u + euclidNormSq u := by
              have hsecond :
                  (∑ b : Fin 4, u b * (∑ a : Fin 4, Lp a b * v a)) = -euclidNormSq u :=
                skewFour_dot_mulVec_swap Lp hLp_skew u v
              rw [hsecond]
              change euclidNormSq u - -euclidNormSq u = _
              ring
        _ = 2 * sk := by rw [hu_norm]; ring
    have hR_cross : ∑ a : Fin 4, ∑ b : Fin 4, Rq a b * (u a * v b - v a * u b) = 2 * sk := by
      calc
        ∑ a : Fin 4, ∑ b : Fin 4, Rq a b * (u a * v b - v a * u b)
            = (∑ a : Fin 4, u a * (Rq.mulVec v a)) -
                ∑ b : Fin 4, u b * (∑ a : Fin 4, Rq a b * v a) := by
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
              ring
        _ = euclidNormSq u + euclidNormSq u := by
              have hsecond :
                  (∑ b : Fin 4, u b * (∑ a : Fin 4, Rq a b * v a)) = -euclidNormSq u := by
                rw [skewFour_dot_mulVec_swap Rq hRq_skew u v, hRqv]
                rfl
              rw [hRqv, hsecond]
              change euclidNormSq u - -euclidNormSq u = _
              ring
        _ = 2 * sk := by rw [hu_norm]; ring
    unfold wedgeMatrix
    have hsplit :
        (∑ a : Fin 4, ∑ b : Fin 4, (Lp a b + Rq a b) * (u a * v b - v a * u b)) =
          (∑ a : Fin 4, ∑ b : Fin 4, Lp a b * (u a * v b - v a * u b)) +
            (∑ a : Fin 4, ∑ b : Fin 4, Rq a b * (u a * v b - v a * u b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsplit, hL_cross, hR_cross]
    ring
  have hwedge_eq : wedgeMatrix u v = (sk / 2) • (Lp + Rq) := by
    have hdiff_zero :
        ∑ a : Fin 4, ∑ b : Fin 4,
          (wedgeMatrix u v a b - (sk / 2) * (Lp a b + Rq a b)) ^ 2 = 0 := by
      have hw_frob : ∑ a : Fin 4, ∑ b : Fin 4, (wedgeMatrix u v a b) ^ 2 = 2 * sk ^ 2 := by
        calc
          ∑ a : Fin 4, ∑ b : Fin 4, (wedgeMatrix u v a b) ^ 2
              = ∑ a : Fin 4, ∑ b : Fin 4, (u a * v b - u b * v a) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                unfold wedgeMatrix; ring
          _ = 2 * gramAreaSq u v := (two_mul_gramAreaSq_eq_sum_sq u v).symm
          _ = 2 * sk ^ 2 := by rw [harea]
      have hexp :
          (∑ a : Fin 4, ∑ b : Fin 4,
            (wedgeMatrix u v a b - (sk / 2) * (Lp a b + Rq a b)) ^ 2) =
            (∑ a : Fin 4, ∑ b : Fin 4, (wedgeMatrix u v a b) ^ 2) -
              sk * (∑ a : Fin 4, ∑ b : Fin 4, (Lp a b + Rq a b) * wedgeMatrix u v a b) +
              (sk / 2) ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, (Lp a b + Rq a b) ^ 2) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hexp, hw_frob, hcross_frob, hLR_frob]
      ring
    ext a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ =>
        sq_nonneg (wedgeMatrix u v i j - (sk / 2) * (Lp i j + Rq i j)))).mp
      hdiff_zero a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (wedgeMatrix u v a j - (sk / 2) * (Lp a j + Rq a j)))).mp
      h1 b (Finset.mem_univ b)
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    nlinarith [sq_nonneg (wedgeMatrix u v a b - (sk / 2) * (Lp a b + Rq a b))]
  refine ⟨u, v, ?_, ?_⟩
  · rw [harea]; exact sq_pos_of_pos hk_pos
  · rw [← fourDimMatrixPairing_wedge R u v, hwedge_eq, harea]
    have hbilin_right :
        ∀ M N₁ N₂ : Matrix (Fin 4) (Fin 4) ℝ,
          fourDimMatrixPairing R M (N₁ + N₂) =
            fourDimMatrixPairing R M N₁ + fourDimMatrixPairing R M N₂ := fun M N₁ N₂ => by
      rw [fourDimMatrixPairing_symm R M, fourDimMatrixPairing_add_left,
          fourDimMatrixPairing_symm R N₁, fourDimMatrixPairing_symm R N₂]
    have hsmul_right :
        ∀ (c : ℝ) (M N : Matrix (Fin 4) (Fin 4) ℝ),
          fourDimMatrixPairing R M (c • N) = c * fourDimMatrixPairing R M N := fun c M N => by
      rw [fourDimMatrixPairing_symm R M, fourDimMatrixPairing_smul_left,
          fourDimMatrixPairing_symm R N]
    rw [fourDimMatrixPairing_smul_left, hsmul_right,
        fourDimMatrixPairing_add_left, hbilin_right, hbilin_right,
        fourDimMatrixPairing_symm R Rq Lp]
    have hLL :
        fourDimMatrixPairing R Lp Lp =
          2 * ∑ i : Fin 3, ∑ j : Fin 3, p i * selfDualBlock R i j * p j := by
      dsimp only [Lp]
      rw [quatLeftCombo_eq_sum]
      unfold selfDualBlock
      simp only [Fin.sum_univ_three, fourDimMatrixPairing_add_left, hbilin_right,
        fourDimMatrixPairing_smul_left, hsmul_right]
      ring
    have hRR :
        fourDimMatrixPairing R Rq Rq =
          2 * ∑ i : Fin 3, ∑ j : Fin 3, q i * antiSelfDualBlock R i j * q j := by
      dsimp only [Rq]
      rw [quatRightCombo_eq_sum]
      unfold antiSelfDualBlock
      simp only [Fin.sum_univ_three, fourDimMatrixPairing_add_left, hbilin_right,
        fourDimMatrixPairing_smul_left, hsmul_right]
      ring
    have hLR :
        fourDimMatrixPairing R Lp Rq =
          2 * ∑ i : Fin 3, ∑ j : Fin 3, p i * mixedHodgeBlock R i j * q j := by
      dsimp only [Lp, Rq]
      rw [quatLeftCombo_eq_sum, quatRightCombo_eq_sum]
      unfold mixedHodgeBlock
      simp only [Fin.sum_univ_three, fourDimMatrixPairing_add_left, hbilin_right,
        fourDimMatrixPairing_smul_left, hsmul_right]
      ring
    rw [hLL, hRR, hLR]
    ring

lemma matThreeFrobSq_eq_trace_transpose_mul (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matThreeFrobSq M = (Mᵀ * M).trace := by
  unfold matThreeFrobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- **Sharp Pinched Four-Dimensional Pfaffian Bound**:
For every four-dimensional algebraic curvature tensor `R` with pinched negative sectional
curvature `-1 ≤ K_R ≤ -λ` (`0 ≤ λ ≤ 1`),
`Pf_4(R) ≤ 1 - 2 λ (1 + Scal_R / 12) - (1 + Scal_R / 12)² - (5 / 9) ‖Z_R‖_F²`. -/
theorem sharp_pinched_fourDim_pfaffian_bound (R : AlgebraicCurvatureTensor 4)
    {lam : ℝ} (hR : IsPinchedCurvature R (-1) (-lam)) :
    fourDimPfaffian R ≤
      1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R) := by
  have hAp := selfDualBlock_isHermitian R
  have hAm := antiSelfDualBlock_isHermitian R
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hAp.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let V : Matrix (Fin 3) (Fin 3) ℝ := (hAm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let a : Fin 3 → ℝ := hAp.eigenvalues
  let b : Fin 3 → ℝ := hAm.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hAp.eigenvectorUnitary.2)
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hAp.eigenvectorUnitary.2)
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hAm.eigenvectorUnitary.2)
  have hVVt : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hAm.eigenvectorUnitary.2)
  have hAp_spec : selfDualBlock R = U * Matrix.diagonal a * Uᵀ := by
    have hs := hAp.spectral_theorem
    simpa [U, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hAm_spec : antiSelfDualBlock R = V * Matrix.diagonal b * Vᵀ := by
    have hs := hAm.spectral_theorem
    simpa [V, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hUtApU : Uᵀ * selfDualBlock R * U = Matrix.diagonal a := by
    rw [hAp_spec]
    calc
      Uᵀ * (U * Matrix.diagonal a * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal a * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal a := by rw [hUtU, one_mul, mul_one]
  have hVtAmV : Vᵀ * antiSelfDualBlock R * V = Matrix.diagonal b := by
    rw [hAm_spec]
    calc
      Vᵀ * (V * Matrix.diagonal b * Vᵀ) * V
          = (Vᵀ * V) * Matrix.diagonal b * (Vᵀ * V) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal b := by rw [hVtV, one_mul, mul_one]
  have hsum_a : ∑ i : Fin 3, a i = scalarCurvature R / 4 := by
    rw [← selfDualBlock_trace_eq_quarter_scalar R, hAp_spec, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hUtU, one_mul]
    simp [Matrix.trace, Matrix.diag]
  have hsum_b : ∑ j : Fin 3, b j = scalarCurvature R / 4 := by
    rw [← antiSelfDualBlock_trace_eq_quarter_scalar R, hAm_spec, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hVtV, one_mul]
    simp [Matrix.trace, Matrix.diag]
  have hfrob_a : matThreeFrobSq (selfDualBlock R) = ∑ i : Fin 3, (a i) ^ 2 := by
    rw [matThreeFrobSq_eq_trace_transpose_mul]
    have hsym : (selfDualBlock R)ᵀ = selfDualBlock R := by
      simpa [Matrix.star_eq_conjTranspose] using hAp.eq
    rw [hsym, hAp_spec]
    have hstep1 :
        (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal a * Uᵀ) =
          U * (Matrix.diagonal a * Matrix.diagonal a) * Uᵀ := by
      calc
        (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal a * Uᵀ)
            = U * (Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal a) * Uᵀ := by
                simp [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal a * Matrix.diagonal a) * Uᵀ := by rw [hUtU, mul_one]
    rw [hstep1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, one_mul]
    simp [Matrix.trace, Matrix.diag, sq]
  have hfrob_b : matThreeFrobSq (antiSelfDualBlock R) = ∑ j : Fin 3, (b j) ^ 2 := by
    rw [matThreeFrobSq_eq_trace_transpose_mul]
    have hsym : (antiSelfDualBlock R)ᵀ = antiSelfDualBlock R := by
      simpa [Matrix.star_eq_conjTranspose] using hAm.eq
    rw [hsym, hAm_spec]
    have hstep1 :
        (V * Matrix.diagonal b * Vᵀ) * (V * Matrix.diagonal b * Vᵀ) =
          V * (Matrix.diagonal b * Matrix.diagonal b) * Vᵀ := by
      calc
        (V * Matrix.diagonal b * Vᵀ) * (V * Matrix.diagonal b * Vᵀ)
            = V * (Matrix.diagonal b * (Vᵀ * V) * Matrix.diagonal b) * Vᵀ := by
                simp [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal b * Matrix.diagonal b) * Vᵀ := by rw [hVtV, mul_one]
    rw [hstep1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, one_mul]
    simp [Matrix.trace, Matrix.diag, sq]
  let Zt : Matrix (Fin 3) (Fin 3) ℝ := Uᵀ * mixedHodgeBlock R * V
  have hfrob_Z : matThreeFrobSq Zt = matThreeFrobSq (mixedHodgeBlock R) := by
    rw [matThreeFrobSq_eq_trace_transpose_mul, matThreeFrobSq_eq_trace_transpose_mul]
    dsimp only [Zt]
    have htr : (Uᵀ * mixedHodgeBlock R * V)ᵀ = Vᵀ * (mixedHodgeBlock R)ᵀ * U := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr]
    have hstep1 :
        (Vᵀ * (mixedHodgeBlock R)ᵀ * U) * (Uᵀ * mixedHodgeBlock R * V) =
          Vᵀ * ((mixedHodgeBlock R)ᵀ * mixedHodgeBlock R) * V := by
      calc
        (Vᵀ * (mixedHodgeBlock R)ᵀ * U) * (Uᵀ * mixedHodgeBlock R * V)
            = Vᵀ * ((mixedHodgeBlock R)ᵀ * (U * Uᵀ) * mixedHodgeBlock R) * V := by
                simp [Matrix.mul_assoc]
        _ = Vᵀ * ((mixedHodgeBlock R)ᵀ * mixedHodgeBlock R) * V := by rw [hUUt, mul_one]
    rw [hstep1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVVt, one_mul]
  have hcell :
      ∀ i j : Fin 3,
        (a i + b j + 2) * (a i + b j + 2 * lam) + 4 * (Zt i j) ^ 2 ≤ 0 := by
    intro i j
    let pi : Fin 3 → ℝ := fun r => U r i
    let qj : Fin 3 → ℝ := fun s => V s j
    have hpi : euclidNormSq pi = 1 := by
      have := congr_fun (congr_fun hUtU i) i
      simpa [euclidNormSq, euclidDot, pi, Matrix.mul_apply] using this
    have hqj : euclidNormSq qj = 1 := by
      have := congr_fun (congr_fun hVtV j) j
      simpa [euclidNormSq, euclidDot, qj, Matrix.mul_apply] using this
    have hnqj : euclidNormSq (-qj) = 1 := by
      unfold euclidNormSq euclidDot at hqj ⊢
      simpa using hqj
    have hquad_a : ∑ r : Fin 3, ∑ s : Fin 3, pi r * selfDualBlock R r s * pi s = a i := by
      have h := congr_fun (congr_fun hUtApU i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
        Fin.sum_univ_three] at h
      simp only [pi, Fin.sum_univ_three]
      linarith
    have hquad_b : ∑ r : Fin 3, ∑ s : Fin 3, qj r * antiSelfDualBlock R r s * qj s = b j := by
      have h := congr_fun (congr_fun hVtAmV j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
        Fin.sum_univ_three] at h
      simp only [qj, Fin.sum_univ_three]
      linarith
    have hquad_nb :
        ∑ r : Fin 3, ∑ s : Fin 3, (-qj) r * antiSelfDualBlock R r s * (-qj) s = b j := by
      rw [← hquad_b]
      simp only [Pi.neg_apply, Fin.sum_univ_three]
      ring
    have hquad_z : ∑ r : Fin 3, ∑ s : Fin 3, pi r * mixedHodgeBlock R r s * qj s = Zt i j := by
      simp only [Zt, pi, qj, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    have hquad_nz :
        ∑ r : Fin 3, ∑ s : Fin 3, pi r * mixedHodgeBlock R r s * (-qj) s = -Zt i j := by
      rw [← hquad_z]
      simp only [Pi.neg_apply, Fin.sum_univ_three]
      ring
    obtain ⟨u₁, v₁, harea₁, heq₁⟩ :=
      quaternion_decomposable_sectional_realization R pi qj hpi hqj
    obtain ⟨u₂, v₂, harea₂, heq₂⟩ :=
      quaternion_decomposable_sectional_realization R pi (-qj) hpi hnqj
    rw [hquad_a, hquad_b, hquad_z] at heq₁
    rw [hquad_a, hquad_nb, hquad_nz] at heq₂
    obtain ⟨hl₁, hu₁⟩ := hR u₁ v₁
    obtain ⟨hl₂, hu₂⟩ := hR u₂ v₂
    have hpos_l : -2 ≤ a i + b j + 2 * Zt i j := by nlinarith
    have hpos_u : a i + b j + 2 * Zt i j ≤ -2 * lam := by nlinarith
    have hneg_l : -2 ≤ a i + b j - 2 * Zt i j := by nlinarith
    have hneg_u : a i + b j - 2 * Zt i j ≤ -2 * lam := by nlinarith
    have hp₁ : (a i + b j + 2 * Zt i j + 2) * (a i + b j + 2 * Zt i j + 2 * lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hp₂ : (a i + b j - 2 * Zt i j + 2) * (a i + b j - 2 * Zt i j + 2 * lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hsum_cells :
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((a i + b j + 2) * (a i + b j + 2 * lam) + 4 * (Zt i j) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hcell i j
  have hsum_expand :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((a i + b j + 2) * (a i + b j + 2 * lam) + 4 * (Zt i j) ^ 2)) =
        3 * (matThreeFrobSq (selfDualBlock R) + matThreeFrobSq (antiSelfDualBlock R)) +
          (scalarCurvature R) ^ 2 / 8 +
          3 * (1 + lam) * scalarCurvature R +
          36 * lam +
          4 * matThreeFrobSq (mixedHodgeBlock R) := by
    rw [← hfrob_Z, hfrob_a, hfrob_b]
    unfold matThreeFrobSq
    have ha3 : a 0 + a 1 + a 2 = scalarCurvature R / 4 := by
      simpa [Fin.sum_univ_three] using hsum_a
    have hb3 : b 0 + b 1 + b 2 = scalarCurvature R / 4 := by
      simpa [Fin.sum_univ_three] using hsum_b
    simp only [Fin.sum_univ_three]
    have hsc : scalarCurvature R = 4 * (a 0 + a 1 + a 2) := by linarith
    have hb2 : b 2 = a 0 + a 1 + a 2 - b 0 - b 1 := by linarith
    rw [hsc, hb2]
    ring
  rw [fourDimPfaffian_singer_thorpe_identity]
  have hfrobZ_nn : 0 ≤ matThreeFrobSq (mixedHodgeBlock R) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Corollary recovering Ville (1987) and Ghomi (`arXiv:2608.12020`, Lemma 2.4) at `λ = 0`:
under `-1 ≤ K_R ≤ 0`, `Pf_4(R) ≤ 1 - (1 + Scal_R / 12)²`. -/
theorem ville_ghomi_fourDim_pfaffian_corollary (R : AlgebraicCurvatureTensor 4)
    (hR : IsPinchedCurvature R (-1) 0) :
    fourDimPfaffian R ≤ 1 - (1 + scalarCurvature R / 12) ^ 2 := by
  have hR' : IsPinchedCurvature R (-1) (-0) := by simpa using hR
  have hmain := sharp_pinched_fourDim_pfaffian_bound R hR'
  have hfrobZ_nn : 0 ≤ matThreeFrobSq (mixedHodgeBlock R) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- Strict improvement of the sharp pinched four-dimensional Pfaffian bound over the
Ville-Ghomi bound `1 - (1 + Scal_R / 12)²` on every pinched tensor with `λ > 0` and
`Scal_R > -12` (including every constant-curvature tensor `R_{-λ}` for `0 < λ < 1`, where
our bound attains exact equality `λ² < 2 λ - λ²`). -/
theorem sharp_pinched_fourDim_pfaffian_strict_improvement (R : AlgebraicCurvatureTensor 4)
    {lam : ℝ} (hlam : 0 < lam) (hscal : -12 < scalarCurvature R) :
    1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R) <
      1 - (1 + scalarCurvature R / 12) ^ 2 := by
  have hfrobZ_nn : 0 ≤ matThreeFrobSq (mixedHodgeBlock R) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpos : 0 < 1 + scalarCurvature R / 12 := by linarith
  nlinarith

end TruthMines.CartanHadamardPinchedTotalCurvature

