module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Statements for Pinched Total Curvature and the Four-Dimensional Pfaffian

Self-contained definitions and headline claims for
`TruthMines.Results.CartanHadamardPinchedTotalCurvature`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CartanHadamardPinchedTotalCurvature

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

/-- Algebraic curvature tensor on `ℝⁿ`. -/
structure AlgebraicCurvatureTensor (n : ℕ) where
  eval : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  add_first : ∀ x₁ x₂ y z w, eval (x₁ + x₂) y z w = eval x₁ y z w + eval x₂ y z w
  smul_first : ∀ (c : ℝ) x y z w, eval (c • x) y z w = c * eval x y z w
  skew_left : ∀ x y z w, eval y x z w = -eval x y z w
  skew_right : ∀ x y z w, eval x y w z = -eval x y z w
  pair_symm : ∀ x y z w, eval z w x y = eval x y z w
  first_bianchi : ∀ x y z w, eval x y z w + eval x z w y + eval x w y z = 0

namespace AlgebraicCurvatureTensor

variable {n : ℕ}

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

/-- Constant-sectional-curvature algebraic curvature tensor `R_c` on `ℝⁿ`. -/
def constCurvatureTensor (n : ℕ) (c : ℝ) : AlgebraicCurvatureTensor n where
  eval x y z w := c * (euclidDot x z * euclidDot y w - euclidDot x w * euclidDot y z)
  add_first x₁ x₂ y z w := by
    have hadd : ∀ u v t : Fin n → ℝ, euclidDot (u + v) t = euclidDot u t + euclidDot v t := by
      intro u v t; simp [euclidDot, add_mul, Finset.sum_add_distrib]
    simp only [hadd]
    ring
  smul_first a x y z w := by
    have hsmul : ∀ (r : ℝ) (u t : Fin n → ℝ), euclidDot (r • u) t = r * euclidDot u t := by
      intro r u t; simp [euclidDot, Finset.mul_sum, mul_assoc]
    simp only [hsmul]
    ring
  skew_left x y z w := by ring
  skew_right x y z w := by ring
  pair_symm x y z w := by
    have hcomm : ∀ u v : Fin n → ℝ, euclidDot u v = euclidDot v u := by
      intro u v; unfold euclidDot; congr 1; ext i; ring
    rw [hcomm z x, hcomm w y, hcomm z y, hcomm w x]
    ring
  first_bianchi x y z w := by
    have hcomm : ∀ u v : Fin n → ℝ, euclidDot u v = euclidDot v u := by
      intro u v; unfold euclidDot; congr 1; ext i; ring
    rw [hcomm z y, hcomm w z, hcomm w y]
    ring

/-- Half Kulkarni-Nomizu product `(1/2)(A Ⓦ A)` of a symmetric matrix `A`. -/
def halfKulkarniNomizu {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    AlgebraicCurvatureTensor n where
  eval x y z w :=
    euclidDot (A.mulVec x) z * euclidDot (A.mulVec y) w -
      euclidDot (A.mulVec x) w * euclidDot (A.mulVec y) z
  add_first x₁ x₂ y z w := by
    have hadd : ∀ u v t : Fin n → ℝ, euclidDot (u + v) t = euclidDot u t + euclidDot v t := by
      intro u v t; simp [euclidDot, add_mul, Finset.sum_add_distrib]
    simp only [Matrix.mulVec_add, hadd]
    ring
  smul_first c x y z w := by
    have hsmul : ∀ (r : ℝ) (u t : Fin n → ℝ), euclidDot (r • u) t = r * euclidDot u t := by
      intro r u t; simp [euclidDot, Finset.mul_sum, mul_assoc]
    simp only [Matrix.mulVec_smul, hsmul]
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

/-- Normalized four-dimensional Gauss-Bonnet Pfaffian `Pf_4(R)`. -/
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

/-- Bilinear curvature pairing `(1/4) ∑_{a,b,c,d} M_{a,b} N_{c,d} R(e_a, e_b, e_c, e_d)`
on `4 × 4` matrices. -/
noncomputable def fourDimMatrixPairing (R : AlgebraicCurvatureTensor 4)
    (M N : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    M a b * N c d *
      R.eval (stdBasisVec a) (stdBasisVec b) (stdBasisVec c) (stdBasisVec d)) / 4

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

/-- Mixed trace-free Ricci `3 × 3` Singer-Thorpe block `Z`. -/
noncomputable def mixedHodgeBlock (R : AlgebraicCurvatureTensor 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fourDimMatrixPairing R (quatLeftBasis i) (quatRightBasis j) / 2

/-- Squared Frobenius norm of a `3 × 3` real matrix. -/
def matThreeFrobSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2

/-- A linear map `L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserving the Euclidean inner product. -/
def IsOrthonormalMap {m n : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ u v : Fin m → ℝ, euclidDot (L u) (L v) = euclidDot u v

/-- A unit normal `nu ∈ ℝ⁵` together with an isometric hyperplane embedding
`L : ℝ⁴ →ₗ[ℝ] ℝ⁵` mapping onto `nu⊥`. -/
structure IsUnitNormalHyperplane (nu : Fin 5 → ℝ)
    (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) : Prop where
  unit_normal : euclidNormSq nu = 1
  orthonormal_map : IsOrthonormalMap L
  orth_normal : ∀ w : Fin 4 → ℝ, euclidDot nu (L w) = 0

/-- Vector representative of `x ↦ Ric_R(nu, x)` in `ℝⁿ`. -/
def ricciVec {n : ℕ} (R : AlgebraicCurvatureTensor n) (nu : Fin n → ℝ) : Fin n → ℝ :=
  fun a => ricciForm R nu (stdBasisVec a)

/-- Tangential projection `(Ric_R(nu))⊤ = Ric_R(nu) - Ric_R(nu, nu) nu` in `ℝ⁵`. -/
def tangentialRicciVec (R : AlgebraicCurvatureTensor 5) (nu : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ricciVec R nu - (ricciForm R nu nu) • nu

/-- Euclidean norm `‖(Ric_R(nu))⊤‖` of the tangential Ricci vector in `ℝ⁵`. -/
noncomputable def tangentialRicciNorm (R : AlgebraicCurvatureTensor 5) (nu : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq (tangentialRicciVec R nu))

/-- Gauss-Kronecker curvature `GK(κ) = κ_0 κ_1 κ_2 κ_3` of a 4-hypersurface. -/
def fourDimGaussKronecker (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 * kap 1 * kap 2 * kap 3

/-- First elementary symmetric function `σ_1(κ) = ∑_i κ_i` of principal curvatures on `Γ⁴`. -/
def fourDimFirstMeanCurvature (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 + kap 1 + kap 2 + kap 3

/-- Second elementary symmetric function `σ_2(κ) = ∑_{i < j} κ_i κ_j` on `Γ⁴`. -/
def fourDimSecondMeanCurvature (kap : Fin 4 → ℝ) : ℝ :=
  kap 0 * kap 1 + kap 0 * kap 2 + kap 0 * kap 3 +
    kap 1 * kap 2 + kap 1 * kap 3 + kap 2 * kap 3

/-- Linear ambient-extrinsic transgression curvature term `L = ∑_{i < j} K_{ij} ∏_{ℓ ≠ i,j} κ_ℓ`. -/
def fourDimLinearCurvatureTerm (Rtan : AlgebraicCurvatureTensor 4) (kap : Fin 4 → ℝ) : ℝ :=
  let e : Fin 4 → Fin 4 → ℝ := stdBasisVec
  kap 2 * kap 3 * Rtan.eval (e 0) (e 1) (e 0) (e 1) +
    kap 1 * kap 3 * Rtan.eval (e 0) (e 2) (e 0) (e 2) +
    kap 1 * kap 2 * Rtan.eval (e 0) (e 3) (e 0) (e 3) +
    kap 0 * kap 3 * Rtan.eval (e 1) (e 2) (e 1) (e 2) +
    kap 0 * kap 2 * Rtan.eval (e 1) (e 3) (e 1) (e 3) +
    kap 0 * kap 1 * Rtan.eval (e 2) (e 3) (e 2) (e 3)

/-- Positive linear functional on a subspace `dom` of integrable functions `X → ℝ`. -/
structure SurfaceIntegral (X : Type*) where
  dom : (X → ℝ) → Prop
  dom_const : ∀ c : ℝ, dom (fun _ => c)
  dom_add : ∀ {f g : X → ℝ}, dom f → dom g → dom (fun x => f x + g x)
  dom_smul : ∀ (c : ℝ) {f : X → ℝ}, dom f → dom (fun x => c * f x)
  int : (X → ℝ) → ℝ
  int_add : ∀ {f g : X → ℝ}, dom f → dom g → int (fun x => f x + g x) = int f + int g
  int_smul : ∀ (c : ℝ) {f : X → ℝ}, dom f → int (fun x => c * f x) = c * int f
  int_nonneg : ∀ {f : X → ℝ}, dom f → (∀ x : X, 0 ≤ f x) → 0 ≤ int f

/-- Abstract model for a convex hypersurface `Γ⁴` in a `-1 ≤ K ≤ -λ`-pinched `5`-manifold. -/
structure FiveDimConvexHypersurfaceModel (X : Type*) (lam : ℝ) where
  surf : SurfaceIntegral X
  unitSphereFourArea : ℝ
  ambientR : X → AlgebraicCurvatureTensor 5
  normalVec : X → Fin 5 → ℝ
  tangentMap : X → (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)
  principalCurv : X → Fin 4 → ℝ
  radialCos : X → ℝ
  pinched_ambient : ∀ x : X, IsPinchedCurvature (ambientR x) (-1) (-lam)
  hyperplane_orth : ∀ x : X, IsUnitNormalHyperplane (normalVec x) (tangentMap x)
  convex_curv : ∀ (x : X) (i : Fin 4), 0 ≤ principalCurv x i
  radialCos_nonneg : ∀ x : X, 0 ≤ radialCos x
  radialCos_le_one : ∀ x : X, radialCos x ≤ 1
  dom_radialCos_sq : surf.dom (fun x => (radialCos x) ^ 2)
  dom_firstMean : surf.dom (fun x => fourDimFirstMeanCurvature (principalCurv x))
  dom_radial_firstMean :
    surf.dom (fun x => radialCos x * fourDimFirstMeanCurvature (principalCurv x))
  dom_radialSq_firstMean :
    surf.dom (fun x => (radialCos x) ^ 2 * fourDimFirstMeanCurvature (principalCurv x))
  dom_secondMean : surf.dom (fun x => fourDimSecondMeanCurvature (principalCurv x))
  dom_gaussKronecker : surf.dom (fun x => fourDimGaussKronecker (principalCurv x))
  dom_tangentialRicci :
    surf.dom (fun x => tangentialRicciNorm (ambientR x) (normalVec x))
  dom_ambientPfaffian :
    surf.dom (fun x => fourDimPfaffian ((ambientR x).pullback (tangentMap x)))
  dom_linearCurvature :
    surf.dom (fun x =>
      fourDimLinearCurvatureTerm ((ambientR x).pullback (tangentMap x)) (principalCurv x))
  intrinsic_gauss_bonnet :
    surf.int (fun x =>
      fourDimPfaffian
        ((ambientR x).pullback (tangentMap x) +
          halfKulkarniNomizu (Matrix.diagonal (principalCurv x))
            (Matrix.isSymm_diagonal (principalCurv x)))) = unitSphereFourArea
  hsiung_minkowski_first :
    Real.sqrt lam * (3 * surf.int (fun _ => 1) + surf.int (fun x => (radialCos x) ^ 2)) ≤
      surf.int (fun x => radialCos x * fourDimFirstMeanCurvature (principalCurv x))
  hsiung_minkowski_second :
    Real.sqrt lam *
        (2 * surf.int (fun x => fourDimFirstMeanCurvature (principalCurv x)) +
          surf.int (fun x => (radialCos x) ^ 2 * fourDimFirstMeanCurvature (principalCurv x))) -
      surf.int (fun x => tangentialRicciNorm (ambientR x) (normalVec x)) ≤
      2 * surf.int (fun x => fourDimSecondMeanCurvature (principalCurv x))

/-- Improved five-dimensional diameter-free Willmore-Saleemi total-curvature pinching threshold. -/
noncomputable def fiveDimPinchingThresholdStar : ℝ :=
  (Real.sqrt 5 - 2 + Real.sqrt (73 + 12 * Real.sqrt 5)) / (2 * (4 + Real.sqrt 5))

/-- Ghomi's five-dimensional pinching threshold `λ_5 = (1 + √113) / 14`. -/
noncomputable def ghomiFiveDimPinchingThreshold : ℝ :=
  (1 + Real.sqrt 113) / 14

/-- **Constructive All-Dimension Berger-Karcher Pinched Curvature Polarization Bounds**. -/
def ConstructiveAllDimPinchedCurvaturePolarizationBounds : Prop :=
  (∀ (n : ℕ) (R : AlgebraicCurvatureTensor n) (lam : ℝ) (x y z w : Fin n → ℝ),
    lam ≤ 1 → IsPinchedCurvature R (-1) (-lam) →
    euclidNormSq x = 1 → euclidNormSq y = 1 → euclidNormSq z = 1 → euclidNormSq w = 1 →
    |(R - constCurvatureTensor n (-1)).eval x y z w| ≤ 2 * (1 - lam)) ∧
  (∀ (n : ℕ) (R : AlgebraicCurvatureTensor n) (upperB : ℝ) (x y z w : Fin n → ℝ),
    0 ≤ upperB → IsPinchedCurvature R (-(upperB ^ 2)) 0 →
    euclidNormSq x = 1 → euclidNormSq y = 1 → euclidNormSq z = 1 → euclidNormSq w = 1 →
    |R.eval x y z w| ≤ 2 * upperB ^ 2)

def Claim.constructiveAllDimPinchedCurvaturePolarizationBounds_proved : Prop :=
  ConstructiveAllDimPinchedCurvaturePolarizationBounds

/-- **Sharp Pinched Four-Dimensional Singer-Thorpe Gauss-Bonnet Pfaffian Inequality**. -/
def SharpPinchedFourDimSingerThorpePfaffianBound : Prop :=
  (∀ (R : AlgebraicCurvatureTensor 4) (lam : ℝ),
    IsPinchedCurvature R (-1) (-lam) →
    fourDimPfaffian R ≤
      1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R)) ∧
  (∀ (R : AlgebraicCurvatureTensor 4) (lam : ℝ),
    0 < lam → -12 < scalarCurvature R →
    1 - 2 * lam * (1 + scalarCurvature R / 12) -
        (1 + scalarCurvature R / 12) ^ 2 -
        (5 / 9 : ℝ) * matThreeFrobSq (mixedHodgeBlock R) <
      1 - (1 + scalarCurvature R / 12) ^ 2) ∧
  (∀ c : ℝ, fourDimPfaffian (constCurvatureTensor 4 c) = c ^ 2)

def Claim.sharpPinchedFourDimSingerThorpePfaffianBound_proved : Prop :=
  SharpPinchedFourDimSingerThorpePfaffianBound

/-- **Improved Five-Dimensional Diameter-Free Total-Curvature Pinching Threshold**. -/
def ImprovedFiveDimPinchedTotalCurvatureThreshold : Prop :=
  fiveDimPinchingThresholdStar < (410023 / 500000 : ℝ) ∧
  (410023 / 500000 : ℝ) < ghomiFiveDimPinchingThreshold ∧
  (∀ (R : AlgebraicCurvatureTensor 5) (lam : ℝ)
      (nu : Fin 5 → ℝ) (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)),
    0 ≤ lam → lam ≤ 1 → IsPinchedCurvature R (-1) (-lam) → IsUnitNormalHyperplane nu L →
    fourDimPfaffian (R.pullback L) + (lam / 6) * tangentialRicciNorm R nu ≤
      1 + ((Real.sqrt 5 - 2) / 4) * lam * (1 - lam)) ∧
  (∀ (X : Type) (lam : ℝ) (M : FiveDimConvexHypersurfaceModel X lam),
    fiveDimPinchingThresholdStar ≤ lam → lam ≤ 1 →
    M.unitSphereFourArea ≤ M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x))) ∧
  (∀ (X : Type) (M : FiveDimConvexHypersurfaceModel X (410023 / 500000 : ℝ)),
    0 < M.surf.int (fun _ => 1) →
    M.unitSphereFourArea < M.surf.int (fun x => fourDimGaussKronecker (M.principalCurv x)))

def Claim.improvedFiveDimPinchedTotalCurvatureThreshold_proved : Prop :=
  ImprovedFiveDimPinchedTotalCurvatureThreshold

end TruthMines.Results.CartanHadamardPinchedTotalCurvature

end
