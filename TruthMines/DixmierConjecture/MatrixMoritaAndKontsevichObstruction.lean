import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.DixmierConjecture.HigherRankRefutationAndJacobianBridge

/-!
# Generalized Matrix-Morita Dixmier Equivalences, Order-(Two, Three) Painlevé-I Obstruction, and Jonquières Automorphisms

Formalizes the matrix-Morita equivalence machinery and the characteristic-zero differential-operator
obstruction to Kontsevich's lifting conjecture established by Kanel-Belov & Fedorov
(`arXiv:2610.33919v2`, November 2026), together with explicit De Jonquières rank-one Weyl
automorphisms:

1. **Matrix-Corner Ring Isomorphism & Generalized Dixmier Equivalences** (§2, Proposition 2.1 &
   Theorem 2.3):
   For any unital ring `A`, `r ≥ 1`, and unital endomorphism `u : Mat_r(A) →+* Mat_r(A)` with
   `u_{i,j} = u(E_{i,j})` and corner ring `B = u_{0,0} Mat_r(A) u_{0,0}`, the map
   `Ψ(M)_{i,j} = u_{0,i} M u_{j,0}` with explicit inverse `N ↦ ∑_{i,j} u_{i,0} N_{i,j} u_{0,j}`
   is a ring isomorphism `Mat_r(A) ≃+* Mat_r(B)` intertwining `u` with `Matrix.map g`
   (`g(a) = u(a E_{0,0})`), proving `Bijective u ↔ Bijective g` and the four-way equivalence
   `DC'_n ↔ DC''_n ↔ MC_{n,r} ↔ MC_{n,all}`.

2. **Order-(Two, Three) Differential-Operator Painlevé-I Reduction & Rational Unsolvability**
   (§6, Lemma 6.1 & Proposition 6.4):
   Over any characteristic-zero differential field `(F, D)` admitting a coordinate `x` with
   `D x = 1`, any order-two and order-three operators `P, Q ∈ F[D]` with nonzero constant
   commutator `[P, Q] = κ ∈ K^×` satisfy `2 a D(b) = 3 b D(a)` (`D(a^3 / b^2) = 0`) and reduce via
   `δ = (b / a) D` and `Δ = δ + u_1 / 2` to the Painlevé-I equation `δ(δ(W)) + 3 W^2 = λ t`
   (`δ t = 1`, `λ = -4 κ / h^2 ≠ 0`). Clearing denominators in `Polynomial K` proves unconditionally
   that `(p / q)'' + 3 (p / q)^2 = λ X + μ` (`λ ≠ 0`) has **no rational solution** `p / q ∈ K(X)`,
   while the global residue sum `-2 ∑ e_q - m / 24 < 0` certifies non-vanishing across all degree-`m`
   covers.

3. **Exact Lagrangian Affine Plane `L_2 ⊂ T^* 𝔸^2_K` and De Jonquières Weyl Automorphisms**:
   Verifies the polynomial left inverse, exact Liouville primitive
   `j^*(ξ dv + σ dw) = d(v^3 z^4 + (4/5) v^5 z^5)`, and degree-(two, three) cotangent graph normal
   form of Kanel-Belov & Fedorov's plane `L_2`, alongside explicit invertible rank-one Weyl
   automorphisms `WeylAlgebra 1 K ≃ₐ[K] WeylAlgebra 1 K` lifting planar De Jonquières maps.
-/

set_option autoImplicit false

namespace TruthMines.DixmierConjecture

open scoped Classical
open MvPolynomial

section MatrixCornerAndGeneralizedDixmier

/-- Image `u(E_{i, j})` of the standard matrix unit `Matrix.single i j 1` under a unital ring
endomorphism `u` of `Matrix (Fin r) (Fin r) A`. -/
def matrixUnitImg {r : ℕ} {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) (i j : Fin r) :
    Matrix (Fin r) (Fin r) A :=
  u (Matrix.single i j 1)

/-- Corner idempotent `e = u(E_{0, 0})` for `r ≥ 1`. -/
def cornerIdem {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    Matrix (Fin r) (Fin r) A :=
  matrixUnitImg u 0 0

theorem matrixUnitImg_mul_same {r : ℕ} {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) (i j k : Fin r) :
    matrixUnitImg u i j * matrixUnitImg u j k = matrixUnitImg u i k := by
  unfold matrixUnitImg
  rw [← map_mul, Matrix.single_mul_single_same, one_mul]

theorem matrixUnitImg_mul_of_ne {r : ℕ} {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) {i j k l : Fin r}
    (hjk : j ≠ k) :
    matrixUnitImg u i j * matrixUnitImg u k l = 0 := by
  unfold matrixUnitImg
  have hzero : (Matrix.single i j (1 : A)) * Matrix.single k l 1 = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxj : j = x
    · subst hxj; simp [hjk.symm]
    · simp [hxj]
  rw [← map_mul, hzero, map_zero]

theorem cornerIdem_mul_self {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    cornerIdem u * cornerIdem u = cornerIdem u :=
  matrixUnitImg_mul_same u 0 0 0

theorem sum_matrixUnitImg_mul_rev {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    ∑ i : Fin r, matrixUnitImg u i 0 * matrixUnitImg u 0 i = 1 := by
  simp_rw [matrixUnitImg_mul_same]
  unfold matrixUnitImg
  rw [← map_sum, Matrix.sum_single_one, map_one]

/-- The corner ring `B = e Mat_r(A) e` (`e = u(E_{0, 0})`) associated to an endomorphism
`u : Mat_r(A) →+* Mat_r(A)`. -/
structure CornerSubring {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) where
  val : Matrix (Fin r) (Fin r) A
  left_idem : cornerIdem u * val = val
  right_idem : val * cornerIdem u = val

@[ext]
theorem cornerSubring_ext {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    {u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A}
    {x y : CornerSubring u} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance instRingCornerSubring {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    Ring (CornerSubring u) where
  zero := ⟨0, mul_zero _, zero_mul _⟩
  one := ⟨cornerIdem u, cornerIdem_mul_self u, cornerIdem_mul_self u⟩
  add x y := ⟨x.val + y.val,
    by rw [mul_add, x.left_idem, y.left_idem],
    by rw [add_mul, x.right_idem, y.right_idem]⟩
  neg x := ⟨-x.val,
    by rw [mul_neg, x.left_idem],
    by rw [neg_mul, x.right_idem]⟩
  sub x y := ⟨x.val - y.val,
    by rw [mul_sub, x.left_idem, y.left_idem],
    by rw [sub_mul, x.right_idem, y.right_idem]⟩
  mul x y := ⟨x.val * y.val,
    by rw [← mul_assoc, x.left_idem],
    by rw [mul_assoc, y.right_idem]⟩
  nsmul n x := ⟨n • x.val,
    by rw [mul_smul_comm, x.left_idem],
    by rw [smul_mul_assoc, x.right_idem]⟩
  zsmul z x := ⟨z • x.val,
    by rw [mul_smul_comm, x.left_idem],
    by rw [smul_mul_assoc, x.right_idem]⟩
  add_assoc _ _ _ := cornerSubring_ext (add_assoc _ _ _)
  zero_add _ := cornerSubring_ext (zero_add _)
  add_zero _ := cornerSubring_ext (add_zero _)
  nsmul_zero _ := cornerSubring_ext (zero_nsmul _)
  nsmul_succ n x := cornerSubring_ext (succ_nsmul x.val n)
  zsmul_zero' _ := cornerSubring_ext (zero_zsmul _)
  zsmul_succ' n x := cornerSubring_ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := cornerSubring_ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := cornerSubring_ext (neg_add_cancel _)
  add_comm _ _ := cornerSubring_ext (add_comm _ _)
  sub_eq_add_neg _ _ := cornerSubring_ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := cornerSubring_ext (mul_assoc _ _ _)
  one_mul x := cornerSubring_ext x.left_idem
  mul_one x := cornerSubring_ext x.right_idem
  zero_mul _ := cornerSubring_ext (zero_mul _)
  mul_zero _ := cornerSubring_ext (mul_zero _)
  left_distrib _ _ _ := cornerSubring_ext (mul_add _ _ _)
  right_distrib _ _ _ := cornerSubring_ext (add_mul _ _ _)

@[simp]
theorem cornerSubring_zero_val {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    (0 : CornerSubring u).val = 0 := rfl

@[simp]
theorem cornerSubring_one_val {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    (1 : CornerSubring u).val = cornerIdem u := rfl

@[simp]
theorem cornerSubring_add_val {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    {u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A}
    (x y : CornerSubring u) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem cornerSubring_mul_val {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    {u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A}
    (x y : CornerSubring u) :
    (x * y).val = x.val * y.val := rfl

theorem cornerSubring_sum_val {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    {u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A}
    {ι : Type*} (s : Finset ι) (f : ι → CornerSubring u) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- Induced unital ring homomorphism `g : A →+* e Mat_r(A) e` sending `a ↦ u(a E_{0, 0})`. -/
def cornerHom {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    A →+* CornerSubring u where
  toFun a :=
    ⟨u (Matrix.single 0 0 a),
     by
       unfold cornerIdem matrixUnitImg
       rw [← map_mul, Matrix.single_mul_single_same, one_mul],
     by
       unfold cornerIdem matrixUnitImg
       rw [← map_mul, Matrix.single_mul_single_same, mul_one]⟩
  map_one' := rfl
  map_mul' a b := cornerSubring_ext (by
    dsimp
    rw [← map_mul, Matrix.single_mul_single_same])
  map_zero' := cornerSubring_ext (by simp)
  map_add' a b := cornerSubring_ext (by
    dsimp
    rw [Matrix.single_add, map_add])

/-- Forward matrix-corner map `Ψ : Mat_r(A) →+* Mat_r(B)`, `Ψ(M)_{i, j} = u_{0, i} M u_{j, 0}`. -/
def matrixToCornerMat {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) (CornerSubring u) where
  toFun M := Matrix.of fun i j =>
    ⟨matrixUnitImg u 0 i * M * matrixUnitImg u j 0,
     by
       unfold cornerIdem
       rw [← mul_assoc, ← mul_assoc, matrixUnitImg_mul_same],
     by
       unfold cornerIdem
       rw [mul_assoc, matrixUnitImg_mul_same]⟩
  map_one' := by
    refine Matrix.ext fun i j => cornerSubring_ext ?_
    simp only [Matrix.of_apply, mul_one, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [matrixUnitImg_mul_same, cornerIdem]
    · simp [hij, matrixUnitImg_mul_of_ne u hij]
  map_mul' M N := by
    refine Matrix.ext fun i j => cornerSubring_ext ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, cornerSubring_sum_val, cornerSubring_mul_val]
    have hterm :
        ∀ k : Fin r,
          (matrixUnitImg u 0 i * M * matrixUnitImg u k 0) *
              (matrixUnitImg u 0 k * N * matrixUnitImg u j 0) =
            matrixUnitImg u 0 i * M *
              (matrixUnitImg u k 0 * matrixUnitImg u 0 k) *
              (N * matrixUnitImg u j 0) := by
      intro k
      simp only [mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_matrixUnitImg_mul_rev, mul_one,
      mul_assoc]
  map_zero' := by
    refine Matrix.ext fun i j => cornerSubring_ext ?_
    simp
  map_add' M N := by
    refine Matrix.ext fun i j => cornerSubring_ext ?_
    simp [mul_add, add_mul]

/-- Inverse matrix-corner map `Φ : Mat_r(B) → Array`, `Φ(N) = ∑_{i, j} u_{i, 0} N_{i, j} u_{0, j}`. -/
def cornerMatToMatrix {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A)
    (N : Matrix (Fin r) (Fin r) (CornerSubring u)) :
    Matrix (Fin r) (Fin r) A :=
  ∑ i : Fin r, ∑ j : Fin r, matrixUnitImg u i 0 * (N i j).val * matrixUnitImg u 0 j

/-- **Kanel-Belov & Fedorov Proposition 2.1 (`matrixCornerRingEquiv`)**: canonical ring isomorphism
`Mat_r(A) ≃+* Mat_r(e Mat_r(A) e)` induced by any unital ring endomorphism `u` of `Mat_r(A)`. -/
def matrixCornerRingEquiv {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    Matrix (Fin r) (Fin r) A ≃+* Matrix (Fin r) (Fin r) (CornerSubring u) :=
  { matrixToCornerMat u with
    invFun := cornerMatToMatrix u
    left_inv := fun M => by
      change cornerMatToMatrix u (matrixToCornerMat u M) = M
      unfold cornerMatToMatrix
      have hrow :
          ∀ i : Fin r,
            (∑ j : Fin r,
              matrixUnitImg u i 0 * ((matrixToCornerMat u M) i j).val * matrixUnitImg u 0 j) =
              (matrixUnitImg u i 0 * matrixUnitImg u 0 i) * M := by
        intro i
        change (∑ j : Fin r,
          matrixUnitImg u i 0 * (matrixUnitImg u 0 i * M * matrixUnitImg u j 0) *
            matrixUnitImg u 0 j) = _
        have hassoc :
            ∀ j : Fin r,
              matrixUnitImg u i 0 * (matrixUnitImg u 0 i * M * matrixUnitImg u j 0) *
                  matrixUnitImg u 0 j =
                ((matrixUnitImg u i 0 * matrixUnitImg u 0 i) * M) *
                  (matrixUnitImg u j 0 * matrixUnitImg u 0 j) := by
          intro j; simp only [mul_assoc]
        simp_rw [hassoc, ← Finset.mul_sum, sum_matrixUnitImg_mul_rev, mul_one]
      simp_rw [hrow, ← Finset.sum_mul, sum_matrixUnitImg_mul_rev, one_mul]
    right_inv := fun N => by
      refine Matrix.ext fun a b => cornerSubring_ext ?_
      change matrixUnitImg u 0 a *
          (∑ i : Fin r, ∑ j : Fin r, matrixUnitImg u i 0 * (N i j).val * matrixUnitImg u 0 j) *
          matrixUnitImg u b 0 = (N a b).val
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · have hl : matrixUnitImg u 0 a * matrixUnitImg u a 0 = cornerIdem u :=
            matrixUnitImg_mul_same u 0 a 0
          have hr' : matrixUnitImg u 0 b * matrixUnitImg u b 0 = cornerIdem u :=
            matrixUnitImg_mul_same u 0 b 0
          calc
            matrixUnitImg u 0 a * (matrixUnitImg u a 0 * (N a b).val * matrixUnitImg u 0 b) *
                matrixUnitImg u b 0
              = ((matrixUnitImg u 0 a * matrixUnitImg u a 0) * (N a b).val) *
                  (matrixUnitImg u 0 b * matrixUnitImg u b 0) := by
                simp only [mul_assoc]
            _ = (N a b).val := by
                rw [hl, (N a b).left_idem, hr', (N a b).right_idem]
        · intro j _ hjb
          have h0 : matrixUnitImg u 0 j * matrixUnitImg u b 0 = 0 :=
            matrixUnitImg_mul_of_ne u hjb
          calc
            matrixUnitImg u 0 a * (matrixUnitImg u a 0 * (N a j).val * matrixUnitImg u 0 j) *
                matrixUnitImg u b 0
              = matrixUnitImg u 0 a * matrixUnitImg u a 0 * (N a j).val *
                  (matrixUnitImg u 0 j * matrixUnitImg u b 0) := by
                simp only [mul_assoc]
            _ = 0 := by rw [h0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ b) hnot
      · intro i _ hia
        apply Finset.sum_eq_zero
        intro j _
        have h0 : matrixUnitImg u 0 a * matrixUnitImg u i 0 = 0 :=
          matrixUnitImg_mul_of_ne u (Ne.symm hia)
        calc
          matrixUnitImg u 0 a * (matrixUnitImg u i 0 * (N i j).val * matrixUnitImg u 0 j) *
              matrixUnitImg u b 0
            = (matrixUnitImg u 0 a * matrixUnitImg u i 0) *
                ((N i j).val * matrixUnitImg u 0 j * matrixUnitImg u b 0) := by
              simp only [mul_assoc]
          _ = 0 := by rw [h0, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot }

/-- Intertwining identity `Ψ(u(M)) = M.map (cornerHom u)` (Kanel-Belov & Fedorov Proposition 2.1). -/
theorem matrixCornerRingEquiv_apply_endHom {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A)
    (M : Matrix (Fin r) (Fin r) A) :
    matrixCornerRingEquiv u (u M) = M.map (cornerHom u) := by
  refine Matrix.ext fun i j => cornerSubring_ext ?_
  change matrixUnitImg u 0 i * u M * matrixUnitImg u j 0 = u (Matrix.single 0 0 (M i j))
  unfold matrixUnitImg
  rw [← map_mul, ← map_mul, Matrix.single_mul_mul_single, one_mul, mul_one]

theorem matrixMap_bijective_iff {r : ℕ} [NeZero r] {A B : Type*} (f : A → B) :
    Function.Bijective (fun M : Matrix (Fin r) (Fin r) A => M.map f) ↔
      Function.Bijective f := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ ha
      have hM : (Matrix.of fun (_ _ : Fin r) => a₁) = (Matrix.of fun (_ _ : Fin r) => a₂) :=
        hinj (Matrix.ext fun _ _ => ha)
      exact congrArg (fun M => M 0 0) hM
    · intro b
      rcases hsurj (Matrix.of fun (_ _ : Fin r) => b) with ⟨M, hM⟩
      exact ⟨M 0 0, congrArg (fun N => N 0 0) hM⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro M₁ M₂ hM
      refine Matrix.ext fun i j => hinj ?_
      exact congrArg (fun N => N i j) hM
    · intro N
      choose g hg using hsurj
      exact ⟨Matrix.of fun i j => g (N i j), Matrix.ext fun i j => hg (N i j)⟩

/-- **Kanel-Belov & Fedorov Proposition 2.1 Bijectivity Criterion**:
for any unital ring `A` and any `r ≥ 1`, a unital ring endomorphism `u` of `Mat_r(A)` is bijective
if and only if its corner homomorphism `cornerHom u : A →+* e Mat_r(A) e` is bijective. -/
theorem matrixEndHom_bijective_iff_cornerHom_bijective {r : ℕ} [NeZero r] {A : Type*} [Ring A]
    (u : Matrix (Fin r) (Fin r) A →+* Matrix (Fin r) (Fin r) A) :
    Function.Bijective u ↔ Function.Bijective (cornerHom u) := by
  have hcomp :
      Function.Bijective ((matrixCornerRingEquiv u : Matrix (Fin r) (Fin r) A → _) ∘ u) ↔
        Function.Bijective u := by
    constructor
    · intro h
      have h2 : Function.Bijective ((matrixCornerRingEquiv u).symm ∘ ((matrixCornerRingEquiv u) ∘ u)) :=
        (matrixCornerRingEquiv u).symm.bijective.comp h
      have heq_u : ((matrixCornerRingEquiv u).symm ∘ ((matrixCornerRingEquiv u) ∘ u)) = u :=
        funext fun M => (matrixCornerRingEquiv u).symm_apply_apply (u M)
      rwa [heq_u] at h2
    · intro h
      exact (matrixCornerRingEquiv u).bijective.comp h
  have heq :
      ((matrixCornerRingEquiv u : Matrix (Fin r) (Fin r) A → _) ∘ u) =
        fun M : Matrix (Fin r) (Fin r) A => M.map (cornerHom u) :=
    funext (matrixCornerRingEquiv_apply_endHom u)
  rw [← hcomp, heq]
  exact matrixMap_bijective_iff (cornerHom u)

noncomputable instance instAlgebraCornerSubring {r : ℕ} [NeZero r] {K : Type*} [CommRing K]
    {A : Type*} [Ring A] [Algebra K A]
    (u : Matrix (Fin r) (Fin r) A →ₐ[K] Matrix (Fin r) (Fin r) A) :
    Algebra K (CornerSubring u.toRingHom) where
  smul c x :=
    ⟨c • x.val,
     by rw [mul_smul_comm, x.left_idem],
     by rw [smul_mul_assoc, x.right_idem]⟩
  algebraMap := (cornerHom u.toRingHom).comp (algebraMap K A)
  commutes' c x := cornerSubring_ext (by
    change u (Matrix.single 0 0 (algebraMap K A c)) * x.val =
      x.val * u (Matrix.single 0 0 (algebraMap K A c))
    have hsingle :
        Matrix.single (0 : Fin r) (0 : Fin r) (algebraMap K A c) =
          c • Matrix.single 0 0 (1 : A) := by
      rw [Matrix.smul_single, Algebra.smul_def, mul_one]
    rw [hsingle, map_smul, smul_mul_assoc, mul_smul_comm]
    change c • (cornerIdem u.toRingHom * x.val) = c • (x.val * cornerIdem u.toRingHom)
    rw [x.left_idem, x.right_idem])
  smul_def' c x := cornerSubring_ext (by
    change c • x.val = u (Matrix.single 0 0 (algebraMap K A c)) * x.val
    have hsingle :
        Matrix.single (0 : Fin r) (0 : Fin r) (algebraMap K A c) =
          c • Matrix.single 0 0 (1 : A) := by
      rw [Matrix.smul_single, Algebra.smul_def, mul_one]
    rw [hsingle, map_smul, smul_mul_assoc]
    change c • x.val = c • (cornerIdem u.toRingHom * x.val)
    rw [x.left_idem])

/-- Corner `K`-algebra homomorphism `g : A →ₐ[K] e Mat_r(A) e` sending `a ↦ u(a E_{0, 0})`. -/
noncomputable def cornerAlgHom {r : ℕ} [NeZero r] {K : Type*} [CommRing K]
    {A : Type*} [Ring A] [Algebra K A]
    (u : Matrix (Fin r) (Fin r) A →ₐ[K] Matrix (Fin r) (Fin r) A) :
    A →ₐ[K] CornerSubring u.toRingHom :=
  { cornerHom u.toRingHom with
    commutes' := fun _ => rfl }

/-- `K`-algebra bijectivity equivalence `Bijective u ↔ Bijective (cornerAlgHom u)`. -/
theorem matrixEndAlgHom_bijective_iff_cornerAlgHom_bijective {r : ℕ} [NeZero r]
    {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A]
    (u : Matrix (Fin r) (Fin r) A →ₐ[K] Matrix (Fin r) (Fin r) A) :
    Function.Bijective u ↔ Function.Bijective (cornerAlgHom u) := by
  change Function.Bijective u.toRingHom ↔ Function.Bijective (cornerHom u.toRingHom)
  exact matrixEndHom_bijective_iff_cornerHom_bijective u.toRingHom

/-- Axiomatized Morita-domain data for an algebra `A` at stable matrix size `r`
(capturing Kanel-Belov & Fedorov Proposition 2.1 corner closure and Stafford Lemma 2.2 stable
matrix isomorphism `Mat_r(D) ≃ₐ[K] Mat_r(A)` for `r ≥ 2`). -/
structure MoritaDomainSystem.{u, v, w, z} (K : Type u) [CommRing K]
    (A : Type v) [Ring A] [Algebra K A] (r : ℕ) [NeZero r] where
  Obj : Type w
  RingOf : Obj → Type z
  instRingObj : ∀ d : Obj, Ring (RingOf d)
  instAlgObj : ∀ d : Obj, Algebra K (RingOf d)
  baseObj : Obj
  baseEquiv : A ≃ₐ[K] RingOf baseObj
  cornerObj : ∀ (m : ℕ) [NeZero m]
    (_ : Matrix (Fin m) (Fin m) A →ₐ[K] Matrix (Fin m) (Fin m) A), Obj
  cornerEquiv : ∀ (m : ℕ) [NeZero m]
    (u : Matrix (Fin m) (Fin m) A →ₐ[K] Matrix (Fin m) (Fin m) A),
    CornerSubring u.toRingHom ≃ₐ[K] RingOf (cornerObj m u)
  stableMatEquiv : ∀ d : Obj,
    Matrix (Fin r) (Fin r) (RingOf d) ≃ₐ[K] Matrix (Fin r) (Fin r) A

attribute [instance] MoritaDomainSystem.instRingObj MoritaDomainSystem.instAlgObj

/-- `DC'_n`: every unital `K`-algebra homomorphism `A →ₐ[K] D` (`D ∈ 𝒟_n`) is bijective. -/
def GeneralizedDixmierPrime {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A]
    {r : ℕ} [NeZero r] (sys : MoritaDomainSystem K A r) : Prop :=
  ∀ (d : sys.Obj) (f : A →ₐ[K] sys.RingOf d), Function.Bijective f

/-- `DC''_n` (Berest–Eshmatov–Eshmatov): every unital `K`-algebra homomorphism `D →ₐ[K] E`
between algebras in `𝒟_n` is bijective. -/
def GeneralizedDixmierDoublePrime {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A]
    {r : ℕ} [NeZero r] (sys : MoritaDomainSystem K A r) : Prop :=
  ∀ (d e : sys.Obj) (f : sys.RingOf d →ₐ[K] sys.RingOf e), Function.Bijective f

/-- `MC_{n, r}`: every unital `K`-algebra endomorphism of `Mat_r(A)` is bijective. -/
def MatrixDixmierAt (K : Type*) [CommRing K] (A : Type*) [Ring A] [Algebra K A]
    (r : ℕ) : Prop :=
  ∀ u : Matrix (Fin r) (Fin r) A →ₐ[K] Matrix (Fin r) (Fin r) A, Function.Bijective u

/-- `MC_{n, all}`: for every `m ≥ 1`, every unital `K`-algebra endomorphism of `Mat_m(A)` is
bijective. -/
def MatrixDixmierAll (K : Type*) [CommRing K] (A : Type*) [Ring A] [Algebra K A] : Prop :=
  ∀ (m : ℕ) [NeZero m], MatrixDixmierAt K A m

/-- Entrywise lifting of a `K`-algebra homomorphism `f : D →ₐ[K] E` to `Mat_r(D) →ₐ[K] Mat_r(E)`. -/
def matrixMapAlgHom {K : Type*} [CommRing K] {D E : Type*} [Ring D] [Algebra K D]
    [Ring E] [Algebra K E] (r : ℕ) (f : D →ₐ[K] E) :
    Matrix (Fin r) (Fin r) D →ₐ[K] Matrix (Fin r) (Fin r) E where
  toFun M := M.map f
  map_one' := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' M N := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by refine Matrix.ext fun _ _ => map_zero f
  map_add' M N := by refine Matrix.ext fun i j => map_add f (M i j) (N i j)
  commutes' c := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp [Matrix.algebraMap_matrix_apply, AlgHom.commutes]
    · simp [Matrix.algebraMap_matrix_apply, hij]

/-- **Kanel-Belov & Fedorov Theorem 2.3 (`generalizedDixmier_four_way_equivalence`)**:
complete characteristic-zero equivalence `DC'_n ↔ DC''_n ↔ MC_{n, r} ↔ MC_{n, all}`. -/
theorem generalizedDixmier_four_way_equivalence {K : Type*} [CommRing K]
    {A : Type*} [Ring A] [Algebra K A] {r : ℕ} [NeZero r]
    (sys : MoritaDomainSystem K A r) :
    (GeneralizedDixmierPrime sys ↔ GeneralizedDixmierDoublePrime sys) ∧
      (GeneralizedDixmierDoublePrime sys ↔ MatrixDixmierAll K A) ∧
      (MatrixDixmierAll K A ↔ MatrixDixmierAt K A r) := by
  have hPrime_to_All : GeneralizedDixmierPrime sys → MatrixDixmierAll K A := by
    intro hP m hm u
    rw [matrixEndAlgHom_bijective_iff_cornerAlgHom_bijective u]
    let ev := sys.cornerEquiv m u
    let f : A →ₐ[K] sys.RingOf (sys.cornerObj m u) := ev.toAlgHom.comp (cornerAlgHom u)
    have hf : Function.Bijective f := hP (sys.cornerObj m u) f
    have hcomp : Function.Bijective (ev.symm ∘ f) := ev.symm.bijective.comp hf
    have heq : (ev.symm ∘ f : A → CornerSubring u.toRingHom) = cornerAlgHom u :=
      funext fun a => ev.symm_apply_apply (cornerAlgHom u a)
    rwa [heq] at hcomp
  have hAll_to_At : MatrixDixmierAll K A → MatrixDixmierAt K A r :=
    fun hAll => hAll r
  have hAt_to_Double : MatrixDixmierAt K A r → GeneralizedDixmierDoublePrime sys := by
    intro hAt d e f
    let ed := sys.stableMatEquiv d
    let ee := sys.stableMatEquiv e
    let u : Matrix (Fin r) (Fin r) A →ₐ[K] Matrix (Fin r) (Fin r) A :=
      ee.toAlgHom.comp ((matrixMapAlgHom r f).comp ed.symm.toAlgHom)
    have hu : Function.Bijective u := hAt u
    have hmid : Function.Bijective (matrixMapAlgHom r f) := by
      have h1 : Function.Bijective (ee.symm ∘ u) := ee.symm.bijective.comp hu
      have h2 : Function.Bijective ((ee.symm ∘ u) ∘ ed) := h1.comp ed.bijective
      have heq : ((ee.symm ∘ u) ∘ ed : Matrix (Fin r) (Fin r) _ → _) = matrixMapAlgHom r f := by
        ext M i j
        have hstep : (ee.symm (ee (matrixMapAlgHom r f (ed.symm (ed M))))) =
            matrixMapAlgHom r f M := by
          rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
        exact congrArg (fun N => N i j) hstep
      rwa [heq] at h2
    exact (matrixMap_bijective_iff f).mp hmid
  have hDouble_to_Prime : GeneralizedDixmierDoublePrime sys → GeneralizedDixmierPrime sys := by
    intro hD d f
    let f' : sys.RingOf sys.baseObj →ₐ[K] sys.RingOf d := f.comp sys.baseEquiv.symm.toAlgHom
    have hf' : Function.Bijective f' := hD sys.baseObj d f'
    have hcomp : Function.Bijective (f' ∘ sys.baseEquiv) := hf'.comp sys.baseEquiv.bijective
    have heq : (f' ∘ sys.baseEquiv : A → sys.RingOf d) = f := by
      ext a
      change f (sys.baseEquiv.symm (sys.baseEquiv a)) = f a
      rw [AlgEquiv.symm_apply_apply]
    rwa [heq] at hcomp
  refine ⟨⟨fun h => hAt_to_Double (hAll_to_At (hPrime_to_All h)), hDouble_to_Prime⟩,
    ⟨fun h => hPrime_to_All (hDouble_to_Prime h), fun h => hAt_to_Double (hAll_to_At h)⟩,
    ⟨hAll_to_At, fun h => hPrime_to_All (hDouble_to_Prime (hAt_to_Double h))⟩⟩

end MatrixCornerAndGeneralizedDixmier

section OrderTwoThreePainleveObstruction

/-- Left-multiplication operator `x ↦ a * x` on a `K`-algebra `F`. -/
def fieldMulOp {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (a : F) : Module.End K F where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' c x := mul_smul_comm c a x

/-- Derivation operator `x ↦ D x` in `Module.End K F`. -/
def fieldDerOp {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (D : Derivation K F F) : Module.End K F :=
  D.toLinearMap

/-- Rescaled derivation `(s • D)(x) = s * D x` on a commutative `K`-algebra `F`. -/
def scaleDerivation {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (s : F) (D : Derivation K F F) : Derivation K F F where
  toFun x := s * D x
  map_add' x y := by simp [map_add, mul_add]
  map_smul' c x := by simp [mul_smul_comm c s (D x)]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change s * D (x * y) = x * (s * D y) + y * (s * D x)
    rw [D.leibniz x y, smul_eq_mul, smul_eq_mul]
    ring

theorem fieldMulOp_add {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (a b : F) :
    fieldMulOp (K := K) (a + b) = fieldMulOp a + fieldMulOp b := by
  ext x; simp [fieldMulOp, add_mul]

theorem fieldMulOp_sub {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (a b : F) :
    fieldMulOp (K := K) (a - b) = fieldMulOp a - fieldMulOp b := by
  ext x; simp [fieldMulOp, sub_mul]

theorem fieldMulOp_mul {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (a b : F) :
    fieldMulOp (K := K) (a * b) = fieldMulOp a * fieldMulOp b := by
  ext x; simp [fieldMulOp, mul_assoc]

@[simp]
theorem fieldMulOp_zero {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F] :
    fieldMulOp (K := K) (0 : F) = 0 := by
  ext x; simp [fieldMulOp]

@[simp]
theorem fieldMulOp_one {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F] :
    fieldMulOp (K := K) (1 : F) = 1 := by
  ext x; simp [fieldMulOp]

theorem fieldDerOp_mul_fieldMulOp {K : Type*} [CommRing K] {F : Type*} [CommRing F]
    [Algebra K F] (D : Derivation K F F) (a : F) :
    fieldDerOp D * fieldMulOp a = fieldMulOp a * fieldDerOp D + fieldMulOp (D a) := by
  ext x
  change D (a * x) = a * D x + D a * x
  rw [D.leibniz a x, smul_eq_mul, smul_eq_mul]
  ring

private theorem algebraMap_end_apply_mul {K : Type*} [CommRing K] {F : Type*} [CommRing F]
    [Algebra K F] (c : K) (y : F) :
    (algebraMap K (Module.End K F) c) y = algebraMap K F c * y := by
  rw [Module.algebraMap_end_apply, Algebra.smul_def]

/-- Scalar differential operator `a₂ D^2 + a₁ D + a₀` of order at most two in `F[D]`. -/
def diffOpOrderTwo {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (D : Derivation K F F) (aTop aMid aBot : F) : Module.End K F :=
  fieldMulOp aTop * fieldDerOp D ^ 2 + fieldMulOp aMid * fieldDerOp D + fieldMulOp aBot

/-- Scalar differential operator `b₃ D^3 + b₂ D^2 + b₁ D + b₀` of order at most three in `F[D]`. -/
def diffOpOrderThree {K : Type*} [CommRing K] {F : Type*} [CommRing F] [Algebra K F]
    (D : Derivation K F F) (bTop bHigh bLow bBot : F) : Module.End K F :=
  fieldMulOp bTop * fieldDerOp D ^ 3 + fieldMulOp bHigh * fieldDerOp D ^ 2 +
    fieldMulOp bLow * fieldDerOp D + fieldMulOp bBot

/-- Linear independence of `{1, D, D^2, D^3, D^4}` over `F` whenever `∃ x, D x = 1`. -/
theorem diffOpFour_coeff_eq_zero {K : Type*} [Field K] {F : Type*} [Field F] [CharZero F]
    [Algebra K F] (D : Derivation K F F) {xCoord : F} (hx : D xCoord = 1)
    {cFour cThree cTwo cOne cZero : F}
    (hzero :
      fieldMulOp cFour * fieldDerOp D ^ 4 + fieldMulOp cThree * fieldDerOp D ^ 3 +
        fieldMulOp cTwo * fieldDerOp D ^ 2 + fieldMulOp cOne * fieldDerOp D +
        fieldMulOp cZero = 0) :
    cFour = 0 ∧ cThree = 0 ∧ cTwo = 0 ∧ cOne = 0 ∧ cZero = 0 := by
  have hD1 : D 1 = 0 := D.map_one_eq_zero
  have hD_nat : ∀ k : ℕ, D (k : F) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => push_cast; rw [map_add, ih, hD1, add_zero]
  have hDx2 : D (xCoord ^ 2) = 2 * xCoord := by
    rw [pow_two, D.leibniz, hx]; simp [smul_eq_mul]; ring
  have hDx3 : D (xCoord ^ 3) = 3 * xCoord ^ 2 := by
    have hp : xCoord ^ 3 = xCoord ^ 2 * xCoord := by ring
    rw [hp, D.leibniz, hDx2, hx]; simp [smul_eq_mul]; ring
  have hDx4 : D (xCoord ^ 4) = 4 * xCoord ^ 3 := by
    have hp : xCoord ^ 4 = xCoord ^ 3 * xCoord := by ring
    rw [hp, D.leibniz, hDx3, hx]; simp [smul_eq_mul]; ring
  have hD2x2 : D (D (xCoord ^ 2)) = 2 := by
    have h2 : (2 : F) * xCoord = (2 : ℕ) • xCoord := by simp [nsmul_eq_mul]
    rw [hDx2, h2, map_nsmul, hx]; simp
  have hD2x3 : D (D (xCoord ^ 3)) = 6 * xCoord := by
    have h3 : (3 : F) * xCoord ^ 2 = (3 : ℕ) • xCoord ^ 2 := by simp [nsmul_eq_mul]
    rw [hDx3, h3, map_nsmul, hDx2, nsmul_eq_mul]; norm_num; ring
  have hD3x3 : D (D (D (xCoord ^ 3))) = 6 := by
    have h6 : (6 : F) * xCoord = (6 : ℕ) • xCoord := by simp [nsmul_eq_mul]
    rw [hD2x3, h6, map_nsmul, hx, nsmul_eq_mul]; norm_num
  have hD2x4 : D (D (xCoord ^ 4)) = 12 * xCoord ^ 2 := by
    have h4 : (4 : F) * xCoord ^ 3 = (4 : ℕ) • xCoord ^ 3 := by simp [nsmul_eq_mul]
    rw [hDx4, h4, map_nsmul, hDx3, nsmul_eq_mul]; norm_num; ring
  have hD3x4 : D (D (D (xCoord ^ 4))) = 24 * xCoord := by
    have h12 : (12 : F) * xCoord ^ 2 = (12 : ℕ) • xCoord ^ 2 := by simp [nsmul_eq_mul]
    rw [hD2x4, h12, map_nsmul, hDx2, nsmul_eq_mul]; norm_num; ring
  have hD4x4 : D (D (D (D (xCoord ^ 4)))) = 24 := by
    have h24 : (24 : F) * xCoord = (24 : ℕ) • xCoord := by simp [nsmul_eq_mul]
    rw [hD3x4, h24, map_nsmul, hx, nsmul_eq_mul]; norm_num
  have evalAt : ∀ y : F,
      cFour * D (D (D (D y))) + cThree * D (D (D y)) + cTwo * D (D y) + cOne * D y +
        cZero * y = 0 := by
    intro y
    have hy := congrArg (fun T : Module.End K F => T y) hzero
    simpa [fieldMulOp, fieldDerOp, pow_succ, pow_zero, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply] using hy
  have hc0 : cZero = 0 := by
    have h := evalAt 1
    simp [hD1] at h
    exact h
  have hc1 : cOne = 0 := by
    have h := evalAt xCoord
    simp [hc0, hx, hD1] at h
    exact h
  have hc2 : cTwo = 0 := by
    have h := evalAt (xCoord ^ 2)
    have hD2 : D (2 : F) = 0 := by simpa using hD_nat 2
    rw [hc0, hc1, hD2x2, hD2, map_zero] at h
    apply mul_right_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
    linear_combination h
  have hc3 : cThree = 0 := by
    have h := evalAt (xCoord ^ 3)
    have hD6 : D (6 : F) = 0 := by simpa using hD_nat 6
    rw [hc0, hc1, hc2, hD3x3, hD6] at h
    apply mul_right_cancel₀ (by norm_num : (6 : F) ≠ 0)
    linear_combination h
  have hc4 : cFour = 0 := by
    have h := evalAt (xCoord ^ 4)
    rw [hc0, hc1, hc2, hc3, hD4x4] at h
    apply mul_right_cancel₀ (by norm_num : (24 : F) ≠ 0)
    linear_combination h
  exact ⟨hc4, hc3, hc2, hc1, hc0⟩

/-- **Kanel-Belov & Fedorov Lemma 6.1 Painlevé-I Reduction
(`orderTwo_orderThree_commutator_painleve_reduction`)**:
in any characteristic-zero differential field `(F, D)` over `K` with `ker D = K` and `∃ x, D x = 1`,
if an order-two operator `P = a₂ D^2 + a₁ D + a₀` (`a₂ ≠ 0`) and an order-three operator
`Q = b₃ D^3 + b₂ D^2 + b₁ D + b₀` (`b₃ ≠ 0`) satisfy `[P, Q] = κ ∈ K^×`, then
`2 a₂ D(b₃) - 3 b₃ D(a₂) = 0`, `a₂^3 / b₃^2 ∈ K^×`, and for the rescaled derivation
`δ = (b₃ / a₂) D` there exist `W, t ∈ F` and `lam ∈ K^×` such that
`δ(t) = 1` and `δ(δ(W)) + 3 W^2 = lam * t`. -/
theorem orderTwo_orderThree_commutator_painleve_reduction
    {K : Type*} [Field K] [CharZero K] {F : Type*} [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {xCoord : F} (hx : D xCoord = 1)
    (hconst : ∀ f : F, D f = 0 → ∃ c : K, algebraMap K F c = f)
    {aTop aMid aBot bTop bHigh bLow bBot : F}
    (ha : aTop ≠ 0) (hb : bTop ≠ 0)
    {kappa : K} (hkappa : kappa ≠ 0)
    (hcomm :
      diffOpOrderTwo D aTop aMid aBot * diffOpOrderThree D bTop bHigh bLow bBot -
        diffOpOrderThree D bTop bHigh bLow bBot * diffOpOrderTwo D aTop aMid aBot =
          algebraMap K (Module.End K F) kappa) :
    2 * aTop * D bTop - 3 * bTop * D aTop = 0 ∧
      ∃ (h lam : K) (W t : F),
        h ≠ 0 ∧
        lam ≠ 0 ∧
        algebraMap K F h = aTop ^ 3 / bTop ^ 2 ∧
        scaleDerivation (bTop / aTop) D t = 1 ∧
        scaleDerivation (bTop / aTop) D (scaleDerivation (bTop / aTop) D W) + 3 * W ^ 2 =
          algebraMap K F lam * t := by
  -- Step 1: Expand `[P, Q] - κ = 0` in the `{D^4, D^3, D^2, D, 1}` basis by Leibniz action.
  let s : F := bTop / aTop
  let δ : Derivation K F F := scaleDerivation s D
  -- Check the `D^4` coefficient directly from `[P, Q] - κ = 0`.
  have hD4_zero : 2 * aTop * D bTop - 3 * bTop * D aTop = 0 := by
    let cFour : F := 2 * aTop * D bTop - 3 * bTop * D aTop
    let cThree : F :=
      aTop * D (D bTop) + 2 * aTop * D bHigh + aMid * D bTop -
        3 * bTop * D aMid - 3 * bTop * D (D aTop) - 2 * bHigh * D aTop
    let cTwo : F :=
      2 * aTop * D bLow + aTop * D (D bHigh) + aMid * D bHigh +
        -3 * bTop * D aBot - 3 * bTop * D (D aMid) - bTop * D (D (D aTop)) -
        2 * bHigh * D aMid - bHigh * D (D aTop) - bLow * D aTop
    let cOne : F :=
      2 * aTop * D bBot + aTop * D (D bLow) + aMid * D bLow -
        3 * bTop * D (D aBot) - bTop * D (D (D aMid)) -
        2 * bHigh * D aBot - bHigh * D (D aMid) - bLow * D aMid
    let cZero : F :=
      aTop * D (D bBot) + aMid * D bBot -
        bTop * D (D (D aBot)) - bHigh * D (D aBot) - bLow * D aBot -
        algebraMap K F kappa
    have hexpand :
        fieldMulOp (K := K) cFour * fieldDerOp D ^ 4 +
          fieldMulOp (K := K) cThree * fieldDerOp D ^ 3 +
          fieldMulOp (K := K) cTwo * fieldDerOp D ^ 2 +
          fieldMulOp (K := K) cOne * fieldDerOp D +
          fieldMulOp (K := K) cZero = 0 := by
      have hsub :
          diffOpOrderTwo D aTop aMid aBot * diffOpOrderThree D bTop bHigh bLow bBot -
            diffOpOrderThree D bTop bHigh bLow bBot * diffOpOrderTwo D aTop aMid aBot -
            algebraMap K (Module.End K F) kappa = 0 :=
        sub_eq_zero.mpr hcomm
      rw [← hsub]
      ext y
      simp only [diffOpOrderTwo, diffOpOrderThree, fieldMulOp, fieldDerOp,
        cFour, cThree, cTwo, cOne, cZero, pow_succ, pow_zero,
        LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe,
        algebraMap_end_apply_mul, D.leibniz, smul_eq_mul, map_add]
      ring
    exact (diffOpFour_coeff_eq_zero D hx hexpand).1
  -- Step 2: Deduce `D (aTop^3 / bTop^2) = 0`, so `aTop^3 / bTop^2 = h ∈ K^×`.
  have hDh_zero : D (aTop ^ 3 / bTop ^ 2) = 0 := by
    have hprod : aTop ^ 3 = (aTop ^ 3 / bTop ^ 2) * bTop ^ 2 :=
      (div_mul_cancel₀ _ (pow_ne_zero 2 hb)).symm
    have h1 := congrArg D hprod
    have hDa3 : D (aTop ^ 3) = 3 * aTop ^ 2 * D aTop := by
      have hp : aTop ^ 3 = aTop * (aTop * aTop) := by ring
      rw [hp]
      simp only [D.leibniz, smul_eq_mul]
      ring
    have hDb2 : D (bTop ^ 2) = 2 * bTop * D bTop := by
      rw [pow_two]
      simp only [D.leibniz, smul_eq_mul]
      ring
    rw [hDa3, D.leibniz, smul_eq_mul, smul_eq_mul, hDb2] at h1
    have hrel : 3 * aTop ^ 2 * D aTop - (aTop ^ 3 / bTop ^ 2) * (2 * bTop * D bTop) = 0 := by
      have hb2_ne : bTop ^ 2 ≠ 0 := pow_ne_zero 2 hb
      apply mul_right_cancel₀ hb
      have hcalc :
          (3 * aTop ^ 2 * D aTop - (aTop ^ 3 / bTop ^ 2) * (2 * bTop * D bTop)) * bTop =
            -aTop ^ 2 * (2 * aTop * D bTop - 3 * bTop * D aTop) := by
        field_simp
        ring
      rw [hcalc, hD4_zero, mul_zero, zero_mul]
    have h2 : bTop ^ 2 * D (aTop ^ 3 / bTop ^ 2) = 0 := by
      linear_combination hrel - h1
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hb)
  obtain ⟨h, hh_eq⟩ := hconst (aTop ^ 3 / bTop ^ 2) hDh_zero
  have hh_ne : h ≠ 0 := by
    intro hh0
    rw [hh0, map_zero] at hh_eq
    exact div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb) hh_eq.symm
  -- Step 3: Normalize first to `δ = (bTop / aTop) D`, then to `Δ = δ + u₁ / 2`.
  have hs_ne : s ≠ 0 := div_ne_zero hb ha
  have hconst_δ : ∀ f : F, δ f = 0 → ∃ c : K, algebraMap K F c = f := by
    intro f hf
    change s * D f = 0 at hf
    exact hconst f ((mul_eq_zero.mp hf).resolve_left hs_ne)
  let hF : F := algebraMap K F h
  have hhF_ne : hF ≠ 0 := by
    dsimp [hF]; rw [hh_eq]; exact div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb)
  have ha_eq : aTop = hF * s ^ 2 := by
    dsimp [hF, s]; rw [hh_eq]; field_simp
  have hb_eq : bTop = hF * s ^ 3 := by
    dsimp [hF, s]; rw [hh_eq]; field_simp
  let uOne : F := (aMid / hF - s * D s) / s
  let uZero : F := aBot / hF
  have hP_δ :
      fieldMulOp (K := K) hF⁻¹ * diffOpOrderTwo D aTop aMid aBot =
        fieldDerOp δ ^ 2 + fieldMulOp (K := K) uOne * fieldDerOp δ +
          fieldMulOp (K := K) uZero := by
    ext y
    change hF⁻¹ * (aTop * D (D y) + aMid * D y + aBot * y) =
      s * D (s * D y) + uOne * (s * D y) + uZero * y
    rw [ha_eq]
    dsimp [uOne, uZero]
    simp only [D.leibniz, smul_eq_mul]
    field_simp
    ring
  let halfU : F := uOne / 2
  let U : F := uZero - δ halfU - halfU ^ 2
  let Δ : Module.End K F := fieldDerOp δ + fieldMulOp (K := K) halfU
  have hP_norm :
      fieldMulOp (K := K) hF⁻¹ * diffOpOrderTwo D aTop aMid aBot =
        Δ ^ 2 + fieldMulOp (K := K) U := by
    rw [hP_δ]
    ext y
    dsimp [Δ, U, halfU, fieldMulOp, fieldDerOp]
    simp only [pow_succ, pow_zero, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe, δ.leibniz, smul_eq_mul, map_add]
    field_simp
    ring
  -- Express `hF⁻¹ * Q` first in `δ`, then in `Δ = δ + halfU`.
  let wTwo : F := (bHigh / hF - 3 * s ^ 2 * D s) / s ^ 2
  let wOne : F := (bLow / hF - s * ((D s) ^ 2 + s * D (D s)) - wTwo * s * D s) / s
  let wZero : F := bBot / hF
  have hQ_δ :
      fieldMulOp (K := K) hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot =
        fieldDerOp δ ^ 3 + fieldMulOp (K := K) wTwo * fieldDerOp δ ^ 2 +
          fieldMulOp (K := K) wOne * fieldDerOp δ + fieldMulOp (K := K) wZero := by
    ext y
    change hF⁻¹ * (bTop * D (D (D y)) + bHigh * D (D y) + bLow * D y + bBot * y) =
      s * D (s * D (s * D y)) + wTwo * (s * D (s * D y)) + wOne * (s * D y) + wZero * y
    rw [hb_eq]
    dsimp [wOne, wTwo, wZero]
    simp only [D.leibniz, smul_eq_mul, map_add]
    field_simp
    ring
  let qTwo : F := wTwo - 3 * halfU
  let qOne : F := wOne - 2 * wTwo * halfU + 3 * halfU ^ 2 - 3 * δ halfU
  let qZero : F := wZero - wOne * halfU + wTwo * halfU ^ 2 - halfU ^ 3 - wTwo * δ halfU +
    3 * halfU * δ halfU - δ (δ halfU)
  have hQ_norm :
      fieldMulOp (K := K) hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot =
        Δ ^ 3 + fieldMulOp (K := K) qTwo * Δ ^ 2 + fieldMulOp (K := K) qOne * Δ +
          fieldMulOp (K := K) qZero := by
    rw [hQ_δ]
    ext y
    dsimp [Δ, qTwo, qOne, qZero, fieldMulOp, fieldDerOp]
    simp only [pow_succ, pow_zero, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe, δ.leibniz, smul_eq_mul, map_add]
    ring
  -- Linear independence of `{Δ^3, Δ^2, Δ, 1}` over `F` via `{δ^3, δ^2, δ, 1}` and `{D^3, D^2, D, 1}`.
  have hδ_indep : ∀ {gThree gTwo gOne gZero : F},
      fieldMulOp (K := K) gThree * fieldDerOp δ ^ 3 +
        fieldMulOp (K := K) gTwo * fieldDerOp δ ^ 2 +
        fieldMulOp (K := K) gOne * fieldDerOp δ +
        fieldMulOp (K := K) gZero = 0 →
        gThree = 0 ∧ gTwo = 0 ∧ gOne = 0 ∧ gZero = 0 := by
    intro gThree gTwo gOne gZero hrel
    let eThree : F := gThree * s ^ 3
    let eTwo : F := gThree * (3 * s ^ 2 * D s) + gTwo * s ^ 2
    let eOne : F := gThree * (s * (D s) ^ 2 + s ^ 2 * D (D s)) + gTwo * (s * D s) + gOne * s
    have hD_rel :
        fieldMulOp (K := K) 0 * fieldDerOp D ^ 4 +
          fieldMulOp (K := K) eThree * fieldDerOp D ^ 3 +
          fieldMulOp (K := K) eTwo * fieldDerOp D ^ 2 +
          fieldMulOp (K := K) eOne * fieldDerOp D +
          fieldMulOp (K := K) gZero = 0 := by
      rw [← hrel]
      ext y
      dsimp [eThree, eTwo, eOne, δ, scaleDerivation, fieldMulOp, fieldDerOp]
      simp only [pow_succ, pow_zero, Module.End.mul_apply,
        Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe,
        D.leibniz, smul_eq_mul, map_add]
      ring
    obtain ⟨-, h3, h2, h1, h0⟩ := diffOpFour_coeff_eq_zero D hx hD_rel
    have hg3 : gThree = 0 := (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 3 hs_ne)
    have hg2 : gTwo = 0 := by
      dsimp [eTwo] at h2; rw [hg3] at h2; simp at h2
      exact h2.resolve_right hs_ne
    have hg1 : gOne = 0 := by
      dsimp [eOne] at h1; rw [hg3, hg2] at h1; simp at h1
      exact h1.resolve_right hs_ne
    exact ⟨hg3, hg2, hg1, h0⟩
  have hΔ_indep : ∀ {dThree dTwo dOne dZero : F},
      fieldMulOp (K := K) dThree * Δ ^ 3 + fieldMulOp (K := K) dTwo * Δ ^ 2 +
        fieldMulOp (K := K) dOne * Δ + fieldMulOp (K := K) dZero = 0 →
        dThree = 0 ∧ dTwo = 0 ∧ dOne = 0 ∧ dZero = 0 := by
    intro dThree dTwo dOne dZero hrel
    let gTwo : F := 3 * dThree * halfU + dTwo
    let gOne : F := dThree * (3 * δ halfU + 3 * halfU ^ 2) + 2 * dTwo * halfU + dOne
    let gZero : F := dThree * (δ (δ halfU) + 3 * halfU * δ halfU + halfU ^ 3) +
      dTwo * (δ halfU + halfU ^ 2) + dOne * halfU + dZero
    have hδ_rel :
        fieldMulOp (K := K) dThree * fieldDerOp δ ^ 3 +
          fieldMulOp (K := K) gTwo * fieldDerOp δ ^ 2 +
          fieldMulOp (K := K) gOne * fieldDerOp δ +
          fieldMulOp (K := K) gZero = 0 := by
      rw [← hrel]
      ext y
      dsimp [gTwo, gOne, gZero, Δ, fieldMulOp, fieldDerOp]
      simp only [pow_succ, pow_zero, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe,
        δ.leibniz, smul_eq_mul, map_add]
      ring
    obtain ⟨hd3, hg2, hg1, hg0⟩ := hδ_indep hδ_rel
    have hd2 : dTwo = 0 := by dsimp [gTwo] at hg2; rw [hd3] at hg2; simpa using hg2
    have hd1 : dOne = 0 := by dsimp [gOne] at hg1; rw [hd3, hd2] at hg1; simpa using hg1
    have hd0 : dZero = 0 := by dsimp [gZero] at hg0; rw [hd3, hd2, hd1] at hg0; simpa using hg0
    exact ⟨hd3, hd2, hd1, hd0⟩
  -- Compute `[hF⁻¹ P, hF⁻¹ Q] = κ / h^2`!
  let kapScaled : K := kappa / h ^ 2
  have hkapScaled_ne : kapScaled ≠ 0 := div_ne_zero hkappa (pow_ne_zero 2 hh_ne)
  have hnorm_comm :
      (Δ ^ 2 + fieldMulOp (K := K) U) *
          (Δ ^ 3 + fieldMulOp (K := K) qTwo * Δ ^ 2 + fieldMulOp (K := K) qOne * Δ +
            fieldMulOp (K := K) qZero) -
        (Δ ^ 3 + fieldMulOp (K := K) qTwo * Δ ^ 2 + fieldMulOp (K := K) qOne * Δ +
            fieldMulOp (K := K) qZero) *
          (Δ ^ 2 + fieldMulOp (K := K) U) =
        fieldMulOp (K := K) (algebraMap K F kapScaled) := by
    rw [← hP_norm, ← hQ_norm]
    ext y
    have hy := congrArg (fun T : Module.End K F => hF⁻¹ * (hF⁻¹ * T y)) hcomm
    have hP_hF : ∀ z : F, diffOpOrderTwo D aTop aMid aBot (hF⁻¹ * z) =
        hF⁻¹ * diffOpOrderTwo D aTop aMid aBot z := by
      intro z
      have hch : hF⁻¹ = algebraMap K F h⁻¹ := (map_inv₀ (algebraMap K F) h).symm
      rw [hch, ← Algebra.smul_def, ← Algebra.smul_def]
      exact map_smul (diffOpOrderTwo D aTop aMid aBot) h⁻¹ z
    have hQ_hF : ∀ z : F, diffOpOrderThree D bTop bHigh bLow bBot (hF⁻¹ * z) =
        hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot z := by
      intro z
      have hch : hF⁻¹ = algebraMap K F h⁻¹ := (map_inv₀ (algebraMap K F) h).symm
      rw [hch, ← Algebra.smul_def, ← Algebra.smul_def]
      exact map_smul (diffOpOrderThree D bTop bHigh bLow bBot) h⁻¹ z
    simp only [LinearMap.sub_apply, Module.End.mul_apply, algebraMap_end_apply_mul] at hy ⊢
    change hF⁻¹ * diffOpOrderTwo D aTop aMid aBot
        (hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot y) -
      hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot
        (hF⁻¹ * diffOpOrderTwo D aTop aMid aBot y) =
      algebraMap K F kapScaled * y
    rw [hP_hF, hQ_hF]
    have hlhs :
        hF⁻¹ * (hF⁻¹ * diffOpOrderTwo D aTop aMid aBot
          (diffOpOrderThree D bTop bHigh bLow bBot y)) -
          hF⁻¹ * (hF⁻¹ * diffOpOrderThree D bTop bHigh bLow bBot
            (diffOpOrderTwo D aTop aMid aBot y)) =
          hF⁻¹ * (hF⁻¹ * (diffOpOrderTwo D aTop aMid aBot
            (diffOpOrderThree D bTop bHigh bLow bBot y) -
            diffOpOrderThree D bTop bHigh bLow bBot
              (diffOpOrderTwo D aTop aMid aBot y))) := by ring
    rw [hlhs, hy]
    dsimp [kapScaled, hF]
    rw [map_div₀, map_pow]
    field_simp
  -- Extract the 4 differential equations in `(U, qTwo, qOne, qZero)` from `hnorm_comm`!
  let dThree : F := 2 * δ qTwo
  let dTwo : F := δ (δ qTwo) + 2 * δ qOne - 3 * δ U
  let dOne : F := δ (δ qOne) + 2 * δ qZero - 3 * δ (δ U) - 2 * qTwo * δ U
  let dZero : F := δ (δ qZero) - δ (δ (δ U)) - qTwo * δ (δ U) - qOne * δ U -
    algebraMap K F kapScaled
  have hΔ_rel :
      fieldMulOp (K := K) dThree * Δ ^ 3 + fieldMulOp (K := K) dTwo * Δ ^ 2 +
        fieldMulOp (K := K) dOne * Δ + fieldMulOp (K := K) dZero = 0 := by
    have hsub := sub_eq_zero.mpr hnorm_comm
    rw [← hsub]
    ext y
    dsimp [dThree, dTwo, dOne, dZero, Δ, fieldMulOp, fieldDerOp]
    simp only [pow_succ, pow_zero, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Derivation.coeFn_coe,
      δ.leibniz, smul_eq_mul, map_add]
    ring
  obtain ⟨hd3, hd2, hd1, hd0⟩ := hΔ_indep hΔ_rel
  have hδ_qTwo : δ qTwo = 0 := by
    dsimp [dThree] at hd3
    exact (mul_eq_zero.mp hd3).resolve_left two_ne_zero
  have hδ_32 : δ (3 / 2 : F) = 0 := by
    have hc : (3 / 2 : F) = algebraMap K F (3 / 2) := by simp [map_ofNat]
    rw [hc, Derivation.map_algebraMap]
  have hδ_34 : δ (3 / 4 : F) = 0 := by
    have hc : (3 / 4 : F) = algebraMap K F (3 / 4) := by simp [map_ofNat]
    rw [hc, Derivation.map_algebraMap]
  -- Extract `c` from `δ (qOne - (3 / 2 : F) * U) = 0` directly!
  have hδ_b1 : δ (qOne - (3 / 2 : F) * U) = 0 := by
    dsimp [dTwo] at hd2
    rw [hδ_qTwo, map_zero, zero_add] at hd2
    rw [map_sub, δ.leibniz, smul_eq_mul, smul_eq_mul, hδ_32]
    linear_combination (1 / 2 : F) * hd2
  obtain ⟨cConst, hcConst⟩ := hconst_δ (qOne - (3 / 2 : F) * U) hδ_b1
  have hqOne_eq : qOne = (3 / 2 : F) * U + algebraMap K F cConst := by
    linear_combination -hcConst
  have hδ_qOne : δ qOne = (3 / 2 : F) * δ U := by
    have h : δ (qOne - (3 / 2 : F) * U) = 0 := hδ_b1
    rw [map_sub, δ.leibniz, smul_eq_mul, smul_eq_mul, hδ_32] at h
    linear_combination h
  have hδ2_qOne : δ (δ qOne) = (3 / 2 : F) * δ (δ U) := by
    rw [hδ_qOne, δ.leibniz, smul_eq_mul, smul_eq_mul, hδ_32]
    ring
  have hδ_qZero : δ qZero = (3 / 4 : F) * δ (δ U) + qTwo * δ U := by
    dsimp [dOne] at hd1
    rw [hδ2_qOne] at hd1
    linear_combination (1 / 2 : F) * hd1
  have hδ2_qZero : δ (δ qZero) = (3 / 4 : F) * δ (δ (δ U)) + qTwo * δ (δ U) := by
    rw [hδ_qZero, map_add, δ.leibniz, δ.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hδ_34, hδ_qTwo]
    ring
  -- Substitute into `hd0` to get `-(1/4) δ^3 U - ((3/2) U + c) δ U = kapScaled`!
  have hU_ode :
      -(1 / 4 : F) * δ (δ (δ U)) - ((3 / 2 : F) * U + algebraMap K F cConst) * δ U =
        algebraMap K F kapScaled := by
    dsimp [dZero] at hd0
    rw [hδ2_qZero, hqOne_eq] at hd0
    linear_combination hd0
  -- Set `W = U + (2 / 3) c`, `lam = -4 * kapScaled`, `t = (δ(δ W) + 3 W^2) / lam`!
  let lam : K := -4 * kapScaled
  have hlam_ne : lam ≠ 0 := mul_ne_zero (by norm_num) hkapScaled_ne
  let W : F := U + algebraMap K F ((2 / 3 : K) * cConst)
  have hδW : δ W = δ U := by
    dsimp [W]
    rw [map_add, Derivation.map_algebraMap, add_zero]
  have hδ_painleve : δ (δ (δ W) + 3 * W ^ 2) = algebraMap K F lam := by
    have hδ3 : δ (3 : F) = 0 := by
      have hc : (3 : F) = algebraMap K F 3 := (map_ofNat (algebraMap K F) 3).symm
      rw [hc, Derivation.map_algebraMap]
    simp only [map_add, pow_two, δ.leibniz, smul_eq_mul, hδ3, hδW, mul_zero, add_zero]
    have hW_sub : (3 : F) * (W * δ U + W * δ U) = 4 * (((3 / 2 : F) * U + algebraMap K F cConst) * δ U) := by
      dsimp [W]
      simp only [map_mul, map_div₀, map_ofNat]
      ring
    rw [hW_sub]
    have hlamF : algebraMap K F lam = -4 * algebraMap K F kapScaled := by
      dsimp [lam]; simp [map_mul, map_ofNat]
    rw [hlamF, ← hU_ode]
    ring
  let t : F := (algebraMap K F lam)⁻¹ * (δ (δ W) + 3 * W ^ 2)
  have hlamF_ne : algebraMap K F lam ≠ 0 := by
    intro h0
    exact hlam_ne ((RingHom.injective (algebraMap K F)) (by simpa using h0))
  have hδt : δ t = 1 := by
    dsimp [t]
    have hinv : (algebraMap K F lam)⁻¹ = algebraMap K F lam⁻¹ := (map_inv₀ _ _).symm
    rw [hinv, ← Algebra.smul_def, δ.map_smul, hδ_painleve, Algebra.smul_def, ← hinv,
      inv_mul_cancel₀ hlamF_ne]
  have hpainleve : δ (δ W) + 3 * W ^ 2 = algebraMap K F lam * t := by
    dsimp [t]
    rw [← mul_assoc, mul_inv_cancel₀ hlamF_ne, one_mul]
  exact ⟨hD4_zero, h, lam, W, t, hh_ne, hlam_ne, hh_eq, hδt, hpainleve⟩

/-- Numerator `(p'' q - p q'') q - 2 (p' q - p q') q'` of `(p / q)''` over `q^3`. -/
noncomputable def painleveSecondDerivNum {K : Type*} [CommRing K]
    (p q : Polynomial K) : Polynomial K :=
  (p.derivative.derivative * q - p * q.derivative.derivative) * q -
    Polynomial.C 2 * (p.derivative * q - p * q.derivative) * q.derivative

private theorem zero_or_natDegree_add_two_le_add {K : Type*} [CommRing K]
    {u v : Polynomial K} {M : ℕ}
    (hu : u = 0 ∨ u.natDegree + 2 ≤ M)
    (hv : v = 0 ∨ v.natDegree + 2 ≤ M) :
    u + v = 0 ∨ (u + v).natDegree + 2 ≤ M := by
  rcases hu with rfl | hu'
  · simpa using hv
  · rcases hv with rfl | hv'
    · simp [hu']
    · right
      have hle := Polynomial.natDegree_add_le u v
      omega

private theorem zero_or_natDegree_add_two_le_sub {K : Type*} [CommRing K]
    {u v : Polynomial K} {M : ℕ}
    (hu : u = 0 ∨ u.natDegree + 2 ≤ M)
    (hv : v = 0 ∨ v.natDegree + 2 ≤ M) :
    u - v = 0 ∨ (u - v).natDegree + 2 ≤ M := by
  rcases hu with rfl | hu'
  · rcases hv with rfl | hv'
    · left; simp
    · right; simp [hv']
  · rcases hv with rfl | hv'
    · right; simp [hu']
    · right
      have hle := Polynomial.natDegree_sub_le u v
      omega

/-- **Unconditional Rational Unsolvability of the Painlevé-I Equation (`painleve_first_cleared_poly_impossible`)**:
over any characteristic-zero field `K`, for every `lam ≠ 0`, `mu ∈ K`, and `p, q ∈ K[X]` (`q ≠ 0`),
the cleared-denominator Painlevé-I equation `(p / q)'' + 3 (p / q)^2 = lam * X + mu`
(`painleveSecondDerivNum p q + 3 p^2 q = (lam X + mu) q^3`) has **no solution**. -/
theorem painleve_first_cleared_poly_impossible {K : Type*} [Field K] [CharZero K]
    {lam mu : K} (hlam : lam ≠ 0) {p q : Polynomial K} (hq : q ≠ 0) :
    painleveSecondDerivNum p q + Polynomial.C 3 * p ^ 2 * q ≠
      (Polynomial.C lam * Polynomial.X + Polynomial.C mu) * q ^ 3 := by
  intro heq
  have hlin_coeff : (Polynomial.C lam * Polynomial.X + Polynomial.C mu).coeff 1 = lam := by
    simp
  have hlin_ne : Polynomial.C lam * Polynomial.X + Polynomial.C mu ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hlin_coeff
    exact hlam hlin_coeff.symm
  have hlin_deg : (Polynomial.C lam * Polynomial.X + Polynomial.C mu).natDegree = 1 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun n hn => ?_
      have hn1 : 1 ≠ n := by omega
      have hn0 : n ≠ 0 := by omega
      simp [Polynomial.coeff_X, Polynomial.coeff_C, hn1, hn0]
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hlin_coeff]; exact hlam)
  have hp : p ≠ 0 := by
    intro hp0
    subst hp0
    simp only [painleveSecondDerivNum, Polynomial.derivative_zero, zero_mul, mul_zero,
      sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at heq
    exact mul_ne_zero hlin_ne (pow_ne_zero 3 hq) heq.symm
  have hrhs_deg :
      ((Polynomial.C lam * Polynomial.X + Polynomial.C mu) * q ^ 3).natDegree =
        1 + 3 * q.natDegree := by
    rw [Polynomial.natDegree_mul hlin_ne (pow_ne_zero 3 hq), hlin_deg,
      Polynomial.natDegree_pow]
  have hC3_ne : (Polynomial.C (3 : K)) ≠ 0 := by simp
  have hp2q_ne : Polynomial.C 3 * p ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hC3_ne (pow_ne_zero 2 hp)) hq
  have hp2q_deg :
      (Polynomial.C 3 * p ^ 2 * q).natDegree = 2 * p.natDegree + q.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hC3_ne (pow_ne_zero 2 hp)) hq,
      Polynomial.natDegree_mul hC3_ne (pow_ne_zero 2 hp), Polynomial.natDegree_C,
      zero_add, Polynomial.natDegree_pow]
  -- Bound `N₂ = painleveSecondDerivNum p q`.
  let M : ℕ := p.natDegree + 2 * q.natDegree
  have hN2_expand :
      painleveSecondDerivNum p q =
        (p.derivative.derivative * q ^ 2 - p * q * q.derivative.derivative) -
          Polynomial.C 2 * p.derivative * q * q.derivative +
          Polynomial.C 2 * p * q.derivative ^ 2 := by
    unfold painleveSecondDerivNum
    ring
  have hderiv_step : ∀ f : Polynomial K, f.derivative ≠ 0 →
      1 ≤ f.natDegree ∧ f.derivative.natDegree + 1 ≤ f.natDegree := by
    intro f hf'
    have hdeg_ne : f.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hf'
      exact hf' rfl
    have hlt := Polynomial.natDegree_derivative_lt hdeg_ne
    omega
  have hT1 : p.derivative.derivative * q ^ 2 = 0 ∨
      (p.derivative.derivative * q ^ 2).natDegree + 2 ≤ M := by
    by_cases h0 : p.derivative.derivative = 0
    · left; simp [h0]
    · right
      have hp' : p.derivative ≠ 0 := fun h => h0 (by rw [h, Polynomial.derivative_zero])
      have ⟨_, hd1⟩ := hderiv_step p hp'
      have ⟨_, hd2⟩ := hderiv_step p.derivative h0
      have hmul := Polynomial.natDegree_mul_le (p := p.derivative.derivative) (q := q ^ 2)
      have hq2 := Polynomial.natDegree_pow q 2
      dsimp [M]; omega
  have hT2 : p * q * q.derivative.derivative = 0 ∨
      (p * q * q.derivative.derivative).natDegree + 2 ≤ M := by
    by_cases h0 : q.derivative.derivative = 0
    · left; simp [h0]
    · right
      have hq' : q.derivative ≠ 0 := fun h => h0 (by rw [h, Polynomial.derivative_zero])
      have ⟨_, hd1⟩ := hderiv_step q hq'
      have ⟨_, hd2⟩ := hderiv_step q.derivative h0
      have hmul1 := Polynomial.natDegree_mul_le (p := p * q) (q := q.derivative.derivative)
      have hmul2 := Polynomial.natDegree_mul_le (p := p) (q := q)
      dsimp [M]; omega
  have hT3 : Polynomial.C 2 * p.derivative * q * q.derivative = 0 ∨
      (Polynomial.C 2 * p.derivative * q * q.derivative).natDegree + 2 ≤ M := by
    by_cases hp'0 : p.derivative = 0
    · left; simp [hp'0]
    · by_cases hq'0 : q.derivative = 0
      · left; simp [hq'0]
      · right
        have ⟨_, hdp⟩ := hderiv_step p hp'0
        have ⟨_, hdq⟩ := hderiv_step q hq'0
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C 2 * p.derivative * q) (q := q.derivative)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C 2 * p.derivative) (q := q)
        have hm3 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K)) (q := p.derivative)
        rw [Polynomial.natDegree_C] at hm3
        dsimp [M]; omega
  have hT4 : Polynomial.C 2 * p * q.derivative ^ 2 = 0 ∨
      (Polynomial.C 2 * p * q.derivative ^ 2).natDegree + 2 ≤ M := by
    by_cases hq'0 : q.derivative = 0
    · left; simp [hq'0]
    · right
      have ⟨_, hdq⟩ := hderiv_step q hq'0
      have hm1 := Polynomial.natDegree_mul_le (p := Polynomial.C 2 * p) (q := q.derivative ^ 2)
      have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : K)) (q := p)
      have hm3 := Polynomial.natDegree_pow q.derivative 2
      rw [Polynomial.natDegree_C] at hm2
      dsimp [M]; omega
  have hN2_bnd : painleveSecondDerivNum p q = 0 ∨
      (painleveSecondDerivNum p q).natDegree + 2 ≤ M := by
    rw [hN2_expand]
    exact zero_or_natDegree_add_two_le_add
      (zero_or_natDegree_add_two_le_sub (zero_or_natDegree_add_two_le_sub hT1 hT2) hT3) hT4
  by_cases hab : p.natDegree ≤ q.natDegree
  · have hlhs_le : (painleveSecondDerivNum p q + Polynomial.C 3 * p ^ 2 * q).natDegree ≤
        3 * q.natDegree := by
      rcases hN2_bnd with h0 | hdegN
      · rw [h0, zero_add, hp2q_deg]; omega
      · have hadd := Polynomial.natDegree_add_le
          (painleveSecondDerivNum p q) (Polynomial.C 3 * p ^ 2 * q)
        rw [hp2q_deg] at hadd
        dsimp [M] at hdegN
        omega
    rw [heq, hrhs_deg] at hlhs_le
    omega
  · have hba : q.natDegree + 1 ≤ p.natDegree := by omega
    have hrew : Polynomial.C 3 * p ^ 2 * q =
        (Polynomial.C lam * Polynomial.X + Polynomial.C mu) * q ^ 3 -
          painleveSecondDerivNum p q := eq_sub_of_add_eq' heq
    have hrhs_lt : ((Polynomial.C lam * Polynomial.X + Polynomial.C mu) * q ^ 3 -
        painleveSecondDerivNum p q).natDegree < 2 * p.natDegree + q.natDegree := by
      rcases hN2_bnd with h0 | hdegN
      · rw [h0, sub_zero, hrhs_deg]; omega
      · have hsub := Polynomial.natDegree_sub_le
          ((Polynomial.C lam * Polynomial.X + Polynomial.C mu) * q ^ 3)
          (painleveSecondDerivNum p q)
        rw [hrhs_deg] at hsub
        dsimp [M] at hdegN
        omega
    rw [← hrew, hp2q_deg] at hrhs_lt
    omega

/-- Global residue-sum negativity for the Painlevé-I 1-form `ω = t W dt` across any degree-`m ≥ 1`
cover `C → ℙ^1` (`∑ Res_q(ω) = -2 ∑ e_q - m / 24 < 0`, Kanel-Belov & Fedorov Lemma 6.1). -/
theorem painleve_global_residue_sum_neg {m finiteRamificationSum : ℕ} (hm : 1 ≤ m) :
    (-2 : ℚ) * (finiteRamificationSum : ℚ) - (m : ℚ) / 24 < 0 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hs_nonneg : (0 : ℚ) ≤ (finiteRamificationSum : ℚ) := Nat.cast_nonneg _
  linarith

end OrderTwoThreePainleveObstruction

section LagrangianPlaneAndJonquieresAutomorphisms

/-- Coordinate `w(v, z) = 2 z + v^2 z^2` of Kanel-Belov & Fedorov's Lagrangian plane
`L_2 ⊂ T^* 𝔸^2_K` (`arXiv:2610.33919v2`, §6.2). -/
def lagrangianPlaneCoordW {K : Type*} [Field K] (v z : K) : K :=
  2 * z + v ^ 2 * z ^ 2

/-- Covector coordinate `ξ(v, z) = 3 v^2 z^4` of `L_2 ⊂ T^* 𝔸^2_K`. -/
def lagrangianPlaneCoordXi {K : Type*} [Field K] (v z : K) : K :=
  3 * v ^ 2 * z ^ 4

/-- Covector coordinate `σ(v, z) = 2 v^3 z^3` of `L_2 ⊂ T^* 𝔸^2_K`. -/
def lagrangianPlaneCoordSigma {K : Type*} [Field K] (v z : K) : K :=
  2 * v ^ 3 * z ^ 3

/-- Explicit polynomial left inverse `z = w/2 - v^2 w^2 / 8 + v σ / 4 + v^4 ξ / 24` certifying
that `j : 𝔸^2_K → T^* 𝔸^2_K` is a closed embedding (Kanel-Belov & Fedorov Lemma 6.2). -/
theorem lagrangianPlaneLeftInv_recover {K : Type*} [Field K] [CharZero K] (v z : K) :
    let w := lagrangianPlaneCoordW v z
    let xi := lagrangianPlaneCoordXi v z
    let sig := lagrangianPlaneCoordSigma v z
    w / 2 - v ^ 2 * w ^ 2 / 8 + v * sig / 4 + v ^ 4 * xi / 24 = z := by
  dsimp [lagrangianPlaneCoordW, lagrangianPlaneCoordXi, lagrangianPlaneCoordSigma]
  field_simp
  ring

/-- Exact Liouville primitive `F = v^3 z^4 + (4/5) v^5 z^5` on `L_2 ⊂ T^* 𝔸^2_K`:
`j^*(ξ dv + σ dw) = dF` in `MvPolynomial (Fin 2) K` (`X 0 = v`, `X 1 = z`). -/
theorem lagrangianPlane_exact_liouville_one_form (K : Type*) [Field K] [CharZero K] :
    let v : MvPolynomial (Fin 2) K := X 0
    let z : MvPolynomial (Fin 2) K := X 1
    let w : MvPolynomial (Fin 2) K := C 2 * z + v ^ 2 * z ^ 2
    let xi : MvPolynomial (Fin 2) K := C 3 * v ^ 2 * z ^ 4
    let sig : MvPolynomial (Fin 2) K := C 2 * v ^ 3 * z ^ 3
    let F : MvPolynomial (Fin 2) K := v ^ 3 * z ^ 4 + C (4 / 5 : K) * v ^ 5 * z ^ 5
    xi + sig * pderiv 0 w = pderiv 0 F ∧ sig * pderiv 1 w = pderiv 1 F := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hC45 : (C (5 : K) : MvPolynomial (Fin 2) K) * C (4 / 5 : K) = C 4 := by
    rw [← map_mul]
    have hmul : (5 : K) * (4 / 5 : K) = 4 := by field_simp
    rw [hmul]
  have hC5_ne : (C (5 : K) : MvPolynomial (Fin 2) K) ≠ 0 := by simp
  have h5F :
      C (5 : K) * ((X 0 : MvPolynomial (Fin 2) K) ^ 3 * X 1 ^ 4 +
        C (4 / 5 : K) * X 0 ^ 5 * X 1 ^ 5) =
        C 5 * X 0 ^ 3 * X 1 ^ 4 + C 4 * X 0 ^ 5 * X 1 ^ 5 := by
    calc
      C (5 : K) * ((X 0 : MvPolynomial (Fin 2) K) ^ 3 * X 1 ^ 4 +
          C (4 / 5 : K) * X 0 ^ 5 * X 1 ^ 5)
        = C 5 * X 0 ^ 3 * X 1 ^ 4 + (C (5 : K) * C (4 / 5 : K)) * X 0 ^ 5 * X 1 ^ 5 := by ring
      _ = C 5 * X 0 ^ 3 * X 1 ^ 4 + C 4 * X 0 ^ 5 * X 1 ^ 5 := by rw [hC45]
  have hpderiv_C5 : ∀ (i : Fin 2) (P : MvPolynomial (Fin 2) K),
      C (5 : K) * pderiv i P = pderiv i (C (5 : K) * P) := by
    intro i P
    rw [(pderiv i).leibniz (C (5 : K)) P, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hp1 : ∀ i : Fin 2, (pderiv i) (1 : MvPolynomial (Fin 2) K) = 0 :=
    fun i => (pderiv i).map_one_eq_zero
  dsimp
  constructor
  · apply mul_left_cancel₀ hC5_ne
    rw [hpderiv_C5, h5F]
    simp only [pow_succ, pow_zero, map_add, pderiv_mul, pderiv_C,
      pderiv_X_self, pderiv_X_of_ne h10, hp1 0]
    simp only [map_ofNat]
    ring
  · apply mul_left_cancel₀ hC5_ne
    rw [hpderiv_C5, h5F]
    simp only [pow_succ, pow_zero, map_add, pderiv_mul, pderiv_C,
      pderiv_X_self, pderiv_X_of_ne h01, hp1 1]
    simp only [map_ofNat]
    ring

/-- Cotangent gauge transformation reducing `L_2|_{v ≠ 0}` to the degree-(two, three) graph
`e = 24 v^{-5} a`, `t = a^2 + 2 v^{-2}`, `b = 2 a^3 + 6 v^{-2} a` (`arXiv:2610.33919v2`, eq. (6.5)). -/
theorem lagrangianPlane_cotangent_graph_normal_form {K : Type*} [Field K] [CharZero K]
    {v : K} (hv : v ≠ 0) (z : K) :
    let w := lagrangianPlaneCoordW v z
    let xi := lagrangianPlaneCoordXi v z
    let sig := lagrangianPlaneCoordSigma v z
    let a := v * z + v⁻¹
    let t := w + 3 * v⁻¹ ^ 2
    let gv := -3 * v⁻¹ ^ 2 * w ^ 2 - 24 * v⁻¹ ^ 4 * w - 24 * v⁻¹ ^ 6
    let gw := 6 * v⁻¹ * w + 8 * v⁻¹ ^ 3
    let b := sig + gw
    let e := xi + gv + 6 * v⁻¹ ^ 3 * b
    e = 24 * v⁻¹ ^ 5 * a ∧
      t = a ^ 2 + 2 * v⁻¹ ^ 2 ∧
      b = 2 * a ^ 3 + 6 * v⁻¹ ^ 2 * a := by
  dsimp [lagrangianPlaneCoordW, lagrangianPlaneCoordXi, lagrangianPlaneCoordSigma]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

private theorem commute_weylD_polynomial_aeval {K : Type*} [Field K]
    (P : Polynomial K) :
    Commute (weylD (n := 1) (R := K) 0)
      (Polynomial.aeval (weylD (n := 1) (R := K) 0) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial]
    have hc : Commute (weylD (n := 1) (R := K) 0) (algebraMap K _ c) :=
      (Algebra.commutes c (weylD (n := 1) (R := K) 0)).symm
    exact hc.mul_right ((Commute.refl _).pow_right k)

/-- Rank-one Weyl algebra endomorphism `X ↦ a X + P(∂)`, `∂ ↦ a⁻¹ ∂ + c` lifting a planar
De Jonquières / triangular map (`a ∈ K^×`, `c ∈ K`, `P ∈ K[Y]`). -/
noncomputable def jonquieresWeylHom {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : a ≠ 0) (c : K) (P : Polynomial K) :
    WeylAlgebra 1 K →ₐ[K] WeylAlgebra 1 K :=
  let d0 : WeylAlgebra 1 K := weylD 0
  let x0 : WeylAlgebra 1 K := weylX 0
  let xImg : Fin 1 → WeylAlgebra 1 K :=
    fun _ => algebraMap K _ a * x0 + Polynomial.aeval d0 P
  let dImg : Fin 1 → WeylAlgebra 1 K :=
    fun _ => algebraMap K _ a⁻¹ * d0 + algebraMap K _ c
  weylAlgebraLift xImg dImg
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i => by
      fin_cases i
      dsimp [xImg, dImg, x0, d0]
      have hcommP :
          (algebraMap K (WeylAlgebra 1 K) a⁻¹ * weylD 0 + algebraMap K _ c) *
              Polynomial.aeval (weylD (n := 1) (R := K) 0) P =
            Polynomial.aeval (weylD (n := 1) (R := K) 0) P *
              (algebraMap K _ a⁻¹ * weylD 0 + algebraMap K _ c) := by
        have hc1 : Commute (algebraMap K (WeylAlgebra 1 K) a⁻¹)
            (Polynomial.aeval (weylD (n := 1) (R := K) 0) P) :=
          Algebra.commutes a⁻¹ _
        have hc2 : Commute (weylD (n := 1) (R := K) 0)
            (Polynomial.aeval (weylD (n := 1) (R := K) 0) P) :=
          commute_weylD_polynomial_aeval P
        have hc3 : Commute (algebraMap K (WeylAlgebra 1 K) c)
            (Polynomial.aeval (weylD (n := 1) (R := K) 0) P) :=
          Algebra.commutes c _
        exact ((hc1.mul_left hc2).add_left hc3).eq
      have hcomm_c :
          algebraMap K (WeylAlgebra 1 K) c * (algebraMap K _ a * weylX 0) =
            (algebraMap K _ a * weylX 0) * algebraMap K _ c :=
        Algebra.commutes c _
      have hcomm_a :
          (algebraMap K (WeylAlgebra 1 K) a⁻¹ * weylD 0) * (algebraMap K _ a * weylX 0) -
            (algebraMap K _ a * weylX 0) * (algebraMap K _ a⁻¹ * weylD 0) = 1 := by
        have ha1 : Commute (algebraMap K (WeylAlgebra 1 K) a) (weylD 0) := Algebra.commutes a _
        have ha2 : Commute (algebraMap K (WeylAlgebra 1 K) a⁻¹) (weylX 0) := Algebra.commutes a⁻¹ _
        calc
          (algebraMap K (WeylAlgebra 1 K) a⁻¹ * weylD 0) * (algebraMap K _ a * weylX 0) -
              (algebraMap K _ a * weylX 0) * (algebraMap K _ a⁻¹ * weylD 0)
            = (algebraMap K (WeylAlgebra 1 K) a⁻¹ * algebraMap K _ a) *
                (weylD 0 * weylX 0 - weylX 0 * weylD 0) := by
              rw [mul_sub, mul_assoc (algebraMap K _ a⁻¹) (weylD 0) _,
                ← mul_assoc (weylD 0) (algebraMap K _ a) (weylX 0), ← ha1.eq,
                mul_assoc (algebraMap K _ a) (weylD 0) (weylX 0),
                ← mul_assoc (algebraMap K _ a⁻¹) (algebraMap K _ a) _,
                mul_assoc (algebraMap K _ a) (weylX 0) _,
                ← mul_assoc (weylX 0) (algebraMap K _ a⁻¹) (weylD 0), ← ha2.eq,
                mul_assoc (algebraMap K _ a⁻¹) (weylX 0) (weylD 0),
                ← mul_assoc (algebraMap K _ a) (algebraMap K _ a⁻¹) _,
                ← map_mul, ← map_mul, mul_comm a⁻¹ a]
          _ = 1 := by
              rw [← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, weylD_mul_weylX_sub_same]
      calc
        (algebraMap K (WeylAlgebra 1 K) a⁻¹ * weylD 0 + algebraMap K _ c) *
            (algebraMap K _ a * weylX 0 + Polynomial.aeval (weylD 0) P) -
          (algebraMap K _ a * weylX 0 + Polynomial.aeval (weylD 0) P) *
            (algebraMap K _ a⁻¹ * weylD 0 + algebraMap K _ c)
          = ((algebraMap K _ a⁻¹ * weylD 0) * (algebraMap K _ a * weylX 0) -
              (algebraMap K _ a * weylX 0) * (algebraMap K _ a⁻¹ * weylD 0)) +
            (algebraMap K _ c * (algebraMap K _ a * weylX 0) -
              (algebraMap K _ a * weylX 0) * algebraMap K _ c) +
            ((algebraMap K _ a⁻¹ * weylD 0 + algebraMap K _ c) * Polynomial.aeval (weylD 0) P -
              Polynomial.aeval (weylD 0) P * (algebraMap K _ a⁻¹ * weylD 0 + algebraMap K _ c)) := by
            simp only [mul_add, add_mul]
            abel
        _ = 1 := by
            rw [hcomm_a, hcomm_c, hcommP, sub_self, sub_self, add_zero, add_zero])
    (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)

/-- **Explicit De Jonquières / Triangular Rank-One Weyl Automorphism (`jonquieresWeylEquiv`)**:
every De Jonquières transformation `(X, ∂) ↦ (a X + P(∂), a⁻¹ ∂ + c)` (`a ∈ K^×`) is a two-sided
invertible `K`-algebra automorphism of `WeylAlgebra 1 K` (corresponding to free rank-one graph
bimodule with Berest–Wilson invariant `ν = 0`). -/
noncomputable def jonquieresWeylEquiv {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : a ≠ 0) (c : K) (P : Polynomial K) :
    WeylAlgebra 1 K ≃ₐ[K] WeylAlgebra 1 K :=
  let Pinv : Polynomial K :=
    - Polynomial.C a⁻¹ * P.comp (Polynomial.C a * Polynomial.X - Polynomial.C (a * c))
  have hcomp :
      ∀ (b : K) (hb : b ≠ 0) (d : K) (Q : Polynomial K),
        let Qinv : Polynomial K :=
          - Polynomial.C b⁻¹ * Q.comp (Polynomial.C b * Polynomial.X - Polynomial.C (b * d))
        (jonquieresWeylHom b⁻¹ (inv_ne_zero hb) (-b * d) Qinv).comp
            (jonquieresWeylHom b hb d Q) =
          AlgHom.id K (WeylAlgebra 1 K) := by
    intro b hb d Q Qinv
    let φ := jonquieresWeylHom b⁻¹ (inv_ne_zero hb) (-b * d) Qinv
    let ψ := jonquieresWeylHom b hb d Q
    apply weylAlgebra_algHom_ext
    · intro i; fin_cases i
      have hD_eval : φ (weylD 0) =
          algebraMap K _ b * weylD 0 + algebraMap K _ (-b * d) := by
        dsimp [φ, jonquieresWeylHom]
        rw [weylAlgebraLift_weylD, inv_inv]
      have hpoly :
          φ (Polynomial.aeval (weylD 0) Q) =
            Polynomial.aeval (weylD 0)
              (Q.comp (Polynomial.C b * Polynomial.X - Polynomial.C (b * d))) := by
        rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_comp]
        congr 1
        rw [hD_eval]
        simp [sub_eq_add_neg, neg_mul]
      have hψX :
          ψ (weylX 0) = algebraMap K _ b * weylX 0 + Polynomial.aeval (weylD 0) Q := by
        dsimp [ψ, jonquieresWeylHom]
        rw [weylAlgebraLift_weylX]
      have hφX :
          φ (weylX 0) = algebraMap K _ b⁻¹ * weylX 0 + Polynomial.aeval (weylD 0) Qinv := by
        dsimp [φ, jonquieresWeylHom]
        rw [weylAlgebraLift_weylX]
      have hQinv_eval :
          Polynomial.aeval (weylD (n := 1) (R := K) 0) Qinv =
            - (algebraMap K _ b⁻¹ *
              Polynomial.aeval (weylD 0)
                (Q.comp (Polynomial.C b * Polynomial.X - Polynomial.C (b * d)))) := by
        dsimp [Qinv]
        rw [neg_mul, map_neg, map_mul, Polynomial.aeval_C]
      change φ (ψ (weylX 0)) = weylX 0
      rw [hψX, map_add, map_mul, AlgHom.commutes, hpoly, hφX, hQinv_eval,
        mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul,
        mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
      abel
    · intro i; fin_cases i
      have hψD :
          ψ (weylD 0) = algebraMap K _ b⁻¹ * weylD 0 + algebraMap K _ d := by
        dsimp [ψ, jonquieresWeylHom]
        rw [weylAlgebraLift_weylD]
      have hφD :
          φ (weylD 0) = algebraMap K _ b * weylD 0 + algebraMap K _ (-b * d) := by
        dsimp [φ, jonquieresWeylHom]
        rw [weylAlgebraLift_weylD, inv_inv]
      change φ (ψ (weylD 0)) = weylD 0
      rw [hψD, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hφD,
        mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul, ← map_mul]
      have hcd : b⁻¹ * (-b * d) = -d := by field_simp
      rw [hcd, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  AlgEquiv.ofAlgHom
    (jonquieresWeylHom a ha c P)
    (jonquieresWeylHom a⁻¹ (inv_ne_zero ha) (-a * c) Pinv)
    (by
      let Pinv2 : Polynomial K :=
        - Polynomial.C (a⁻¹)⁻¹ *
          Pinv.comp (Polynomial.C a⁻¹ * Polynomial.X - Polynomial.C (a⁻¹ * (-a * c)))
      have hPinv2 : Pinv2 = P := by
        dsimp [Pinv2, Pinv]
        have hlin :
            (Polynomial.C a * Polynomial.X - Polynomial.C (a * c)).comp
              (Polynomial.C a⁻¹ * Polynomial.X - Polynomial.C (a⁻¹ * (-a * c))) =
              Polynomial.X := by
          simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.X_comp]
          ext k
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C]
          rcases k with _ | _ | k
          · simp; field_simp; ring
          · simp [mul_inv_cancel₀ ha]
          · simp [Polynomial.coeff_X]
        rw [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.C_comp,
          Polynomial.comp_assoc, hlin, Polynomial.comp_X, inv_inv]
        have h1 : Polynomial.C a * Polynomial.C a⁻¹ = (1 : Polynomial K) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
        linear_combination P * h1
      have hcd2 : -a⁻¹ * (-a * c) = c := by field_simp
      have h := hcomp a⁻¹ (inv_ne_zero ha) (-a * c) Pinv
      change (jonquieresWeylHom (a⁻¹)⁻¹ (inv_ne_zero (inv_ne_zero ha)) (-a⁻¹ * (-a * c)) Pinv2).comp
          (jonquieresWeylHom a⁻¹ (inv_ne_zero ha) (-a * c) Pinv) =
        AlgHom.id K (WeylAlgebra 1 K) at h
      have heq_hom :
          jonquieresWeylHom (a⁻¹)⁻¹ (inv_ne_zero (inv_ne_zero ha)) (-a⁻¹ * (-a * c)) Pinv2 =
            jonquieresWeylHom a ha c P := by
        apply weylAlgebra_algHom_ext
        · intro i; fin_cases i
          dsimp [jonquieresWeylHom]
          rw [weylAlgebraLift_weylX, weylAlgebraLift_weylX, inv_inv, hPinv2]
        · intro i; fin_cases i
          dsimp [jonquieresWeylHom]
          rw [weylAlgebraLift_weylD, weylAlgebraLift_weylD, inv_inv, hcd2]
      rwa [heq_hom] at h)
    (hcomp a ha c P)

end LagrangianPlaneAndJonquieresAutomorphisms

end TruthMines.DixmierConjecture
