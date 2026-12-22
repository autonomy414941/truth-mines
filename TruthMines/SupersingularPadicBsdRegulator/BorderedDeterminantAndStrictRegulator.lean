module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Bordered-Determinant Strict-Regulator Identity and Symmetric-Logarithm Algebraic Independence

Establishes the universal algebraic identities and transcendence-extraction theorems linking
Bernardi's `p`-adic `σ`-height matrix `F`, the formal-logarithm vector `q = (log_{ω_E}(P_i))`,
Perrin-Riou's `D_p(E)`-valued supersingular BSD regulator `Reg_p^{BPR}`, and Perrin-Riou /
Castella's strict Mordell–Weil regulator `Reg_p^{str}` (`0 sorry`):

1. **Universal Bordered-Determinant and Rank-1 Perturbation Identities**:
   For every commutative ring `R`, every `r : ℕ`, every `F : Matrix (Fin r) (Fin r) R`, and all
   vectors `u w q : Fin r → R` and scalars `c b d : R`:
   * `det_fromBlocks_border`:
     `(Matrix.fromBlocks F (col1 u) (row1 w) (Matrix.of fun _ _ => d)).det =
      d * F.det - w ⬝ᵥ (F.adjugate *ᵥ u)`.
   * `det_fromBlocks_border_zero`:
     `(Matrix.fromBlocks F (col1 q) (row1 q) 0).det =
      -(q ⬝ᵥ (F.adjugate *ᵥ q))`.
   * `det_add_smul_vecMulVec`:
     `(F + c • Matrix.vecMulVec q q).det = F.det + c * (q ⬝ᵥ (F.adjugate *ᵥ q))`.
   * `det_linear_comb_sub_vecMulVec`:
     `(b • F - c • Matrix.vecMulVec q q).det =
      b ^ r * F.det - c * b ^ (r - 1) * (q ⬝ᵥ (F.adjugate *ᵥ q))`.
2. **Strict Mordell–Weil Regulator Bordered-Determinant Identity and Unimodular `ℤ_[p]` Basis**:
   * `strictMinor_mul_sq_eq_det_sq_mul_quadAdjugate`: for any adapted basis matrix
     `V : Matrix (Fin (m + 1)) (Fin (m + 1)) R` whose first `m` columns annihilate `q` and whose
     last column pairs with `q` to `c₀`,
     `c₀ ^ 2 * ((Vᵀ * F * V).submatrix Fin.castSucc Fin.castSucc).det =
      V.det ^ 2 * (q ⬝ᵥ (F.adjugate *ᵥ q))`.
   * `exists_unimodular_padic_strictBasis`: for any prime `p` and any nonzero vector
     `q : Fin (m + 1) → ℚ_[p]`, constructs an explicit unimodular matrix
     `V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]` with `V.det = 1 ∨ V.det = -1` whose first `m`
     columns form an exact `ℤ_[p]`-basis of `ker(qᵀ : (Fin (m + 1) → ℤ_[p]) → ℚ_[p])` and whose
     last column pairs with `q` to a pivot coordinate `q i₀ ≠ 0` maximizing `‖q i‖`.
3. **Monomial-Specialization Joint Algebraic Independence of `(det F, qᵀ adj(F) q)`**:
   * `algebraicIndependent_det_and_quadAdjugate`: whenever the `r(r + 1)/2 + r` upper-triangular
     entries of a symmetric matrix `F : Matrix (Fin r) (Fin r) E` (`r ≥ 1`) together with
     `q : Fin r → E` are algebraically independent over a field `K`, the pair
     `![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)]` is algebraically independent over `K`; in particular both
     `F.det` and `q ⬝ᵥ (F.adjugate *ᵥ q)` (hence `Reg_p^{str}`) are transcendental over `K` and
     nonzero, and `F.det - c * (q ⬝ᵥ (F.adjugate *ᵥ q))` is transcendental over `K` and nonzero
     for every `c ∈ K`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial MvPolynomial
open scoped BigOperators Matrix

namespace TruthMines.SupersingularPadicBsdRegulator
/-! ## Section 1: Universal Bordered-Determinant and Rank-1 Perturbation Identities -/

section UniversalBorderedDeterminant

/-- Single-column `r × 1` matrix associated to a vector `u : Fin r → R`. -/
abbrev col1 {R : Type*} {r : ℕ} (u : Fin r → R) : Matrix (Fin r) (Fin 1) R :=
  Matrix.of fun i _ => u i

/-- Single-row `1 × r` matrix associated to a vector `w : Fin r → R`. -/
abbrev row1 {R : Type*} {r : ℕ} (w : Fin r → R) : Matrix (Fin 1) (Fin r) R :=
  Matrix.of fun _ j => w j

private inductive BorderVar (r : ℕ) : Type
  | mat : Fin r → Fin r → BorderVar r
  | colV : Fin r → BorderVar r
  | rowV : Fin r → BorderVar r
  | corner : BorderVar r

private lemma univMat_det_ne_zero (r : ℕ) :
    (Matrix.of fun i j : Fin r => (X (BorderVar.mat i j) : MvPolynomial (BorderVar r) ℤ)).det ≠
      0 := by
  intro h0
  let φ : MvPolynomial (BorderVar r) ℤ →+* ℤ :=
    (MvPolynomial.aeval fun v : BorderVar r =>
      match v with
      | BorderVar.mat i j => if i = j then (1 : ℤ) else 0
      | _ => 0).toRingHom
  have h1 : φ (Matrix.of fun i j : Fin r =>
      (X (BorderVar.mat i j) : MvPolynomial (BorderVar r) ℤ)).det = 0 := by
    rw [h0, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at h1
  have hid : (Matrix.of fun i j : Fin r =>
      (X (BorderVar.mat i j) : MvPolynomial (BorderVar r) ℤ)).map φ =
      (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    simp [φ, Matrix.one_apply]
  rw [hid, Matrix.det_one] at h1
  exact one_ne_zero h1

/-- **Universal Bordered-Determinant Identity**:
Over every commutative ring `R` and for every `r : ℕ`,
`det [F, u; wᵀ, d] = d * det F - w ⬝ᵥ (adj(F) *ᵥ u)`. -/
theorem det_fromBlocks_border {R : Type*} [CommRing R] {r : ℕ}
    (F : Matrix (Fin r) (Fin r) R) (u w : Fin r → R) (d : R) :
    (Matrix.fromBlocks F (col1 u) (row1 w)
      (Matrix.of fun _ _ : Fin 1 => d)).det =
    d * F.det - w ⬝ᵥ (F.adjugate *ᵥ u) := by
  -- Prove over `MvPolynomial (BorderVar r) ℤ` by right-multiplying by `[det F • 1, -adj(F) u; 0, det F]`
  let P := MvPolynomial (BorderVar r) ℤ
  let F₀ : Matrix (Fin r) (Fin r) P := Matrix.of fun i j => X (BorderVar.mat i j)
  let u₀ : Fin r → P := fun i => X (BorderVar.colV i)
  let w₀ : Fin r → P := fun i => X (BorderVar.rowV i)
  let d₀ : P := X BorderVar.corner
  let B₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) P :=
    Matrix.fromBlocks F₀ (col1 u₀) (row1 w₀)
      (Matrix.of fun _ _ : Fin 1 => d₀)
  let C₀ : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) P :=
    Matrix.fromBlocks (F₀.det • (1 : Matrix (Fin r) (Fin r) P))
      (-col1 (F₀.adjugate *ᵥ u₀)) 0
      (Matrix.of fun _ _ : Fin 1 => F₀.det)
  have htop_right :
      F₀ * (-col1 (F₀.adjugate *ᵥ u₀)) +
        col1 u₀ * (Matrix.of fun _ _ : Fin 1 => F₀.det) = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    simp only [col1, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    have hmul : (F₀ *ᵥ (F₀.adjugate *ᵥ u₀)) i = F₀.det * u₀ i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
    change -(F₀ *ᵥ (F₀.adjugate *ᵥ u₀)) i + u₀ i * F₀.det = 0
    rw [hmul]; ring
  have hprod :
      B₀ * C₀ =
        Matrix.fromBlocks (F₀.det • F₀) 0
          (row1 w₀ * (F₀.det • (1 : Matrix (Fin r) (Fin r) P)))
          (Matrix.of fun _ _ : Fin 1 => d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀)) := by
    dsimp only [B₀, C₀]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, htop_right]
    have h11 : F₀ * (F₀.det • (1 : Matrix (Fin r) (Fin r) P)) = F₀.det • F₀ := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have h22 :
        row1 w₀ * (-col1 (F₀.adjugate *ᵥ u₀)) +
            (Matrix.of fun _ _ : Fin 1 => d₀) * (Matrix.of fun _ _ : Fin 1 => F₀.det) =
          Matrix.of fun _ _ : Fin 1 => d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀) := by
      apply Matrix.ext
      intro i j
      fin_cases i; fin_cases j
      simp only [col1, row1, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_one, dotProduct]
      ring
    rw [h11, h22]
  have hC_det : C₀.det = F₀.det ^ (r + 1) := by
    dsimp only [C₀]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, ← pow_succ]
  have hRHS_det :
      (B₀ * C₀).det = F₀.det ^ (r + 1) * (d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀)) := by
    rw [hprod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_fin_one, Matrix.of_apply, ← pow_succ]
  have heq₀ : B₀.det = d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀) := by
    have hdet_mul : B₀.det * F₀.det ^ (r + 1) =
        (d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀)) * F₀.det ^ (r + 1) := by
      calc B₀.det * F₀.det ^ (r + 1) = B₀.det * C₀.det := by rw [hC_det]
        _ = (B₀ * C₀).det := (Matrix.det_mul B₀ C₀).symm
        _ = (d₀ * F₀.det - w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀)) * F₀.det ^ (r + 1) := by
            rw [hRHS_det, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero (r + 1) (univMat_det_ne_zero r)) hdet_mul
  -- Specialize `BorderVar r` into `R` via `MvPolynomial.aeval`
  let ψA : P →ₐ[ℤ] R :=
    MvPolynomial.aeval fun v : BorderVar r =>
      match v with
      | BorderVar.mat i j => F i j
      | BorderVar.colV i => u i
      | BorderVar.rowV i => w i
      | BorderVar.corner => d
  let ψ : P →+* R := ψA.toRingHom
  have hψX : ∀ v : BorderVar r, ψ (X v) =
      match v with
      | BorderVar.mat i j => F i j
      | BorderVar.colV i => u i
      | BorderVar.rowV i => w i
      | BorderVar.corner => d :=
    fun v => MvPolynomial.aeval_X _ v
  have hψ := congrArg ψ heq₀
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hψ
  have hB_map :
      B₀.map ψ =
        Matrix.fromBlocks F (col1 u) (row1 w)
          (Matrix.of fun _ _ : Fin 1 => d) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> simp [B₀, F₀, u₀, w₀, d₀, col1, row1, hψX]
  have hF_map : F₀.map ψ = F := by
    apply Matrix.ext; intro i j; simp [F₀, hψX]
  rw [hB_map] at hψ
  refine hψ.trans ?_
  rw [map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, hF_map]
  have hψd : ψ d₀ = d := by simp [d₀, hψX]
  have hdot :
      ψ (w₀ ⬝ᵥ (F₀.adjugate *ᵥ u₀)) = w ⬝ᵥ (F.adjugate *ᵥ u) := by
    have hadj : (F₀.adjugate).map ψ = F.adjugate := by
      have h1 := RingHom.map_adjugate ψ F₀
      simpa [RingHom.mapMatrix_apply, hF_map] using h1
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw_i : ψ (w₀ i) = w i := by simp [w₀, hψX]
    rw [hw_i]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu_j : ψ (u₀ j) = u j := by simp [u₀, hψX]
    have hadj_ij : ψ (F₀.adjugate i j) = F.adjugate i j := by
      rw [← hadj, Matrix.map_apply]
    rw [hu_j, hadj_ij]
  rw [hψd, hdot]

/-- Zero-corner Bordered-Determinant Identity:
`det [F, q; qᵀ, 0] = -(q ⬝ᵥ (F.adjugate *ᵥ q))`. -/
theorem det_fromBlocks_border_zero {R : Type*} [CommRing R] {r : ℕ}
    (F : Matrix (Fin r) (Fin r) R) (q : Fin r → R) :
    (Matrix.fromBlocks F (col1 q) (row1 q) 0).det =
    -(q ⬝ᵥ (F.adjugate *ᵥ q)) := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) R) = Matrix.of fun _ _ : Fin 1 => (0 : R) := by
    ext i j; rfl
  rw [h0, det_fromBlocks_border, zero_mul, zero_sub]

/-- **Rank-1 Perturbation Determinant Law (Matrix Determinant Lemma)**:
`(F + c • vecMulVec u w).det = F.det + c * (w ⬝ᵥ (F.adjugate *ᵥ u))`. -/
theorem det_add_smul_vecMulVec {R : Type*} [CommRing R] {r : ℕ}
    (F : Matrix (Fin r) (Fin r) R) (u w : Fin r → R) (c : R) :
    (F + c • Matrix.vecMulVec u w).det = F.det + c * (w ⬝ᵥ (F.adjugate *ᵥ u)) := by
  have hschur :
      (Matrix.fromBlocks F (col1 u) (row1 (-(c • w)))
        (1 : Matrix (Fin 1) (Fin 1) R)).det =
      (F + c • Matrix.vecMulVec u w).det := by
    rw [Matrix.det_fromBlocks_one₂₂]
    congr 1
    ext i j
    simp only [col1, row1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : (1 : Matrix (Fin 1) (Fin 1) R) = Matrix.of fun _ _ : Fin 1 => (1 : R) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [← hschur, h1, det_fromBlocks_border, one_mul, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    sub_neg_eq_add]

/-- Homogeneous linear-combination determinant law for `b • F - c • vecMulVec q q`,
giving the linear dependence of `det(⟨P_i, P_j⟩_{c ω_E + b η_E}) / b^{r - 1}` on `(c, b)`:
`(b • F - c • vecMulVec q q).det = b ^ r * F.det - c * b ^ (r - 1) * (q ⬝ᵥ (F.adjugate *ᵥ q))`. -/
theorem det_linear_comb_sub_vecMulVec {R : Type*} [CommRing R] {r : ℕ}
    (F : Matrix (Fin r) (Fin r) R) (q : Fin r → R) (b c : R) :
    (b • F - c • Matrix.vecMulVec q q).det =
    b ^ r * F.det - c * b ^ (r - 1) * (q ⬝ᵥ (F.adjugate *ᵥ q)) := by
  rw [sub_eq_add_neg, ← neg_smul, det_add_smul_vecMulVec, Matrix.det_smul, Matrix.adjugate_smul,
    Fintype.card_fin, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

end UniversalBorderedDeterminant

/-! ## Section 2: Strict Mordell–Weil Regulator Bordered-Determinant Identity and `ℤ_[p]` Basis -/

section StrictRegulatorBorderedIdentity

/-- The `(Fin.last m, Fin.last m)` entry of `A.adjugate` equals the leading `m × m` principal
minor `(A.submatrix Fin.castSucc Fin.castSucc).det`. -/
lemma adjugate_last_last_eq_submatrix_det {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    A.adjugate (Fin.last m) (Fin.last m) =
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_apply]
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have he_inl : ∀ i : Fin m, e (Sum.inl i) = i.castSucc := by
    intro i; ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr : ∀ i : Fin 1, e (Sum.inr i) = Fin.last m := by
    intro i; fin_cases i; ext; simp [e, finSumFinEquiv_apply_right, Fin.last]
  rw [← Matrix.det_submatrix_equiv_self e (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1))]
  have hblk :
      (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)).submatrix e e =
        Matrix.fromBlocks (A.submatrix Fin.castSucc Fin.castSucc)
          (Matrix.of fun (i : Fin m) (_ : Fin 1) => A i.castSucc (Fin.last m))
          0 (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_inl]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, he_inl,
        he_inr]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, he_inr,
        he_inl]
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
    · fin_cases i; fin_cases j
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, he_inr, Matrix.one_apply,
        ↓reduceIte]
      rw [Matrix.updateRow_self, Pi.single_eq_same]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Exact Bordered-Determinant Identity for the Strict Mordell–Weil Minor**:
If the first `m` columns of `V : Matrix (Fin (m + 1)) (Fin (m + 1)) R` annihilate `q` and the last
column pairs with `q` to `c₀`, then
`c₀ ^ 2 * ((Vᵀ * F * V).submatrix Fin.castSucc Fin.castSucc).det =
 V.det ^ 2 * (q ⬝ᵥ (F.adjugate *ᵥ q))`. -/
theorem strictMinor_mul_sq_eq_det_sq_mul_quadAdjugate {R : Type*} [CommRing R] {m : ℕ}
    (F V : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (q : Fin (m + 1) → R) (c₀ : R)
    (hker : ∀ j : Fin m, q ⬝ᵥ (fun i => V i j.castSucc) = 0)
    (hlast : q ⬝ᵥ (fun i => V i (Fin.last m)) = c₀) :
    c₀ ^ 2 * ((Vᵀ * F * V).submatrix Fin.castSucc Fin.castSucc).det =
      V.det ^ 2 * (q ⬝ᵥ (F.adjugate *ᵥ q)) := by
  have hVq : Vᵀ *ᵥ q = Pi.single (Fin.last m) c₀ := by
    ext k
    induction k using Fin.lastCases with
    | last =>
      rw [Pi.single_eq_same]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hlast
    | cast j =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hker j
  let B := Matrix.fromBlocks F (col1 q) (row1 q) 0
  let LV := Matrix.fromBlocks Vᵀ (0 : Matrix (Fin (m + 1)) (Fin 1) R) 0 (1 : Matrix (Fin 1) (Fin 1) R)
  let RV := Matrix.fromBlocks V (0 : Matrix (Fin (m + 1)) (Fin 1) R) 0 (1 : Matrix (Fin 1) (Fin 1) R)
  have hconj :
      LV * B * RV =
        Matrix.fromBlocks (Vᵀ * F * V) (col1 (Vᵀ *ᵥ q))
          (row1 (Vᵀ *ᵥ q)) 0 := by
    dsimp only [LV, B, RV]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    have h12 : Vᵀ * col1 q = col1 (Vᵀ *ᵥ q) := by
      apply Matrix.ext; intro i j; fin_cases j
      simp [col1, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h21 : row1 q * V = row1 (Vᵀ *ᵥ q) := by
      apply Matrix.ext; intro i j; fin_cases i
      simp [row1, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [h12, h21]
  have hdet_LHS : (LV * B * RV).det = -(V.det ^ 2 * (q ⬝ᵥ (F.adjugate *ᵥ q))) := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have hLV : LV.det = V.det := by
      dsimp only [LV]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_one, mul_one]
    have hRV : RV.det = V.det := by
      dsimp only [RV]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    have hB : B.det = -(q ⬝ᵥ (F.adjugate *ᵥ q)) := det_fromBlocks_border_zero F q
    rw [hLV, hRV, hB]
    ring
  have hdet_RHS :
      (LV * B * RV).det =
        -(c₀ ^ 2 * ((Vᵀ * F * V).submatrix Fin.castSucc Fin.castSucc).det) := by
    rw [hconj, det_fromBlocks_border_zero, hVq]
    congr 1
    have hquad :
        Pi.single (Fin.last m) c₀ ⬝ᵥ
            ((Vᵀ * F * V).adjugate *ᵥ Pi.single (Fin.last m) c₀) =
          c₀ ^ 2 * (Vᵀ * F * V).adjugate (Fin.last m) (Fin.last m) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      ring
    rw [hquad, adjugate_last_last_eq_submatrix_det]
  exact neg_injective (hdet_RHS.symm.trans hdet_LHS)

/-- **Explicit Unimodular `ℤ_[p]`-Basis Construction for `ker(qᵀ)`**:
For any prime `p` and any nonzero `q : Fin (m + 1) → ℚ_[p]`, there exist a pivot index `i₀` with
`q i₀ ≠ 0` (`∀ i, ‖q i‖ ≤ ‖q i₀‖`) and a unimodular integral matrix
`V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]` such that:
1. `V.det = 1 ∨ V.det = -1` (hence `(V.map (algebraMap ℤ_[p] ℚ_[p])).det ^ 2 = 1`),
2. the first `m` columns of `V` annihilate `q` and form a `ℤ_[p]`-basis of
   `{x : Fin (m + 1) → ℤ_[p] | ∑ i, q i * (x i : ℚ_[p]) = 0}`, and
3. the last column of `V` pairs with `q` to `q i₀`. -/
theorem exists_unimodular_padic_strictBasis {p : ℕ} [Fact p.Prime] {m : ℕ}
    (q : Fin (m + 1) → ℚ_[p]) (hq : q ≠ 0) :
    ∃ (i₀ : Fin (m + 1)) (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]),
      q i₀ ≠ 0 ∧
      (∀ i, ‖q i‖ ≤ ‖q i₀‖) ∧
      (V.det = 1 ∨ V.det = -1) ∧
      (let VQ := V.map (algebraMap ℤ_[p] ℚ_[p])
       (∀ j : Fin m, q ⬝ᵥ (fun i => VQ i j.castSucc) = 0) ∧
       q ⬝ᵥ (fun i => VQ i (Fin.last m)) = q i₀) ∧
      (∀ x : Fin (m + 1) → ℤ_[p],
        (∑ i, q i * (x i : ℚ_[p]) = 0) ↔
          ∃ y : Fin m → ℤ_[p], ∀ i, x i = ∑ j : Fin m, V i j.castSucc * y j) := by
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) => ‖q i‖) Finset.univ_nonempty
  have hqi₀ : q i₀ ≠ 0 := by
    intro h0
    apply hq
    ext i
    have hle : ‖q i‖ ≤ 0 := by simpa [h0] using hi₀_max i (Finset.mem_univ i)
    exact norm_le_zero_iff.mp hle
  have hratio_le : ∀ i : Fin (m + 1), ‖q i / q i₀‖ ≤ 1 := fun i => by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hqi₀)).mpr (hi₀_max i (Finset.mem_univ i))
  let α : Fin (m + 1) → ℤ_[p] := fun i => ⟨q i / q i₀, hratio_le i⟩
  have hα_coe : ∀ i, (α i : ℚ_[p]) = q i / q i₀ := fun _ => rfl
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
  -- Lower-unitriangular matrix `U` with `1`s on diagonal and `-α(σ k)` in row `Fin.last m` (`k < m`)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p] :=
    Matrix.of fun i k =>
      if i = k then 1
      else if i = Fin.last m then -(α (σ k))
      else 0
  have hU_tri : U.IsLowerTriangular := by
    intro i k hik
    have hik' : i < k := hik
    have hne : i ≠ k := ne_of_lt hik'
    have hnot_last : i ≠ Fin.last m := by
      intro hlast; subst hlast
      exact not_lt_of_ge (Fin.le_last k) hik'
    simp [U, hne, hnot_last]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  let Pσ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p] :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]).submatrix σ.symm id
  obtain ⟨V, hV_def⟩ : ∃ V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p], V = Pσ * U := ⟨Pσ * U, rfl⟩
  have hV_apply : ∀ i k : Fin (m + 1), V i k = U (σ.symm i) k := by
    intro i k
    rw [hV_def]
    dsimp [Pσ]
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hV_det : V.det = 1 ∨ V.det = -1 := by
    have hP_det : Pσ.det = ↑(Equiv.Perm.sign σ.symm) := by
      simpa [Pσ] using Matrix.det_permute σ.symm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p])
    rw [hV_def, Matrix.det_mul, hP_det, hU_det, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | hm1
    · left; simp [h1]
    · right; simp [hm1]
  have hker_col : ∀ j : Fin m,
      q ⬝ᵥ (fun i => (V.map (algebraMap ℤ_[p] ℚ_[p])) i j.castSucc) = 0 := by
    intro j
    have hj_ne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
    have hsum :
        (∑ i : Fin (m + 1), q i * (V i j.castSucc : ℚ_[p])) =
          ∑ k : Fin (m + 1), q (σ k) * (U k j.castSucc : ℚ_[p]) := by
      refine Equiv.sum_comp σ (fun i => q i * (V i j.castSucc : ℚ_[p])) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hV_apply (σ k) j.castSucc, Equiv.symm_apply_apply]
    change ∑ i : Fin (m + 1), q i * (V i j.castSucc : ℚ_[p]) = 0
    rw [hsum, Fin.sum_univ_castSucc]
    have hfirst :
        (∑ r : Fin m, q (σ r.castSucc) * (U r.castSucc j.castSucc : ℚ_[p])) =
          q (σ j.castSucc) := by
      rw [Finset.sum_eq_single j]
      · simp [U]
      · intro r _ hrj
        have hne : r.castSucc ≠ j.castSucc := fun h => hrj (Fin.castSucc_inj.mp h)
        simp [U, hne, Fin.castSucc_ne_last r]
      · intro hj_not; exact (hj_not (Finset.mem_univ j)).elim
    have hsecond :
        q (σ (Fin.last m)) * (U (Fin.last m) j.castSucc : ℚ_[p]) = -q (σ j.castSucc) := by
      have hlast_ne : Fin.last m ≠ j.castSucc := hj_ne.symm
      have hσ_last : σ (Fin.last m) = i₀ := by simp [σ]
      simp only [U, Matrix.of_apply, hlast_ne, ↓reduceIte, hσ_last, PadicInt.coe_neg, hα_coe]
      rw [mul_neg, mul_div_cancel₀ _ hqi₀]
    rw [hfirst, hsecond, add_neg_cancel]
  have hlast_col :
      q ⬝ᵥ (fun i => (V.map (algebraMap ℤ_[p] ℚ_[p])) i (Fin.last m)) = q i₀ := by
    change ∑ i : Fin (m + 1), q i * (V i (Fin.last m) : ℚ_[p]) = q i₀
    have hsum :
        (∑ i : Fin (m + 1), q i * (V i (Fin.last m) : ℚ_[p])) =
          ∑ k : Fin (m + 1), q (σ k) * (U k (Fin.last m) : ℚ_[p]) := by
      refine Equiv.sum_comp σ (fun i => q i * (V i (Fin.last m) : ℚ_[p])) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hV_apply (σ k) (Fin.last m), Equiv.symm_apply_apply]
    rw [hsum, Finset.sum_eq_single (Fin.last m)]
    · simp [U, σ]
    · intro k _ hk
      simp [U, hk]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨i₀, V, hqi₀, fun i => hi₀_max i (Finset.mem_univ i), hV_det, ⟨hker_col, hlast_col⟩, ?_⟩
  intro x
  constructor
  · intro hx0
    let y : Fin m → ℤ_[p] := fun j => x (σ j.castSucc)
    refine ⟨y, fun i => ?_⟩
    -- Case split on `σ.symm i`: either `r.castSucc` or `Fin.last m`
    generalize hk : σ.symm i = k
    have hi_eq : i = σ k := by rw [← hk, Equiv.apply_symm_apply]
    induction k using Fin.lastCases with
    | cast r =>
      have hsum_r : (∑ j : Fin m, V i j.castSucc * y j) = y r := by
        rw [Finset.sum_eq_single r]
        · rw [hV_apply i r.castSucc, hk]; simp [U]
        · intro j _ hjr
          rw [hV_apply i j.castSucc, hk]
          have hne : r.castSucc ≠ j.castSucc := fun h => hjr (Fin.castSucc_inj.mp h).symm
          simp [U, hne, Fin.castSucc_ne_last r]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      simpa [hi_eq, y] using hsum_r.symm
    | last =>
      have hi_i₀ : i = i₀ := by simpa [σ] using hi_eq
      rw [hi_i₀]
      apply PadicInt.coe_inj.mp
      have hsum_last :
          ((∑ j : Fin m, V i₀ j.castSucc * y j : ℤ_[p]) : ℚ_[p]) =
            -(∑ j : Fin m, (q (σ j.castSucc) / q i₀) * (x (σ j.castSucc) : ℚ_[p])) := by
        have hσ_symm_i₀ : σ.symm i₀ = Fin.last m := by
          apply σ.injective; simp [σ]
        have hcs : ((∑ j : Fin m, V i₀ j.castSucc * y j : ℤ_[p]) : ℚ_[p]) =
            ∑ j : Fin m, ((V i₀ j.castSucc * y j : ℤ_[p]) : ℚ_[p]) :=
          map_sum (algebraMap ℤ_[p] ℚ_[p]) (fun j : Fin m => V i₀ j.castSucc * y j) Finset.univ
        refine hcs.trans ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PadicInt.coe_mul, hV_apply i₀ j.castSucc, hσ_symm_i₀]
        have hlast_ne : Fin.last m ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        simp [U, hlast_ne, hα_coe, y]
      rw [hsum_last]
      have hx_reindexed :
          (∑ k : Fin (m + 1), q (σ k) * (x (σ k) : ℚ_[p])) = 0 := by
        simpa using (Equiv.sum_comp σ fun l => q l * (x l : ℚ_[p])).trans hx0
      rw [Fin.sum_univ_castSucc] at hx_reindexed
      have hσ_last : σ (Fin.last m) = i₀ := by simp [σ]
      rw [hσ_last] at hx_reindexed
      have hxi₀ :
          (x i₀ : ℚ_[p]) =
            -(∑ j : Fin m, (q (σ j.castSucc) / q i₀) * (x (σ j.castSucc) : ℚ_[p])) := by
        apply mul_left_cancel₀ hqi₀
        calc q i₀ * (x i₀ : ℚ_[p])
            = -(∑ j : Fin m, q (σ j.castSucc) * (x (σ j.castSucc) : ℚ_[p])) :=
              eq_neg_of_add_eq_zero_right hx_reindexed
          _ = q i₀ * (-(∑ j : Fin m, (q (σ j.castSucc) / q i₀) * (x (σ j.castSucc) : ℚ_[p]))) := by
              rw [mul_neg, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, mul_div_cancel₀ _ hqi₀]
      exact hxi₀
  · rintro ⟨y, hy⟩
    have hx_sum :
        (∑ i : Fin (m + 1), q i * (x i : ℚ_[p])) =
          ∑ j : Fin m, (y j : ℚ_[p]) *
            (q ⬝ᵥ (fun i => (V.map (algebraMap ℤ_[p] ℚ_[p])) i j.castSucc)) := by
      have h_lhs :
          (∑ i : Fin (m + 1), q i * (x i : ℚ_[p])) =
            ∑ i : Fin (m + 1), ∑ j : Fin m, q i * ((V i j.castSucc : ℚ_[p]) * (y j : ℚ_[p])) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcs : ((x i : ℤ_[p]) : ℚ_[p]) =
            ∑ j : Fin m, ((V i j.castSucc * y j : ℤ_[p]) : ℚ_[p]) := by
          rw [hy i]
          exact map_sum (algebraMap ℤ_[p] ℚ_[p]) (fun j : Fin m => V i j.castSucc * y j) Finset.univ
        rw [hcs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PadicInt.coe_mul]
      rw [h_lhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ i : Fin (m + 1), q i * ((V i j.castSucc : ℚ_[p]) * (y j : ℚ_[p]))) =
        (y j : ℚ_[p]) * ∑ i : Fin (m + 1), q i * (V i j.castSucc : ℚ_[p])
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hx_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hker_col j, mul_zero]

end StrictRegulatorBorderedIdentity

/-! ## Section 3: Monomial-Specialization Joint Algebraic Independence of `(det F, qᵀ adj(F) q)` -/

section AlgebraicIndependenceExtraction

/-- Index type for the `r(r + 1)/2` upper-triangular entries `(i, j)` (`i ≤ j`) of an `r × r`
symmetric matrix. -/
abbrev SymIdx (r : ℕ) : Type := { ij : Fin r × Fin r // ij.1 ≤ ij.2 }

/-- Canonical lookup of `(i, j)` in `SymIdx r` via `(min i j, max i j)`. -/
def toSymIdx {r : ℕ} (i j : Fin r) : SymIdx r :=
  ⟨(min i j, max i j), min_le_max⟩

/-- Combined `r(r + 1)/2 + r` variable vector packing the upper-triangular entries of `F` together
with `q`. -/
def symAndVecEntries {E : Type*} {r : ℕ} (F : Matrix (Fin r) (Fin r) E) (q : Fin r → E) :
    SymIdx r ⊕ Fin r → E :=
  Sum.elim (fun ij => F ij.1.1 ij.1.2) q

lemma symMatrix_apply_toSymIdx {E : Type*} {r : ℕ} {F : Matrix (Fin r) (Fin r) E}
    (hF : F.IsSymm) (i j : Fin r) :
    F (toSymIdx i j).1.1 (toSymIdx i j).1.2 = F i j := by
  dsimp [toSymIdx]
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
  · rw [min_eq_right hji, max_eq_left hji, hF.apply j i]

/-- **Joint Algebraic Independence of `(det F, qᵀ adj(F) q)` from Symmetric-Entry + Vector
Independence**:
Let `K` be a field, `E` a commutative `K`-algebra, `r ≥ 1`, `F : Matrix (Fin r) (Fin r) E` a
symmetric matrix, and `q : Fin r → E`. If `symAndVecEntries F q` is algebraically independent over
`K`, then `![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)]` is algebraically independent over `K`. -/
theorem algebraicIndependent_det_and_quadAdjugate
    {K E : Type*} [Field K] [CommRing E] [Nontrivial E] [Algebra K E]
    {r : ℕ} (hr : 1 ≤ r) {F : Matrix (Fin r) (Fin r) E} (hF : F.IsSymm) {q : Fin r → E}
    (hai : AlgebraicIndependent K (symAndVecEntries F q)) :
    AlgebraicIndependent K ![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)] := by
  let i₀ : Fin r := ⟨0, hr⟩
  -- Universal symmetric matrix and vector over `MvPolynomial (SymIdx r ⊕ Fin r) K`
  let VPoly := MvPolynomial (SymIdx r ⊕ Fin r) K
  obtain ⟨F_poly, hF_poly⟩ : ∃ M : Matrix (Fin r) (Fin r) VPoly,
      M = Matrix.of fun i j => X (Sum.inl (toSymIdx i j)) := ⟨_, rfl⟩
  let q_poly : Fin r → VPoly := fun i => X (Sum.inr i)
  let P₁ : VPoly := F_poly.det
  let P₂ : VPoly := q_poly ⬝ᵥ (F_poly.adjugate *ᵥ q_poly)
  let evA : VPoly →ₐ[K] E := MvPolynomial.aeval (symAndVecEntries F q)
  have hF_eval : F_poly.map evA.toRingHom = F := by
    apply Matrix.ext
    intro i j
    rw [hF_poly]
    exact (MvPolynomial.aeval_X (symAndVecEntries F q) (Sum.inl (toSymIdx i j))).trans
      (symMatrix_apply_toSymIdx hF i j)
  have hq_eval : ∀ i, evA (q_poly i) = q i :=
    fun i => MvPolynomial.aeval_X (symAndVecEntries F q) (Sum.inr i)
  have hP₁_eval : evA P₁ = F.det := by
    dsimp [P₁]
    change evA.toRingHom F_poly.det = F.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hF_eval]
  have hP₂_eval : evA P₂ = q ⬝ᵥ (F.adjugate *ᵥ q) := by
    dsimp [P₂]
    have hadj : F_poly.adjugate.map evA.toRingHom = F.adjugate := by
      have h1 := RingHom.map_adjugate evA.toRingHom F_poly
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hF_eval] at h1
      exact h1
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hq_eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadj_ij : evA (F_poly.adjugate i j) = F.adjugate i j := by
      rw [← hadj]
      rfl
    rw [hadj_ij]
  rw [algebraicIndependent_iff]
  intro G hG
  have hG_comp :
      evA (MvPolynomial.aeval ![P₁, P₂] G) = 0 := by
    have hcomp :=
      MvPolynomial.comp_aeval_apply (f := ![P₁, P₂]) evA G
    have hpair :
        (fun k : Fin 2 => evA (![P₁, P₂] k)) =
          ![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)] := by
      funext k; fin_cases k
      · exact hP₁_eval
      · exact hP₂_eval
    rw [hcomp, hpair]
    exact hG
  have hG_poly : MvPolynomial.aeval ![P₁, P₂] G = 0 :=
    (algebraicIndependent_iff.mp hai) _ hG_comp
  -- Specialize `(SymIdx r ⊕ Fin r)` to bivariate polynomials `MvPolynomial (Fin 2) K` with
  -- `F_{ii} ↦ T = X 0`, `F_{ij} ↦ 0` (`i < j`), `q_{i₀} ↦ U = X 1`, `q_{i ≠ i₀} ↦ 0`
  let Biv := MvPolynomial (Fin 2) K
  let T : Biv := X 0
  let U : Biv := X 1
  let spec : SymIdx r ⊕ Fin r → Biv :=
    Sum.elim (fun ij => if ij.1.1 = ij.1.2 then T else 0)
      (fun i => if i = i₀ then U else 0)
  let spA : VPoly →ₐ[K] Biv := MvPolynomial.aeval spec
  have hF_spec :
      F_poly.map spA.toRingHom =
        T • (1 : Matrix (Fin r) (Fin r) Biv) := by
    apply Matrix.ext
    intro i j
    rw [hF_poly]
    change spA (X (Sum.inl (toSymIdx i j))) = (T • (1 : Matrix (Fin r) (Fin r) Biv)) i j
    have hmin_eq_max : (min i j = max i j) ↔ i = j := by
      constructor
      · intro h
        have h1 : min i j ≤ i ∧ i ≤ max i j := ⟨min_le_left i j, le_max_left i j⟩
        have h2 : min i j ≤ j ∧ j ≤ max i j := ⟨min_le_right i j, le_max_right i j⟩
        rw [h] at h1 h2
        have hi : i = max i j := le_antisymm h1.2 h1.1
        have hj : j = max i j := le_antisymm h2.2 h2.1
        exact hi.trans hj.symm
      · rintro rfl; simp
    have hsp_ij : spA (X (Sum.inl (toSymIdx i j))) = if min i j = max i j then T else 0 :=
      MvPolynomial.aeval_X spec (Sum.inl (toSymIdx i j))
    rw [hsp_ij]
    simp [hmin_eq_max, Matrix.one_apply]
  have hP₁_spec : spA P₁ = T ^ r := by
    dsimp [P₁]
    change spA.toRingHom F_poly.det = T ^ r
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hF_spec, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one]
  have hP₂_spec : spA P₂ = T ^ (r - 1) * U ^ 2 := by
    dsimp [P₂]
    have hadj_spec :
        F_poly.adjugate.map spA.toRingHom =
          T ^ (r - 1) • (1 : Matrix (Fin r) (Fin r) Biv) := by
      have h1 := RingHom.map_adjugate spA.toRingHom F_poly
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hF_spec, Matrix.adjugate_smul,
        Fintype.card_fin, Matrix.adjugate_one] at h1
      exact h1
    have hq_spec : ∀ i, spA (q_poly i) = if i = i₀ then U else 0 :=
      fun i => MvPolynomial.aeval_X spec (Sum.inr i)
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hq_spec]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
        have hadj_ii : spA (F_poly.adjugate i₀ i₀) = T ^ (r - 1) := by
          have h := congrFun (congrFun hadj_spec i₀) i₀
          simpa [Matrix.one_apply] using h
        rw [hadj_ii]; ring
      · intro j _ hji₀; simp [hji₀]
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    · intro i _ hii₀; simp [hii₀]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  have hG_biv : MvPolynomial.aeval ![T ^ r, T ^ (r - 1) * U ^ 2] G = 0 := by
    have hcomp :=
      MvPolynomial.comp_aeval_apply (f := ![P₁, P₂]) spA G
    have hpair : (fun k : Fin 2 => spA (![P₁, P₂] k)) =
        ![T ^ r, T ^ (r - 1) * U ^ 2] := by
      funext k; fin_cases k
      · exact hP₁_spec
      · exact hP₂_spec
    rw [← hpair, ← hcomp, hG_poly, map_zero]
  -- Monomial exponent map `e ↦ (r * e 0 + (r - 1) * e 1, 2 * e 1)` is injective for `r ≥ 1`
  let expMap : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun e =>
    Finsupp.single 0 (r * e 0 + (r - 1) * e 1) + Finsupp.single 1 (2 * e 1)
  have hexp_inj : Function.Injective expMap := by
    intro e₁ e₂ heq
    have h1 : 2 * e₁ 1 = 2 * e₂ 1 := by
      simpa [expMap] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    have he1 : e₁ 1 = e₂ 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
    have h0 : r * e₁ 0 + (r - 1) * e₁ 1 = r * e₂ 0 + (r - 1) * e₂ 1 := by
      simpa [expMap] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    rw [he1] at h0
    have hr_mul : r * e₁ 0 = r * e₂ 0 := Nat.add_right_cancel h0
    have he0 : e₁ 0 = e₂ 0 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hr_mul
    ext k; fin_cases k
    · exact he0
    · exact he1
  have hX_pow : ∀ (k : Fin 2) (n : ℕ),
      (X k : Biv) ^ n = MvPolynomial.monomial (Finsupp.single k n) (1 : K) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← Finsupp.single_add]
  have hmon : ∀ e : Fin 2 →₀ ℕ,
      (∏ k : Fin 2, (![T ^ r, T ^ (r - 1) * U ^ 2] k) ^ e k) =
        MvPolynomial.monomial (expMap e) (1 : K) := by
    intro e
    rw [Fin.prod_univ_two]
    dsimp [T, U]
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
      hX_pow 0 (r * e 0 + (r - 1) * e 1), hX_pow 1 (2 * e 1),
      MvPolynomial.monomial_mul_monomial, mul_one]
  apply MvPolynomial.ext
  intro d
  change G.coeff d = (0 : MvPolynomial (Fin 2) K).coeff d
  have hzero_d : (0 : MvPolynomial (Fin 2) K).coeff d = 0 :=
    (MvPolynomial.coeffAddMonoidHom d).map_zero
  rw [hzero_d]
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (expMap d)) hG_biv
  rw [map_zero] at hcoeff
  change ((MvPolynomial.aeval ![T ^ r, T ^ (r - 1) * U ^ 2]) G).coeff (expMap d) = 0 at hcoeff
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hcoeff
  simp only [Algebra.algebraMap_eq_smul_one] at hcoeff
  have hterm :
      ∀ e : Fin 2 →₀ ℕ,
        G.coeff e • (1 : Biv) * (∏ i : Fin 2, (![T ^ r, T ^ (r - 1) * U ^ 2] i) ^ e i) =
          MvPolynomial.monomial (expMap e) (G.coeff e) := by
    intro e
    rw [hmon e, smul_mul_assoc, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  simp_rw [hterm] at hcoeff
  rw [MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single d] at hcoeff
  · simpa [MvPolynomial.coeff_monomial] using hcoeff
  · intro e _ hed
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => (hed (hexp_inj h)).elim)]
  · intro hd_not
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact MvPolynomial.notMem_support_iff.mp hd_not
    · rfl

/-- Direct transcendence and nonvanishing corollaries of
`algebraicIndependent_det_and_quadAdjugate`:
1. `Transcendental K F.det` and `F.det ≠ 0`,
2. `Transcendental K (q ⬝ᵥ (F.adjugate *ᵥ q))` and `q ⬝ᵥ (F.adjugate *ᵥ q) ≠ 0`,
3. For every `c : K`, `Transcendental K (F.det - algebraMap K E c * (q ⬝ᵥ (F.adjugate *ᵥ q)))`
   and `F.det - algebraMap K E c * (q ⬝ᵥ (F.adjugate *ᵥ q)) ≠ 0`. -/
theorem transcendental_and_ne_zero_of_det_and_quadAdjugate
    {K E : Type*} [Field K] [CommRing E] [IsDomain E] [Algebra K E]
    {r : ℕ} (hr : 1 ≤ r) {F : Matrix (Fin r) (Fin r) E} (hF : F.IsSymm) {q : Fin r → E}
    (hai : AlgebraicIndependent K (symAndVecEntries F q)) :
    Transcendental K F.det ∧
    F.det ≠ 0 ∧
    Transcendental K (q ⬝ᵥ (F.adjugate *ᵥ q)) ∧
    q ⬝ᵥ (F.adjugate *ᵥ q) ≠ 0 ∧
    ∀ c : K,
      Transcendental K (F.det - algebraMap K E c * (q ⬝ᵥ (F.adjugate *ᵥ q))) ∧
      F.det - algebraMap K E c * (q ⬝ᵥ (F.adjugate *ᵥ q)) ≠ 0 := by
  have hpair := algebraicIndependent_det_and_quadAdjugate hr hF hai
  -- Direct degree-1 linear proof valid over EVERY field `K` (even finite fields!):
  have hlin :
      ∀ (a b : K), (a ≠ 0 ∨ b ≠ 0) →
        Transcendental K
          (algebraMap K E a * F.det + algebraMap K E b * (q ⬝ᵥ (F.adjugate *ᵥ q))) := by
    intro a b hab ⟨Q, hQ_ne, hQ_eval⟩
    let L : MvPolynomial (Fin 2) K := MvPolynomial.C a * X 0 + MvPolynomial.C b * X 1
    have hL_eval :
        MvPolynomial.aeval ![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)] L =
          algebraMap K E a * F.det + algebraMap K E b * (q ⬝ᵥ (F.adjugate *ᵥ q)) := by
      simp [L]
    have hQL_eval :
        MvPolynomial.aeval ![F.det, q ⬝ᵥ (F.adjugate *ᵥ q)] (Polynomial.aeval L Q) = 0 := by
      rw [← Polynomial.aeval_algHom_apply, hL_eval, hQ_eval]
    have hQL_zero : Polynomial.aeval L Q = 0 :=
      (algebraicIndependent_iff.mp hpair) _ hQL_eval
    -- Specialize `(X 0, X 1)` to `(a⁻¹ * Polynomial.X, 0)` if `a ≠ 0`, else `(0, b⁻¹ * Polynomial.X)`
    rcases hab with ha | hb
    · let φ : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
        MvPolynomial.aeval ![Polynomial.C a⁻¹ * Polynomial.X, 0]
      have hφL : φ L = Polynomial.X := by
        simp [φ, L, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha]
      have hQ0 : Q = 0 := by
        have h := congrArg φ hQL_zero
        rw [map_zero, ← Polynomial.aeval_algHom_apply, hφL, Polynomial.aeval_X_left_apply] at h
        exact h
      exact hQ_ne hQ0
    · let φ : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
        MvPolynomial.aeval ![0, Polynomial.C b⁻¹ * Polynomial.X]
      have hφL : φ L = Polynomial.X := by
        simp [φ, L, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb]
      have hQ0 : Q = 0 := by
        have h := congrArg φ hQL_zero
        rw [map_zero, ← Polynomial.aeval_algHom_apply, hφL, Polynomial.aeval_X_left_apply] at h
        exact h
      exact hQ_ne hQ0
  have hne_of_trans : ∀ {z : E}, Transcendental K z → z ≠ 0 := by
    rintro z hz rfl
    exact hz (isAlgebraic_zero)
  have ht1 : Transcendental K F.det := by
    simpa using hlin 1 0 (Or.inl one_ne_zero)
  have ht2 : Transcendental K (q ⬝ᵥ (F.adjugate *ᵥ q)) := by
    simpa using hlin 0 1 (Or.inr one_ne_zero)
  refine ⟨ht1, hne_of_trans ht1, ht2, hne_of_trans ht2, fun c => ?_⟩
  have htc : Transcendental K (F.det - algebraMap K E c * (q ⬝ᵥ (F.adjugate *ᵥ q))) := by
    simpa [sub_eq_add_neg] using hlin 1 (-c) (Or.inl one_ne_zero)
  exact ⟨htc, hne_of_trans htc⟩

end AlgebraicIndependenceExtraction

end TruthMines.SupersingularPadicBsdRegulator

end
