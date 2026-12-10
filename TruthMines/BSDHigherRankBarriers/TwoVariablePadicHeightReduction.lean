import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-Variable `p`-adic Height Pencils, Anticyclotomic Rank-Asymmetry Vanishing, and Rubin Identities

This module develops the general algebraic theory of two-variable `(cyclotomic, anticyclotomic)`
`p`-adic height pairings on conjugation-split Mordell-Weil modules `M = M⁺ ⊕ M⁻` and rank-`2` CM
elliptic curves `E_D : y² = x³ - Dx` (Rubin, *Invent. Math.* **107**, 1992; Perrin-Riou, *Invent.
Math.* **109**, 1992; Calonge Fabregat, `arXiv:2611.09192v1`, Theorems A and B):

1. **Conjugation parity block decomposition (`even_pairing_orthogonality`,
   `even_block_diagonal_det`, `odd_pairing_self_eigenspace_vanishing`)**:
   Whenever `2 ∈ Rˣ`, any `τ`-even pairing (`H_cyc(τ x, τ y) = H_cyc(x, y)`) vanishes across
   `M⁺ × M⁻` and block-diagonalizes with `det(G_cyc) = det(G_cyc⁺) · det(G_cyc⁻)`, whereas any
   `τ`-odd pairing (`H_anti(τ x, τ y) = -H_anti(x, y)`) vanishes identically on both `M⁺ × M⁺`
   and `M⁻ × M⁻`.
2. **Rank-asymmetry vanishing and `α^{r⁺ - r⁻}` polynomial divisibility
   (`offDiagonalBlockMatrix_det_eq_zero_of_ne`,
   `alpha_pow_dvd_two_variable_height_pencil_det`)**:
   Over **any** commutative ring `R`, by Leibniz expansion and the pigeonhole principle on
   `Fin r⁺ ⊕ Fin r⁻`:
   - every `(r⁺ + r⁻) × (r⁺ + r⁻)` purely off-diagonal block matrix `[[0, A], [B, 0]]` has
     `det = 0` whenever `r⁺ ≠ r⁻` (in particular, the rational anticyclotomic regulator vanishes
     identically on non-CM rank-`2` quadratic-twist configurations `(r⁺, r⁻) = (2, 0)` and on
     `(r⁺, r⁻) = (2, 1)`);
   - for all `r⁻ ≤ r⁺`, the polynomial `X ^ (r⁺ - r⁻) ∈ R[X]` divides
     `det(X • G_cyc + β • G_anti)` in `R[X]`.
3. **Exact `(r⁺, r⁻) = (2, 1)` derived anticyclotomic Rubin-regulator formula
   (`rank_two_one_two_variable_height_pencil_det`)**:
   On `(r⁺, r⁻) = (2, 1)`,
   `det(α G_cyc + β G_anti) = α³ d · det(C⁺) - α β² · (bᵀ adj(C⁺) a)`, identifying the first
   cyclotomic derivative along the anticyclotomic axis `α = 0, β = 1` with `- bᵀ adj(C⁺) a`.
4. **Rank-`2` CM three-direction Katz quadratic pencil and Rubin elliptic-unit identity
   (`katz_three_direction_height_pencil_det`,
   `rubin_elliptic_unit_zero_log_height_identity`)**:
   Over any commutative ring `R` with `ι² = -1` (modeling `ℤ_p` at a good ordinary split prime
   `p ≡ 1 (mod 4)`), for symmetric `2 × 2` cyclotomic height matrix `H` and skew-symmetric
   anticyclotomic matrix `J = [[0, j], [-j, 0]]`:
   - `det((a - b) • H - (a + b) • (ι • J)) = (a - b)² det H - (a + b)² j²`, unifying the
     cyclotomic (`det H`), anticyclotomic (`-j²`), and `𝔭`-adic (`Δ = det H - j²`) regulators of
     `arXiv:2611.09192v1`, Theorem A;
   - for formal logarithm vector `ℓ = (ℓ₁, ℓ₂)`, zero-logarithm generator `Q_λ = (-ℓ₂, ℓ₁)`, and
     Rubin's elliptic-unit vector `x* = adj(H - ι J) · ℓ`, `x*` is `(H - ι J)`-orthogonal to `Q_λ`
     while its formal logarithm pairing `ℓ · x*` equals the cyclotomic height
     `Q_λ · (H · Q_λ) = h⁺(Q_λ)` (`arXiv:2611.09192v1`, Theorem B).
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

private lemma eq_zero_of_eq_neg_of_isUnit_two
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {x : R} (hx : x = -x) :
    x = 0 := by
  have hsum : (2 : R) * x = 0 := by
    calc (2 : R) * x = x + x := two_mul x
      _ = x + (-x) := by conv_lhs => rhs; rw [hx]
      _ = 0 := add_neg_cancel x
  rcases h2 with ⟨u, hu⟩
  rw [← hu] at hsum
  calc x = (↑u⁻¹ : R) * ((u : R) * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = 0 := by rw [hsum, mul_zero]

/-- Any `τ`-even pairing (`B (τ x) (τ y) = B x y`) vanishes identically across opposite
`τ`-eigenspaces (`τ x = x`, `τ y = -y`) whenever `2 ∈ Rˣ`. -/
theorem even_pairing_orthogonality
    {R M : Type*} [CommRing R] [AddCommGroup M] (h2 : IsUnit (2 : R))
    (B : M → M → R) (tau : M → M)
    (heven : ∀ x y : M, B (tau x) (tau y) = B x y)
    (hneg_right : ∀ x y : M, B x (-y) = - B x y)
    {x y : M} (hx : tau x = x) (hy : tau y = -y) :
    B x y = 0 := by
  apply eq_zero_of_eq_neg_of_isUnit_two h2
  calc B x y = B (tau x) (tau y) := (heven x y).symm
    _ = B x (-y) := by rw [hx, hy]
    _ = - B x y := hneg_right x y

/-- Block-diagonal cyclotomic Gram determinant factorization
`det [[C⁺, 0], [0, C⁻]] = det(C⁺) * det(C⁻)`. -/
theorem even_block_diagonal_det
    {R : Type*} [CommRing R] {rPlus rMinus : ℕ}
    (CPlus : Matrix (Fin rPlus) (Fin rPlus) R)
    (CMinus : Matrix (Fin rMinus) (Fin rMinus) R) :
    (Matrix.fromBlocks CPlus (0 : Matrix (Fin rPlus) (Fin rMinus) R)
      (0 : Matrix (Fin rMinus) (Fin rPlus) R) CMinus).det =
      CPlus.det * CMinus.det :=
  Matrix.det_fromBlocks_zero₁₂ CPlus 0 CMinus

/-- Any `τ`-odd pairing (`B (τ x) (τ y) = - B x y`, modeling the rational anticyclotomic `p`-adic
height pairing) vanishes identically on both `M⁺ × M⁺` and `M⁻ × M⁻` whenever `2 ∈ Rˣ`. -/
theorem odd_pairing_self_eigenspace_vanishing
    {R M : Type*} [CommRing R] [AddCommGroup M] (h2 : IsUnit (2 : R))
    (B : M → M → R) (tau : M → M)
    (hodd : ∀ x y : M, B (tau x) (tau y) = - B x y)
    (hneg_both : ∀ x y : M, B (-x) (-y) = B x y) :
    (∀ x y : M, tau x = x → tau y = y → B x y = 0) ∧
      (∀ x y : M, tau x = -x → tau y = -y → B x y = 0) := by
  constructor
  · intro x y hx hy
    apply eq_zero_of_eq_neg_of_isUnit_two h2
    calc B x y = - B (tau x) (tau y) := by rw [hodd x y, neg_neg]
      _ = - B x y := by rw [hx, hy]
  · intro x y hx hy
    apply eq_zero_of_eq_neg_of_isUnit_two h2
    calc B x y = - B (tau x) (tau y) := by rw [hodd x y, neg_neg]
      _ = - B (-x) (-y) := by rw [hx, hy]
      _ = - B x y := by rw [hneg_both x y]

/-- Set of `M⁺`-indices `i : Fin rPlus` whose image under `σ` remains in `Fin rPlus`. -/
def stayLeftFinset {rPlus rMinus : ℕ}
    (sigma : Equiv.Perm (Fin rPlus ⊕ Fin rMinus)) : Finset (Fin rPlus) :=
  Finset.univ.filter (fun i => (sigma (Sum.inl i)).isLeft = true)

/-- **Pigeonhole Bound on Left-Block Fixed-Side Indices**:
For every permutation `σ` of `Fin rPlus ⊕ Fin rMinus`, at least `rPlus - rMinus` elements of
`Fin rPlus` are mapped back into `Fin rPlus` by `σ`. -/
theorem card_stayLeftFinset_ge {rPlus rMinus : ℕ}
    (sigma : Equiv.Perm (Fin rPlus ⊕ Fin rMinus)) :
    rPlus - rMinus ≤ (stayLeftFinset sigma).card := by
  let goRight : Finset (Fin rPlus) :=
    Finset.univ.filter (fun i => ¬ ((sigma (Sum.inl i)).isLeft = true))
  have hpart : (stayLeftFinset sigma).card + goRight.card = rPlus := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin rPlus)))
      (p := fun i => (sigma (Sum.inl i)).isLeft = true)
    simpa [stayLeftFinset, goRight] using h
  let toRightFn : {i : Fin rPlus // i ∈ goRight} → Fin rMinus := fun x =>
    match h : sigma (Sum.inl x.1) with
    | Sum.inl _ =>
        False.elim (by
          have hx : ¬ ((sigma (Sum.inl x.1)).isLeft = true) :=
            (Finset.mem_filter.mp x.2).2
          rw [h] at hx
          exact hx rfl)
    | Sum.inr j => j
  have hinj : Function.Injective toRightFn := by
    intro x y hxy
    apply Subtype.ext
    have hx_eq : sigma (Sum.inl x.1) = Sum.inr (toRightFn x) := by
      dsimp only [toRightFn]
      split
      · next h =>
          exfalso
          have hx := (Finset.mem_filter.mp x.2).2
          rw [h] at hx; exact hx rfl
      · next j h => exact h
    have hy_eq : sigma (Sum.inl y.1) = Sum.inr (toRightFn y) := by
      dsimp only [toRightFn]
      split
      · next h =>
          exfalso
          have hy := (Finset.mem_filter.mp y.2).2
          rw [h] at hy; exact hy rfl
      · next j h => exact h
    have hsigma : sigma (Sum.inl x.1) = sigma (Sum.inl y.1) := by
      rw [hx_eq, hy_eq, hxy]
    exact Sum.inl_injective (sigma.injective hsigma)
  have hle : goRight.card ≤ rMinus := by
    have hc := Fintype.card_le_of_injective toRightFn hinj
    simpa using hc
  omega

private theorem offDiagonalBlockMatrix_det_eq_zero_of_gt
    {R : Type*} [CommRing R] {rPlus rMinus : ℕ} (hgt : rMinus < rPlus)
    (A : Matrix (Fin rPlus) (Fin rMinus) R)
    (B : Matrix (Fin rMinus) (Fin rPlus) R) :
    (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
      (0 : Matrix (Fin rMinus) (Fin rMinus) R)).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero (fun sigma _ => ?_)
  have hcard : 0 < (stayLeftFinset sigma).card := by
    have hge := card_stayLeftFinset_ge sigma
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  have hisLeft : (sigma (Sum.inl i)).isLeft = true := (Finset.mem_filter.mp hi).2
  have hzero_entry :
      (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
        (0 : Matrix (Fin rMinus) (Fin rMinus) R)) (sigma (Sum.inl i)) (Sum.inl i) = 0 := by
    cases h : sigma (Sum.inl i) with
    | inl i' => rfl
    | inr j => rw [h] at hisLeft; cases hisLeft
  have hprod_zero :
      (∏ x : Fin rPlus ⊕ Fin rMinus,
        (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
          (0 : Matrix (Fin rMinus) (Fin rMinus) R)) (sigma x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) hzero_entry
  rw [hprod_zero, smul_zero]

/-- **Universal Rank-Asymmetry Vanishing of Anticyclotomic Off-Diagonal Gram Determinants**:
Over any commutative ring `R`, whenever `rPlus ≠ rMinus`, every `(rPlus + rMinus) × (rPlus + rMinus)`
off-diagonal block matrix `[[0, A], [B, 0]]` has determinant `0`. -/
theorem offDiagonalBlockMatrix_det_eq_zero_of_ne
    {R : Type*} [CommRing R] {rPlus rMinus : ℕ} (hne : rPlus ≠ rMinus)
    (A : Matrix (Fin rPlus) (Fin rMinus) R)
    (B : Matrix (Fin rMinus) (Fin rPlus) R) :
    (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
      (0 : Matrix (Fin rMinus) (Fin rMinus) R)).det = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let e := Equiv.sumComm (Fin rMinus) (Fin rPlus)
    have hsub :
        (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
          (0 : Matrix (Fin rMinus) (Fin rMinus) R)).submatrix e e =
        Matrix.fromBlocks (0 : Matrix (Fin rMinus) (Fin rMinus) R) B A
          (0 : Matrix (Fin rPlus) (Fin rPlus) R) := by
      ext i j
      cases i <;> cases j <;> rfl
    have hdet_eq := Matrix.det_submatrix_equiv_self e
      (Matrix.fromBlocks (0 : Matrix (Fin rPlus) (Fin rPlus) R) A B
        (0 : Matrix (Fin rMinus) (Fin rMinus) R))
    rw [← hdet_eq, hsub]
    exact offDiagonalBlockMatrix_det_eq_zero_of_gt hlt B A
  · exact offDiagonalBlockMatrix_det_eq_zero_of_gt hgt A B

/-- Two-variable directional `p`-adic height pencil `X • G_cyc + β • G_anti` over `R[X]`, where `X`
is the cyclotomic weight variable and `β ∈ R` is the anticyclotomic weight scalar. -/
noncomputable def twoVarHeightPencil
    {R : Type*} [CommRing R] {rPlus rMinus : ℕ}
    (CPlus : Matrix (Fin rPlus) (Fin rPlus) R)
    (CMinus : Matrix (Fin rMinus) (Fin rMinus) R)
    (A : Matrix (Fin rPlus) (Fin rMinus) R)
    (B : Matrix (Fin rMinus) (Fin rPlus) R)
    (beta : R) :
    Matrix (Fin rPlus ⊕ Fin rMinus) (Fin rPlus ⊕ Fin rMinus) (Polynomial R) :=
  Matrix.fromBlocks
    (CPlus.map (fun c => Polynomial.X * Polynomial.C c))
    (A.map (fun a => Polynomial.C (beta * a)))
    (B.map (fun b => Polynomial.C (beta * b)))
    (CMinus.map (fun d => Polynomial.X * Polynomial.C d))

/-- **Two-Variable Height Pencil Vanishing-Order Theorem**:
Over any commutative ring `R` and for all `rMinus ≤ rPlus`, the polynomial `X ^ (rPlus - rMinus)`
divides `det(X • G_cyc + β • G_anti)` in `R[X]`. -/
theorem alpha_pow_dvd_two_variable_height_pencil_det
    {R : Type*} [CommRing R] {rPlus rMinus : ℕ}
    (CPlus : Matrix (Fin rPlus) (Fin rPlus) R)
    (CMinus : Matrix (Fin rMinus) (Fin rMinus) R)
    (A : Matrix (Fin rPlus) (Fin rMinus) R)
    (B : Matrix (Fin rMinus) (Fin rPlus) R)
    (beta : R) :
    Polynomial.X ^ (rPlus - rMinus) ∣
      (twoVarHeightPencil CPlus CMinus A B beta).det := by
  let P := twoVarHeightPencil CPlus CMinus A B beta
  change Polynomial.X ^ (rPlus - rMinus) ∣ P.det
  rw [Matrix.det_apply]
  refine Finset.dvd_sum (fun sigma _ => ?_)
  let S : Finset (Fin rPlus ⊕ Fin rMinus) :=
    (stayLeftFinset sigma).map ⟨Sum.inl, Sum.inl_injective⟩
  have hScard : S.card = (stayLeftFinset sigma).card := Finset.card_map _
  have hXdvd_each : ∀ x ∈ S, (Polynomial.X : Polynomial R) ∣ P (sigma x) x := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hisLeft : (sigma (Sum.inl i)).isLeft = true := (Finset.mem_filter.mp hi).2
    cases h : sigma (Sum.inl i) with
    | inl i' =>
        dsimp [P, twoVarHeightPencil]
        exact ⟨Polynomial.C (CPlus i' i), rfl⟩
    | inr j =>
        rw [h] at hisLeft; cases hisLeft
  have hprodS : (Polynomial.X : Polynomial R) ^ S.card ∣ ∏ x ∈ S, P (sigma x) x := by
    revert hXdvd_each
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a s ha ih =>
        intro hX
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_dvd_mul (hX a (Finset.mem_insert_self a s))
          (ih (fun x hx => hX x (Finset.mem_insert_of_mem hx)))
  have hprodUniv : (∏ x ∈ S, P (sigma x) x) ∣ ∏ x : Fin rPlus ⊕ Fin rMinus, P (sigma x) x :=
    Finset.prod_dvd_prod_of_subset S Finset.univ (fun x => P (sigma x) x) (Finset.subset_univ S)
  have hpow_le : (Polynomial.X : Polynomial R) ^ (rPlus - rMinus) ∣ Polynomial.X ^ S.card := by
    rw [hScard]
    exact pow_dvd_pow Polynomial.X (card_stayLeftFinset_ge sigma)
  have hdvd_prod :
      (Polynomial.X : Polynomial R) ^ (rPlus - rMinus) ∣
        ∏ x : Fin rPlus ⊕ Fin rMinus, P (sigma x) x :=
    dvd_trans hpow_le (dvd_trans hprodS hprodUniv)
  rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h1 | hm1
  · rw [h1, one_smul]; exact hdvd_prod
  · rw [hm1, Units.neg_smul, one_smul]; exact dvd_neg.mpr hdvd_prod

/-- **Exact `(r⁺, r⁻) = (2, 1)` Two-Variable `p`-adic Height Determinant & Derived Rubin Formula**:
For any `2 × 2` cyclotomic height matrix `[[c₀₀, c₀₁], [c₁₀, c₁₁]]`, `1 × 1` minus-cyclotomic
entry `d`, and anticyclotomic pairing vectors `a = (a₀, a₁)`, `b = (b₀, b₁)`:
`det(α G_cyc + β G_anti) = α³ d (c₀₀ c₁₁ - c₀₁ c₁₀) - α β² (bᵀ adj(C⁺) a)`. -/
theorem rank_two_one_two_variable_height_pencil_det
    {R : Type*} [CommRing R]
    (c00 c01 c10 c11 d a0 a1 b0 b1 alpha beta : R) :
    (Matrix.of ![![alpha * c00, alpha * c01, beta * a0],
                 ![alpha * c10, alpha * c11, beta * a1],
                 ![beta * b0, beta * b1, alpha * d]]).det =
      alpha ^ 3 * d * (c00 * c11 - c01 * c10) -
        alpha * beta ^ 2 *
          (b0 * (c11 * a0 - c01 * a1) + b1 * (-c10 * a0 + c00 * a1)) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- **Rank-`2` CM Three-Direction Katz Quadratic Height Pencil**
(Calonge Fabregat, `arXiv:2611.09192v1`, Theorem A):
Over any commutative ring `R` with `ι² = -1` (modeling `ℤ_p` at a split prime `p ≡ 1 (mod 4)`),
for symmetric `2 × 2` cyclotomic height matrix `H = [[h₁₁, h₁₂], [h₁₂, h₂₂]]` and skew-symmetric
anticyclotomic matrix `J = [[0, j], [-j, 0]]`, the directional height matrix
`M(a, b) = (a - b) • H - (a + b) • (ι • J)` satisfies
`det M(a, b) = (a - b)² det H - (a + b)² j²`. -/
theorem katz_three_direction_height_pencil_det
    {R : Type*} [CommRing R] {iota : R} (hiota : iota ^ 2 = -1)
    (h11 h12 h22 j a b : R) :
    let H : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![h11, h12], ![h12, h22]]
    let J : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, j], ![-j, 0]]
    ((a - b) • H - (a + b) • (iota • J)).det =
      (a - b) ^ 2 * H.det - (a + b) ^ 2 * j ^ 2 := by
  intro H J
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  dsimp [H, J]
  calc ((a - b) * h11 - (a + b) * (iota * 0)) * ((a - b) * h22 - (a + b) * (iota * 0)) -
        ((a - b) * h12 - (a + b) * (iota * j)) * ((a - b) * h12 - (a + b) * (iota * (-j)))
      = (a - b) ^ 2 * (h11 * h22 - h12 ^ 2) + iota ^ 2 * (a + b) ^ 2 * j ^ 2 := by ring
    _ = (a - b) ^ 2 * (h11 * h22 - h12 * h12) - (a + b) ^ 2 * j ^ 2 := by
        rw [hiota]; ring

/-- **Rubin Elliptic-Unit Zero-Logarithm Pairing Identity**
(Calonge Fabregat, `arXiv:2611.09192v1`, Theorem B):
Let `H = [[h₁₁, h₁₂], [h₁₂, h₂₂]]`, `J = [[0, j], [-j, 0]]`, `M_𝔭 = H - ι • J`, formal logarithm
vector `ℓ = ![ℓ₁, ℓ₂]`, zero-logarithm generator `Q_λ = ![-ℓ₂, ℓ₁]`, and Rubin's elliptic-unit
vector `x* = M_𝔭.adjugate.mulVec ℓ`. Then:
1. `ℓ₁ * Q_λ 0 + ℓ₂ * Q_λ 1 = 0` (`Q_λ` lies in the kernel of the formal logarithm);
2. `Q_λ 0 * (M_𝔭.mulVec x*) 0 + Q_λ 1 * (M_𝔭.mulVec x*) 1 = 0` (`x*` is `M_𝔭`-orthogonal to `Q_λ`);
3. `ℓ 0 * x* 0 + ℓ 1 * x* 1 = Q_λ 0 * (H.mulVec Q_λ) 0 + Q_λ 1 * (H.mulVec Q_λ) 1`
   (the formal logarithm of Rubin's vector equals the cyclotomic height `h⁺(Q_λ)` of `Q_λ`, with
   exact cancellation of the skew-symmetric anticyclotomic term `ι • J`). -/
theorem rubin_elliptic_unit_zero_log_height_identity
    {R : Type*} [CommRing R] (iota h11 h12 h22 j l1 l2 : R) :
    let H : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![h11, h12], ![h12, h22]]
    let J : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, j], ![-j, 0]]
    let Mp : Matrix (Fin 2) (Fin 2) R := H - iota • J
    let ell : Fin 2 → R := ![l1, l2]
    let Qlam : Fin 2 → R := ![-l2, l1]
    let xStar : Fin 2 → R := Mp.adjugate.mulVec ell
    (l1 * Qlam 0 + l2 * Qlam 1 = 0) ∧
      (Qlam 0 * (Mp.mulVec xStar) 0 + Qlam 1 * (Mp.mulVec xStar) 1 = 0) ∧
      (ell 0 * xStar 0 + ell 1 * xStar 1 =
        Qlam 0 * (H.mulVec Qlam) 0 + Qlam 1 * (H.mulVec Qlam) 1) := by
  intro H J Mp ell Qlam xStar
  refine ⟨by dsimp [Qlam]; ring, ?_, ?_⟩
  · have hmul : Mp.mulVec xStar = Mp.det • ell := by
      dsimp [xStar]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmul]
    dsimp [Qlam, ell]
    ring
  · dsimp only [xStar]
    rw [Matrix.adjugate_fin_two]
    simp [Mp, H, J, ell, Qlam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

end BSDHigherRankBarriers
