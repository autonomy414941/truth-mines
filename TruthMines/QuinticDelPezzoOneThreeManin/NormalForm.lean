module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import TruthMines.QuinticDelPezzoOneThreeManin.EulerProduct
public import TruthMines.QuinticDelPezzoOneThreeManin.Torsor

/-!
# `GL₃(ℚ) × GL₂(ℚ)` Normal-Form Theorem for Non-Split `(1, 3)` Conic-Bundle Pencils

Every smooth quintic del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank
`ρ(S) = 3`, blowing up `ℙ²_ℚ` at one `ℚ`-rational point `P₀ = [v₀]` and one irreducible closed
degree-`3` point `M₃ = Spec K → ℙ²_ℚ` in general linear position) embeds via its `2`-dimensional
pencil `H⁰(ℙ²_ℚ, ℐ_M(2))` of conics through `M = {P₀} ⊔ M₃` as a bidegree-`(2, 1)` divisor

`S(Q_a, Q_b) : wy₀ Q_a(z) + wy₁ Q_b(z) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`

(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.1, Lemmas 2.1–2.3).

This module gives a machine-checked derivation (`exists_normalForm_of_one_three_pencil`) showing
that every such rational bidegree-`(2, 1)` conic-bundle pencil `(Q_a, Q_b)` admits:
1. an integral monic binary cubic coefficient triple `c : CubicCoeffs` with `NoRatRoot c` obtained
   from an algebraic integer primitive element `θ ∈ K` (`K ≅_ℚ CubicField c`); and
2. an explicit invertible coordinate transformation `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` aligning `[v₀]`
   with `[0 : 0 : 1]` and `[w] ∈ ℙ²(K)` with `[θ : 1 : θ²]`, transforming `wy₀ Q_a(z) + wy₁ Q_b(z)`
   identically into `y₀ Q₀(x) + y₁ Q₁(c; x)` (`x = A z`, `y = My wy`), and mapping the open
   complement `U(Q_a, Q_b)` of all ten geometric `(-1)`-curves bijectively onto `U_c`, so that
   `Nat.card (openPencilSet Q_a Q_b A My B) = #(openPoints c B)` for every height bound `B : ℝ`.

We also establish the converse satisfiability theorem `canonical_isOneThreePencil` confirming that
every `c : CubicCoeffs` with `NoRatRoot c` defines a valid non-split `(1, 3)` conic-bundle pencil
over `K = CubicField c`.
-/

open Finset Matrix Polynomial

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

@[simp] private lemma vecCons_two_fin3 {α : Type*} (a b c : α) (f : Fin 0 → α) :
    Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c f)) (2 : Fin 3) = c := rfl

@[simp] private lemma algMap_rat_self (q : ℚ) : algebraMap ℚ ℚ q = q := rfl

private lemma rat_num_cast_eq (q : ℚ) : (q.num : ℚ) = q * (q.den : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  exact (div_eq_iff hd).mp (Rat.num_div_den q)

/-! ### Section 1: Rational Ternary Quadratic Forms, Gram Matrices, and Conic Pencils -/

/-- Homogeneous ternary quadratic form
`Q(x₀, x₁, x₂) = c₀₀ x₀² + c₁₁ x₁² + c₂₂ x₂² + c₀₁ x₀ x₁ + c₀₂ x₀ x₂ + c₁₂ x₁ x₂` over `ℚ`. -/
@[ext]
structure TernaryQuadRat where
  c00 : ℚ
  c11 : ℚ
  c22 : ℚ
  c01 : ℚ
  c02 : ℚ
  c12 : ℚ
  deriving DecidableEq

/-- Zero ternary quadratic form. -/
def TernaryQuadRat.zero : TernaryQuadRat :=
  ⟨0, 0, 0, 0, 0, 0⟩

/-- Linear combination `α Q_a + β Q_b` of two rational ternary quadratic forms. -/
def TernaryQuadRat.linComb (α : ℚ) (Q_a : TernaryQuadRat) (β : ℚ) (Q_b : TernaryQuadRat) :
    TernaryQuadRat where
  c00 := α * Q_a.c00 + β * Q_b.c00
  c11 := α * Q_a.c11 + β * Q_b.c11
  c22 := α * Q_a.c22 + β * Q_b.c22
  c01 := α * Q_a.c01 + β * Q_b.c01
  c02 := α * Q_a.c02 + β * Q_b.c02
  c12 := α * Q_a.c12 + β * Q_b.c12

/-- Evaluation of `Q : TernaryQuadRat` in any `ℚ`-algebra `R` (such as `ℚ` or a cubic field `K`). -/
def TernaryQuadRat.evalAlgebra (Q : TernaryQuadRat) {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : Fin 3 → R) : R :=
  algebraMap ℚ R Q.c00 * (x 0) ^ 2 +
    algebraMap ℚ R Q.c11 * (x 1) ^ 2 +
    algebraMap ℚ R Q.c22 * (x 2) ^ 2 +
    algebraMap ℚ R Q.c01 * (x 0) * (x 1) +
    algebraMap ℚ R Q.c02 * (x 0) * (x 2) +
    algebraMap ℚ R Q.c12 * (x 1) * (x 2)

lemma TernaryQuadRat.evalAlgebra_linComb (α : ℚ) (Q_a : TernaryQuadRat) (β : ℚ)
    (Q_b : TernaryQuadRat) {R : Type*} [CommRing R] [Algebra ℚ R] (x : Fin 3 → R) :
    (TernaryQuadRat.linComb α Q_a β Q_b).evalAlgebra x =
      algebraMap ℚ R α * Q_a.evalAlgebra x + algebraMap ℚ R β * Q_b.evalAlgebra x := by
  unfold linComb evalAlgebra
  simp only [map_add, map_mul]
  ring

/-- Symmetric `3 × 3` Gram matrix `G(Q)` satisfying `xᵀ G(Q) x = 2 Q(x)`. -/
def TernaryQuadRat.gramMatrix (Q : TernaryQuadRat) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2 * Q.c00, Q.c01, Q.c02;
     Q.c01, 2 * Q.c11, Q.c12;
     Q.c02, Q.c12, 2 * Q.c22]

lemma TernaryQuadRat.gramMatrix_linComb (α : ℚ) (Q_a : TernaryQuadRat) (β : ℚ)
    (Q_b : TernaryQuadRat) :
    (TernaryQuadRat.linComb α Q_a β Q_b).gramMatrix =
      α • Q_a.gramMatrix + β • Q_b.gramMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramMatrix, linComb] <;> ring

/-- Reconstruction of a ternary quadratic form from a symmetric `3 × 3` Gram matrix `G`. -/
def TernaryQuadRat.fromSymMatrix (G : Matrix (Fin 3) (Fin 3) ℚ) : TernaryQuadRat where
  c00 := (1 / 2 : ℚ) * G 0 0
  c11 := (1 / 2 : ℚ) * G 1 1
  c22 := (1 / 2 : ℚ) * G 2 2
  c01 := (1 / 2 : ℚ) * (G 0 1 + G 1 0)
  c02 := (1 / 2 : ℚ) * (G 0 2 + G 2 0)
  c12 := (1 / 2 : ℚ) * (G 1 2 + G 2 1)

/-- Pullback `z ↦ Q(M z)` of `Q : TernaryQuadRat` along `M : Matrix (Fin 3) (Fin 3) ℚ`. -/
def TernaryQuadRat.pullback (Q : TernaryQuadRat) (M : Matrix (Fin 3) (Fin 3) ℚ) : TernaryQuadRat :=
  TernaryQuadRat.fromSymMatrix (M.transpose * Q.gramMatrix * M)

lemma TernaryQuadRat.gramMatrix_pullback (Q : TernaryQuadRat) (M : Matrix (Fin 3) (Fin 3) ℚ) :
    (Q.pullback M).gramMatrix = M.transpose * Q.gramMatrix * M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma TernaryQuadRat.pullback_pullback (Q : TernaryQuadRat)
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℚ) :
    (Q.pullback M₁).pullback M₂ = Q.pullback (M₁ * M₂) := by
  have hG : ((Q.pullback M₁).pullback M₂).gramMatrix = (Q.pullback (M₁ * M₂)).gramMatrix := by
    rw [gramMatrix_pullback, gramMatrix_pullback, gramMatrix_pullback, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hinj : ∀ Qa Qb : TernaryQuadRat, Qa.gramMatrix = Qb.gramMatrix → Qa = Qb := by
    intro Qa Qb h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h22 := congrFun (congrFun h 2) 2
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, vecCons_two_fin3] at h00 h11 h22 h01 h02 h12
    ext <;> linarith
  exact hinj _ _ hG

lemma TernaryQuadRat.pullback_one (Q : TernaryQuadRat) : Q.pullback 1 = Q := by
  have hG : (Q.pullback 1).gramMatrix = Q.gramMatrix := by
    rw [gramMatrix_pullback, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h00 := congrFun (congrFun hG 0) 0
  have h11 := congrFun (congrFun hG 1) 1
  have h22 := congrFun (congrFun hG 2) 2
  have h01 := congrFun (congrFun hG 0) 1
  have h02 := congrFun (congrFun hG 0) 2
  have h12 := congrFun (congrFun hG 1) 2
  simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, vecCons_two_fin3] at h00 h11 h22 h01 h02 h12
  ext <;> linarith

lemma TernaryQuadRat.evalAlgebra_pullback (Q : TernaryQuadRat) (M : Matrix (Fin 3) (Fin 3) ℚ)
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : Fin 3 → R) :
    (Q.pullback M).evalAlgebra z = Q.evalAlgebra ((M.map (algebraMap ℚ R)).mulVec z) := by
  have hc00 : (Q.pullback M).c00 =
      Q.c00 * M 0 0 ^ 2 + Q.c11 * M 1 0 ^ 2 + Q.c22 * M 2 0 ^ 2 +
        Q.c01 * M 0 0 * M 1 0 + Q.c02 * M 0 0 * M 2 0 + Q.c12 * M 1 0 * M 2 0 := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hc11 : (Q.pullback M).c11 =
      Q.c00 * M 0 1 ^ 2 + Q.c11 * M 1 1 ^ 2 + Q.c22 * M 2 1 ^ 2 +
        Q.c01 * M 0 1 * M 1 1 + Q.c02 * M 0 1 * M 2 1 + Q.c12 * M 1 1 * M 2 1 := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hc22 : (Q.pullback M).c22 =
      Q.c00 * M 0 2 ^ 2 + Q.c11 * M 1 2 ^ 2 + Q.c22 * M 2 2 ^ 2 +
        Q.c01 * M 0 2 * M 1 2 + Q.c02 * M 0 2 * M 2 2 + Q.c12 * M 1 2 * M 2 2 := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hc01 : (Q.pullback M).c01 =
      2 * Q.c00 * M 0 0 * M 0 1 + 2 * Q.c11 * M 1 0 * M 1 1 + 2 * Q.c22 * M 2 0 * M 2 1 +
        Q.c01 * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
        Q.c02 * (M 0 0 * M 2 1 + M 0 1 * M 2 0) +
        Q.c12 * (M 1 0 * M 2 1 + M 1 1 * M 2 0) := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hc02 : (Q.pullback M).c02 =
      2 * Q.c00 * M 0 0 * M 0 2 + 2 * Q.c11 * M 1 0 * M 1 2 + 2 * Q.c22 * M 2 0 * M 2 2 +
        Q.c01 * (M 0 0 * M 1 2 + M 0 2 * M 1 0) +
        Q.c02 * (M 0 0 * M 2 2 + M 0 2 * M 2 0) +
        Q.c12 * (M 1 0 * M 2 2 + M 1 2 * M 2 0) := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hc12 : (Q.pullback M).c12 =
      2 * Q.c00 * M 0 1 * M 0 2 + 2 * Q.c11 * M 1 1 * M 1 2 + 2 * Q.c22 * M 2 1 * M 2 2 +
        Q.c01 * (M 0 1 * M 1 2 + M 0 2 * M 1 1) +
        Q.c02 * (M 0 1 * M 2 2 + M 0 2 * M 2 1) +
        Q.c12 * (M 1 1 * M 2 2 + M 1 2 * M 2 1) := by
    simp [pullback, fromSymMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  unfold evalAlgebra
  rw [hc00, hc11, hc22, hc01, hc02, hc12]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, Fin.isValue,
    map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Canonical first quadratic form `Q₀(x) = x₁ x₂ - x₀²` over `ℚ`. -/
def canonicalQ0 : TernaryQuadRat :=
  ⟨-1, 0, 0, 0, 0, 1⟩

/-- Canonical second quadratic form `Q₁(c; x) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²` over `ℚ`. -/
def canonicalQ1 (c : CubicCoeffs) : TernaryQuadRat :=
  ⟨(c.a1 : ℚ), (c.a3 : ℚ), 0, (c.a2 : ℚ), 1, 0⟩

/-- Coercion of an integer triple `(x₀, x₁, x₂)` to `Fin 3 → ℚ`. -/
def intTripleToRat (x : ℤ × ℤ × ℤ) : Fin 3 → ℚ :=
  ![(x.1 : ℚ), (x.2.1 : ℚ), (x.2.2 : ℚ)]

/-- Coercion of an integer pair `(y₀, y₁)` to `Fin 2 → ℚ`. -/
def intPairToRat (y : ℤ × ℤ) : Fin 2 → ℚ :=
  ![(y.1 : ℚ), (y.2 : ℚ)]

/-- Determinant cubic `det(wy₀ G(Q_a) + wy₁ G(Q_b))` of a general rational conic pencil `(Q_a, Q_b)`. -/
def detPencil (Q_a Q_b : TernaryQuadRat) (wy : Fin 2 → ℚ) : ℚ :=
  (wy 0 • Q_a.gramMatrix + wy 1 • Q_b.gramMatrix).det

/-- Defining bidegree-`(2, 1)` surface equation `wy₀ Q_a(z) + wy₁ Q_b(z) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`. -/
def OnPencilSurface (Q_a Q_b : TernaryQuadRat) (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : Prop :=
  wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z = 0

/-- Coordinate-independent open complement `U(Q_a, Q_b) ⊂ S(Q_a, Q_b)` of all ten geometric
`(-1)`-curves (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q_a(z), Q_b(z)) ≠ (0, 0)` (off the four exceptional curves above the blown-up locus `M`) and
`detPencil Q_a Q_b wy ≠ 0` (off the six line components of the three singular conic fibers). -/
def OffPencilExceptional (Q_a Q_b : TernaryQuadRat) (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : Prop :=
  ¬ (Q_a.evalAlgebra z = 0 ∧ Q_b.evalAlgebra z = 0) ∧ detPencil Q_a Q_b wy ≠ 0

lemma canonicalQ0_eval_int (x : ℤ × ℤ × ℤ) :
    canonicalQ0.evalAlgebra (intTripleToRat x) = (Q0 x : ℚ) := by
  unfold canonicalQ0 TernaryQuadRat.evalAlgebra intTripleToRat Q0
  simp [vecCons_two_fin3]
  ring

lemma canonicalQ1_eval_int (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) :
    (canonicalQ1 c).evalAlgebra (intTripleToRat x) = (Q1 c x : ℚ) := by
  unfold canonicalQ1 TernaryQuadRat.evalAlgebra intTripleToRat Q1
  simp [vecCons_two_fin3]
  ring

lemma detPencil_canonical_int (c : CubicCoeffs) (y : ℤ × ℤ) :
    detPencil canonicalQ0 (canonicalQ1 c) (intPairToRat y) = (detCubic c y : ℚ) := by
  unfold detPencil canonicalQ0 canonicalQ1 TernaryQuadRat.gramMatrix intPairToRat detCubic evalCubic
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, vecCons_two_fin3]
  ring

lemma onPencilSurface_canonical_int_iff (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) :
    OnPencilSurface canonicalQ0 (canonicalQ1 c) (intTripleToRat x) (intPairToRat y) ↔
      OnSurface c x y := by
  unfold OnPencilSurface OnSurface
  rw [canonicalQ0_eval_int, canonicalQ1_eval_int]
  simp only [intPairToRat, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast Iff.rfl

lemma offPencilExceptional_canonical_int_iff (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) :
    OffPencilExceptional canonicalQ0 (canonicalQ1 c) (intTripleToRat x) (intPairToRat y) ↔
      OffExceptional c x y := by
  unfold OffPencilExceptional OffExceptional
  rw [canonicalQ0_eval_int, canonicalQ1_eval_int, detPencil_canonical_int]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ⟨hq0, hq1⟩ => h1 ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩,
      fun hd => h2 (by exact_mod_cast hd)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ⟨hq0, hq1⟩ => h1 ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩,
      fun hd => h2 (by exact_mod_cast hd)⟩⟩

lemma onPencilSurface_scale {Q_a Q_b : TernaryQuadRat} {z : Fin 3 → ℚ} {wy : Fin 2 → ℚ}
    {α β : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    OnPencilSurface Q_a Q_b (α • z) (β • wy) ↔ OnPencilSurface Q_a Q_b z wy := by
  have hQ_scale : ∀ Q : TernaryQuadRat, Q.evalAlgebra (α • z) = α ^ 2 * Q.evalAlgebra z := by
    intro Q
    unfold TernaryQuadRat.evalAlgebra
    simp only [Pi.smul_apply, smul_eq_mul, algMap_rat_self]
    ring
  unfold OnPencilSurface
  rw [hQ_scale Q_a, hQ_scale Q_b]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrew : (β * wy 0) * (α ^ 2 * Q_a.evalAlgebra z) +
      (β * wy 1) * (α ^ 2 * Q_b.evalAlgebra z) =
      (β * α ^ 2) * (wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z) := by ring
  rw [hrew, mul_eq_zero]
  have hnz : β * α ^ 2 ≠ 0 := mul_ne_zero hβ (pow_ne_zero 2 hα)
  exact ⟨fun h => h.resolve_left hnz, Or.inr⟩

lemma offPencilExceptional_scale {Q_a Q_b : TernaryQuadRat} {z : Fin 3 → ℚ} {wy : Fin 2 → ℚ}
    {α β : ℚ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    OffPencilExceptional Q_a Q_b (α • z) (β • wy) ↔ OffPencilExceptional Q_a Q_b z wy := by
  have hQ_scale : ∀ Q : TernaryQuadRat, Q.evalAlgebra (α • z) = α ^ 2 * Q.evalAlgebra z := by
    intro Q
    unfold TernaryQuadRat.evalAlgebra
    simp only [Pi.smul_apply, smul_eq_mul, algMap_rat_self]
    ring
  have hdet_scale : detPencil Q_a Q_b (β • wy) = β ^ 3 * detPencil Q_a Q_b wy := by
    unfold detPencil
    have hmat : (β • wy) 0 • Q_a.gramMatrix + (β • wy) 1 • Q_b.gramMatrix =
        β • (wy 0 • Q_a.gramMatrix + wy 1 • Q_b.gramMatrix) := by
      ext i j; simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  unfold OffPencilExceptional
  rw [hQ_scale Q_a, hQ_scale Q_b, hdet_scale]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hβ3 : β ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  simp only [mul_eq_zero, hα2, hβ3, false_or, ne_eq]

/-! ### Section 2: General Non-Split `(1, 3)` Pencils and `GL₃(ℚ) × GL₂(ℚ)` Normal Form -/

/-- A rational conic pencil `(Q_a, Q_b)` is of **non-split `(1, 3)` blow-up type** over a cubic
field `K / ℚ` (`Module.finrank ℚ K = 3`) with `ℚ`-rational base point `[v₀] ∈ ℙ²(ℚ)` and degree-`3`
closed point `[w] ∈ ℙ²(K)` when:
1. `v₀ ≠ 0` and `LinearIndependent ℚ w` (`[w]` lies on no `ℚ`-rational line in `ℙ²`, equivalently
   its three geometric conjugates in `ℙ²(ℚ̄)` are non-collinear and in general linear position with
   `[v₀]`);
2. `Q_a` and `Q_b` vanish at both `v₀` (over `ℚ`) and `w` (over `K`); and
3. `Q_a` and `Q_b` are `ℚ`-linearly independent (`α Q_a + β Q_b = 0 ⟹ α = β = 0`), so they span
   the `2`-dimensional pencil `H⁰(ℙ²_ℚ, ℐ_M(2))`. -/
structure IsOneThreePencil (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (v0 : Fin 3 → ℚ) (w : Fin 3 → K) (Q_a Q_b : TernaryQuadRat) : Prop where
  finrank_eq : Module.finrank ℚ K = 3
  v0_ne_zero : v0 ≠ 0
  w_linIndep : LinearIndependent ℚ w
  Qa_v0 : Q_a.evalAlgebra v0 = 0
  Qb_v0 : Q_b.evalAlgebra v0 = 0
  Qa_w : Q_a.evalAlgebra w = 0
  Qb_w : Q_b.evalAlgebra w = 0
  pencil_indep : ∀ α β : ℚ, TernaryQuadRat.linComb α Q_a β Q_b = TernaryQuadRat.zero →
    α = 0 ∧ β = 0

private def mkBasis3 {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hfin : Module.finrank ℚ V = 3) {v : Fin 3 → V} (hli : LinearIndependent ℚ v) :
    Module.Basis (Fin 3) ℚ V :=
  Module.Basis.mk hli (by
    have hsp : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = Module.finrank ℚ V := by
      rw [finrank_span_eq_card hli, hfin]; decide
    exact (Submodule.eq_top_of_finrank_eq hsp).ge)

private lemma li_powers_of_not_rat {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hfin : Module.finrank ℚ K = 3) {θ₀ : K} (hnot : ∀ q : ℚ, algebraMap ℚ K q ≠ θ₀) :
    LinearIndependent ℚ ![1, θ₀, θ₀ ^ 2] := by
  let F := IntermediateField.adjoin ℚ ({θ₀} : Set K)
  have hint : IsIntegral ℚ θ₀ := Algebra.IsIntegral.isIntegral θ₀
  have hF_deg : Module.finrank ℚ F = (minpoly ℚ θ₀).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hmul := Module.finrank_mul_finrank ℚ F K
  rw [hfin, hF_deg] at hmul
  have hdeg_pos : 0 < (minpoly ℚ θ₀).natDegree := minpoly.natDegree_pos hint
  have hdeg_ne1 : (minpoly ℚ θ₀).natDegree ≠ 1 := by
    intro h1
    have hmon := minpoly.monic hint
    have hlc : (minpoly ℚ θ₀).coeff 1 = 1 := by
      have : (minpoly ℚ θ₀).leadingCoeff = 1 := hmon
      rwa [Polynomial.leadingCoeff, h1] at this
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le (p := minpoly ℚ θ₀)
    rw [hlc, map_one, one_mul] at heq
    have haev := minpoly.aeval ℚ θ₀
    rw [heq, map_add, aeval_X, aeval_C] at haev
    exact hnot (-(minpoly ℚ θ₀).coeff 0) (by rw [map_neg]; linear_combination -haev)
  have hdeg3 : (minpoly ℚ θ₀).natDegree = 3 := by
    have hdvd : (minpoly ℚ θ₀).natDegree ∣ 3 := ⟨Module.finrank F K, hmul.symm⟩
    have hle : (minpoly ℚ θ₀).natDegree ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hne2 : (minpoly ℚ θ₀).natDegree ≠ 2 := fun h2 => by rw [h2] at hmul; omega
    omega
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  let P : ℚ[X] := C (g 0) + C (g 1) * X + C (g 2) * X ^ 2
  have haevP : Polynomial.aeval θ₀ P = 0 := by
    dsimp only [P]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
    rw [Fin.sum_univ_three] at hg
    simpa [Algebra.smul_def] using hg
  have hdvd : minpoly ℚ θ₀ ∣ P := minpoly.dvd ℚ θ₀ haevP
  have hP_deg : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    dsimp only [P]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have hN0 : N ≠ 0 := by omega
    have hN1 : (1 = N) = False := eq_false (by omega)
    have hN2 : N ≠ 2 := by omega
    simp [hN0, hN1, hN2]
  have hP0 : P = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by omega)
  intro i
  fin_cases i
  · have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hP0
    simpa [P] using h0
  · have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hP0
    simpa [P] using h1
  · have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hP0
    simpa [P] using h2

/-- From any `θ₀ ∈ K \ ℚ` in a cubic field `K / ℚ`, clearing denominators produces an positive
integer `D ∈ ℕ` (`0 < D`) and `c : CubicCoeffs` with `NoRatRoot c` such that `θ = D * θ₀` satisfies
`θ³ + a₁ θ² + a₂ θ + a₃ = 0` and `LinearIndependent ℚ ![1, θ, θ ^ 2]`. -/
private lemma exists_integral_primitive_cubic {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hfin : Module.finrank ℚ K = 3) {θ₀ : K}
    (hnot : ∀ q : ℚ, algebraMap ℚ K q ≠ θ₀) :
    ∃ (D : ℕ) (c : CubicCoeffs), 0 < D ∧ NoRatRoot c ∧
      let θ : K := (D : K) * θ₀
      LinearIndependent ℚ ![1, θ, θ ^ 2] ∧
        θ ^ 3 + (c.a1 : K) * θ ^ 2 + (c.a2 : K) * θ + (c.a3 : K) = 0 := by
  have hli0 := li_powers_of_not_rat hfin hnot
  let b0 := mkBasis3 hfin hli0
  let α : Fin 3 → ℚ := b0.repr (θ₀ ^ 3)
  have hθ0_cub : θ₀ ^ 3 =
      algebraMap ℚ K (α 0) + algebraMap ℚ K (α 1) * θ₀ + algebraMap ℚ K (α 2) * θ₀ ^ 2 := by
    have hsum := (b0.sum_repr (θ₀ ^ 3)).symm
    rw [Fin.sum_univ_three] at hsum
    have hb0 : b0 0 = 1 := by simp [b0, mkBasis3]
    have hb1 : b0 1 = θ₀ := by simp [b0, mkBasis3]
    have hb2 : b0 2 = θ₀ ^ 2 := by simp [b0, mkBasis3]
    rw [hb0, hb1, hb2] at hsum
    simpa [α, Algebra.smul_def, mul_one] using hsum
  let D : ℕ := (α 2).den * (α 1).den * (α 0).den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (α 2).pos (α 1).pos) (α 0).pos
  let a1 : ℤ := -((α 2).num * (((α 1).den * (α 0).den : ℕ) : ℤ))
  let a2 : ℤ := -((α 1).num * (((α 2).den * (α 0).den * D : ℕ) : ℤ))
  let a3 : ℤ := -((α 0).num * (((α 2).den * (α 1).den * D ^ 2 : ℕ) : ℤ))
  let c : CubicCoeffs := ⟨a1, a2, a3⟩
  have ha1_q : (a1 : ℚ) = -(D : ℚ) * α 2 := by
    dsimp only [a1, D]; push_cast; rw [rat_num_cast_eq (α 2)]; ring
  have ha2_q : (a2 : ℚ) = -(D : ℚ) ^ 2 * α 1 := by
    dsimp only [a2, D]; push_cast; rw [rat_num_cast_eq (α 1)]; ring
  have ha3_q : (a3 : ℚ) = -(D : ℚ) ^ 3 * α 0 := by
    dsimp only [a3, D]; push_cast; rw [rat_num_cast_eq (α 0)]; ring
  set θ : K := (D : K) * θ₀
  have hli_θ : LinearIndependent ℚ ![1, θ, θ ^ 2] := by
    refine li_powers_of_not_rat hfin fun q hq => ?_
    apply hnot (q / (D : ℚ))
    have hDK : (D : K) = algebraMap ℚ K (D : ℚ) := by simp
    have hDK_ne : (D : K) ≠ 0 := by
      rw [hDK]
      exact (_root_.map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hD_pos.ne')
    rw [map_div₀, ← hDK, hq, mul_div_cancel_left₀ θ₀ hDK_ne]
  have hcub_θ : θ ^ 3 + (c.a1 : K) * θ ^ 2 + (c.a2 : K) * θ + (c.a3 : K) = 0 := by
    have hcast : ∀ n : ℤ, (n : K) = algebraMap ℚ K (n : ℚ) := fun n => by simp
    have hDK : (D : K) = algebraMap ℚ K (D : ℚ) := by simp
    dsimp only [θ, c]
    rw [hcast a1, hcast a2, hcast a3, ha1_q, ha2_q, ha3_q, hDK]
    have h1 : (algebraMap ℚ K (D : ℚ) * θ₀) ^ 3 =
        (algebraMap ℚ K (D : ℚ)) ^ 3 * θ₀ ^ 3 := by ring
    rw [h1, hθ0_cub]
    simp only [map_neg, map_mul, map_pow]
    ring
  have hno_root : NoRatRoot c := by
    intro u v huv hev
    by_cases hv0 : v = 0
    · have hu_ne : u ≠ 0 := huv.resolve_right (not_not.mpr hv0)
      unfold evalCubic at hev
      rw [hv0] at hev
      simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), add_zero] at hev
      rcases mul_eq_zero.mp (show u * u ^ 2 = 0 by linear_combination hev) with hu0 | hu2
      · exact hu_ne hu0
      · rcases mul_eq_zero.mp (show u * u = 0 by linear_combination hu2) with hu0 | hu0 <;>
          exact hu_ne hu0
    · let q : ℚ := (u : ℚ) / (v : ℚ)
      have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv0
      have hq_cub : q ^ 3 + (c.a1 : ℚ) * q ^ 2 + (c.a2 : ℚ) * q + (c.a3 : ℚ) = 0 := by
        have hev_q : (evalCubic c u v : ℚ) = 0 := by exact_mod_cast hev
        unfold evalCubic at hev_q
        push_cast at hev_q
        dsimp only [q]
        field_simp [hv_q]
        linarith
      have hq_K : (algebraMap ℚ K q) ^ 3 + (c.a1 : K) * (algebraMap ℚ K q) ^ 2 +
          (c.a2 : K) * algebraMap ℚ K q + (c.a3 : K) = 0 := by
        have := congrArg (algebraMap ℚ K) hq_cub
        simpa [map_add, map_mul, map_pow] using this
      have hdiff : (θ - algebraMap ℚ K q) *
          (θ ^ 2 + (algebraMap ℚ K q + (c.a1 : K)) * θ +
            ((algebraMap ℚ K q) ^ 2 + (c.a1 : K) * algebraMap ℚ K q + (c.a2 : K))) = 0 := by
        linear_combination hcub_θ - hq_K
      rcases mul_eq_zero.mp hdiff with hlin | hquad
      · have hg := Fintype.linearIndependent_iff.mp hli_θ ![-q, 1, 0] (by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
            Algebra.smul_def, map_neg, map_one, map_zero, zero_mul, add_zero, one_mul, mul_one]
          linear_combination hlin) 1
        norm_num at hg
      · have hg := Fintype.linearIndependent_iff.mp hli_θ
          ![q ^ 2 + (c.a1 : ℚ) * q + (c.a2 : ℚ), q + (c.a1 : ℚ), 1] (by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
            Algebra.smul_def, map_add, map_mul, map_pow, map_intCast, map_one, one_mul, mul_one]
          linear_combination hquad) 2
        norm_num at hg
  exact ⟨D, c, hD_pos, hno_root, hli_θ, hcub_θ⟩

private lemma exists_two_perp_v0 {v0 : Fin 3 → ℚ} (hv0 : v0 ≠ 0) :
    ∃ r_a r_b : Fin 3 → ℚ,
      dotProduct r_a v0 = 0 ∧ dotProduct r_b v0 = 0 ∧
      ∀ α β : ℚ, α • r_a + β • r_b = 0 → α = 0 ∧ β = 0 := by
  by_cases h0 : v0 0 ≠ 0
  · refine ⟨![-v0 1, v0 0, 0], ![-v0 2, 0, v0 0], ?_, ?_, fun α β h => ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [vecCons_two_fin3] at h1 h2
      exact ⟨h1.resolve_right h0, h2.resolve_right h0⟩
  · push Not at h0
    by_cases h1 : v0 1 ≠ 0
    · refine ⟨![v0 1, -v0 0, 0], ![0, -v0 2, v0 1], ?_, ?_, fun α β h => ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · have ha := congrFun h 0
        have hb := congrFun h 2
        simp [vecCons_two_fin3] at ha hb
        exact ⟨ha.resolve_right h1, hb.resolve_right h1⟩
    · push Not at h1
      have h2 : v0 2 ≠ 0 := fun h2 => hv0 (by
        ext i; fin_cases i <;> simp [h0, h1, h2])
      refine ⟨![v0 2, 0, -v0 0], ![0, v0 2, -v0 1], ?_, ?_, fun α β h => ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · have ha := congrFun h 0
        have hb := congrFun h 1
        simp at ha hb
        exact ⟨ha.resolve_right h2, hb.resolve_right h2⟩

private lemma quad_eq_linComb_of_vanish_canonical {K : Type*} [Field K] [Algebra ℚ K]
    (c : CubicCoeffs) {θ : K} (hli : LinearIndependent ℚ ![1, θ, θ ^ 2])
    (hcub : θ ^ 3 + (c.a1 : K) * θ ^ 2 + (c.a2 : K) * θ + (c.a3 : K) = 0)
    (Q' : TernaryQuadRat)
    (h0 : Q'.evalAlgebra (![0, 0, 1] : Fin 3 → ℚ) = 0)
    (hθ : Q'.evalAlgebra (![θ, 1, θ ^ 2] : Fin 3 → K) = 0) :
    Q' = TernaryQuadRat.linComb Q'.c12 canonicalQ0 Q'.c02 (canonicalQ1 c) := by
  have hc22 : Q'.c22 = 0 := by
    unfold TernaryQuadRat.evalAlgebra at h0
    simpa [vecCons_two_fin3] using h0
  have hrel :
      (Q'.c11 - Q'.c02 * (c.a3 : ℚ)) • (1 : K) +
        (Q'.c01 - Q'.c02 * (c.a2 : ℚ)) • θ +
        (Q'.c00 + Q'.c12 - Q'.c02 * (c.a1 : ℚ)) • θ ^ 2 = 0 := by
    unfold TernaryQuadRat.evalAlgebra at hθ
    rw [hc22, map_zero, zero_mul] at hθ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
      Algebra.smul_def, map_sub, map_add, map_mul, map_intCast, mul_one, one_pow] at hθ ⊢
    linear_combination hθ - algebraMap ℚ K Q'.c02 * hcub
  have hg := Fintype.linearIndependent_iff.mp hli
    ![Q'.c11 - Q'.c02 * (c.a3 : ℚ),
      Q'.c01 - Q'.c02 * (c.a2 : ℚ),
      Q'.c00 + Q'.c12 - Q'.c02 * (c.a1 : ℚ)]
    (by rw [Fin.sum_univ_three]; simpa [vecCons_two_fin3] using hrel)
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3] at hg0 hg1 hg2
  ext <;> simp [TernaryQuadRat.linComb, canonicalQ0, canonicalQ1, hc22] <;> linarith

/-- **`GL₃(ℚ) × GL₂(ℚ)` Normal-Form Theorem for Non-Split `(1, 3)` Conic-Bundle Pencils**:
Every rational conic pencil `(Q_a, Q_b)` of non-split `(1, 3)` blow-up type over a cubic field
`K / ℚ` (`IsOneThreePencil K v0 w Q_a Q_b`) admits an integral binary cubic coefficient triple
`c : CubicCoeffs` with `NoRatRoot c`, an algebraic integer primitive element `θ : K` of `cubicPolyInt c`,
and invertible coordinate matrices `A : Matrix (Fin 3) (Fin 3) ℚ` (`IsUnit A.det`) and
`My : Matrix (Fin 2) (Fin 2) ℚ` (`IsUnit My.det`) aligning `[v₀]` with `[0 : 0 : 1]` and `[w]`
with `[θ : 1 : θ²]`, transforming the bidegree-`(2, 1)` surface equation identically into
`OnPencilSurface canonicalQ0 (canonicalQ1 c)` and preserving the open complement
`OffPencilExceptional` off all ten geometric `(-1)`-curves. -/
theorem exists_normalForm_of_one_three_pencil
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {v0 : Fin 3 → ℚ} {w : Fin 3 → K} {Q_a Q_b : TernaryQuadRat}
    (hp : IsOneThreePencil K v0 w Q_a Q_b) :
    ∃ (c : CubicCoeffs) (θ : K) (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ),
      NoRatRoot c ∧
      LinearIndependent ℚ ![1, θ, θ ^ 2] ∧
      θ ^ 3 + (c.a1 : K) * θ ^ 2 + (c.a2 : K) * θ + (c.a3 : K) = 0 ∧
      IsUnit A.det ∧
      IsUnit My.det ∧
      A.mulVec v0 = ![0, 0, 1] ∧
      (∃ μ : K, μ ≠ 0 ∧ (A.map (algebraMap ℚ K)).mulVec w = ![μ * θ, μ, μ * θ ^ 2]) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z =
          (My.mulVec wy) 0 * canonicalQ0.evalAlgebra (A.mulVec z) +
            (My.mulVec wy) 1 * (canonicalQ1 c).evalAlgebra (A.mulVec z)) ∧
      (∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
        OffPencilExceptional Q_a Q_b z wy ↔
          OffPencilExceptional canonicalQ0 (canonicalQ1 c) (A.mulVec z) (My.mulVec wy)) := by
  -- Step 1: Build the `ℚ`-linear isomorphism `Ψ_w : (Fin 3 → ℚ) ≃ₗ[ℚ] K` from `b_w = mkBasis3`
  let b_w := mkBasis3 hp.finrank_eq hp.w_linIndep
  have hbw_apply : ∀ j : Fin 3, b_w j = w j := fun j => by simp [b_w, mkBasis3]
  -- Pick two linearly independent rational vectors `r_a, r_b ⊥ v0`
  obtain ⟨r_a, r_b, hra_perp, hrb_perp, hrab_ind⟩ := exists_two_perp_v0 hp.v0_ne_zero
  let μ₀ : K := ∑ j : Fin 3, algebraMap ℚ K (r_a j) * w j
  let η₀ : K := ∑ j : Fin 3, algebraMap ℚ K (r_b j) * w j
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h0
    have hrepr : b_w.equivFun.symm r_a = 0 := by
      rw [Module.Basis.equivFun_symm_apply]
      simpa [μ₀, hbw_apply, Algebra.smul_def] using h0
    have hra0 : r_a = 0 := b_w.equivFun.symm.injective (hrepr.trans (map_zero _).symm)
    have h10 : (1 : ℚ) = 0 := (hrab_ind 1 0 (by simp [hra0])).1
    norm_num at h10
  let θ₀ : K := η₀ / μ₀
  have hθ₀_not_rat : ∀ q : ℚ, algebraMap ℚ K q ≠ θ₀ := by
    intro q hq
    have hη_eq : η₀ = algebraMap ℚ K q * μ₀ := by
      change algebraMap ℚ K q = η₀ / μ₀ at hq
      rw [hq, div_mul_cancel₀ _ hμ₀_ne]
    have hcomb : b_w.equivFun.symm ((-q) • r_a + (1 : ℚ) • r_b) = 0 := by
      rw [map_add, map_smul, map_smul, one_smul]
      have h_ra : b_w.equivFun.symm r_a = μ₀ := by
        rw [Module.Basis.equivFun_symm_apply]
        simp [μ₀, hbw_apply, Algebra.smul_def]
      have h_rb : b_w.equivFun.symm r_b = η₀ := by
        rw [Module.Basis.equivFun_symm_apply]
        simp [η₀, hbw_apply, Algebra.smul_def]
      rw [h_ra, h_rb, Algebra.smul_def, map_neg, hη_eq]
      ring
    have hrel0 : (-q) • r_a + (1 : ℚ) • r_b = 0 :=
      b_w.equivFun.symm.injective (hcomb.trans (map_zero _).symm)
    have h10 : (1 : ℚ) = 0 := (hrab_ind (-q) 1 hrel0).2
    norm_num at h10
  -- Step 2: Obtain integral primitive cubic element `θ = D * θ₀` and `c : CubicCoeffs` (`NoRatRoot c`)
  obtain ⟨D, c, hD_pos, hno_root, hli_θ, hcub_θ⟩ :=
    exists_integral_primitive_cubic hp.finrank_eq hθ₀_not_rat
  set θ : K := (D : K) * θ₀
  have hμ₀_θ : μ₀ * θ = ∑ j : Fin 3, algebraMap ℚ K ((D : ℚ) * r_b j) * w j := by
    have hDK : (D : K) = algebraMap ℚ K (D : ℚ) := by simp
    have hμθ₀ : μ₀ * θ₀ = η₀ := mul_div_cancel₀ η₀ hμ₀_ne
    calc μ₀ * θ = (D : K) * (μ₀ * θ₀) := by dsimp only [θ]; ring
      _ = algebraMap ℚ K (D : ℚ) * η₀ := by rw [hDK, hμθ₀]
      _ = ∑ j : Fin 3, algebraMap ℚ K ((D : ℚ) * r_b j) * w j := by
          dsimp only [η₀]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  -- Raw third row `r_c := b_w.repr (μ₀ * θ ^ 2)`
  let r_c : Fin 3 → ℚ := b_w.repr (μ₀ * θ ^ 2)
  have hrc_w : ∑ j : Fin 3, algebraMap ℚ K (r_c j) * w j = μ₀ * θ ^ 2 := by
    have h := b_w.sum_repr (μ₀ * θ ^ 2)
    simpa [r_c, hbw_apply, Algebra.smul_def] using h
  -- Check `{μ₀ * θ, μ₀, μ₀ * θ ^ 2}` is `ℚ`-linearly independent, hence `{D • r_b, r_a, r_c}` is
  have hli_μθ : LinearIndependent ℚ ![μ₀ * θ, μ₀, μ₀ ^ 1 * θ ^ 2] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
      Algebra.smul_def, pow_one] at hg
    have hfac : μ₀ * (algebraMap ℚ K (g 1) * 1 + algebraMap ℚ K (g 0) * θ +
        algebraMap ℚ K (g 2) * θ ^ 2) = 0 := by linear_combination hg
    have hinner := (mul_eq_zero.mp hfac).resolve_left hμ₀_ne
    have hg' := Fintype.linearIndependent_iff.mp hli_θ ![g 1, g 0, g 2] (by
      rw [Fin.sum_univ_three]
      simpa [Algebra.smul_def, vecCons_two_fin3] using hinner)
    intro i; fin_cases i
    · exact hg' 1
    · exact hg' 0
    · exact hg' 2
  have hli_rows0 : LinearIndependent ℚ ![(D : ℚ) • r_b, r_a, r_c] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have himg := congrArg b_w.equivFun.symm hg
    rw [map_zero, Fin.sum_univ_three] at himg
    simp only [map_add, map_smul, Module.Basis.equivFun_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, vecCons_two_fin3, hbw_apply] at himg
    have hw_0 : (D : ℚ) • ∑ i : Fin 3, r_b i • w i = μ₀ * θ := by
      rw [Algebra.smul_def, hμ₀_θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, mul_assoc]
    have hw_1 : ∑ i : Fin 3, r_a i • w i = μ₀ := by
      dsimp only [μ₀]; simp [Algebra.smul_def]
    have hw_2 : ∑ i : Fin 3, r_c i • w i = μ₀ ^ 1 * θ ^ 2 := by
      rw [pow_one]; simpa [Algebra.smul_def] using hrc_w
    rw [hw_0, hw_1, hw_2] at himg
    exact Fintype.linearIndependent_iff.mp hli_μθ g (by rw [Fin.sum_univ_three]; exact himg)
  -- Since `{D • r_b, r_a, r_c}` spans `Fin 3 → ℚ` and `r_a, r_b ⊥ v0 ≠ 0`, `s := dotProduct r_c v0 ≠ 0`
  let s : ℚ := dotProduct r_c v0
  have hs_ne : s ≠ 0 := by
    intro hs0
    let A0 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![(D : ℚ) • r_b, r_a, r_c]
    have hA0_v0 : A0.mulVec v0 = 0 := by
      ext i; fin_cases i
      · change dotProduct ((D : ℚ) • r_b) v0 = 0
        rw [smul_dotProduct, hrb_perp, smul_zero]
      · change dotProduct r_a v0 = 0; exact hra_perp
      · change dotProduct r_c v0 = 0; exact hs0
    let b_r0 := mkBasis3 (Module.finrank_fin_fun ℚ) hli_rows0
    have hspan : ∀ k : Fin 3, ∃ c_k : Fin 3 → ℚ, ∑ i : Fin 3, c_k i • A0 i = Pi.single k 1 := by
      intro k
      refine ⟨b_r0.repr (Pi.single k 1), ?_⟩
      ext j
      have hj := congrFun (b_r0.sum_repr (Pi.single k 1)) j
      simpa [b_r0, mkBasis3, A0] using hj
    choose C_inv hC_inv using hspan
    let B0 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of C_inv
    have hBA0 : B0 * A0 = 1 := by
      ext k j
      rw [Matrix.mul_apply]
      have hkj := congrFun (hC_inv k) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B0, Matrix.of_apply] at hkj ⊢
      rw [hkj]
      by_cases h : k = j <;> simp [Matrix.one_apply, h, eq_comm]
    have hv0_eq : v0 = (B0 * A0).mulVec v0 := by rw [hBA0, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hA0_v0, Matrix.mulVec_zero] at hv0_eq
    exact hp.v0_ne_zero hv0_eq
  -- Step 3: Scale all three rows by `s⁻¹` so `A.mulVec v0 = ![0, 0, 1]` and `A_K w = ![μ θ, μ, μ θ²]`
  let A : Matrix (Fin 3) (Fin 3) ℚ :=
    s⁻¹ • Matrix.of ![(D : ℚ) • r_b, r_a, r_c]
  have hli_rowsA : LinearIndependent ℚ (fun i : Fin 3 => A i) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hscaled : ∑ i : Fin 3, (s⁻¹ * g i) • (![(D : ℚ) • r_b, r_a, r_c] i) = 0 := by
      ext j
      have hj := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A,
        Matrix.smul_apply, Matrix.of_apply] at hj ⊢
      rw [← hj]
      refine Finset.sum_congr rfl fun i _ => by ring
    intro i
    have h0 := Fintype.linearIndependent_iff.mp hli_rows0 _ hscaled i
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hs_ne)
  have hAdet_unit : IsUnit A.det := by
    let bA := mkBasis3 (Module.finrank_fin_fun ℚ) hli_rowsA
    have hspan : ∀ k : Fin 3, ∃ c_k : Fin 3 → ℚ, ∑ i : Fin 3, c_k i • A i = Pi.single k 1 := by
      intro k
      refine ⟨bA.repr (Pi.single k 1), ?_⟩
      simpa [bA, mkBasis3] using bA.sum_repr (Pi.single k 1)
    choose C_inv hC_inv using hspan
    let BA : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of C_inv
    have hBA : BA * A = 1 := by
      ext k j
      rw [Matrix.mul_apply]
      have hkj := congrFun (hC_inv k) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BA, Matrix.of_apply] at hkj ⊢
      rw [hkj]
      by_cases h : k = j <;> simp [Matrix.one_apply, h, eq_comm]
    have hdet1 : BA.det * A.det = 1 := by rw [← Matrix.det_mul, hBA, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1)
  have hA_v0 : A.mulVec v0 = ![0, 0, 1] := by
    ext i; fin_cases i
    · change dotProduct (s⁻¹ • ((D : ℚ) • r_b)) v0 = 0
      rw [smul_dotProduct, smul_dotProduct, hrb_perp, smul_zero, smul_zero]
    · change dotProduct (s⁻¹ • r_a) v0 = 0
      rw [smul_dotProduct, hra_perp, smul_zero]
    · change dotProduct (s⁻¹ • r_c) v0 = 1
      rw [smul_dotProduct]; change s⁻¹ * s = 1; exact inv_mul_cancel₀ hs_ne
  let μ : K := algebraMap ℚ K s⁻¹ * μ₀
  have hμ_ne : μ ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero (algebraMap ℚ K)).mpr (inv_ne_zero hs_ne)) hμ₀_ne
  have hA_w : (A.map (algebraMap ℚ K)).mulVec w = ![μ * θ, μ, μ * θ ^ 2] := by
    ext i; fin_cases i
    · change ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * ((D : ℚ) * r_b j)) * w j = μ * θ
      calc ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * ((D : ℚ) * r_b j)) * w j
          = algebraMap ℚ K s⁻¹ * ∑ j : Fin 3, algebraMap ℚ K ((D : ℚ) * r_b j) * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = μ * θ := by rw [← hμ₀_θ]; dsimp only [μ]; ring
    · change ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * r_a j) * w j = μ
      calc ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * r_a j) * w j
          = algebraMap ℚ K s⁻¹ * μ₀ := by
            dsimp only [μ₀]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = μ := rfl
    · change ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * r_c j) * w j = μ * θ ^ 2
      calc ∑ j : Fin 3, algebraMap ℚ K (s⁻¹ * r_c j) * w j
          = algebraMap ℚ K s⁻¹ * ∑ j : Fin 3, algebraMap ℚ K (r_c j) * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = μ * θ ^ 2 := by rw [hrc_w]; dsimp only [μ]; ring
  -- Step 4: Pull back `Q_a, Q_b` along `A⁻¹` and identify with linear combinations of `Q₀, Q₁(c)`
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet_unit
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet_unit
  let Q'_a := Q_a.pullback A⁻¹
  let Q'_b := Q_b.pullback A⁻¹
  have hQa_rec : Q'_a.pullback A = Q_a := by
    dsimp only [Q'_a]; rw [TernaryQuadRat.pullback_pullback, hA_inv_mul, TernaryQuadRat.pullback_one]
  have hQb_rec : Q'_b.pullback A = Q_b := by
    dsimp only [Q'_b]; rw [TernaryQuadRat.pullback_pullback, hA_inv_mul, TernaryQuadRat.pullback_one]
  have hQa_gram : Q_a.gramMatrix = A.transpose * Q'_a.gramMatrix * A := by
    rw [← hQa_rec, TernaryQuadRat.gramMatrix_pullback]
  have hQb_gram : Q_b.gramMatrix = A.transpose * Q'_b.gramMatrix * A := by
    rw [← hQb_rec, TernaryQuadRat.gramMatrix_pullback]
  have hQa_pull_ev : ∀ z : Fin 3 → ℚ, Q_a.evalAlgebra z = Q'_a.evalAlgebra (A.mulVec z) := by
    intro z
    rw [← hQa_rec, TernaryQuadRat.evalAlgebra_pullback,
      show A.map (algebraMap ℚ ℚ) = A by ext i j; rfl]
  have hQb_pull_ev : ∀ z : Fin 3 → ℚ, Q_b.evalAlgebra z = Q'_b.evalAlgebra (A.mulVec z) := by
    intro z
    rw [← hQb_rec, TernaryQuadRat.evalAlgebra_pullback,
      show A.map (algebraMap ℚ ℚ) = A by ext i j; rfl]
  have hAinv_001 : A⁻¹.mulVec (![0, 0, 1] : Fin 3 → ℚ) = v0 := by
    rw [← hA_v0, Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec]
  have hAinv_w : ((A⁻¹.map (algebraMap ℚ K)).mulVec ![μ * θ, μ, μ * θ ^ 2]) = w := by
    rw [← hA_w, Matrix.mulVec_mulVec, ← Matrix.map_mul, hA_inv_mul,
      Matrix.map_one (algebraMap ℚ K) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hvanish_θ : ∀ {Q : TernaryQuadRat}, Q.evalAlgebra w = 0 →
      (Q.pullback A⁻¹).evalAlgebra (![θ, 1, θ ^ 2] : Fin 3 → K) = 0 := by
    intro Q hQw
    have hscaled : (Q.pullback A⁻¹).evalAlgebra (![μ * θ, μ, μ * θ ^ 2] : Fin 3 → K) = 0 := by
      rw [TernaryQuadRat.evalAlgebra_pullback, hAinv_w, hQw]
    have hhom : (Q.pullback A⁻¹).evalAlgebra (![μ * θ, μ, μ * θ ^ 2] : Fin 3 → K) =
        μ ^ 2 * (Q.pullback A⁻¹).evalAlgebra (![θ, 1, θ ^ 2] : Fin 3 → K) := by
      unfold TernaryQuadRat.evalAlgebra
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3]
      ring
    rw [hhom] at hscaled
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hμ_ne)
  obtain ⟨α₀, α₁, hQ'a_eq⟩ :
      ∃ α₀ α₁ : ℚ, Q'_a = TernaryQuadRat.linComb α₀ canonicalQ0 α₁ (canonicalQ1 c) :=
    ⟨Q'_a.c12, Q'_a.c02,
      quad_eq_linComb_of_vanish_canonical c hli_θ hcub_θ Q'_a
        (by dsimp only [Q'_a]; rw [TernaryQuadRat.evalAlgebra_pullback,
          show A⁻¹.map (algebraMap ℚ ℚ) = A⁻¹ by ext i j; rfl, hAinv_001, hp.Qa_v0])
        (hvanish_θ hp.Qa_w)⟩
  obtain ⟨β₀, β₁, hQ'b_eq⟩ :
      ∃ β₀ β₁ : ℚ, Q'_b = TernaryQuadRat.linComb β₀ canonicalQ0 β₁ (canonicalQ1 c) :=
    ⟨Q'_b.c12, Q'_b.c02,
      quad_eq_linComb_of_vanish_canonical c hli_θ hcub_θ Q'_b
        (by dsimp only [Q'_b]; rw [TernaryQuadRat.evalAlgebra_pullback,
          show A⁻¹.map (algebraMap ℚ ℚ) = A⁻¹ by ext i j; rfl, hAinv_001, hp.Qb_v0])
        (hvanish_θ hp.Qb_w)⟩
  -- Step 5: Construct the `2 × 2` fiber matrix `My ∈ GL₂(ℚ)`
  let My : Matrix (Fin 2) (Fin 2) ℚ :=
    !![α₀, β₀;
       α₁, β₁]
  have hMy_det_ne : My.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    dsimp only [My]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    intro hdet0
    have hpull_comb : ∀ α β : ℚ,
        TernaryQuadRat.linComb α Q'_a β Q'_b = TernaryQuadRat.zero →
        TernaryQuadRat.linComb α Q_a β Q_b = TernaryQuadRat.zero := by
      intro α β h0
      have hG : (TernaryQuadRat.linComb α Q_a β Q_b).gramMatrix = TernaryQuadRat.zero.gramMatrix := by
        rw [TernaryQuadRat.gramMatrix_linComb, hQa_gram, hQb_gram]
        have h1 : α • (A.transpose * Q'_a.gramMatrix * A) + β • (A.transpose * Q'_b.gramMatrix * A) =
            A.transpose * (TernaryQuadRat.linComb α Q'_a β Q'_b).gramMatrix * A := by
          rw [TernaryQuadRat.gramMatrix_linComb]
          ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
        rw [h1, h0]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [TernaryQuadRat.zero, TernaryQuadRat.gramMatrix, Matrix.mul_apply, Fin.sum_univ_three]
      have h00 := congrFun (congrFun hG 0) 0
      have h11 := congrFun (congrFun hG 1) 1
      have h22 := congrFun (congrFun hG 2) 2
      have h01 := congrFun (congrFun hG 0) 1
      have h02 := congrFun (congrFun hG 0) 2
      have h12 := congrFun (congrFun hG 1) 2
      simp only [TernaryQuadRat.gramMatrix, TernaryQuadRat.zero, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        vecCons_two_fin3] at h00 h11 h22 h01 h02 h12
      dsimp only [TernaryQuadRat.zero]
      ext <;> linarith
    have hd1 : (α₀ * β₁ - β₀ * α₁) * (c.a1 : ℚ) = 0 := by rw [hdet0, zero_mul]
    have hd2 : (α₀ * β₁ - β₀ * α₁) * (c.a2 : ℚ) = 0 := by rw [hdet0, zero_mul]
    have hd3 : (α₀ * β₁ - β₀ * α₁) * (c.a3 : ℚ) = 0 := by rw [hdet0, zero_mul]
    by_cases hb0 : β₀ ≠ 0
    · have hcomb0 : TernaryQuadRat.linComb β₀ Q'_a (-α₀) Q'_b = TernaryQuadRat.zero := by
        rw [hQ'a_eq, hQ'b_eq]
        ext <;> simp [TernaryQuadRat.linComb, TernaryQuadRat.zero, canonicalQ0, canonicalQ1] <;>
          linarith
      exact hb0 (hp.pencil_indep _ _ (hpull_comb _ _ hcomb0)).1
    · push Not at hb0
      rw [hb0, zero_mul, sub_zero] at hdet0
      by_cases hb1 : β₁ ≠ 0
      · have hα0 : α₀ = 0 := (mul_eq_zero.mp hdet0).resolve_right hb1
        have hcomb0 : TernaryQuadRat.linComb β₁ Q'_a (-α₁) Q'_b = TernaryQuadRat.zero := by
          rw [hQ'a_eq, hQ'b_eq]
          ext <;> simp [TernaryQuadRat.linComb, TernaryQuadRat.zero, canonicalQ0, canonicalQ1,
            hb0, hα0] <;> ring
        exact hb1 (hp.pencil_indep _ _ (hpull_comb _ _ hcomb0)).1
      · push Not at hb1
        have hQb0 : TernaryQuadRat.linComb 0 Q'_a 1 Q'_b = TernaryQuadRat.zero := by
          rw [hQ'b_eq]
          ext <;> simp [TernaryQuadRat.linComb, TernaryQuadRat.zero, canonicalQ0, canonicalQ1,
            hb0, hb1]
        have h10 := (hp.pencil_indep 0 1 (hpull_comb 0 1 hQb0)).2
        norm_num at h10
  have hMy_unit : IsUnit My.det := isUnit_iff_ne_zero.mpr hMy_det_ne
  -- Step 6: Verify exact transformation of surface equation and open complement
  have hQa_eval : ∀ z : Fin 3 → ℚ,
      Q_a.evalAlgebra z =
        α₀ * canonicalQ0.evalAlgebra (A.mulVec z) +
          α₁ * (canonicalQ1 c).evalAlgebra (A.mulVec z) := by
    intro z
    rw [hQa_pull_ev, hQ'a_eq, TernaryQuadRat.evalAlgebra_linComb]
    rfl
  have hQb_eval : ∀ z : Fin 3 → ℚ,
      Q_b.evalAlgebra z =
        β₀ * canonicalQ0.evalAlgebra (A.mulVec z) +
          β₁ * (canonicalQ1 c).evalAlgebra (A.mulVec z) := by
    intro z
    rw [hQb_pull_ev, hQ'b_eq, TernaryQuadRat.evalAlgebra_linComb]
    rfl
  have hsurf_eq : ∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
      wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z =
        (My.mulVec wy) 0 * canonicalQ0.evalAlgebra (A.mulVec z) +
          (My.mulVec wy) 1 * (canonicalQ1 c).evalAlgebra (A.mulVec z) := by
    intro z wy
    rw [hQa_eval z, hQb_eval z]
    simp only [My, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdet_eq : ∀ wy : Fin 2 → ℚ,
      detPencil Q_a Q_b wy = A.det ^ 2 * detPencil canonicalQ0 (canonicalQ1 c) (My.mulVec wy) := by
    intro wy
    unfold detPencil
    have hmat : wy 0 • Q_a.gramMatrix + wy 1 • Q_b.gramMatrix =
        A.transpose * ((My.mulVec wy) 0 • canonicalQ0.gramMatrix +
          (My.mulVec wy) 1 • (canonicalQ1 c).gramMatrix) * A := by
      rw [hQa_gram, hQb_gram, hQ'a_eq, hQ'b_eq,
        TernaryQuadRat.gramMatrix_linComb, TernaryQuadRat.gramMatrix_linComb]
      ext i j
      simp [My, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hoff_iff : ∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
      OffPencilExceptional Q_a Q_b z wy ↔
        OffPencilExceptional canonicalQ0 (canonicalQ1 c) (A.mulVec z) (My.mulVec wy) := by
    intro z wy
    unfold OffPencilExceptional
    rw [hdet_eq wy]
    have hAdet_ne : A.det ^ 2 ≠ 0 := pow_ne_zero 2 hAdet_unit.ne_zero
    have hbase_iff : (Q_a.evalAlgebra z = 0 ∧ Q_b.evalAlgebra z = 0) ↔
        (canonicalQ0.evalAlgebra (A.mulVec z) = 0 ∧
          (canonicalQ1 c).evalAlgebra (A.mulVec z) = 0) := by
      rw [hQa_eval z, hQb_eval z]
      constructor
      · rintro ⟨ha0, hb0⟩
        set u0 := canonicalQ0.evalAlgebra (A.mulVec z)
        set u1 := (canonicalQ1 c).evalAlgebra (A.mulVec z)
        have hdet_val : α₀ * β₁ - α₁ * β₀ ≠ 0 := by
          intro h0
          apply hMy_det_ne
          rw [Matrix.det_fin_two]
          dsimp only [My]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.isValue]
          linarith
        have hu0 : (α₀ * β₁ - α₁ * β₀) * u0 = 0 := by
          linear_combination β₁ * ha0 - α₁ * hb0
        have hu1 : (α₀ * β₁ - α₁ * β₀) * u1 = 0 := by
          linear_combination -β₀ * ha0 + α₀ * hb0
        exact ⟨(mul_eq_zero.mp hu0).resolve_left hdet_val,
          (mul_eq_zero.mp hu1).resolve_left hdet_val⟩
      · rintro ⟨hu0, hu1⟩
        rw [hu0, hu1]; simp
    rw [hbase_iff]
    simp only [mul_eq_zero, hAdet_ne, false_or, ne_eq]
  exact ⟨c, θ, A, My, hno_root, hli_θ, hcub_θ, hAdet_unit, hMy_unit,
    hA_v0, ⟨μ, hμ_ne, hA_w⟩, hsurf_eq, hoff_iff⟩

/-! ### Section 3: Canonical Projective Integer Representatives and Satisfiability Witness -/

/-- Satisfiability and converse witness: for every
`c : CubicCoeffs` with `NoRatRoot c`, the canonical normal form `(canonicalQ0, canonicalQ1 c)` is a
valid non-split `(1, 3)` conic-bundle pencil over `CubicField c = AdjoinRoot (cubicPolyRat c)` with
base points `v₀ = ![0, 0, 1]` and `w = ![θ_c, 1, θ_c²]`. -/
theorem canonical_isOneThreePencil {c : CubicCoeffs} (hc : NoRatRoot c) :
    letI : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
    letI : FiniteDimensional ℚ (CubicField c) :=
      (AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero).finite
    let θ : CubicField c := AdjoinRoot.root (cubicPolyRat c)
    IsOneThreePencil (CubicField c) (![0, 0, 1] : Fin 3 → ℚ) (![θ, 1, θ ^ 2])
      canonicalQ0 (canonicalQ1 c) := by
  have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  have : FiniteDimensional ℚ (CubicField c) := pb.finite
  set θ : CubicField c := AdjoinRoot.root (cubicPolyRat c)
  have hfin : Module.finrank ℚ (CubicField c) = 3 := finrank_cubicField c
  have hθ_cub : θ ^ 3 + (c.a1 : CubicField c) * θ ^ 2 +
      (c.a2 : CubicField c) * θ + (c.a3 : CubicField c) = 0 := by
    have h := aeval_root_cubicPolyInt c
    unfold cubicPolyInt at h
    simpa [θ, map_add, map_mul, map_pow] using h
  have hnot_rat : ∀ q : ℚ, algebraMap ℚ (CubicField c) q ≠ θ := by
    intro q hq
    have hsub : AdjoinRoot.mk (cubicPolyRat c) (X - C q) = 0 := by
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      change θ - algebraMap ℚ (CubicField c) q = 0
      rw [hq, sub_self]
    have hdvd : cubicPolyRat c ∣ (X - C q) := AdjoinRoot.mk_eq_zero.mp hsub
    have hne : X - C q ≠ 0 := Polynomial.X_sub_C_ne_zero q
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [natDegree_cubicPolyRat, Polynomial.natDegree_X_sub_C] at hle
    omega
  have hli1 := li_powers_of_not_rat hfin hnot_rat
  have hli_w : LinearIndependent ℚ (![θ, 1, θ ^ 2] : Fin 3 → CubicField c) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    have hg' := Fintype.linearIndependent_iff.mp hli1 ![g 1, g 0, g 2] (by
      rw [Fin.sum_univ_three] at hg ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3] at hg ⊢
      linear_combination hg)
    intro i; fin_cases i
    · exact hg' 1
    · exact hg' 0
    · exact hg' 2
  refine
    { finrank_eq := hfin
      v0_ne_zero := fun h => by have h2 := congrFun h 2; norm_num [vecCons_two_fin3] at h2
      w_linIndep := hli_w
      Qa_v0 := by simp [canonicalQ0, TernaryQuadRat.evalAlgebra]
      Qb_v0 := by simp [canonicalQ1, TernaryQuadRat.evalAlgebra]
      Qa_w := by
        unfold canonicalQ0 TernaryQuadRat.evalAlgebra
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
          map_neg, map_one, map_zero]
        ring
      Qb_w := by
        unfold canonicalQ1 TernaryQuadRat.evalAlgebra
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vecCons_two_fin3,
          map_intCast, map_zero, map_one]
        linear_combination hθ_cub
      pencil_indep := fun α β h => by
        have h12 := congrArg TernaryQuadRat.c12 h
        have h02 := congrArg TernaryQuadRat.c02 h
        simp only [TernaryQuadRat.linComb, TernaryQuadRat.zero, canonicalQ0, canonicalQ1,
          mul_one, mul_zero, add_zero, zero_add] at h12 h02
        exact ⟨h12, h02⟩ }

/-- Canonical primitive integer lift `(x₀, x₁, x₂) ∈ ℤ³` of a rational projective triple
`x : Fin 3 → ℚ`. -/
def ratToCanon3 (x : Fin 3 → ℚ) : ℤ × ℤ × ℤ :=
  let X0 : ℤ := (x 0).num * (((x 1).den * (x 2).den : ℕ) : ℤ)
  let X1 : ℤ := (x 1).num * (((x 0).den * (x 2).den : ℕ) : ℤ)
  let X2 : ℤ := (x 2).num * (((x 0).den * (x 1).den : ℕ) : ℤ)
  let g : ℤ := (Nat.gcd X0.natAbs (Nat.gcd X1.natAbs X2.natAbs) : ℤ)
  normalize3 (X0 / g, X1 / g, X2 / g)

/-- Canonical primitive integer lift `(y₀, y₁) ∈ ℤ²` of a rational projective pair
`y : Fin 2 → ℚ`. -/
def ratToCanon2 (y : Fin 2 → ℚ) : ℤ × ℤ :=
  let Y0 : ℤ := (y 0).num * ((y 1).den : ℤ)
  let Y1 : ℤ := (y 1).num * ((y 0).den : ℤ)
  let g : ℤ := (Nat.gcd Y0.natAbs Y1.natAbs : ℤ)
  normalize2 (Y0 / g, Y1 / g)

/-- Pulled-back normal-form `ℓ_∞` biprojective anticanonical height on a general `(1, 3)` pencil
under `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)`. -/
def pulledBackHeight (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ)
    (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ) : ℕ :=
  biprojHeight (ratToCanon3 (A.mulVec z), ratToCanon2 (My.mulVec wy))

private lemma normalize2_smul_nf {y : ℤ × ℤ} (hy : IsCanon2 y) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    normalize2 (k * y.1, k * y.2) = y := by
  rcases hk with rfl | rfl
  · simpa using normalize2_eq_self_of_isCanon2 hy
  · simp only [neg_one_mul]
    unfold normalize2
    have hnot : ¬ (0 < -y.1 ∨ (-y.1 = 0 ∧ 0 < -y.2)) := by
      rcases hy.2 with h1 | ⟨h10, h2⟩ <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    cases y; simp

lemma isCanon3_ratToCanon3_and_scale {x : Fin 3 → ℚ} (hx : x ≠ 0) :
    IsCanon3 (ratToCanon3 x) ∧
      ∃ cx : ℚ, cx ≠ 0 ∧ x = cx • intTripleToRat (ratToCanon3 x) := by
  set X0 : ℤ := (x 0).num * (((x 1).den * (x 2).den : ℕ) : ℤ)
  set X1 : ℤ := (x 1).num * (((x 0).den * (x 2).den : ℕ) : ℤ)
  set X2 : ℤ := (x 2).num * (((x 0).den * (x 1).den : ℕ) : ℤ)
  let D : ℚ := ((x 0).den : ℚ) * ((x 1).den : ℚ) * ((x 2).den : ℚ)
  have hd0 : ((x 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x 0).pos.ne'
  have hd1 : ((x 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x 1).pos.ne'
  have hd2 : ((x 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x 2).pos.ne'
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  have hX0 : (X0 : ℚ) = x 0 * D := by
    dsimp only [X0, D]; push_cast; rw [rat_num_cast_eq (x 0)]; ring
  have hX1 : (X1 : ℚ) = x 1 * D := by
    dsimp only [X1, D]; push_cast; rw [rat_num_cast_eq (x 1)]; ring
  have hX2 : (X2 : ℚ) = x 2 * D := by
    dsimp only [X2, D]; push_cast; rw [rat_num_cast_eq (x 2)]; ring
  set gn : ℕ := Nat.gcd X0.natAbs (Nat.gcd X1.natAbs X2.natAbs)
  have hgn_pos : 0 < gn := by
    by_contra h0
    have hgn0 : gn = 0 := by omega
    have h00 : X0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgn0).1
    have h12 : Nat.gcd X1.natAbs X2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hgn0).2
    have h11 : X1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h12).1
    have h22 : X2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h12).2
    apply hx
    ext i; fin_cases i
    · change x 0 = 0
      exact (mul_eq_zero.mp (by rw [← hX0, h00]; rfl)).resolve_right hD_ne
    · change x 1 = 0
      exact (mul_eq_zero.mp (by rw [← hX1, h11]; rfl)).resolve_right hD_ne
    · change x 2 = 0
      exact (mul_eq_zero.mp (by rw [← hX2, h22]; rfl)).resolve_right hD_ne
  set g : ℤ := (gn : ℤ)
  have hgn0 : gn ∣ X0.natAbs := Nat.gcd_dvd_left _ _
  have hgn12 : gn ∣ Nat.gcd X1.natAbs X2.natAbs := Nat.gcd_dvd_right _ _
  have hgn1 : gn ∣ X1.natAbs := hgn12.trans (Nat.gcd_dvd_left _ _)
  have hgn2 : gn ∣ X2.natAbs := hgn12.trans (Nat.gcd_dvd_right _ _)
  have hg_dvd0 : g ∣ X0 := Int.ofNat_dvd_left.mpr hgn0
  have hg_dvd1 : g ∣ X1 := Int.ofNat_dvd_left.mpr hgn1
  have hg_dvd2 : g ∣ X2 := Int.ofNat_dvd_left.mpr hgn2
  have hprim : IsPrim3 (X0 / g, X1 / g, X2 / g) := by
    unfold IsPrim3
    have ha0 : (X0 / g).natAbs = X0.natAbs / gn := by
      rw [Int.natAbs_ediv_of_dvd hg_dvd0, Int.natAbs_natCast]
    have ha1 : (X1 / g).natAbs = X1.natAbs / gn := by
      rw [Int.natAbs_ediv_of_dvd hg_dvd1, Int.natAbs_natCast]
    have ha2 : (X2 / g).natAbs = X2.natAbs / gn := by
      rw [Int.natAbs_ediv_of_dvd hg_dvd2, Int.natAbs_natCast]
    dsimp only
    rw [ha0, ha1, ha2, Nat.gcd_div hgn1 hgn2, Nat.gcd_div hgn0 hgn12]
    exact Nat.div_self hgn_pos
  have hcan : IsCanon3 (ratToCanon3 x) := isCanon3_normalize3 hprim
  have hnorm_sign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (X0 / g, X1 / g, X2 / g) =
        (ε * (ratToCanon3 x).1, ε * (ratToCanon3 x).2.1, ε * (ratToCanon3 x).2.2) := by
    change ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (X0 / g, X1 / g, X2 / g) =
        (ε * (normalize3 (X0 / g, X1 / g, X2 / g)).1,
         ε * (normalize3 (X0 / g, X1 / g, X2 / g)).2.1,
         ε * (normalize3 (X0 / g, X1 / g, X2 / g)).2.2)
    unfold normalize3
    split_ifs
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨ε, hε, hdiv_eq⟩ := hnorm_sign
  have hε_ne : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hg_ne : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine ⟨hcan, ((ε : ℚ) * (g : ℚ)) / D, div_ne_zero (mul_ne_zero hε_ne hg_ne) hD_ne, ?_⟩
  have h0_eq : X0 = g * (ε * (ratToCanon3 x).1) := by
    rw [← (Prod.mk.inj hdiv_eq).1, Int.mul_ediv_cancel' hg_dvd0]
  have h1_eq : X1 = g * (ε * (ratToCanon3 x).2.1) := by
    rw [← (Prod.mk.inj (Prod.mk.inj hdiv_eq).2).1, Int.mul_ediv_cancel' hg_dvd1]
  have h2_eq : X2 = g * (ε * (ratToCanon3 x).2.2) := by
    rw [← (Prod.mk.inj (Prod.mk.inj hdiv_eq).2).2, Int.mul_ediv_cancel' hg_dvd2]
  ext i; fin_cases i
  · change x 0 = (((ε : ℚ) * (g : ℚ)) / D) * ((ratToCanon3 x).1 : ℚ)
    have hq := congrArg (Int.cast : ℤ → ℚ) h0_eq
    rw [hX0] at hq; push_cast at hq; field_simp [hD_ne]; linarith
  · change x 1 = (((ε : ℚ) * (g : ℚ)) / D) * ((ratToCanon3 x).2.1 : ℚ)
    have hq := congrArg (Int.cast : ℤ → ℚ) h1_eq
    rw [hX1] at hq; push_cast at hq; field_simp [hD_ne]; linarith
  · change x 2 = (((ε : ℚ) * (g : ℚ)) / D) * ((ratToCanon3 x).2.2 : ℚ)
    have hq := congrArg (Int.cast : ℤ → ℚ) h2_eq
    rw [hX2] at hq; push_cast at hq; field_simp [hD_ne]; linarith

lemma isCanon2_ratToCanon2_and_scale {y : Fin 2 → ℚ} (hy : y ≠ 0) :
    IsCanon2 (ratToCanon2 y) ∧
      ∃ cy : ℚ, cy ≠ 0 ∧ y = cy • intPairToRat (ratToCanon2 y) := by
  set Y0 : ℤ := (y 0).num * ((y 1).den : ℤ)
  set Y1 : ℤ := (y 1).num * ((y 0).den : ℤ)
  let D : ℚ := ((y 0).den : ℚ) * ((y 1).den : ℚ)
  have hd0 : ((y 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y 0).pos.ne'
  have hd1 : ((y 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y 1).pos.ne'
  have hD_ne : D ≠ 0 := mul_ne_zero hd0 hd1
  have hY0 : (Y0 : ℚ) = y 0 * D := by
    dsimp only [Y0, D]; push_cast; rw [rat_num_cast_eq (y 0)]; ring
  have hY1 : (Y1 : ℚ) = y 1 * D := by
    dsimp only [Y1, D]; push_cast; rw [rat_num_cast_eq (y 1)]; ring
  set gn : ℕ := Nat.gcd Y0.natAbs Y1.natAbs
  have hgn_pos : 0 < gn := by
    by_contra h0
    have hgn0 : gn = 0 := by omega
    have h00 : Y0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgn0).1
    have h11 : Y1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hgn0).2
    apply hy
    ext i; fin_cases i
    · change y 0 = 0
      exact (mul_eq_zero.mp (by rw [← hY0, h00]; rfl)).resolve_right hD_ne
    · change y 1 = 0
      exact (mul_eq_zero.mp (by rw [← hY1, h11]; rfl)).resolve_right hD_ne
  set g : ℤ := (gn : ℤ)
  have hgn0 : gn ∣ Y0.natAbs := Nat.gcd_dvd_left _ _
  have hgn1 : gn ∣ Y1.natAbs := Nat.gcd_dvd_right _ _
  have hg_dvd0 : g ∣ Y0 := Int.ofNat_dvd_left.mpr hgn0
  have hg_dvd1 : g ∣ Y1 := Int.ofNat_dvd_left.mpr hgn1
  have hprim : IsPrim2 (Y0 / g, Y1 / g) := by
    unfold IsPrim2
    dsimp only
    rw [Int.natAbs_ediv_of_dvd hg_dvd0, Int.natAbs_ediv_of_dvd hg_dvd1, Int.natAbs_natCast,
      Nat.gcd_div hgn0 hgn1]
    exact Nat.div_self hgn_pos
  have hcan : IsCanon2 (ratToCanon2 y) := isCanon2_normalize2 hprim
  have hnorm_sign : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Y0 / g, Y1 / g) = (ε * (ratToCanon2 y).1, ε * (ratToCanon2 y).2) := by
    change ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Y0 / g, Y1 / g) =
        (ε * (normalize2 (Y0 / g, Y1 / g)).1, ε * (normalize2 (Y0 / g, Y1 / g)).2)
    unfold normalize2
    split_ifs
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨ε, hε, hdiv_eq⟩ := hnorm_sign
  have hε_ne : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hg_ne : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine ⟨hcan, ((ε : ℚ) * (g : ℚ)) / D, div_ne_zero (mul_ne_zero hε_ne hg_ne) hD_ne, ?_⟩
  have h0_eq : Y0 = g * (ε * (ratToCanon2 y).1) := by
    rw [← (Prod.mk.inj hdiv_eq).1, Int.mul_ediv_cancel' hg_dvd0]
  have h1_eq : Y1 = g * (ε * (ratToCanon2 y).2) := by
    rw [← (Prod.mk.inj hdiv_eq).2, Int.mul_ediv_cancel' hg_dvd1]
  ext i; fin_cases i
  · change y 0 = (((ε : ℚ) * (g : ℚ)) / D) * ((ratToCanon2 y).1 : ℚ)
    have hq := congrArg (Int.cast : ℤ → ℚ) h0_eq
    rw [hY0] at hq; push_cast at hq; field_simp [hD_ne]; linarith
  · change y 1 = (((ε : ℚ) * (g : ℚ)) / D) * ((ratToCanon2 y).2 : ℚ)
    have hq := congrArg (Int.cast : ℤ → ℚ) h1_eq
    rw [hY1] at hq; push_cast at hq; field_simp [hD_ne]; linarith

lemma ratToCanon3_smul_int {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) {μ : ℚ} (hμ : μ ≠ 0) :
    ratToCanon3 (μ • intTripleToRat x) = x := by
  have hx_ne : intTripleToRat x ≠ 0 := by
    intro h0
    have h1 : x.1 = 0 := by simpa [intTripleToRat] using congrFun h0 0
    have h2 : x.2.1 = 0 := by simpa [intTripleToRat] using congrFun h0 1
    have h3 : x.2.2 = 0 := by simpa [intTripleToRat] using congrFun h0 2
    have hpos := height3_pos_of_isCanon3 hx
    unfold height3 at hpos; rw [h1, h2, h3] at hpos; simp at hpos
  have hμx_ne : μ • intTripleToRat x ≠ 0 := smul_ne_zero hμ hx_ne
  obtain ⟨hy_can, cx, hcx_ne, hprop⟩ := isCanon3_ratToCanon3_and_scale hμx_ne
  set y := ratToCanon3 (μ • intTripleToRat x)
  let r : ℚ := cx / μ
  have hr_eq : intTripleToRat x = r • intTripleToRat y := by
    ext i
    have hi := congrFun hprop i
    simp only [Pi.smul_apply, smul_eq_mul, r] at hi ⊢
    field_simp [hμ]; linarith
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hz_eq : ∀ (a b : ℤ), (a : ℚ) = r * (b : ℚ) → (r.den : ℤ) * a = r.num * b := by
    intro a b h
    rw [← Rat.num_div_den r] at h
    have hq : ((r.den : ℤ) : ℚ) * (a : ℚ) = (r.num : ℚ) * (b : ℚ) := by
      field_simp [hden_ne] at h; push_cast; linarith
    exact_mod_cast hq
  have hz0 := hz_eq x.1 y.1 (congrFun hr_eq 0)
  have hz1 := hz_eq x.2.1 y.2.1 (congrFun hr_eq 1)
  have hz2 := hz_eq x.2.2 y.2.2 (congrFun hr_eq 2)
  have hgcd_eq : r.den = r.num.natAbs := by
    have ha0 := congrArg Int.natAbs hz0
    have ha1 := congrArg Int.natAbs hz1
    have ha2 := congrArg Int.natAbs hz2
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha0 ha1 ha2
    have h1 := hx.1; unfold IsPrim3 at h1
    have h2 := hy_can.1; unfold IsPrim3 at h2
    calc r.den = r.den * Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) := by
          rw [h1, mul_one]
      _ = Nat.gcd (r.den * x.1.natAbs) (Nat.gcd (r.den * x.2.1.natAbs) (r.den * x.2.2.natAbs)) := by
          rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = Nat.gcd (r.num.natAbs * y.1.natAbs)
            (Nat.gcd (r.num.natAbs * y.2.1.natAbs) (r.num.natAbs * y.2.2.natAbs)) := by
          rw [ha0, ha1, ha2]
      _ = r.num.natAbs * Nat.gcd y.1.natAbs (Nat.gcd y.2.1.natAbs y.2.2.natAbs) := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = r.num.natAbs := by rw [h2, mul_one]
  have hden1 : r.den = 1 := by
    have hcop := r.reduced
    rw [← hgcd_eq, Nat.coprime_self] at hcop
    exact hcop
  have hnum_abs : r.num.natAbs = 1 := hgcd_eq.symm.trans hden1
  have hnum_pm : r.num = 1 ∨ r.num = -1 := Int.natAbs_eq_iff.mp hnum_abs
  rw [hden1, Nat.cast_one, one_mul] at hz0 hz1 hz2
  have hxy : x = (r.num * y.1, r.num * y.2.1, r.num * y.2.2) := by
    cases x with | mk x0 rx => cases rx with | mk x1 x2 => simp_all
  have hnorm := normalize3_smul hy_can hnum_pm
  rw [← hxy, normalize3_eq_self_of_isCanon3 hx] at hnorm
  exact hnorm.symm

lemma ratToCanon2_smul_int {y : ℤ × ℤ} (hy : IsCanon2 y) {μ : ℚ} (hμ : μ ≠ 0) :
    ratToCanon2 (μ • intPairToRat y) = y := by
  have hy_ne : intPairToRat y ≠ 0 := by
    intro h0
    have h1 : y.1 = 0 := by simpa [intPairToRat] using congrFun h0 0
    have h2 : y.2 = 0 := by simpa [intPairToRat] using congrFun h0 1
    have hpos := height2_pos_of_isCanon2 hy
    unfold height2 at hpos; rw [h1, h2] at hpos; simp at hpos
  have hμy_ne : μ • intPairToRat y ≠ 0 := smul_ne_zero hμ hy_ne
  obtain ⟨hw_can, cy, _hcy_ne, hprop⟩ := isCanon2_ratToCanon2_and_scale hμy_ne
  set w := ratToCanon2 (μ • intPairToRat y)
  let r : ℚ := cy / μ
  have hr_eq : intPairToRat y = r • intPairToRat w := by
    ext i
    have hi := congrFun hprop i
    simp only [Pi.smul_apply, smul_eq_mul, r] at hi ⊢
    field_simp [hμ]; linarith
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hz_eq : ∀ (a b : ℤ), (a : ℚ) = r * (b : ℚ) → (r.den : ℤ) * a = r.num * b := by
    intro a b h
    rw [← Rat.num_div_den r] at h
    have hq : ((r.den : ℤ) : ℚ) * (a : ℚ) = (r.num : ℚ) * (b : ℚ) := by
      field_simp [hden_ne] at h; push_cast; linarith
    exact_mod_cast hq
  have hz0 := hz_eq y.1 w.1 (congrFun hr_eq 0)
  have hz1 := hz_eq y.2 w.2 (congrFun hr_eq 1)
  have hgcd_eq : r.den = r.num.natAbs := by
    have ha0 := congrArg Int.natAbs hz0
    have ha1 := congrArg Int.natAbs hz1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha0 ha1
    have h1 := hy.1; unfold IsPrim2 at h1
    have h2 := hw_can.1; unfold IsPrim2 at h2
    calc r.den = r.den * Nat.gcd y.1.natAbs y.2.natAbs := by rw [h1, mul_one]
      _ = Nat.gcd (r.den * y.1.natAbs) (r.den * y.2.natAbs) := (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (r.num.natAbs * w.1.natAbs) (r.num.natAbs * w.2.natAbs) := by rw [ha0, ha1]
      _ = r.num.natAbs * Nat.gcd w.1.natAbs w.2.natAbs := Nat.gcd_mul_left _ _ _
      _ = r.num.natAbs := by rw [h2, mul_one]
  have hden1 : r.den = 1 := by
    have hcop := r.reduced
    rw [← hgcd_eq, Nat.coprime_self] at hcop
    exact hcop
  have hnum_abs : r.num.natAbs = 1 := hgcd_eq.symm.trans hden1
  have hnum_pm : r.num = 1 ∨ r.num = -1 := Int.natAbs_eq_iff.mp hnum_abs
  rw [hden1, Nat.cast_one, one_mul] at hz0 hz1
  have hyw : y = (r.num * w.1, r.num * w.2) := by cases y; simp_all
  have hnorm := normalize2_smul_nf hw_can hnum_pm
  rw [← hyw, normalize2_eq_self_of_isCanon2 hy] at hnorm
  exact hnorm.symm

/-- Canonical rational points on `U(Q_a, Q_b)(ℚ)` of pulled-back normal-form anticanonical height
`pulledBackHeight A My ≤ B`. -/
def openPencilSet (Q_a Q_b : TernaryQuadRat)
    (A : Matrix (Fin 3) (Fin 3) ℚ) (My : Matrix (Fin 2) (Fin 2) ℚ) (B : ℝ) :
    Set ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  {p | IsCanon3 p.1 ∧ IsCanon2 p.2 ∧
    OnPencilSurface Q_a Q_b (intTripleToRat p.1) (intPairToRat p.2) ∧
    OffPencilExceptional Q_a Q_b (intTripleToRat p.1) (intPairToRat p.2) ∧
    (pulledBackHeight A My (intTripleToRat p.1) (intPairToRat p.2) : ℝ) ≤ B}

/-- Under any `(A, My) ∈ GL₃(ℚ) × GL₂(ℚ)` satisfying the normal-form conclusions of
`exists_normalForm_of_one_three_pencil`, `openPencilSet Q_a Q_b A My B` is finite and has
cardinality identically equal to `#(openPoints c B)`. -/
theorem card_openPencilSet_eq_card_openPoints {c : CubicCoeffs} {Q_a Q_b : TernaryQuadRat}
    {A : Matrix (Fin 3) (Fin 3) ℚ} {My : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : IsUnit A.det) (hMy : IsUnit My.det)
    (hsurf : ∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
      wy 0 * Q_a.evalAlgebra z + wy 1 * Q_b.evalAlgebra z =
        (My.mulVec wy) 0 * canonicalQ0.evalAlgebra (A.mulVec z) +
          (My.mulVec wy) 1 * (canonicalQ1 c).evalAlgebra (A.mulVec z))
    (hoff : ∀ (z : Fin 3 → ℚ) (wy : Fin 2 → ℚ),
      OffPencilExceptional Q_a Q_b z wy ↔
        OffPencilExceptional canonicalQ0 (canonicalQ1 c) (A.mulVec z) (My.mulVec wy))
    (B : ℝ) :
    (openPencilSet Q_a Q_b A My B).Finite ∧
      Nat.card (openPencilSet Q_a Q_b A My B) = #(openPoints c B) := by
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hMy_inv_mul : My⁻¹ * My = 1 := Matrix.nonsing_inv_mul My hMy
  have hMy_mul_inv : My * My⁻¹ = 1 := Matrix.mul_nonsing_inv My hMy
  have hcan3_nz : ∀ {x : ℤ × ℤ × ℤ}, IsCanon3 x → intTripleToRat x ≠ 0 := by
    intro x hx h0
    have h1 : x.1 = 0 := by simpa [intTripleToRat] using congrFun h0 0
    have h2 : x.2.1 = 0 := by simpa [intTripleToRat] using congrFun h0 1
    have h3 : x.2.2 = 0 := by simpa [intTripleToRat] using congrFun h0 2
    have hp := height3_pos_of_isCanon3 hx
    unfold height3 at hp; rw [h1, h2, h3] at hp; simp at hp
  have hcan2_nz : ∀ {y : ℤ × ℤ}, IsCanon2 y → intPairToRat y ≠ 0 := by
    intro y hy h0
    have h1 : y.1 = 0 := by simpa [intPairToRat] using congrFun h0 0
    have h2 : y.2 = 0 := by simpa [intPairToRat] using congrFun h0 1
    have hp := height2_pos_of_isCanon2 hy
    unfold height2 at hp; rw [h1, h2] at hp; simp at hp
  let fwd (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) :=
    (ratToCanon3 (A.mulVec (intTripleToRat p.1)),
     ratToCanon2 (My.mulVec (intPairToRat p.2)))
  let bwd (q : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ × ℤ) × (ℤ × ℤ) :=
    (ratToCanon3 (A⁻¹.mulVec (intTripleToRat q.1)),
     ratToCanon2 (My⁻¹.mulVec (intPairToRat q.2)))
  have hfwd_mem : ∀ {p}, p ∈ openPencilSet Q_a Q_b A My B → fwd p ∈ openPoints c B := by
    rintro ⟨z, wy⟩ ⟨hz_can, hwy_can, hon_p, hoff_p, hht⟩
    have hAz_nz : A.mulVec (intTripleToRat z) ≠ 0 := fun h0 => by
      have : intTripleToRat z = 0 := by
        rw [← Matrix.one_mulVec (intTripleToRat z), ← hA_inv_mul,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan3_nz hz_can this
    have hMy_nz : My.mulVec (intPairToRat wy) ≠ 0 := fun h0 => by
      have : intPairToRat wy = 0 := by
        rw [← Matrix.one_mulVec (intPairToRat wy), ← hMy_inv_mul,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan2_nz hwy_can this
    obtain ⟨hx_can, cx, hcx, hAz_eq⟩ := isCanon3_ratToCanon3_and_scale hAz_nz
    obtain ⟨hy_can, cy, hcy, hMy_eq⟩ := isCanon2_ratToCanon2_and_scale hMy_nz
    rw [mem_openPoints]
    refine ⟨hx_can, hy_can, ?_, ?_, hht⟩
    · rw [← onPencilSurface_canonical_int_iff]
      dsimp only [fwd]
      rw [← onPencilSurface_scale hcx hcy, ← hAz_eq, ← hMy_eq]
      unfold OnPencilSurface at hon_p ⊢
      rwa [← hsurf]
    · rw [← offPencilExceptional_canonical_int_iff]
      dsimp only [fwd]
      rw [← offPencilExceptional_scale hcx hcy, ← hAz_eq, ← hMy_eq, ← hoff]
      exact hoff_p
  have hbwd_mem : ∀ {q}, q ∈ openPoints c B → bwd q ∈ openPencilSet Q_a Q_b A My B ∧
      fwd (bwd q) = q := by
    rintro ⟨x, y⟩ hq
    rw [mem_openPoints] at hq
    rcases hq with ⟨hx_can, hy_can, hon_c, hoff_c, hht_c⟩
    have hAinv_nz : A⁻¹.mulVec (intTripleToRat x) ≠ 0 := fun h0 => by
      have : intTripleToRat x = 0 := by
        rw [← Matrix.one_mulVec (intTripleToRat x), ← hA_mul_inv,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan3_nz hx_can this
    have hMyinv_nz : My⁻¹.mulVec (intPairToRat y) ≠ 0 := fun h0 => by
      have : intPairToRat y = 0 := by
        rw [← Matrix.one_mulVec (intPairToRat y), ← hMy_mul_inv,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan2_nz hy_can this
    obtain ⟨hz_can, μx, hμx, hAinv_eq⟩ := isCanon3_ratToCanon3_and_scale hAinv_nz
    obtain ⟨hwy_can, μy, hμy, hMyinv_eq⟩ := isCanon2_ratToCanon2_and_scale hMyinv_nz
    have hAz_back : A.mulVec (intTripleToRat (bwd (x, y)).1) = μx⁻¹ • intTripleToRat x := by
      have h1 := congrArg A.mulVec hAinv_eq
      rw [Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      calc A.mulVec (intTripleToRat (bwd (x, y)).1)
          = μx⁻¹ • (μx • A.mulVec (intTripleToRat (bwd (x, y)).1)) :=
            (inv_smul_smul₀ hμx _).symm
        _ = μx⁻¹ • intTripleToRat x := by dsimp only [bwd]; rw [← h1]
    have hMy_back : My.mulVec (intPairToRat (bwd (x, y)).2) = μy⁻¹ • intPairToRat y := by
      have h1 := congrArg My.mulVec hMyinv_eq
      rw [Matrix.mulVec_mulVec, hMy_mul_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      calc My.mulVec (intPairToRat (bwd (x, y)).2)
          = μy⁻¹ • (μy • My.mulVec (intPairToRat (bwd (x, y)).2)) :=
            (inv_smul_smul₀ hμy _).symm
        _ = μy⁻¹ • intPairToRat y := by dsimp only [bwd]; rw [← h1]
    have hfb : fwd (bwd (x, y)) = (x, y) := by
      dsimp only [fwd]
      rw [hAz_back, hMy_back,
        ratToCanon3_smul_int hx_can (inv_ne_zero hμx),
        ratToCanon2_smul_int hy_can (inv_ne_zero hμy)]
    refine ⟨⟨hz_can, hwy_can, ?_, ?_, ?_⟩, hfb⟩
    · unfold OnPencilSurface
      rw [hsurf, hAz_back, hMy_back]
      exact (onPencilSurface_scale (inv_ne_zero hμx) (inv_ne_zero hμy)).mpr
        ((onPencilSurface_canonical_int_iff c x y).mpr hon_c)
    · rw [hoff, hAz_back, hMy_back]
      exact (offPencilExceptional_scale (inv_ne_zero hμx) (inv_ne_zero hμy)).mpr
        ((offPencilExceptional_canonical_int_iff c x y).mpr hoff_c)
    · unfold pulledBackHeight
      change (biprojHeight (fwd (bwd (x, y))) : ℝ) ≤ B
      rw [hfb]; exact hht_c
  have hbf : ∀ {p}, p ∈ openPencilSet Q_a Q_b A My B → bwd (fwd p) = p := by
    rintro ⟨z, wy⟩ hp
    have hAz_nz : A.mulVec (intTripleToRat z) ≠ 0 := fun h0 => by
      have : intTripleToRat z = 0 := by
        rw [← Matrix.one_mulVec (intTripleToRat z), ← hA_inv_mul,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan3_nz hp.1 this
    have hMy_nz : My.mulVec (intPairToRat wy) ≠ 0 := fun h0 => by
      have : intPairToRat wy = 0 := by
        rw [← Matrix.one_mulVec (intPairToRat wy), ← hMy_inv_mul,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact hcan2_nz hp.2.1 this
    obtain ⟨_, cx, hcx, hAz_eq⟩ := isCanon3_ratToCanon3_and_scale hAz_nz
    obtain ⟨_, cy, hcy, hMy_eq⟩ := isCanon2_ratToCanon2_and_scale hMy_nz
    have h1 : A⁻¹.mulVec (intTripleToRat (fwd (z, wy)).1) = cx⁻¹ • intTripleToRat z := by
      have h := congrArg A⁻¹.mulVec hAz_eq
      rw [Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      calc A⁻¹.mulVec (intTripleToRat (fwd (z, wy)).1)
          = cx⁻¹ • (cx • A⁻¹.mulVec (intTripleToRat (fwd (z, wy)).1)) :=
            (inv_smul_smul₀ hcx _).symm
        _ = cx⁻¹ • intTripleToRat z := by dsimp only [fwd]; rw [← h]
    have h2 : My⁻¹.mulVec (intPairToRat (fwd (z, wy)).2) = cy⁻¹ • intPairToRat wy := by
      have h := congrArg My⁻¹.mulVec hMy_eq
      rw [Matrix.mulVec_mulVec, hMy_inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      calc My⁻¹.mulVec (intPairToRat (fwd (z, wy)).2)
          = cy⁻¹ • (cy • My⁻¹.mulVec (intPairToRat (fwd (z, wy)).2)) :=
            (inv_smul_smul₀ hcy _).symm
        _ = cy⁻¹ • intPairToRat wy := by dsimp only [fwd]; rw [← h]
    dsimp only [bwd]
    rw [h1, h2,
      ratToCanon3_smul_int hp.1 (inv_ne_zero hcx),
      ratToCanon2_smul_int hp.2.1 (inv_ne_zero hcy)]
  let e : openPencilSet Q_a Q_b A My B ≃ {q // q ∈ openPoints c B} :=
    { toFun := fun p => ⟨fwd p.1, hfwd_mem p.2⟩
      invFun := fun q => ⟨bwd q.1, (hbwd_mem q.2).1⟩
      left_inv := fun p => Subtype.ext (hbf p.2)
      right_inv := fun q => Subtype.ext (hbwd_mem q.2).2 }
  have hfin_set : (openPencilSet Q_a Q_b A My B).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv {q // q ∈ openPoints c B} e.symm)
  refine ⟨hfin_set, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end QuinticDelPezzoOneThreeManin
