module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Statement

/-!
# Statements for Characteristic-Free Local GRS Binary-Form Duality and Frobenius-Socle Slack
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- Evaluation of the homogeneous degree-`d` binary form with coefficients
`c : Fin (d + 1) → F` at `(x, y) ∈ F × F`, ordered consistently with `Matrix.rectVandermonde`. -/
def evalBinaryForm {F : Type*} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) (x y : F) : F :=
  ∑ r : Fin (d + 1), c r * (x ^ r.val * y ^ r.rev.val)

/-- Alternating insertion sign `(-1) ^ #{s ∈ S | s < i}` when inserting `i` into an ordered
subset `S ⊆ Fin m`. -/
def insertSign {m : ℕ} (F : Type*) [Ring F] (S : Finset (Fin m)) (i : Fin m) : F :=
  (-1 : F) ^ (S.filter (· < i)).card

/-- The `(b + 1) × (b + 1)` matrix formed by `wLeft`, `wRight`, and the ordered rows of `v`
indexed by a `(b - 1)`-subset `S`. -/
def quotientRows {F : Type*} {m b : ℕ} (v : Matrix (Fin m) (Fin (b + 1)) F)
    (S : Finset (Fin m)) (hS : S.card + 1 = b) (wLeft wRight : Fin (b + 1) → F) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
  Matrix.of fun r =>
    @Fin.cons (S.card + 1) (fun _ => Fin (b + 1) → F) wLeft
      (@Fin.cons S.card (fun _ => Fin (b + 1) → F) wRight
        (fun j => v (S.orderEmbOfFin rfl j)))
      (Fin.cast (by omega : b + 1 = S.card + 1 + 1) r)

/-- The `2`-argument quotient determinant bracket on `F^{b+1} / span(v_S)`. -/
def quotientBracket {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (wLeft wRight : Fin (b + 1) → F) : F :=
  (quotientRows v S hS wLeft wRight).det

/-- A quotient frame `(ξ, η)` along a `(b - 1)`-subset `S` of an arc `v` consists of two linear
functionals on `F^{b+1}` whose `2 × 2` exterior bracket equals `quotientBracket v hS`. -/
def IsQuotientFrame {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (ξ η : (Fin (b + 1) → F) →ₗ[F] F) : Prop :=
  ∀ wLeft wRight : Fin (b + 1) → F,
    ξ wLeft * η wRight - ξ wRight * η wLeft = quotientBracket v hS wLeft wRight

/-- A function `g : (Fin (b + 1) → F) → F` is a coordinate-free homogeneous degree-`d` quotient
binary form along `S` if in every quotient frame `(ξ, η)` along `S` it is represented by a
degree-`d` homogeneous binary form in `(ξ w, η w)`. -/
def IsQuotientBinaryForm {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (d : ℕ) (g : (Fin (b + 1) → F) → F) : Prop :=
  ∀ ⦃ξ η : (Fin (b + 1) → F) →ₗ[F] F⦄, IsQuotientFrame v hS ξ η →
    ∃ c : Fin (d + 1) → F, ∀ w : Fin (b + 1) → F, g w = evalBinaryForm c (ξ w) (η w)

/-- Product of all complement `(b + 1) × (b + 1)` minors attached to a `b`-element row `C`. -/
def complementMinorProd {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (C : Row m b) : F :=
  ∏ j ∈ C.valᶜ, minor v C j

/-- The full-complement-rescaled row weight `Y(C) = y(C) * ∏_{j ∉ C} minor v C j`. -/
def rescaledWeight {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F) (C : Row m b) : F :=
  y C * complementMinorProd v C

/-- Evaluation of a homogeneous ternary quadratic form
`c₀ X₀² + c₁ X₁² + c₂ X₂² + c₃ X₀ X₁ + c₄ X₀ X₂ + c₅ X₁ X₂` on `x : Fin 3 → F`. -/
def evalTernaryQuadForm {F : Type*} [CommRing F] (c : Fin 6 → F) (x : Fin 3 → F) : F :=
  c 0 * (x 0) ^ 2 + c 1 * (x 1) ^ 2 + c 2 * (x 2) ^ 2 +
    c 3 * x 0 * x 1 + c 4 * x 0 * x 2 + c 5 * x 1 * x 2

/-- Coordinate-true geometric predicate that all `m` points of a planar configuration
`v : Matrix (Fin m) (Fin 3) F` lie on a common projective plane conic (a nonzero `6`-coefficient
homogeneous ternary quadratic form, valid in every characteristic including characteristic `2`). -/
def LiesOnPlaneConic {F : Type*} [CommRing F] {m : ℕ}
    (v : Matrix (Fin m) (Fin 3) F) : Prop :=
  ∃ c : Fin 6 → F, c ≠ 0 ∧ ∀ i : Fin m, evalTernaryQuadForm c (v i) = 0

/-- Sub-arc matrix obtained by restricting the rows of `v` to an `mSub`-element subset `J` in
monotone index order. -/
noncomputable def subArcMatrix {F : Type*} {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub) :
    Matrix (Fin mSub) (Fin (b + 1)) F :=
  v.submatrix (J.orderEmbOfFin hJ) id

/-- Pushforward of a `b`-row from a sub-arc `Fin mSub` to the ambient index set `Fin m` along
`J.orderEmbOfFin hJ`. -/
def subArcMapRow {m mSub b : ℕ} {J : Finset (Fin m)} (hJ : J.card = mSub)
    (C : Row mSub b) : Row m b :=
  ⟨C.val.map (J.orderEmbOfFin hJ).toEmbedding, by rw [card_map, C.property]⟩

/-- Sub-arc row vector obtained by transporting the full-complement-rescaled weight
`rescaledWeight v y` onto an `mSub`-element sub-arc `J` and dividing by the sub-arc complement
minor product. -/
noncomputable def subArcTransferredKernelVec {F : Type*} [Field F] {m mSub b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {J : Finset (Fin m)} (hJ : J.card = mSub)
    (y : Row m b → F) (C : Row mSub b) : F :=
  rescaledWeight v y (subArcMapRow hJ C) *
    (complementMinorProd (subArcMatrix v hJ) C)⁻¹

/-- Linear projection `(F^{b+2}) →ₗ[F] (F^{b+1})` killing `v w` using pivot coordinate `cPivot`. -/
def pivotProjLinear {F : Type*} [CommRing F] {n b : ℕ}
    (v : Matrix (Fin n) (Fin (b + 2)) F) (w : Fin n) (cPivot : Fin (b + 2)) :
    (Fin (b + 2) → F) →ₗ[F] (Fin (b + 1) → F) where
  toFun x j := v w cPivot * x (cPivot.succAbove j) - x cPivot * v w (cPivot.succAbove j)
  map_add' x y := by ext j; simp only [Pi.add_apply]; ring
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Contracted `m × (b + 1)` arc matrix obtained by projecting `v` along pivot point `w` at
nonzero coordinate `cPivot`. -/
def contractedArcMatrix {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F) (w : Fin (m + 1)) (cPivot : Fin (b + 2)) :
    Matrix (Fin m) (Fin (b + 1)) F :=
  Matrix.of fun r => pivotProjLinear v w cPivot (v (w.succAbove r))

/-- Lifting a `b`-row from `Fin m` to a `(b + 1)`-row in `Fin (m + 1)` containing pivot `w`. -/
def contractedLiftRow {m b : ℕ} (w : Fin (m + 1)) (C : Row m b) : Row (m + 1) (b + 1) :=
  ⟨insert w (C.val.map w.succAboveOrderEmb.toEmbedding), by
    have hwNot : w ∉ C.val.map w.succAboveOrderEmb.toEmbedding := by
      intro hMem
      rcases mem_map.mp hMem with ⟨a, _, haEq⟩
      exact Fin.succAbove_ne w a haEq
    rw [card_insert_of_notMem hwNot, card_map, C.property]⟩

/-- Row vector on the contracted `m`-arc obtained from `rescaledWeight v y` on rows containing
pivot `w`. -/
noncomputable def contractedTransferredKernelVec {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F) (w : Fin (m + 1)) (cPivot : Fin (b + 2))
    (d : ℕ) (y : Row (m + 1) (b + 1) → F) (C : Row m b) : F :=
  (insertSign F (C.val.map w.succAboveOrderEmb.toEmbedding) w) ^ (d + 1) *
    rescaledWeight v y (contractedLiftRow w C) *
    (complementMinorProd (contractedArcMatrix v w cPivot) C)⁻¹

/-- Number of inversion pairs `(x, y) ∈ A × B` with `y < x`. -/
def galeInversionCount {n : ℕ} (A B : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter fun p => p.2 < p.1).card

/-- Grassmann–Gale complement sign `(-1)^{#{ (x, y) ∈ A × B | y < x }}`. -/
def galeComplementSign (F : Type*) [Ring F] {n : ℕ} (A B : Finset (Fin n)) : F :=
  (-1 : F) ^ galeInversionCount A B

/-- `(b + 1) × (b + 1)` minor of `v` on the complement `Cᶜ` of a `b`-row `C` of `Fin (2 * b + 1)`. -/
noncomputable def galeComplementDet {F : Type*} [CommRing F] {b : ℕ}
    (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F) (C : Row (2 * b + 1) b) : F :=
  (v.submatrix
    (C.valᶜ.orderEmbOfFin
      (show C.valᶜ.card = b + 1 by rw [card_compl, Fintype.card_fin, C.property]; omega)) id).det

/-- **Universal Gale–Plücker Complement-Determinant Row Vector** at `(b, e = 1, m = 2 b + 1)`. -/
noncomputable def galeComplementKernelVec {F : Type*} [CommRing F] {b : ℕ}
    (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F) (C : Row (2 * b + 1) b) : F :=
  galeComplementSign F C.val C.valᶜ * galeComplementDet v C

/-- Frobenius-socle slack `σ_F = m - b - (e + 1) (p - 1)` measuring excess complement size over
the Frobenius socle degree `(e + 1) (p - 1)` in characteristic `p`. -/
def frobeniusSlack (p b e m : ℤ) : ℤ := m - b - (e + 1) * (p - 1)

/-- Numerator `(p - 2) q + 6 p - 10` of Xiang Fan's linear MDS dimension bound `B(p, q)`. -/
def fanNumerator (p q : ℕ) : ℕ := (p - 2) * q + 6 * p - 10

/-- Denominator `2 p - 3` of Xiang Fan's linear MDS dimension bound `B(p, q)`. -/
def fanDenominator (p : ℕ) : ℕ := 2 * p - 3

/-- Xiang Fan's linear MDS dimension bound `B(p, q) = ⌊((p - 2) q + 6 p - 10) / (2 p - 3)⌋`. -/
def fanBound (p q : ℕ) : ℕ := fanNumerator p q / fanDenominator p

/-- Characteristic-free local GRS binary-form duality for the left kernel of Chowdhury's lifted
arc matrix `M_v^{↑e}` across all fields, ambient dimensions, lift degrees, and dual degrees. -/
def Claim.characteristicFreeLocalBinaryFormDuality : Prop :=
  ∀ (F : Type) [Field F] (m b e d : ℕ), m = b + e + 1 + d →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
      ∀ y : Row m b → F,
        (chowdhury v e)ᵀ.mulVec y = 0 ↔
          ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
            ∃! g : (Fin (b + 1) → F) → F,
              IsQuotientBinaryForm v hS d g ∧
                ∀ (i : Fin m) (hi : i ∉ S),
                  rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
                    (insertSign F S i) ^ (d + 1) * g (v i)

/-- Dual-degree-one (`d = 1`, `m = b + e + 2`) geometric conic criterion and small-characteristic
rank-deficiency classification strictly outside Xiang Fan's positive-characteristic full-row-rank
range (`b ≥ 3` and `(e + 1)(p - 2) ≥ 2`, *arXiv:2610.03740v2*, Theorem 4.4). -/
def Claim.projectivePlaneDualDegreeOneConicCriterion : Prop :=
  (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
    ∀ (m e : ℕ), m = e + 4 →
      ∀ (v : Matrix (Fin m) (Fin 3) F), IsArc v →
        ((∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0) ↔
          LiesOnPlaneConic v)) ∧
  (∀ (F : Type) [Field F] [CharP F 2] (m b e : ℕ), 1 ≤ b → m = b + e + 2 →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
      ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v e)ᵀ.mulVec y = 0) ∧
  (∀ (F : Type) [Field F] [CharP F 3] (m b : ℕ), 3 ≤ b → m = b + 2 →
    ∀ (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F),
      ((chowdhury v 0)ᵀ.mulVec y = 0 ↔ ∃ κ : F, ∀ C : Row m b, y C = κ))

/-- Universal all-field Gale–Plücker complement-determinant left kernel at `(b, e = 1, m = 2 b + 1)`
together with characteristic-free functorial sub-arc deletion and projective point-contraction
left-kernel transfers over every field `F`. -/
def Claim.universalGaleComplementKernelAndFunctorialTransfers : Prop :=
  (∀ (F : Type) [Field F] (b : ℕ), 1 ≤ b →
    ∀ (v : Matrix (Fin (2 * b + 1)) (Fin (b + 1)) F), IsArc v →
      (chowdhury v 1)ᵀ.mulVec (galeComplementKernelVec v) = 0 ∧
        ∀ C : Row (2 * b + 1) b, galeComplementKernelVec v C ≠ 0) ∧
  (∀ (F : Type) [Field F] (m mSub b e eSub d : ℕ),
    1 ≤ b → m = b + e + 1 + d → mSub = b + eSub + 1 + d →
      ∀ (v : Matrix (Fin m) (Fin (b + 1)) F), IsArc v →
        ∀ (J : Finset (Fin m)) (hJ : J.card = mSub) (y : Row m b → F),
          (chowdhury v e)ᵀ.mulVec y = 0 →
            (chowdhury (subArcMatrix v hJ) eSub)ᵀ.mulVec
              (subArcTransferredKernelVec v hJ y) = 0) ∧
  (∀ (F : Type) [Field F] (m b e d : ℕ),
    1 ≤ b → m = b + e + 1 + d →
      ∀ (v : Matrix (Fin (m + 1)) (Fin (b + 2)) F), IsArc v →
        ∀ (w : Fin (m + 1)) (cPivot : Fin (b + 2)), v w cPivot ≠ 0 →
          ∀ (y : Row (m + 1) (b + 1) → F),
            (chowdhury v e)ᵀ.mulVec y = 0 →
              (chowdhury (contractedArcMatrix v w cPivot) e)ᵀ.mulVec
                (contractedTransferredKernelVec v w cPivot d y) = 0)

/-- **Characteristic-three uniqueness of the zero-slack Frobenius boundary**:
for any odd prime `p` and prime power `q = p ^ h` (`h ≥ 1`), the first dimension beyond Fan's bound
`k = fanBound p (p ^ h) + 1` hits the zero-slack Frobenius boundary
`frobeniusSlack p (k - 1) (q - 2 k + 5) (q + 2) = 0` if and only if `p = 3`. -/
def Claim.firstOpen_frobeniusSlack_eq_zero_iff : Prop :=
  ∀ (p h : ℕ), p.Prime → p ≠ 2 → 1 ≤ h →
    let q := p ^ h
    let k := fanBound p q + 1
    frobeniusSlack (p : ℤ) ((k : ℤ) - 1) ((q : ℤ) - 2 * (k : ℤ) + 5) ((q : ℤ) + 2) = 0 ↔
      p = 3

/-- **All-dimension characteristic-three `H4*(k)` NRC rank deficiency**: over any field `F` of
characteristic `3` and every ambient dimension `k ≥ 5`, every `(3 k - 7)`-point normal rational
subarc `v` in `PG(k - 1, F)` has rank-deficient `chowdhury v (k - 4)`. -/
def Claim.charThree_firstOpen_level_nrc_rank_deficient.{u} : Prop :=
  ∀ (F : Type u) [Field F] [CharP F 3] {k : ℕ}, 5 ≤ k →
    ∀ {v : Matrix (Fin (3 * k - 7)) (Fin ((k - 1) + 1)) F},
      IsNormalRationalSubarc v →
      (chowdhury v (k - 4)).rank < Fintype.card (Row (3 * k - 7) (k - 1))

end TruthMines.Results.ChowdhuryBinaryFormDuality
