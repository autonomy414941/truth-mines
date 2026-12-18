import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TruthMines.Core.LinearAlgebra.ArcMatrix

/-!
# Characteristic-Free Local GRS Binary-Form Duality for Chowdhury's Lifted Arc Matrix

For any field `F`, ambient projective dimension `b` (vector dimension `k = b + 1`), lift degree `e`,
dual degree `d`, and arc `v : Matrix (Fin m) (Fin (b + 1)) F` of size `m = b + e + 1 + d`, this
module proves an exact characteristic-free description of the left kernel of Chowdhury's matrix
`M_v^{↑e} = TruthMines.ArcMatrix.chowdhury v e`:

1. **Homogeneous Euler–Lagrange residue vanishing & projective GRS duality**
   (`homogeneous_euler_lagrange_sum_eq_zero`, `projective_grs_duality_iff`):
   over any field `F` (without algebraic closure or characteristic assumptions), a vector
   `z : α → F` on `d + e + 2` distinct projective points `(x_i : y_i)` annihilates all `e`-fold
   bracket products `∏_{u ∈ U} (x_u y_i - x_i y_u)` (`|U| = e`) if and only if there exists a
   unique homogeneous degree-`d` binary form `c` such that
   `z_i * ∏_{j ≠ i} (x_j y_i - x_i y_j) = evalBinaryForm c x_i y_i` for all `i`.
2. **Quotient-line frames & coordinate-free local quotient binary forms**
   (`IsQuotientFrame`, `exists_isQuotientFrame`, `IsQuotientBinaryForm`):
   fixing any `(b - 1)`-subset `S` of an arc `v`, projecting `F^{b+1}` modulo `span(v_S)` equips
   the `2`-dimensional quotient plane with determinant form `quotientBracket v hS` realized by
   explicit linear coordinates `(ξ, η)` satisfying `ξ u * η w - ξ w * η u = quotientBracket v hS u w`.
3. **Lower-endpoint full row rank & exact local binary-form duality**
   (`chowdhury_fullRowRank_at_lower_endpoint`, `chowdhury_leftKernel_iff_local_binaryForm`):
   at `m = b + e` (`1 ≤ b`), `chowdhury v e` has trivial left kernel over every field; at
   `m = b + e + 1 + d`, `y` lies in the left kernel of `chowdhury v e` if and only if
   the full-complement-rescaled weight `Y(C) = y(C) * ∏_{j ∉ C} minor v C j` admits, on every
   `(b - 1)`-center `S`, a unique degree-`d` quotient binary form `g_S` on `F^{b+1} / span(v_S)`
   such that `Y(S ∪ {i}) = (insertSign F S i) ^ (d + 1) * g_S(v_i)` for every `i ∉ S`.
4. **Overlapping-center plane reciprocity** (`local_binaryForm_plane_reciprocity`):
   on every `(b - 2)`-face `T` and distinct points `p ≠ q` outside `T`, the sign-normalized local
   forms `g̃_{T, p} = (insertSign F T p)^{d+1} g_{T ∪ {p}}` satisfy
   `g̃_{T, p}(v_q) = (-1)^{d+1} g̃_{T, q}(v_p)`.
-/

set_option autoImplicit false

namespace TruthMines.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.ArcMatrix

section HomogeneousBinaryForms

/-- Evaluation of a homogeneous degree-`d` binary form with coefficient tuple
`c : Fin (d + 1) → F` at `(x, y) ∈ F × F`, ordered consistently with `Matrix.rectVandermonde`. -/
def evalBinaryForm {F : Type*} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) (x y : F) : F :=
  ∑ r : Fin (d + 1), c r * (x ^ r.val * y ^ r.rev.val)

@[simp]
theorem evalBinaryForm_zero {F : Type*} [CommRing F] {d : ℕ} (x y : F) :
    evalBinaryForm (0 : Fin (d + 1) → F) x y = 0 := by
  simp [evalBinaryForm]

theorem evalBinaryForm_add {F : Type*} [CommRing F] {d : ℕ}
    (cLeft cRight : Fin (d + 1) → F) (x y : F) :
    evalBinaryForm (cLeft + cRight) x y =
      evalBinaryForm cLeft x y + evalBinaryForm cRight x y := by
  simp only [evalBinaryForm, Pi.add_apply, add_mul, sum_add_distrib]

theorem evalBinaryForm_sub {F : Type*} [CommRing F] {d : ℕ}
    (cLeft cRight : Fin (d + 1) → F) (x y : F) :
    evalBinaryForm (cLeft - cRight) x y =
      evalBinaryForm cLeft x y - evalBinaryForm cRight x y := by
  simp only [evalBinaryForm, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem evalBinaryForm_smul {F : Type*} [CommRing F] {d : ℕ}
    (a : F) (c : Fin (d + 1) → F) (x y : F) :
    evalBinaryForm (a • c) x y = a * evalBinaryForm c x y := by
  simp only [evalBinaryForm, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

theorem rectVandermonde_mulVec_eq_evalBinaryForm {α F : Type*} [CommRing F]
    (x y : α → F) (d : ℕ) (c : Fin (d + 1) → F) (i : α) :
    (rectVandermonde x y (d + 1)).mulVec c i = evalBinaryForm c (x i) (y i) := by
  simp only [mulVec, dotProduct, rectVandermonde, of_apply, evalBinaryForm, mul_comm (c _)]

/-- Over a field, an invertible-determinant square matrix has trivial `mulVec` kernel. -/
theorem mulVec_eq_zero_of_det_ne_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {M : Matrix ι ι F} (hDet : M.det ≠ 0) {c : ι → F} (hc : M.mulVec c = 0) :
    c = 0 := by
  have hAdj : (M.adjugate * M).mulVec c = 0 := by
    rw [← mulVec_mulVec, hc, mulVec_zero]
  rw [adjugate_mul, smul_mulVec, one_mulVec] at hAdj
  ext i
  exact (mul_eq_zero.mp (congrFun hAdj i)).resolve_left hDet

/-- Over a field, an invertible-determinant square matrix has surjective `mulVec`. -/
theorem exists_mulVec_eq_of_det_ne_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    {M : Matrix ι ι F} (hDet : M.det ≠ 0) (rhs : ι → F) :
    ∃ c : ι → F, M.mulVec c = rhs := by
  refine ⟨M.det⁻¹ • M.adjugate.mulVec rhs, ?_⟩
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, inv_smul_smul₀ hDet]

/-- A homogeneous degree-`d` binary form vanishing on at least `d + 1` pairwise projectively
distinct points vanishes identically. -/
theorem evalBinaryForm_eq_zero_of_distinct {α F : Type*} [Fintype α] [Field F]
    {x y : α → F} (hDist : ∀ ⦃i j : α⦄, i ≠ j → x j * y i - x i * y j ≠ 0)
    {d : ℕ} (hCard : d + 1 ≤ Fintype.card α)
    {c : Fin (d + 1) → F} (hZero : ∀ i : α, evalBinaryForm c (x i) (y i) = 0) :
    c = 0 := by
  classical
  let emb : Fin (d + 1) ↪ α :=
    (Fin.castLEEmb hCard).trans (Fintype.equivFin α).symm.toEmbedding
  have hDet : (projVandermonde (x ∘ emb) (y ∘ emb)).det ≠ 0 := by
    rw [det_projVandermonde]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      hDist (emb.injective.ne (mem_Ioi.mp hj).ne)
  apply mulVec_eq_zero_of_det_ne_zero hDet
  ext i
  change (rectVandermonde (x ∘ emb) (y ∘ emb) (d + 1)).mulVec c i = 0
  rw [rectVandermonde_mulVec_eq_evalBinaryForm]
  exact hZero (emb i)

/-- Unique Lagrange interpolation by a homogeneous degree-`d` binary form on `d + 1` pairwise
projectively distinct points. -/
theorem existsUnique_evalBinaryForm_of_distinct {α F : Type*} [Fintype α] [Field F]
    {x y : α → F} (hDist : ∀ ⦃i j : α⦄, i ≠ j → x j * y i - x i * y j ≠ 0)
    {d : ℕ} (hCard : Fintype.card α = d + 1) (rhs : α → F) :
    ∃! c : Fin (d + 1) → F, ∀ i : α, evalBinaryForm c (x i) (y i) = rhs i := by
  classical
  let eqv : Fin (d + 1) ≃ α := (Fintype.equivFinOfCardEq hCard).symm
  have hDet : (projVandermonde (x ∘ eqv) (y ∘ eqv)).det ≠ 0 := by
    rw [det_projVandermonde]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      hDist (eqv.injective.ne (mem_Ioi.mp hj).ne)
  obtain ⟨c, hc⟩ := exists_mulVec_eq_of_det_ne_zero hDet (rhs ∘ eqv)
  have hcEval : ∀ i : α, evalBinaryForm c (x i) (y i) = rhs i := by
    intro i
    obtain ⟨a, rfl⟩ := eqv.surjective i
    have hAt := congrFun hc a
    change (rectVandermonde (x ∘ eqv) (y ∘ eqv) (d + 1)).mulVec c a = rhs (eqv a) at hAt
    rwa [rectVandermonde_mulVec_eq_evalBinaryForm] at hAt
  refine ⟨c, hcEval, ?_⟩
  intro cOther hcOther
  have hDiff : cOther - c = 0 := by
    apply evalBinaryForm_eq_zero_of_distinct hDist (by omega)
    intro i
    rw [evalBinaryForm_sub, hcOther i, hcEval i, sub_self]
  exact sub_eq_zero.mp hDiff

/-- Factorization of a projective Vandermonde determinant on `n + 2` points when isolating row `i`. -/
theorem det_projVandermonde_eq_succAbove_mul {F : Type*} [CommRing F] {n : ℕ}
    (x y : Fin (n + 2) → F) (i : Fin (n + 2)) :
    (projVandermonde x y).det =
      (-1 : F) ^ (i : ℕ) * (projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove)).det *
        ∏ j ∈ univ.erase i, (x j * y i - x i * y j) := by
  let g : Fin (n + 2) → Fin (n + 2) → F := fun a b => x b * y a - x a * y b
  have hRewrite : ∀ (m : ℕ) (u w : Fin m → F),
      (projVandermonde u w).det =
        ∏ a : Fin m, ∏ b : Fin m, if a < b then (u b * w a - u a * w b) else (1 : F) := by
    intro m u w
    rw [det_projVandermonde]
    refine prod_congr rfl fun a _ => ?_
    have hIoi : Ioi a = univ.filter (fun b : Fin m => a < b) := by
      ext b
      simp [mem_Ioi]
    rw [hIoi, prod_filter]
  rw [hRewrite, hRewrite]
  change (∏ a : Fin (n + 2), ∏ b : Fin (n + 2), if a < b then g a b else (1 : F)) = _
  rw [Fin.prod_univ_succAbove _ i]
  have hInner :
      (∏ a : Fin (n + 1), ∏ b : Fin (n + 2),
          if i.succAbove a < b then g (i.succAbove a) b else (1 : F)) =
        (∏ a : Fin (n + 1), if i.succAbove a < i then g (i.succAbove a) i else (1 : F)) *
          ∏ a : Fin (n + 1), ∏ b : Fin (n + 1),
            if a < b then g (i.succAbove a) (i.succAbove b) else (1 : F) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succAbove _ i]
    congr 1
    refine prod_congr rfl fun b _ => ?_
    simp [Fin.succAbove_lt_succAbove_iff]
  rw [hInner]
  have hErase :
      ∏ j ∈ univ.erase i, g i j =
        (∏ b : Fin (n + 1), if i < i.succAbove b then g i (i.succAbove b) else (1 : F)) *
          (∏ a : Fin (n + 1), if i.succAbove a < i then g i (i.succAbove a) else (1 : F)) := by
    have hMap : univ.erase i = univ.map i.succAboveEmb := by
      ext j
      simp [Fin.exists_succAbove_eq_iff]
    rw [hMap, prod_map, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    change g i (i.succAbove a) = _
    rcases lt_trichotomy i (i.succAbove a) with hlt | heq | hgt
    · have hNot : ¬ i.succAbove a < i := not_lt_of_gt hlt
      simp [hlt, hNot]
    · exact absurd heq.symm (Fin.succAbove_ne i a)
    · have hNot : ¬ i < i.succAbove a := not_lt_of_gt hgt
      simp [hgt, hNot]
  have hRowI :
      (∏ b : Fin (n + 2), if i < b then g i b else (1 : F)) =
        ∏ b : Fin (n + 1), if i < i.succAbove b then g i (i.succAbove b) else (1 : F) := by
    rw [Fin.prod_univ_succAbove _ i]
    simp
  have hNeg :
      (∏ a : Fin (n + 1), if i.succAbove a < i then g (i.succAbove a) i else (1 : F)) =
        (-1 : F) ^ (i : ℕ) *
          (∏ a : Fin (n + 1), if i.succAbove a < i then g i (i.succAbove a) else (1 : F)) := by
    have hFactor : ∀ a : Fin (n + 1),
        (if i.succAbove a < i then g (i.succAbove a) i else (1 : F)) =
          (if i.succAbove a < i then (-1 : F) else 1) *
            (if i.succAbove a < i then g i (i.succAbove a) else (1 : F)) := by
      intro a
      split_ifs
      · simp only [g]; ring
      · ring
    simp_rw [hFactor, prod_mul_distrib]
    congr 1
    rw [← prod_filter, prod_const]
    congr 1
    have hCard : (univ.filter (fun a : Fin (n + 1) => i.succAbove a < i)).card = (i : ℕ) := by
      have hEq : univ.filter (fun a : Fin (n + 1) => i.succAbove a < i) =
          univ.filter (fun a : Fin (n + 1) => (a : ℕ) < (i : ℕ)) := by
        ext a
        simp only [mem_filter, mem_univ, true_and]
        unfold Fin.succAbove
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => h⟩
        · exact ⟨fun hS => absurd (lt_trans a.castSucc_lt_succ hS) h, fun hV => absurd hV h⟩
      rw [hEq]
      have hBij : (univ.filter (fun a : Fin (n + 1) => (a : ℕ) < (i : ℕ))).card =
          (Finset.range (i : ℕ)).card := by
        refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_range.mpr (mem_filter.mp ha).2
        · intro a₁ _ a₂ _ hEqVal
          exact Fin.ext hEqVal
        · intro k hk
          have hkLt : k < i := Finset.mem_range.mp hk
          have hkBound : k < n + 1 := Nat.lt_of_lt_of_le hkLt (Nat.lt_succ_iff.mp i.isLt)
          exact ⟨⟨k, hkBound⟩, mem_filter.mpr ⟨mem_univ _, hkLt⟩, rfl⟩
      rw [hBij, Finset.card_range]
    rw [hCard]
  rw [hRowI, hNeg, hErase]
  change _ = (-1 : F) ^ (i : ℕ) *
    (∏ a : Fin (n + 1), ∏ b : Fin (n + 1),
      if a < b then g (i.succAbove a) (i.succAbove b) else (1 : F)) * _
  ring

/-- **Homogeneous Euler–Lagrange residue identity**: for any field `F`, any `n + 2` projectively
distinct points `(x_i : y_i)` in `PG(1, F)`, and any homogeneous binary form `c` of degree `n`,
the sum of `c(x_i, y_i) / ∏_{j ≠ i} (x_j y_i - x_i y_j)` vanishes identically. -/
theorem homogeneous_euler_lagrange_sum_eq_zero {F : Type*} [Field F] {n : ℕ}
    {x y : Fin (n + 2) → F} (hDist : DistinctParameters x y)
    (c : Fin (n + 1) → F) :
    ∑ i : Fin (n + 2),
      evalBinaryForm c (x i) (y i) * (∏ j ∈ univ.erase i, (x j * y i - x i * y j))⁻¹ = 0 := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) F :=
    Matrix.of fun i col =>
      @Fin.cases (n + 1) (fun _ => F) (evalBinaryForm c (x i) (y i))
        (fun j => (x i) ^ j.val * (y i) ^ j.rev.val) col
  have hDetZero : A.det = 0 := by
    have hMonomial : ∀ r : Fin (n + 1),
        (Matrix.of fun i (col : Fin (n + 2)) =>
          @Fin.cases (n + 1) (fun _ => F) ((x i) ^ r.val * (y i) ^ r.rev.val)
            (fun j => (x i) ^ j.val * (y i) ^ j.rev.val) col).det = 0 := by
      intro r
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero r).symm
      intro i
      rfl
    have hSub : ∀ i : Fin (n + 2),
        (A.submatrix i.succAbove Fin.succ) =
          projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove) := by
      intro i
      ext a b
      simp [A, projVandermonde, rectVandermonde]
    rw [Matrix.det_succ_column_zero]
    have hExpand :
        (∑ i : Fin (n + 2), (-1 : F) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det) =
          ∑ i : Fin (n + 2), (-1 : F) ^ (i : ℕ) *
            (∑ r : Fin (n + 1), c r * (x i ^ r.val * y i ^ r.rev.val)) *
            (projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove)).det := by
      refine sum_congr rfl fun i _ => ?_
      rw [hSub i]
      rfl
    rw [hExpand]
    calc
      ∑ i : Fin (n + 2), (-1 : F) ^ (i : ℕ) *
          (∑ r : Fin (n + 1), c r * (x i ^ r.val * y i ^ r.rev.val)) *
          (projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove)).det
        = ∑ r : Fin (n + 1), c r *
            (∑ i : Fin (n + 2), (-1 : F) ^ (i : ℕ) * (x i ^ r.val * y i ^ r.rev.val) *
              (projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove)).det) := by
            simp_rw [mul_sum, sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring
      _ = ∑ r : Fin (n + 1), c r * 0 := by
            refine sum_congr rfl fun r _ => congrArg (c r * ·) ?_
            have hr := hMonomial r
            rw [Matrix.det_succ_column_zero] at hr
            rw [← hr]
            refine sum_congr rfl fun i _ => rfl
      _ = 0 := by simp
  rw [Matrix.det_succ_column_zero] at hDetZero
  have hFullDetNe : (projVandermonde x y).det ≠ 0 := by
    rw [det_projVandermonde]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      hDist (mem_Ioi.mp hj).ne
  have hSub : ∀ i : Fin (n + 2),
      (A.submatrix i.succAbove Fin.succ) =
        projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove) := by
    intro i
    ext a b
    simp [A, projVandermonde, rectVandermonde]
  have hTerm : ∀ i : Fin (n + 2),
      evalBinaryForm c (x i) (y i) * (∏ j ∈ univ.erase i, (x j * y i - x i * y j))⁻¹ =
        (projVandermonde x y).det⁻¹ *
          ((-1 : F) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det) := by
    intro i
    let P : F := ∏ j ∈ univ.erase i, (x j * y i - x i * y j)
    let D : F := (projVandermonde x y).det
    let S : F := (projVandermonde (x ∘ i.succAbove) (y ∘ i.succAbove)).det
    have hProdNe : P ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => hDist (mem_erase.mp hj).1.symm
    rw [hSub i]
    have hFact : D = (-1 : F) ^ (i : ℕ) * S * P := det_projVandermonde_eq_succAbove_mul x y i
    simp only [A, of_apply, Fin.cases_zero]
    change evalBinaryForm c (x i) (y i) * P⁻¹ =
      D⁻¹ * ((-1 : F) ^ (i : ℕ) * evalBinaryForm c (x i) (y i) * S)
    apply mul_left_cancel₀ hFullDetNe
    apply mul_left_cancel₀ hProdNe
    change P * (D * (evalBinaryForm c (x i) (y i) * P⁻¹)) =
      P * (D * (D⁻¹ * ((-1 : F) ^ (i : ℕ) * evalBinaryForm c (x i) (y i) * S)))
    calc
      P * (D * (evalBinaryForm c (x i) (y i) * P⁻¹))
        = D * evalBinaryForm c (x i) (y i) * (P * P⁻¹) := by ring
      _ = D * evalBinaryForm c (x i) (y i) := by rw [mul_inv_cancel₀ hProdNe, mul_one]
      _ = ((-1 : F) ^ (i : ℕ) * S * P) * evalBinaryForm c (x i) (y i) := by rw [hFact]
      _ = P * ((D * D⁻¹) * ((-1 : F) ^ (i : ℕ) * evalBinaryForm c (x i) (y i) * S)) := by
            rw [mul_inv_cancel₀ hFullDetNe]
            ring
      _ = P * (D * (D⁻¹ * ((-1 : F) ^ (i : ℕ) * evalBinaryForm c (x i) (y i) * S))) := by ring
  simp_rw [hTerm, ← mul_sum, hDetZero, mul_zero]

/-- Product of all `2 × 2` projective brackets against points `j ≠ i`. -/
def fullBracketProd {α F : Type*} [Fintype α] [DecidableEq α] [CommRing F]
    (x y : α → F) (i : α) : F :=
  ∏ j ∈ univ.erase i, (x j * y i - x i * y j)

theorem fullBracketProd_ne_zero {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    {x y : α → F} (hDist : ∀ ⦃a b : α⦄, a ≠ b → x b * y a - x a * y b ≠ 0) (i : α) :
    fullBracketProd x y i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj => hDist (mem_erase.mp hj).1.symm

/-- Forward direction of projective GRS duality: rescaled evaluations of any homogeneous binary
form of degree `d` on `d + e + 2` distinct projective points annihilate all `e`-fold bracket
products. -/
theorem projective_grs_duality_forward {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    {x y : α → F} (hDist : ∀ ⦃a b : α⦄, a ≠ b → x b * y a - x a * y b ≠ 0)
    {d e : ℕ} (hCard : Fintype.card α = d + e + 2)
    {z : α → F} {c : Fin (d + 1) → F}
    (hz : ∀ i : α, z i * fullBracketProd x y i = evalBinaryForm c (x i) (y i))
    {U : Finset α} (hU : U.card = e) :
    ∑ i ∈ Uᶜ, z i * (∏ u ∈ U, (x u * y i - x i * y u)) = 0 := by
  have hComplCard : Uᶜ.card = d + 2 := by
    rw [card_compl, hCard, hU]
    omega
  have hSplit : ∀ i ∈ Uᶜ,
      z i * (∏ u ∈ U, (x u * y i - x i * y u)) =
        evalBinaryForm c (x i) (y i) * (∏ j ∈ Uᶜ.erase i, (x j * y i - x i * y j))⁻¹ := by
    intro i hi
    have hiNotU : i ∉ U := mem_compl.mp hi
    have hUnion : univ.erase i = U ∪ Uᶜ.erase i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
      by_cases hj : j ∈ U
      · have hji : j ≠ i := fun hEq => hiNotU (hEq ▸ hj)
        simp [hj, hji]
      · simp [hj]
    have hDisj : Disjoint U (Uᶜ.erase i) :=
      disjoint_left.mpr fun j hjU hjCompl => (mem_compl.mp (mem_erase.mp hjCompl).2) hjU
    have hFull : fullBracketProd x y i =
        (∏ u ∈ U, (x u * y i - x i * y u)) * (∏ j ∈ Uᶜ.erase i, (x j * y i - x i * y j)) := by
      rw [fullBracketProd, hUnion, prod_union hDisj]
    have hRemNe : ∏ j ∈ Uᶜ.erase i, (x j * y i - x i * y j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => hDist (mem_erase.mp hj).1.symm
    have hzAt := hz i
    rw [hFull, ← mul_assoc] at hzAt
    rw [← hzAt, mul_assoc, mul_inv_cancel₀ hRemNe, mul_one]
  rw [sum_congr rfl hSplit]
  let eqv : Fin (d + 2) ≃ {i // i ∈ Uᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hComplCard)).symm
  have hDistSub : DistinctParameters (fun a : Fin (d + 2) => x (eqv a).1)
      (fun a : Fin (d + 2) => y (eqv a).1) := by
    intro a b hab
    exact hDist fun hEq => hab (eqv.injective (Subtype.ext hEq))
  have hEL := homogeneous_euler_lagrange_sum_eq_zero hDistSub c
  rw [← sum_attach Uᶜ]
  change ∑ t : {i // i ∈ Uᶜ},
    evalBinaryForm c (x t.1) (y t.1) * (∏ j ∈ Uᶜ.erase t.1, (x j * y t.1 - x t.1 * y j))⁻¹ = 0
  rw [← eqv.sum_comp]
  convert hEL using 1
  refine sum_congr rfl fun a _ => ?_
  congr 2
  have hMapErase :
      Uᶜ.erase (eqv a).1 = (univ.erase a).map ⟨fun b => (eqv b).1, fun b₁ b₂ h =>
        eqv.injective (Subtype.ext h)⟩ := by
    ext j
    simp only [mem_erase, mem_map, mem_univ, and_true]
    constructor
    · intro ⟨hne, hj⟩
      refine ⟨eqv.symm ⟨j, hj⟩, ?_, ?_⟩
      · intro hEq
        apply hne
        have hSubEq := congrArg (fun t => (eqv t).1) hEq
        simpa using hSubEq
      · change (eqv (eqv.symm ⟨j, hj⟩)).1 = j
        rw [Equiv.apply_symm_apply]
    · rintro ⟨b, hba, rfl⟩
      refine ⟨?_, (eqv b).2⟩
      intro hEq
      exact hba (eqv.injective (Subtype.ext hEq))
  rw [hMapErase, prod_map]
  rfl

/-- **Characteristic-free projective GRS duality**: on `d + e + 2` pairwise projectively distinct
points `(x_i : y_i)` over any field `F`, `z : α → F` annihilates every `e`-fold bracket product if
and only if `z_i * ∏_{j ≠ i} (x_j y_i - x_i y_j)` is the evaluation of a unique homogeneous
degree-`d` binary form. -/
theorem projective_grs_duality_iff {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    {x y : α → F} (hDist : ∀ ⦃a b : α⦄, a ≠ b → x b * y a - x a * y b ≠ 0)
    {d e : ℕ} (hCard : Fintype.card α = d + e + 2) (z : α → F) :
    (∀ U : Finset α, U.card = e → ∑ i ∈ Uᶜ, z i * (∏ u ∈ U, (x u * y i - x i * y u)) = 0) ↔
      ∃! c : Fin (d + 1) → F, ∀ i : α, z i * fullBracketProd x y i = evalBinaryForm c (x i) (y i) := by
  constructor
  · intro hKernel
    let eqv : Fin (d + e + 2) ≃ α := (Fintype.equivFinOfCardEq hCard).symm
    let D : Finset α := (univ : Finset (Fin (d + 1))).map
      ((Fin.castLEEmb (by omega : d + 1 ≤ d + e + 2)).trans eqv.toEmbedding)
    have hDCard : D.card = d + 1 := by simp [D]
    have hDistD : ∀ ⦃a b : {i // i ∈ D}⦄, a ≠ b →
        x b.1 * y a.1 - x a.1 * y b.1 ≠ 0 :=
      fun a b hab => hDist (Subtype.coe_ne_coe.mpr hab)
    obtain ⟨c, hcD, hcUniqueD⟩ :=
      existsUnique_evalBinaryForm_of_distinct (α := {i // i ∈ D})
        (x := fun a => x a.1) (y := fun a => y a.1) hDistD
        (by rw [Fintype.card_coe]; exact hDCard) (fun a => z a.1 * fullBracketProd x y a.1)
    refine ⟨c, ?_, ?_⟩
    · let w : α → F := fun i => evalBinaryForm c (x i) (y i) * (fullBracketProd x y i)⁻¹
      have hwProd : ∀ i : α, w i * fullBracketProd x y i = evalBinaryForm c (x i) (y i) := by
        intro i
        dsimp [w]
        rw [mul_assoc, inv_mul_cancel₀ (fullBracketProd_ne_zero hDist i), mul_one]
      have hwKernel : ∀ U : Finset α, U.card = e →
          ∑ i ∈ Uᶜ, w i * (∏ u ∈ U, (x u * y i - x i * y u)) = 0 :=
        fun U hU => projective_grs_duality_forward hDist hCard hwProd hU
      have hEqOnD : ∀ i ∈ D, z i = w i := by
        intro i hi
        apply mul_right_cancel₀ (fullBracketProd_ne_zero hDist i)
        rw [hwProd i, (hcD ⟨i, hi⟩).symm]
      intro q
      by_cases hq : q ∈ D
      · rw [hEqOnD q hq, hwProd q]
      · let E : Finset α := Dᶜ
        have hqE : q ∈ E := mem_compl.mpr hq
        have hECard : E.card = e + 1 := by
          rw [card_compl, hCard, hDCard]
          omega
        let U : Finset α := E.erase q
        have hUCard : U.card = e := by
          rw [card_erase_of_mem hqE, hECard]
          omega
        have hDiffZero :
            ∑ i ∈ Uᶜ, (z i - w i) * (∏ u ∈ U, (x u * y i - x i * y u)) = 0 := by
          simp_rw [sub_mul, sum_sub_distrib, hKernel U hUCard, hwKernel U hUCard, sub_self]
        have hUCompl : Uᶜ = insert q D := by
          ext j
          simp only [U, E, mem_compl, mem_erase, not_and, not_not, mem_insert]
          tauto
        rw [hUCompl, sum_insert hq] at hDiffZero
        have hTailZero : ∑ i ∈ D, (z i - w i) * (∏ u ∈ U, (x u * y i - x i * y u)) = 0 :=
          sum_eq_zero fun i hi => by rw [hEqOnD i hi, sub_self, zero_mul]
        rw [hTailZero, add_zero] at hDiffZero
        have hProdNe : ∏ u ∈ U, (x u * y q - x q * y u) ≠ 0 :=
          prod_ne_zero_iff.mpr fun u hu => hDist (mem_erase.mp hu).1.symm
        have hzqEq : z q = w q := sub_eq_zero.mp ((mul_eq_zero.mp hDiffZero).resolve_right hProdNe)
        rw [hzqEq, hwProd q]
    · intro cOther hcOther
      exact hcUniqueD cOther fun a => (hcOther a.1).symm
  · rintro ⟨c, hc, _⟩
    exact fun U hU => projective_grs_duality_forward hDist hCard hc hU

end HomogeneousBinaryForms

section QuotientBracketsAndFrames

/-- Alternating insertion sign `(-1) ^ #{s ∈ S | s < i}` when inserting `i` into an ordered
subset `S ⊆ Fin m`. -/
def insertSign {m : ℕ} (F : Type*) [Ring F] (S : Finset (Fin m)) (i : Fin m) : F :=
  (-1 : F) ^ (S.filter (· < i)).card

@[simp]
theorem insertSign_mul_self {m : ℕ} (F : Type*) [CommRing F] (S : Finset (Fin m)) (i : Fin m) :
    insertSign F S i * insertSign F S i = 1 := by
  unfold insertSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem insertSign_ne_zero {m : ℕ} {F : Type*} [CommRing F] [Nontrivial F]
    (S : Finset (Fin m)) (i : Fin m) :
    insertSign F S i ≠ 0 := by
  intro hZero
  have hOne : (1 : F) = 0 := by
    rw [← insertSign_mul_self F S i, hZero, mul_zero]
  exact one_ne_zero hOne

@[simp]
theorem insertSign_sq {m : ℕ} (F : Type*) [CommRing F] (S : Finset (Fin m)) (i : Fin m) :
    (insertSign F S i) ^ 2 = 1 := by
  rw [sq, insertSign_mul_self]

theorem insertSign_insert_comm {m : ℕ} (F : Type*) [CommRing F]
    {T : Finset (Fin m)} {p q : Fin m} (hp : p ∉ T) :
    insertSign F (insert p T) q = (if p < q then (-1 : F) else 1) * insertSign F T q := by
  unfold insertSign
  rw [filter_insert]
  split_ifs with hlt
  · have hpNotFilter : p ∉ T.filter (· < q) := fun hMem => hp (mem_filter.mp hMem).1
    rw [card_insert_of_notMem hpNotFilter, pow_succ']
  · rw [one_mul]

/-- Moving row `k` of a square matrix to row `0` while keeping the remaining rows in order
multiplies the determinant by `(-1)^k`. -/
theorem det_submatrix_cons_succAbove {F : Type*} [CommRing F] {s : ℕ}
    (N : Matrix (Fin (s + 1)) (Fin (s + 1)) F) (k : Fin (s + 1)) :
    (N.submatrix (Fin.cons k k.succAbove) id).det = (-1 : F) ^ (k : ℕ) * N.det := by
  have hSignSq : (-1 : F) ^ (k : ℕ) * (-1 : F) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [Matrix.det_succ_row N k, Matrix.det_succ_row_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hSub :
      ((N.submatrix (Fin.cons k k.succAbove) id).submatrix Fin.succ j.succAbove) =
        N.submatrix k.succAbove j.succAbove := by
    ext a b
    rfl
  rw [hSub, pow_add]
  simp only [submatrix_apply, Fin.cons_zero, id_eq]
  calc
    (-1 : F) ^ (j : ℕ) * N k j * (N.submatrix k.succAbove j.succAbove).det
      = ((-1 : F) ^ (k : ℕ) * (-1 : F) ^ (k : ℕ)) *
          ((-1 : F) ^ (j : ℕ) * N k j * (N.submatrix k.succAbove j.succAbove).det) := by
            rw [hSignSq, one_mul]
    _ = (-1 : F) ^ (k : ℕ) *
          ((-1 : F) ^ (k : ℕ) * (-1 : F) ^ (j : ℕ) * N k j *
            (N.submatrix k.succAbove j.succAbove).det) := by ring

/-- Moving row `k + 1` to row `1` while fixing row `0` multiplies the determinant by `(-1)^k`. -/
theorem det_submatrix_fixZero_cons_succAbove {F : Type*} [CommRing F] {s : ℕ}
    (B : Matrix (Fin (s + 2)) (Fin (s + 2)) F) (k : Fin (s + 1)) :
    (B.submatrix (Fin.cons 0 (Fin.succ ∘ Fin.cons k k.succAbove)) id).det =
      (-1 : F) ^ (k : ℕ) * B.det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero B, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hSub :
      ((B.submatrix (Fin.cons 0 (Fin.succ ∘ Fin.cons k k.succAbove)) id).submatrix
        Fin.succ j.succAbove) =
        (B.submatrix Fin.succ j.succAbove).submatrix (Fin.cons k k.succAbove) id := by
    ext a b
    rfl
  rw [hSub, det_submatrix_cons_succAbove]
  simp only [submatrix_apply, Fin.cons_zero, id_eq]
  ring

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

theorem quotientBracket_self {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (w : Fin (b + 1) → F) :
    quotientBracket v hS w w = 0 := by
  unfold quotientBracket
  let rZero : Fin (b + 1) := ⟨0, by omega⟩
  let rOne : Fin (b + 1) := ⟨1, by omega⟩
  have hNe : rZero ≠ rOne := by simp [rZero, rOne, Fin.ext_iff]
  apply Matrix.det_zero_of_row_eq hNe
  ext col
  have hCastZero : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rZero = 0 := by
    ext; rfl
  have hCastOne : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rOne = Fin.succ 0 := by
    ext; rfl
  simp [quotientRows, hCastZero, hCastOne]

theorem quotientBracket_swap {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (wLeft wRight : Fin (b + 1) → F) :
    quotientBracket v hS wLeft wRight = -quotientBracket v hS wRight wLeft := by
  unfold quotientBracket
  let rZero : Fin (b + 1) := ⟨0, by omega⟩
  let rOne : Fin (b + 1) := ⟨1, by omega⟩
  have hNe : rZero ≠ rOne := by simp [rZero, rOne, Fin.ext_iff]
  have hCastZero : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rZero = 0 := by
    ext; rfl
  have hCastOne : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rOne = Fin.succ 0 := by
    ext; rfl
  have hSwapMat :
      quotientRows v S hS wLeft wRight =
        (quotientRows v S hS wRight wLeft).submatrix (Equiv.swap rZero rOne) id := by
    ext r col
    by_cases hZ : r = rZero
    · subst hZ
      simp [quotientRows, Equiv.swap_apply_left, hCastZero, hCastOne]
    · by_cases hO : r = rOne
      · subst hO
        simp [quotientRows, Equiv.swap_apply_right, hCastZero, hCastOne]
      · simp only [submatrix_apply, id_eq, Equiv.swap_apply_of_ne_of_ne hZ hO]
        rcases r with ⟨rVal, hrLt⟩
        rcases rVal with _ | rVal
        · exact absurd rfl hZ
        · rcases rVal with _ | rVal
          · exact absurd rfl hO
          · rfl
  rw [hSwapMat, Matrix.det_permute, Equiv.Perm.sign_swap hNe]
  simp

theorem quotientBracket_mem_left {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {s : Fin m} (hs : s ∈ S) (w : Fin (b + 1) → F) :
    quotientBracket v hS (v s) w = 0 := by
  unfold quotientBracket
  have hsRange : s ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hs
  obtain ⟨j, hj⟩ := hsRange
  let rZero : Fin (b + 1) := ⟨0, by omega⟩
  let rMatch : Fin (b + 1) := ⟨j.val + 2, by omega⟩
  have hNe : rZero ≠ rMatch := by simp [rZero, rMatch, Fin.ext_iff]
  apply Matrix.det_zero_of_row_eq hNe
  ext col
  have hCastZero : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rZero = 0 := by
    ext; rfl
  have hCastMatch : Fin.cast (by omega : b + 1 = S.card + 1 + 1) rMatch = j.succ.succ := by
    ext; rfl
  simp [quotientRows, hCastZero, hCastMatch, hj]

theorem quotientBracket_mem_right {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (w : Fin (b + 1) → F) {s : Fin m} (hs : s ∈ S) :
    quotientBracket v hS w (v s) = 0 := by
  rw [quotientBracket_swap, quotientBracket_mem_left v hS hs, neg_zero]

theorem quotientBracket_arc_ne_zero {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {p q : Fin m} (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    quotientBracket v hS (v p) (v q) ≠ 0 := by
  unfold quotientBracket
  let tuple : Fin (S.card + 1 + 1) → Fin m :=
    @Fin.cons (S.card + 1) (fun _ => Fin m) p
      (@Fin.cons S.card (fun _ => Fin m) q (S.orderEmbOfFin rfl))
  let idx : Fin (b + 1) → Fin m := fun r =>
    tuple (Fin.cast (by omega : b + 1 = S.card + 1 + 1) r)
  have hTupleInj : Function.Injective tuple := by
    intro a₁ a₂
    refine Fin.cases ?_ (fun t₁ => ?_) a₁
    · refine Fin.cases (fun _ => rfl) (fun t₂ => ?_) a₂
      refine Fin.cases ?_ (fun j₂ => ?_) t₂
      · intro hEq
        simp [tuple] at hEq
        exact absurd hEq hpq
      · intro hEq
        simp [tuple] at hEq
        exact absurd (hEq ▸ Finset.orderEmbOfFin_mem S rfl j₂) hp
    · refine Fin.cases ?_ (fun t₂ => ?_) a₂
      · refine Fin.cases ?_ (fun j₁ => ?_) t₁
        · intro hEq
          simp [tuple] at hEq
          exact absurd hEq.symm hpq
        · intro hEq
          simp [tuple] at hEq
          exact absurd (hEq.symm ▸ Finset.orderEmbOfFin_mem S rfl j₁) hp
      · refine Fin.cases ?_ (fun j₁ => ?_) t₁
        · refine Fin.cases (fun _ => rfl) (fun j₂ => ?_) t₂
          intro hEq
          simp [tuple] at hEq
          exact absurd (hEq ▸ Finset.orderEmbOfFin_mem S rfl j₂) hq
        · refine Fin.cases ?_ (fun j₂ => ?_) t₂
          · intro hEq
            simp [tuple] at hEq
            exact absurd (hEq.symm ▸ Finset.orderEmbOfFin_mem S rfl j₁) hq
          · intro hEq
            simp [tuple] at hEq
            exact congrArg (Fin.succ ∘ Fin.succ) hEq
  have hInj : Function.Injective idx := by
    intro r₁ r₂ hEq
    have hCastEq := hTupleInj hEq
    exact Fin.ext (by simpa using congrArg Fin.val hCastEq)
  let emb : Fin (b + 1) ↪ Fin m := ⟨idx, hInj⟩
  have hSub : quotientRows v S hS (v p) (v q) = v.submatrix emb id := by
    ext r col
    dsimp [quotientRows, emb, idx, tuple]
    generalize Fin.cast (by omega : b + 1 = S.card + 1 + 1) r = a
    refine Fin.cases rfl (fun t => Fin.cases rfl (fun _ => rfl) t) a
  rw [hSub]
  exact hv.2 emb

/-- Exact insertion-sign relation between Chowdhury's `minor v ⟨insert i S, _⟩ u` and the
quotient-line determinant bracket `quotientBracket v hS (v u) (v i)`. -/
theorem minor_insert_eq_insertSign_mul_quotientBracket {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {i : Fin m} (hi : i ∉ S) (u : Fin m) :
    minor v ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ u =
      insertSign F S i * quotientBracket v hS (v u) (v i) := by
  subst hS
  let hCard : (insert i S).card = S.card + 1 := card_insert_of_notMem hi
  let eC : Fin (S.card + 1) ↪o Fin m := (insert i S).orderEmbOfFin hCard
  have hiMem : i ∈ Set.range eC := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_insert_self i S
  obtain ⟨k, hk⟩ := hiMem
  have hFilterEq :
      S.filter (· < i) =
        (univ.filter (fun r : Fin (S.card + 1) => r < k)).map eC.toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hxS, hxLt⟩
      have hxRange : x ∈ Set.range eC := by
        rw [Finset.range_orderEmbOfFin]
        exact mem_insert_of_mem hxS
      obtain ⟨r, rfl⟩ := hxRange
      rw [← hk] at hxLt
      exact ⟨r, eC.lt_iff_lt.mp hxLt, rfl⟩
    · rintro ⟨r, hrLt, rfl⟩
      have hValLt : eC r < i := by
        rw [← hk]
        exact eC.lt_iff_lt.mpr hrLt
      have hMemIns : eC r ∈ insert i S := Finset.orderEmbOfFin_mem (insert i S) hCard r
      rcases mem_insert.mp hMemIns with hEq | hInS
      · exact absurd hValLt (by rw [hEq]; exact lt_irrefl _)
      · exact ⟨hInS, hValLt⟩
  have hCardFilter : (S.filter (· < i)).card = (k : ℕ) := by
    rw [hFilterEq, card_map]
    have hBij :
        (univ.filter (fun r : Fin (S.card + 1) => r < k)).card = (Finset.range (k : ℕ)).card := by
      refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (mem_filter.mp hr).2
      · intro r₁ _ r₂ _ hEq
        exact Fin.ext hEq
      · intro t ht
        have htLt : t < k := Finset.mem_range.mp ht
        exact ⟨⟨t, Nat.lt_trans htLt k.isLt⟩, mem_filter.mpr ⟨mem_univ _, htLt⟩, rfl⟩
    rw [hBij, Finset.card_range]
  have hSuccAboveEq : (eC ∘ k.succAbove) = S.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro r
      have hMemIns : eC (k.succAbove r) ∈ insert i S :=
        Finset.orderEmbOfFin_mem (insert i S) hCard (k.succAbove r)
      rcases mem_insert.mp hMemIns with hEq | hInS
      · rw [← hk] at hEq
        exact absurd (eC.injective hEq) (Fin.succAbove_ne k r)
      · exact hInS
    · intro a b hab
      exact eC.strictMono (Fin.succAbove_lt_succAbove_iff.mpr hab)
  let B : Matrix (Fin (S.card + 2)) (Fin (S.card + 2)) F :=
    v.submatrix (Fin.cons u eC) id
  have hQuotEq :
      quotientRows v S rfl (v u) (v i) =
        B.submatrix (Fin.cons 0 (Fin.succ ∘ Fin.cons k k.succAbove)) id := by
    ext r col
    simp only [quotientRows, of_apply, Fin.cast_refl, id_eq]
    refine Fin.cases rfl (fun t => ?_) r
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [B, hk]
    · have hAt := congrFun hSuccAboveEq j
      simp [B, ← hAt]
  unfold quotientBracket minor insertSign
  rw [hCardFilter, hQuotEq, det_submatrix_fixZero_cons_succAbove]
  change B.det = (-1 : F) ^ (k : ℕ) * ((-1 : F) ^ (k : ℕ) * B.det)
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Linearity of `quotientBracket` in its left vector argument, bundled as a linear map. -/
def quotientBracketLeftLinear {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (wRight : Fin (b + 1) → F) : (Fin (b + 1) → F) →ₗ[F] F where
  toFun wLeft := quotientBracket v hS wLeft wRight
  map_add' x y := by
    have hSub : ∀ z : Fin (b + 1) → F, ∀ j : Fin (b + 1),
        (quotientRows v S hS z wRight).submatrix Fin.succ j.succAbove =
          (quotientRows v S hS x wRight).submatrix Fin.succ j.succAbove := by
      intro z j
      ext r col
      have hCastSucc :
          Fin.cast (by omega : b + 1 = S.card + 1 + 1) r.succ =
            (Fin.cast (by omega : b = S.card + 1) r).succ := by
        ext; rfl
      simp [quotientRows, hCastSucc]
    have hRowZero : ∀ z : Fin (b + 1) → F, ∀ j : Fin (b + 1),
        quotientRows v S hS z wRight 0 j = z j := by
      intro z j
      have hCastZero : Fin.cast (by omega : b + 1 = S.card + 1 + 1) (0 : Fin (b + 1)) = 0 := by
        ext; rfl
      simp [quotientRows, hCastZero]
    unfold quotientBracket
    rw [Matrix.det_succ_row_zero (quotientRows v S hS (x + y) wRight),
      Matrix.det_succ_row_zero (quotientRows v S hS x wRight),
      Matrix.det_succ_row_zero (quotientRows v S hS y wRight), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hSub (x + y) j, hSub y j, hRowZero (x + y) j, hRowZero x j, hRowZero y j, Pi.add_apply]
    ring
  map_smul' a x := by
    have hSub : ∀ j : Fin (b + 1),
        (quotientRows v S hS (a • x) wRight).submatrix Fin.succ j.succAbove =
          (quotientRows v S hS x wRight).submatrix Fin.succ j.succAbove := by
      intro j
      ext r col
      have hCastSucc :
          Fin.cast (by omega : b + 1 = S.card + 1 + 1) r.succ =
            (Fin.cast (by omega : b = S.card + 1) r).succ := by
        ext; rfl
      simp [quotientRows, hCastSucc]
    have hRowZero : ∀ z : Fin (b + 1) → F, ∀ j : Fin (b + 1),
        quotientRows v S hS z wRight 0 j = z j := by
      intro z j
      have hCastZero : Fin.cast (by omega : b + 1 = S.card + 1 + 1) (0 : Fin (b + 1)) = 0 := by
        ext; rfl
      simp [quotientRows, hCastZero]
    unfold quotientBracket
    rw [Matrix.det_succ_row_zero (quotientRows v S hS (a • x) wRight),
      Matrix.det_succ_row_zero (quotientRows v S hS x wRight)]
    simp only [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hSub j, hRowZero (a • x) j, hRowZero x j, Pi.smul_apply, smul_eq_mul]
    ring

/-- Linearity of `quotientBracket` in its right vector argument, bundled as a linear map. -/
def quotientBracketRightLinear {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (wLeft : Fin (b + 1) → F) : (Fin (b + 1) → F) →ₗ[F] F where
  toFun wRight := quotientBracket v hS wLeft wRight
  map_add' x y := by
    have hAdd := (quotientBracketLeftLinear v hS wLeft).map_add x y
    change quotientBracket v hS (x + y) wLeft =
      quotientBracket v hS x wLeft + quotientBracket v hS y wLeft at hAdd
    rw [quotientBracket_swap v hS wLeft (x + y), hAdd,
      quotientBracket_swap v hS x wLeft, quotientBracket_swap v hS y wLeft]
    ring
  map_smul' a x := by
    have hSmul := (quotientBracketLeftLinear v hS wLeft).map_smul a x
    change quotientBracket v hS (a • x) wLeft = a * quotientBracket v hS x wLeft at hSmul
    rw [quotientBracket_swap v hS wLeft (a • x), hSmul, quotientBracket_swap v hS x wLeft]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- A quotient frame `(ξ, η)` along a `(b - 1)`-subset `S` of an arc `v` consists of two linear
functionals on `F^{b+1}` whose `2 × 2` exterior bracket equals `quotientBracket v hS`. -/
def IsQuotientFrame {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (ξ η : (Fin (b + 1) → F) →ₗ[F] F) : Prop :=
  ∀ wLeft wRight : Fin (b + 1) → F,
    ξ wLeft * η wRight - ξ wRight * η wLeft = quotientBracket v hS wLeft wRight

/-- Every `(b - 1)`-subset `S` of an arc `v` admits a linear quotient frame `(ξ, η)` realizing
`quotientBracket v hS` (the 3-term Grassmann–Plücker / Sylvester determinant identity). -/
theorem exists_isQuotientFrame {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b) :
    ∃ ξ η : (Fin (b + 1) → F) →ₗ[F] F, IsQuotientFrame v hS ξ η := by
  have hmLe : b + 1 ≤ m := hv.1
  have hComplCard : 1 < Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨pLeft, hpLeft, pRight, hpRight, hpq⟩ := Finset.one_lt_card.mp hComplCard
  have hpNotS : pLeft ∉ S := mem_compl.mp hpLeft
  have hqNotS : pRight ∉ S := mem_compl.mp hpRight
  let B : Matrix (Fin (b + 1)) (Fin (b + 1)) F := quotientRows v S hS (v pLeft) (v pRight)
  let Δ : F := quotientBracket v hS (v pLeft) (v pRight)
  have hΔNe : Δ ≠ 0 := quotientBracket_arc_ne_zero hv hS hpNotS hqNotS hpq
  have hDetBt : Bᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact hΔNe
  let ξ : (Fin (b + 1) → F) →ₗ[F] F := quotientBracketRightLinear v hS (v pLeft)
  let η : (Fin (b + 1) → F) →ₗ[F] F := Δ⁻¹ • quotientBracketRightLinear v hS (v pRight)
  refine ⟨ξ, η, fun wLeft wRight => ?_⟩
  obtain ⟨cLeft, hcLeft⟩ := exists_mulVec_eq_of_det_ne_zero hDetBt wLeft
  obtain ⟨cRight, hcRight⟩ := exists_mulVec_eq_of_det_ne_zero hDetBt wRight
  have hDecomp : ∀ (c : Fin (b + 1) → F) (w : Fin (b + 1) → F), Bᵀ.mulVec c = w →
      ∃ (a bCoeff : F) (u : Fin (b + 1) → F),
        w = a • v pLeft + bCoeff • v pRight + u ∧
        ∀ φ : (Fin (b + 1) → F) →ₗ[F] F, (∀ s ∈ S, φ (v s) = 0) → φ u = 0 := by
    intro c w hcw
    let eCast : Fin (S.card + 1 + 1) ≃ Fin (b + 1) :=
      (Fin.castOrderIso (by omega : S.card + 1 + 1 = b + 1)).toEquiv
    let rowTuple : Fin (S.card + 1 + 1) → Fin (b + 1) → F :=
      @Fin.cons (S.card + 1) (fun _ => Fin (b + 1) → F) (v pLeft)
        (@Fin.cons S.card (fun _ => Fin (b + 1) → F) (v pRight)
          (fun j => v (S.orderEmbOfFin rfl j)))
    have hwSum : w = ∑ t : Fin (S.card + 1 + 1), c (eCast t) • rowTuple t := by
      ext col
      have hAt := congrFun hcw col
      simp only [mulVec, dotProduct, transpose_apply] at hAt
      rw [← hAt, ← eCast.sum_comp, Finset.sum_apply]
      refine sum_congr rfl fun t _ => ?_
      have hCastId : Fin.cast (by omega : b + 1 = S.card + 1 + 1) (eCast t) = t := by
        ext; rfl
      have hB : B (eCast t) col = rowTuple t col := by
        simp only [B, quotientRows, of_apply, hCastId, rowTuple]
      simp only [Pi.smul_apply, smul_eq_mul, hB]
      ring
    refine ⟨c (eCast 0), c (eCast (Fin.succ 0)),
      ∑ j : Fin S.card, c (eCast j.succ.succ) • v (S.orderEmbOfFin rfl j), ?_, ?_⟩
    · rw [hwSum, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      rfl
    · intro φ hφ
      rw [map_sum]
      refine sum_eq_zero fun j _ => ?_
      rw [map_smul, hφ _ (Finset.orderEmbOfFin_mem S rfl j), smul_zero]
  obtain ⟨a₁, b₁, u₁, hw₁, hu₁⟩ := hDecomp cLeft wLeft hcLeft
  obtain ⟨a₂, b₂, u₂, hw₂, hu₂⟩ := hDecomp cRight wRight hcRight
  have hVanishLeft : ∀ w s, s ∈ S → quotientBracketRightLinear v hS w (v s) = 0 :=
    fun w _ hs => quotientBracket_mem_right v hS w hs
  have hVanishRight : ∀ w s, s ∈ S → quotientBracketLeftLinear v hS w (v s) = 0 :=
    fun w _ hs => quotientBracket_mem_left v hS hs w
  have hξ₁ : ξ wLeft = b₁ * Δ := by
    rw [hw₁, map_add, map_add, map_smul, map_smul, hu₁ ξ (hVanishLeft (v pLeft))]
    change a₁ * quotientBracket v hS (v pLeft) (v pLeft) + b₁ * Δ + 0 = b₁ * Δ
    rw [quotientBracket_self]
    ring
  have hξ₂ : ξ wRight = b₂ * Δ := by
    rw [hw₂, map_add, map_add, map_smul, map_smul, hu₂ ξ (hVanishLeft (v pLeft))]
    change a₂ * quotientBracket v hS (v pLeft) (v pLeft) + b₂ * Δ + 0 = b₂ * Δ
    rw [quotientBracket_self]
    ring
  have hη₁ : η wLeft = -a₁ := by
    change Δ⁻¹ * quotientBracketRightLinear v hS (v pRight) wLeft = -a₁
    rw [hw₁, map_add, map_add, map_smul, map_smul, hu₁ _ (hVanishLeft (v pRight))]
    change Δ⁻¹ * (a₁ * quotientBracket v hS (v pRight) (v pLeft) +
      b₁ * quotientBracket v hS (v pRight) (v pRight) + 0) = -a₁
    rw [quotientBracket_swap v hS (v pRight) (v pLeft), quotientBracket_self]
    change Δ⁻¹ * (a₁ * -Δ + b₁ * 0 + 0) = -a₁
    calc
      Δ⁻¹ * (a₁ * -Δ + b₁ * 0 + 0) = -a₁ * (Δ⁻¹ * Δ) := by ring
      _ = -a₁ := by rw [inv_mul_cancel₀ hΔNe, mul_one]
  have hη₂ : η wRight = -a₂ := by
    change Δ⁻¹ * quotientBracketRightLinear v hS (v pRight) wRight = -a₂
    rw [hw₂, map_add, map_add, map_smul, map_smul, hu₂ _ (hVanishLeft (v pRight))]
    change Δ⁻¹ * (a₂ * quotientBracket v hS (v pRight) (v pLeft) +
      b₂ * quotientBracket v hS (v pRight) (v pRight) + 0) = -a₂
    rw [quotientBracket_swap v hS (v pRight) (v pLeft), quotientBracket_self]
    change Δ⁻¹ * (a₂ * -Δ + b₂ * 0 + 0) = -a₂
    calc
      Δ⁻¹ * (a₂ * -Δ + b₂ * 0 + 0) = -a₂ * (Δ⁻¹ * Δ) := by ring
      _ = -a₂ := by rw [inv_mul_cancel₀ hΔNe, mul_one]
  have hBracket : quotientBracket v hS wLeft wRight = (a₁ * b₂ - b₁ * a₂) * Δ := by
    change quotientBracketLeftLinear v hS wRight wLeft = _
    rw [hw₁, map_add, map_add, map_smul, map_smul, hu₁ _ (hVanishRight wRight)]
    simp only [smul_eq_mul, add_zero]
    change a₁ * quotientBracketRightLinear v hS (v pLeft) wRight +
      b₁ * quotientBracketRightLinear v hS (v pRight) wRight = _
    rw [hw₂, map_add, map_add, map_smul, map_smul, hu₂ _ (hVanishLeft (v pLeft)),
      map_add, map_add, map_smul, map_smul, hu₂ _ (hVanishLeft (v pRight))]
    simp only [smul_eq_mul, add_zero]
    change a₁ * (a₂ * quotientBracket v hS (v pLeft) (v pLeft) + b₂ * Δ) +
      b₁ * (a₂ * quotientBracket v hS (v pRight) (v pLeft) +
        b₂ * quotientBracket v hS (v pRight) (v pRight)) = _
    rw [quotientBracket_self, quotientBracket_self, quotientBracket_swap v hS (v pRight) (v pLeft)]
    change a₁ * (a₂ * 0 + b₂ * Δ) + b₁ * (a₂ * -Δ + b₂ * 0) = _
    ring
  rw [hξ₁, hξ₂, hη₁, hη₂, hBracket]
  ring

/-- Multiplying a homogeneous degree-`d` binary form by `X` raises the degree to `d + 1`. -/
def mulVarLeft {F : Type*} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) : Fin (d + 2) → F :=
  Fin.cons 0 c

/-- Multiplying a homogeneous degree-`d` binary form by `Y` raises the degree to `d + 1`. -/
def mulVarRight {F : Type*} [CommRing F] {d : ℕ} (c : Fin (d + 1) → F) : Fin (d + 2) → F :=
  Fin.snoc c 0

theorem evalBinaryForm_mulVarLeft {F : Type*} [CommRing F] {d : ℕ}
    (c : Fin (d + 1) → F) (x y : F) :
    evalBinaryForm (mulVarLeft c) x y = x * evalBinaryForm c x y := by
  unfold evalBinaryForm mulVarLeft
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
  refine sum_congr rfl fun r _ => ?_
  have hRev : r.succ.rev.val = r.rev.val := by
    simp [Fin.rev]
  rw [hRev, Fin.val_succ, pow_succ']
  ring

theorem evalBinaryForm_mulVarRight {F : Type*} [CommRing F] {d : ℕ}
    (c : Fin (d + 1) → F) (x y : F) :
    evalBinaryForm (mulVarRight c) x y = y * evalBinaryForm c x y := by
  unfold evalBinaryForm mulVarRight
  rw [Fin.sum_univ_castSucc, mul_sum]
  simp only [Fin.snoc_last, zero_mul, add_zero, Fin.snoc_castSucc]
  refine sum_congr rfl fun r _ => ?_
  have hVal : (Fin.castSucc r).val = r.val := rfl
  have hRev : (Fin.castSucc r).rev.val = r.rev.val + 1 := by
    simp only [Fin.rev]
    omega
  rw [hVal, hRev, pow_succ']
  ring

/-- Any homogeneous degree-`d` binary form remains a homogeneous degree-`d` binary form after a
linear change of variables `(x, y) ↦ (a x + b y, c' x + d' y)`. -/
theorem evalBinaryForm_linearChange {F : Type*} [CommRing F] {d : ℕ}
    (c : Fin (d + 1) → F) (a b cCoeff dCoeff : F) :
    ∃ cNew : Fin (d + 1) → F, ∀ x y : F,
      evalBinaryForm c (a * x + b * y) (cCoeff * x + dCoeff * y) =
        evalBinaryForm cNew x y := by
  have hMonomial : ∀ (n : ℕ) (r : ℕ), r ≤ n →
      ∃ cMon : Fin (n + 1) → F, ∀ x y : F,
        (a * x + b * y) ^ r * (cCoeff * x + dCoeff * y) ^ (n - r) =
          evalBinaryForm cMon x y := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hrZero : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hrZero
      refine ⟨fun _ => 1, fun x y => ?_⟩
      simp [evalBinaryForm]
    | succ n ih =>
      intro r hr
      rcases Nat.eq_zero_or_pos r with rfl | hrPos
      · obtain ⟨cPrev, hcPrev⟩ := ih 0 (Nat.zero_le n)
        refine ⟨cCoeff • mulVarLeft cPrev + dCoeff • mulVarRight cPrev, fun x y => ?_⟩
        simp only [Nat.sub_zero] at hcPrev ⊢
        rw [evalBinaryForm_add, evalBinaryForm_smul, evalBinaryForm_smul,
          evalBinaryForm_mulVarLeft, evalBinaryForm_mulVarRight, pow_succ', ← hcPrev]
        ring
      · obtain ⟨rPred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrPos)
        obtain ⟨cPrev, hcPrev⟩ := ih rPred (Nat.le_of_succ_le_succ hr)
        refine ⟨a • mulVarLeft cPrev + b • mulVarRight cPrev, fun x y => ?_⟩
        have hSubEq : n + 1 - (rPred + 1) = n - rPred := Nat.succ_sub_succ n rPred
        rw [hSubEq, evalBinaryForm_add, evalBinaryForm_smul, evalBinaryForm_smul,
          evalBinaryForm_mulVarLeft, evalBinaryForm_mulVarRight, pow_succ', mul_assoc, hcPrev]
        ring
  choose cMon hcMon using fun r : Fin (d + 1) => hMonomial d r.val (Nat.le_of_lt_succ r.isLt)
  refine ⟨∑ r : Fin (d + 1), c r • cMon r, fun x y => ?_⟩
  have hSumEval : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → Fin (d + 1) → F),
      evalBinaryForm (∑ r ∈ s, f r) x y = ∑ r ∈ s, evalBinaryForm (f r) x y := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [evalBinaryForm_zero]
    | cons r t hr ih =>
      rw [sum_cons, evalBinaryForm_add, ih, sum_cons]
  rw [hSumEval]
  conv_lhs => unfold evalBinaryForm
  refine sum_congr rfl fun r _ => ?_
  rw [evalBinaryForm_smul, ← hcMon r x y]
  have hRev : r.rev.val = d - r.val := by
    simp only [Fin.rev]
    omega
  rw [hRev]

/-- A function `g : (Fin (b + 1) → F) → F` is a coordinate-free homogeneous degree-`d` quotient
binary form along `S` if in every quotient frame `(ξ, η)` along `S` it is represented by a
degree-`d` homogeneous binary form in `(ξ w, η w)`. -/
def IsQuotientBinaryForm {F : Type*} [CommRing F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) {S : Finset (Fin m)} (hS : S.card + 1 = b)
    (d : ℕ) (g : (Fin (b + 1) → F) → F) : Prop :=
  ∀ ⦃ξ η : (Fin (b + 1) → F) →ₗ[F] F⦄, IsQuotientFrame v hS ξ η →
    ∃ c : Fin (d + 1) → F, ∀ w : Fin (b + 1) → F, g w = evalBinaryForm c (ξ w) (η w)

/-- Over a field, checking `IsQuotientBinaryForm` in a single quotient frame `(ξ₀, η₀)` suffices
to verify it in every quotient frame `(ξ, η)`. -/
theorem isQuotientBinaryForm_of_frame {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {S : Finset (Fin m)} (hS : S.card + 1 = b) {d : ℕ}
    {ξRef ηRef : (Fin (b + 1) → F) →ₗ[F] F} (hRef : IsQuotientFrame v hS ξRef ηRef)
    {c : Fin (d + 1) → F} {g : (Fin (b + 1) → F) → F}
    (hg : ∀ w : Fin (b + 1) → F, g w = evalBinaryForm c (ξRef w) (ηRef w)) :
    IsQuotientBinaryForm v hS d g := by
  intro ξ η hFrame
  have hmLe : b + 1 ≤ m := hv.1
  have hComplCard : 1 < Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨pLeft, hpLeft, pRight, hpRight, hpq⟩ := Finset.one_lt_card.mp hComplCard
  have hpNotS : pLeft ∉ S := mem_compl.mp hpLeft
  have hqNotS : pRight ∉ S := mem_compl.mp hpRight
  let B : Matrix (Fin (b + 1)) (Fin (b + 1)) F := quotientRows v S hS (v pLeft) (v pRight)
  let Δ : F := quotientBracket v hS (v pLeft) (v pRight)
  have hΔNe : Δ ≠ 0 := quotientBracket_arc_ne_zero hv hS hpNotS hqNotS hpq
  have hDetBt : Bᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact hΔNe
  have hFrameVanish : ∀ ⦃ξ' η' : (Fin (b + 1) → F) →ₗ[F] F⦄, IsQuotientFrame v hS ξ' η' →
      ∀ s ∈ S, ξ' (v s) = 0 ∧ η' (v s) = 0 := by
    intro ξ' η' hF s hs
    have hEqP : ξ' (v s) * η' (v pLeft) - ξ' (v pLeft) * η' (v s) = 0 := by
      rw [hF (v s) (v pLeft), quotientBracket_mem_left v hS hs]
    have hEqQ : ξ' (v s) * η' (v pRight) - ξ' (v pRight) * η' (v s) = 0 := by
      rw [hF (v s) (v pRight), quotientBracket_mem_left v hS hs]
    have hDetFrame : ξ' (v pLeft) * η' (v pRight) - ξ' (v pRight) * η' (v pLeft) = Δ :=
      hF (v pLeft) (v pRight)
    have hξZero : ξ' (v s) = 0 := by
      apply mul_left_cancel₀ hΔNe
      calc
        Δ * ξ' (v s)
          = (ξ' (v pLeft) * η' (v pRight) - ξ' (v pRight) * η' (v pLeft)) * ξ' (v s) := by
              rw [hDetFrame]
        _ = ξ' (v pLeft) * (ξ' (v s) * η' (v pRight) - ξ' (v pRight) * η' (v s)) -
              ξ' (v pRight) * (ξ' (v s) * η' (v pLeft) - ξ' (v pLeft) * η' (v s)) := by ring
        _ = Δ * 0 := by rw [hEqQ, hEqP]; ring
    have hηZero : η' (v s) = 0 := by
      rw [hξZero, zero_mul, zero_sub, neg_eq_zero] at hEqP hEqQ
      apply mul_left_cancel₀ hΔNe
      calc
        Δ * η' (v s)
          = (ξ' (v pLeft) * η' (v pRight) - ξ' (v pRight) * η' (v pLeft)) * η' (v s) := by
              rw [hDetFrame]
        _ = η' (v pRight) * (ξ' (v pLeft) * η' (v s)) -
              η' (v pLeft) * (ξ' (v pRight) * η' (v s)) := by ring
        _ = Δ * 0 := by rw [hEqP, hEqQ]; ring
    exact ⟨hξZero, hηZero⟩
  have hExpress : ∀ φ : (Fin (b + 1) → F) →ₗ[F] F, (∀ s ∈ S, φ (v s) = 0) →
      ∃ a bCoeff : F, ∀ w : Fin (b + 1) → F, φ w = a * ξ w + bCoeff * η w := by
    intro φ hφS
    let a : F := Δ⁻¹ * (φ (v pLeft) * η (v pRight) - φ (v pRight) * η (v pLeft))
    let bCoeff : F := Δ⁻¹ * (ξ (v pLeft) * φ (v pRight) - ξ (v pRight) * φ (v pLeft))
    refine ⟨a, bCoeff, fun w => ?_⟩
    have hDetFrame : ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft) = Δ :=
      hFrame (v pLeft) (v pRight)
    have hAtP : φ (v pLeft) = a * ξ (v pLeft) + bCoeff * η (v pLeft) := by
      apply mul_left_cancel₀ hΔNe
      dsimp [a, bCoeff]
      calc
        Δ * φ (v pLeft)
          = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * φ (v pLeft) := by
              rw [hDetFrame]
        _ = (Δ * Δ⁻¹) * ((φ (v pLeft) * η (v pRight) - φ (v pRight) * η (v pLeft)) * ξ (v pLeft) +
              (ξ (v pLeft) * φ (v pRight) - ξ (v pRight) * φ (v pLeft)) * η (v pLeft)) := by
              rw [mul_inv_cancel₀ hΔNe]
              ring
        _ = Δ * (Δ⁻¹ * (φ (v pLeft) * η (v pRight) - φ (v pRight) * η (v pLeft)) * ξ (v pLeft) +
              Δ⁻¹ * (ξ (v pLeft) * φ (v pRight) - ξ (v pRight) * φ (v pLeft)) * η (v pLeft)) := by
              ring
    have hAtQ : φ (v pRight) = a * ξ (v pRight) + bCoeff * η (v pRight) := by
      apply mul_left_cancel₀ hΔNe
      dsimp [a, bCoeff]
      calc
        Δ * φ (v pRight)
          = (ξ (v pLeft) * η (v pRight) - ξ (v pRight) * η (v pLeft)) * φ (v pRight) := by
              rw [hDetFrame]
        _ = (Δ * Δ⁻¹) * ((φ (v pLeft) * η (v pRight) - φ (v pRight) * η (v pLeft)) * ξ (v pRight) +
              (ξ (v pLeft) * φ (v pRight) - ξ (v pRight) * φ (v pLeft)) * η (v pRight)) := by
              rw [mul_inv_cancel₀ hΔNe]
              ring
        _ = Δ * (Δ⁻¹ * (φ (v pLeft) * η (v pRight) - φ (v pRight) * η (v pLeft)) * ξ (v pRight) +
              Δ⁻¹ * (ξ (v pLeft) * φ (v pRight) - ξ (v pRight) * φ (v pLeft)) * η (v pRight)) := by
              ring
    let ψ : (Fin (b + 1) → F) →ₗ[F] F := φ - (a • ξ + bCoeff • η)
    suffices ψ w = 0 by
      simp only [ψ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul] at this
      exact sub_eq_zero.mp this
    obtain ⟨cVec, hcVec⟩ := exists_mulVec_eq_of_det_ne_zero hDetBt w
    let eCast : Fin (S.card + 1 + 1) ≃ Fin (b + 1) :=
      (Fin.castOrderIso (by omega : S.card + 1 + 1 = b + 1)).toEquiv
    let rowTuple : Fin (S.card + 1 + 1) → Fin (b + 1) → F :=
      @Fin.cons (S.card + 1) (fun _ => Fin (b + 1) → F) (v pLeft)
        (@Fin.cons S.card (fun _ => Fin (b + 1) → F) (v pRight)
          (fun j => v (S.orderEmbOfFin rfl j)))
    have hwSum : w = ∑ t : Fin (S.card + 1 + 1), cVec (eCast t) • rowTuple t := by
      ext col
      have hAt := congrFun hcVec col
      simp only [mulVec, dotProduct, transpose_apply] at hAt
      rw [← hAt, ← eCast.sum_comp, Finset.sum_apply]
      refine sum_congr rfl fun t _ => ?_
      have hCastId : Fin.cast (by omega : b + 1 = S.card + 1 + 1) (eCast t) = t := by
        ext; rfl
      have hB : B (eCast t) col = rowTuple t col := by
        simp only [B, quotientRows, of_apply, hCastId, rowTuple]
      simp only [Pi.smul_apply, smul_eq_mul, hB]
      ring
    rw [hwSum, map_sum]
    refine sum_eq_zero fun t _ => ?_
    rw [map_smul]
    refine Fin.cases ?_ (fun t₁ => Fin.cases ?_ (fun j => ?_) t₁) t
    · simp [ψ, rowTuple, hAtP]
    · simp [ψ, rowTuple, hAtQ]
    · have hs : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
      have ⟨hξS, hηS⟩ := hFrameVanish hFrame _ hs
      simp [ψ, rowTuple, hφS _ hs, hξS, hηS]
  obtain ⟨a, bCoeff, hξRef⟩ := hExpress ξRef fun s hs => (hFrameVanish hRef s hs).1
  obtain ⟨cCoeff, dCoeff, hηRef⟩ := hExpress ηRef fun s hs => (hFrameVanish hRef s hs).2
  obtain ⟨cNew, hcNew⟩ := evalBinaryForm_linearChange c a bCoeff cCoeff dCoeff
  refine ⟨cNew, fun w => ?_⟩
  rw [hg w, hξRef w, hηRef w, hcNew (ξ w) (η w)]

/-- Two degree-`d` quotient binary forms along `S` that agree on all arc points `{v i | i ∉ S}`
agree everywhere on `F^{b+1}` as soon as `b + d ≤ m`. -/
theorem isQuotientBinaryForm_ext_on_complement {F : Type*} [Field F] {m b d : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (hCardBound : b + d ≤ m)
    {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {gLeft gRight : (Fin (b + 1) → F) → F}
    (hgLeft : IsQuotientBinaryForm v hS d gLeft)
    (hgRight : IsQuotientBinaryForm v hS d gRight)
    (hAgree : ∀ i : Fin m, i ∉ S → gLeft (v i) = gRight (v i)) :
    gLeft = gRight := by
  obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
  obtain ⟨cLeft, hcLeft⟩ := hgLeft hFrame
  obtain ⟨cRight, hcRight⟩ := hgRight hFrame
  have hComplCard : d + 1 ≤ Fintype.card {i : Fin m // i ∈ Sᶜ} := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin]
    omega
  have hDist : ∀ ⦃a b : {i : Fin m // i ∈ Sᶜ}⦄, a ≠ b →
      ξ (v b.1) * η (v a.1) - ξ (v a.1) * η (v b.1) ≠ 0 := by
    intro a b hab
    rw [hFrame]
    exact quotientBracket_arc_ne_zero hv hS (mem_compl.mp b.2) (mem_compl.mp a.2)
      (Subtype.coe_ne_coe.mpr hab).symm
  have hDiffZero : cLeft - cRight = 0 := by
    apply evalBinaryForm_eq_zero_of_distinct (α := {i : Fin m // i ∈ Sᶜ})
      (x := fun a => ξ (v a.1)) (y := fun a => η (v a.1)) hDist hComplCard
    intro a
    rw [evalBinaryForm_sub, ← hcLeft (v a.1), ← hcRight (v a.1),
      hAgree a.1 (mem_compl.mp a.2), sub_self]
  have hcEq : cLeft = cRight := sub_eq_zero.mp hDiffZero
  ext w
  rw [hcLeft w, hcRight w, hcEq]

end QuotientBracketsAndFrames

section ChowdhuryLocalDuality

/-- At the lower endpoint `m = b + e` (`1 ≤ b`), Chowdhury's lifted matrix `chowdhury v e` of any
arc `v` over any field `F` has trivial left kernel (`(chowdhury v e)ᵀ *ᵥ y = 0 ↔ y = 0`). -/
theorem chowdhury_fullRowRank_at_lower_endpoint {F : Type*} [Field F] {m b e : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  constructor
  · intro hKer
    ext C
    have hNonempty : C.val.Nonempty := card_pos.mp (by rw [C.property]; omega)
    obtain ⟨i, hiC⟩ := hNonempty
    let S : Finset (Fin m) := C.val.erase i
    let U : Finset (Fin m) := C.valᶜ
    have hSCard : S.card + 1 = b := by
      rw [card_erase_of_mem hiC, C.property]
      omega
    have hUCard : U.card = e := by
      rw [card_compl, Fintype.card_fin, C.property, hm]
      omega
    have hDisjUS : Disjoint U S :=
      disjoint_left.mpr fun u huU huS => (mem_compl.mp huU) (erase_subset i C.val huS)
    let col : Col m b e := ⟨(U, S), hUCard, hSCard, hDisjUS⟩
    have hAt := congrFun hKer col
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at hAt
    have hUniqueRow : ∀ C' : Row m b,
        chowdhury v e C' col * y C' = if C' = C then (∏ u ∈ U, minor v C u) * y C else 0 := by
      intro C'
      unfold chowdhury
      by_cases hMatch : S ⊆ C'.val ∧ Disjoint C'.val U
      · have hEqC : C' = C := by
          apply Subtype.ext
          have hSubC : C'.val ⊆ C.val := by
            intro x hx
            by_contra hxNotC
            exact disjoint_left.mp hMatch.2 hx (mem_compl.mpr hxNotC)
          exact eq_of_subset_of_card_le hSubC (by rw [C'.property, C.property])
        have hCondC : S ⊆ C.val ∧ Disjoint C.val U := hEqC ▸ hMatch
        rw [hEqC]
        simp [col, hCondC]
      · have hNe : C' ≠ C := by
          intro hEq
          rw [hEq] at hMatch
          exact hMatch ⟨erase_subset i C.val, disjoint_compl_right⟩
        simp [col, hMatch, hNe]
    simp_rw [hUniqueRow] at hAt
    simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hAt
    have hProdNe : ∏ u ∈ U, minor v C u ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun u hu => ?_
      have hSIns : insert i S = C.val := insert_erase hiC
      have hC' : C = ⟨insert i S, by rw [hSIns]; exact C.property⟩ :=
        Subtype.ext hSIns.symm
      rw [hC', minor_insert_eq_insertSign_mul_quotientBracket v hSCard (notMem_erase i C.val) u]
      have huNotS : u ∉ S := fun huS => (mem_compl.mp hu) (erase_subset i C.val huS)
      have hui : u ≠ i := fun hEq => (mem_compl.mp hu) (hEq ▸ hiC)
      exact mul_ne_zero (insertSign_ne_zero S i)
        (quotientBracket_arc_ne_zero hv hSCard huNotS (notMem_erase i C.val) hui)
    exact (mul_eq_zero.mp hAt).resolve_left hProdNe
  · rintro rfl
    simp

/-- Product of all complement `(b + 1) × (b + 1)` minors attached to a `b`-element row `C`. -/
def complementMinorProd {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (C : Row m b) : F :=
  ∏ j ∈ C.valᶜ, minor v C j

theorem complementMinorProd_ne_zero {F : Type*} [Field F] {m b : ℕ} (hb : 1 ≤ b)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (C : Row m b) :
    complementMinorProd v C ≠ 0 := by
  have hNonempty : C.val.Nonempty := card_pos.mp (by rw [C.property]; omega)
  obtain ⟨i, hiC⟩ := hNonempty
  let S : Finset (Fin m) := C.val.erase i
  have hSCard : S.card + 1 = b := by
    rw [card_erase_of_mem hiC, C.property]
    omega
  have hCEq : C = ⟨insert i S, by rw [insert_erase hiC]; exact C.property⟩ :=
    Subtype.ext (insert_erase hiC).symm
  unfold complementMinorProd
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  have hjNotC : j ∉ C.val := mem_compl.mp hj
  have hjNotS : j ∉ S := fun hjS => hjNotC (erase_subset i C.val hjS)
  have hji : j ≠ i := fun hEq => hjNotC (hEq ▸ hiC)
  rw [hCEq, minor_insert_eq_insertSign_mul_quotientBracket v hSCard (notMem_erase i C.val) j]
  exact mul_ne_zero (insertSign_ne_zero S i)
    (quotientBracket_arc_ne_zero hv hSCard hjNotS (notMem_erase i C.val) hji)

/-- The full-complement-rescaled row weight `Y(C) = y(C) * ∏_{j ∉ C} minor v C j`. -/
def rescaledWeight {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F) (C : Row m b) : F :=
  y C * complementMinorProd v C

/-- **Exact Local GRS Binary-Form Duality for Chowdhury's Matrix**: over any field `F`, for
`m = b + e + 1 + d`, and any arc `v : Matrix (Fin m) (Fin (b + 1)) F`, a row vector `y` lies in the
left kernel of `chowdhury v e` if and only if for every `(b - 1)`-subset `S`, there exists a unique
coordinate-free homogeneous degree-`d` quotient binary form `g_S` on `F^{b+1} / span(v_S)` such that
`rescaledWeight v y (S ∪ {i}) = (insertSign F S i) ^ (d + 1) * g_S(v_i)` for every `i ∉ S`. -/
theorem chowdhury_leftKernel_iff_local_binaryForm {F : Type*} [Field F] {m b e d : ℕ}
    (hm : m = b + e + 1 + d)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔
      ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
        ∃! g : (Fin (b + 1) → F) → F,
          IsQuotientBinaryForm v hS d g ∧
            ∀ (i : Fin m) (hi : i ∉ S),
              rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
                (insertSign F S i) ^ (d + 1) * g (v i) := by
  have hColumnEq : ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b)
      (U : Finset (Fin m)) (hU : U.card = e) (hDisj : Disjoint U S),
      ((chowdhury v e)ᵀ.mulVec y) ⟨(U, S), hU, hS, hDisj⟩ =
        ∑ a ∈ (U.preimage (Subtype.val : {i : Fin m // i ∈ Sᶜ} → Fin m)
            Subtype.val_injective.injOn)ᶜ,
          ((insertSign F S a.1) ^ e *
            y ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩) *
            ∏ u ∈ U.preimage (Subtype.val : {i : Fin m // i ∈ Sᶜ} → Fin m)
                Subtype.val_injective.injOn,
              quotientBracket v hS (v u.1) (v a.1) := by
    intro S hS U hU hDisj
    let α := {i : Fin m // i ∈ Sᶜ}
    let Usub : Finset α := U.preimage (Subtype.val : α → Fin m) Subtype.val_injective.injOn
    have hMapUsub : Usub.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
      ext u
      simp only [Usub, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hu
        exact ⟨⟨u, mem_compl.mpr (disjoint_left.mp hDisj hu)⟩, hu, rfl⟩
    let rowEmb : α ↪ Row m b :=
      ⟨fun a => ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩, by
        intro a₁ a₂ hEq
        apply Subtype.ext
        have hSetEq : insert a₁.1 S = insert a₂.1 S := congrArg Subtype.val hEq
        have ha₁Mem : a₁.1 ∈ insert a₂.1 S := hSetEq ▸ mem_insert_self a₁.1 S
        rcases mem_insert.mp ha₁Mem with hSame | ha₁InS
        · exact hSame
        · exact absurd ha₁InS (mem_compl.mp a₁.2)⟩
    simp only [mulVec, dotProduct, transpose_apply]
    have hSupport : ∀ C : Row m b,
        chowdhury v e C ⟨(U, S), hU, hS, hDisj⟩ * y C ≠ 0 →
          C ∈ Usubᶜ.map rowEmb := by
      intro C hNe
      unfold chowdhury at hNe
      split_ifs at hNe with hCond
      swap
      · simp at hNe
      dsimp at hCond
      have hDiffCard : (C.val \ S).card = 1 := by
        rw [card_sdiff_of_subset hCond.1, C.property]
        omega
      obtain ⟨i, hiEq⟩ := card_eq_one.mp hDiffCard
      have hiMemDiff : i ∈ C.val \ S := hiEq ▸ mem_singleton_self i
      have hiC : i ∈ C.val := (mem_sdiff.mp hiMemDiff).1
      have hiNotS : i ∉ S := (mem_sdiff.mp hiMemDiff).2
      have hCEq : insert i S = C.val := by
        calc
          insert i S = (C.val \ S) ∪ S := by rw [hiEq, singleton_union]
          _ = C.val := sdiff_union_of_subset hCond.1
      have hiNotU : i ∉ U := disjoint_left.mp hCond.2 hiC
      refine mem_map.mpr ⟨⟨i, mem_compl.mpr hiNotS⟩, ?_, Subtype.ext hCEq⟩
      simp only [Usub, mem_compl, mem_preimage, hiNotU, not_false_eq_true]
    rw [← sum_subset (subset_univ (Usubᶜ.map rowEmb)) fun C _ hNotMem =>
       Classical.not_not.mp (mt (hSupport C) hNotMem)]
    rw [sum_map]
    refine sum_congr rfl fun a ha => ?_
    have haNotU : a.1 ∉ U := by
      simpa [Usub] using mem_compl.mp ha
    have hCond : S ⊆ (rowEmb a).val ∧ Disjoint (rowEmb a).val U := by
      refine ⟨subset_insert a.1 S, disjoint_left.mpr fun x hx hxU => ?_⟩
      rcases mem_insert.mp hx with rfl | hxS
      · exact haNotU hxU
      · exact disjoint_left.mp hDisj hxU hxS
    unfold chowdhury
    simp only [hCond, and_self, ↓reduceIte]
    have hProdEq :
        (∏ u ∈ U, minor v (rowEmb a) u) =
          (insertSign F S a.1) ^ e * ∏ u ∈ Usub, quotientBracket v hS (v u.1) (v a.1) := by
      conv_lhs => rw [← hMapUsub, prod_map]
      change (∏ u ∈ Usub, minor v (rowEmb a) u.1) = _
      have hEach : ∀ u : α,
          minor v (rowEmb a) u.1 =
            insertSign F S a.1 * quotientBracket v hS (v u.1) (v a.1) :=
        fun u => minor_insert_eq_insertSign_mul_quotientBracket v hS (mem_compl.mp a.2) u.1
      rw [prod_congr rfl fun u _ => hEach u, prod_mul_distrib, prod_const]
      have hUsubCard : Usub.card = e := by
        rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hMapUsub, hU]
      rw [hUsubCard]
    rw [hProdEq]
    change ((insertSign F S a.1) ^ e * ∏ u ∈ Usub, quotientBracket v hS (v u.1) (v a.1)) *
      y ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩ = _
    ring
  constructor
  · intro hKer S hS
    obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
    let α := {i : Fin m // i ∈ Sᶜ}
    have hCardα : Fintype.card α = d + e + 2 := by
      rw [Fintype.card_coe, card_compl, Fintype.card_fin]
      omega
    have hDistα : ∀ ⦃a b : α⦄, a ≠ b →
        ξ (v b.1) * η (v a.1) - ξ (v a.1) * η (v b.1) ≠ 0 := by
      intro a b hab
      rw [hFrame]
      exact quotientBracket_arc_ne_zero hv hS (mem_compl.mp b.2) (mem_compl.mp a.2)
        (Subtype.coe_ne_coe.mpr hab).symm
    let z : α → F := fun a =>
      (insertSign F S a.1) ^ e *
        y ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩
    have hzAnn : ∀ Usub : Finset α, Usub.card = e →
        ∑ a ∈ Usubᶜ, z a * ∏ u ∈ Usub, (ξ (v u.1) * η (v a.1) - ξ (v a.1) * η (v u.1)) = 0 := by
      intro Usub hUsub
      let U : Finset (Fin m) := Usub.map ⟨Subtype.val, Subtype.val_injective⟩
      have hUCard : U.card = e := by rw [card_map, hUsub]
      have hDisj : Disjoint U S := by
        refine disjoint_left.mpr ?_
        rintro x hx hxS
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact (mem_compl.mp a.2) hxS
      have hPre : U.preimage (Subtype.val : α → Fin m) Subtype.val_injective.injOn = Usub := by
        ext a
        simp [U]
      have hZeroCol := congrFun hKer ⟨(U, S), hUCard, hS, hDisj⟩
      simp only [Pi.zero_apply] at hZeroCol
      rw [hColumnEq S hS U hUCard hDisj, hPre] at hZeroCol
      rw [← hZeroCol]
      refine sum_congr rfl fun a _ => ?_
      congr 1
      exact prod_congr rfl fun u _ => hFrame (v u.1) (v a.1)
    obtain ⟨c, hc, _⟩ := (projective_grs_duality_iff hDistα hCardα z).mp hzAnn
    let g : (Fin (b + 1) → F) → F := fun w => evalBinaryForm c (ξ w) (η w)
    have hgForm : IsQuotientBinaryForm v hS d g :=
      isQuotientBinaryForm_of_frame hv hS hFrame fun _ => rfl
    have hgEval : ∀ (i : Fin m) (hi : i ∉ S),
        rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ =
          (insertSign F S i) ^ (d + 1) * g (v i) := by
      intro i hi
      let a : α := ⟨i, mem_compl.mpr hi⟩
      let C : Row m b := ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩
      have hcAt := hc a
      have hFullEq :
          fullBracketProd (fun t : α => ξ (v t.1)) (fun t : α => η (v t.1)) a =
            (insertSign F S i) ^ (d + e + 1) * complementMinorProd v C := by
        unfold fullBracketProd complementMinorProd
        have hComplMap :
            C.valᶜ = (univ.erase a).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext j
          simp only [C, mem_compl, mem_insert, not_or, mem_map, mem_erase, mem_univ, and_true,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hji, hjNotS⟩
            exact ⟨⟨j, mem_compl.mpr hjNotS⟩, fun hEq => hji (congrArg Subtype.val hEq), rfl⟩
          · rintro ⟨t, hta, rfl⟩
            exact ⟨fun hEq => hta (Subtype.ext hEq), mem_compl.mp t.2⟩
        rw [hComplMap, prod_map]
        have hEach : ∀ t : α,
            ξ (v t.1) * η (v i) - ξ (v i) * η (v t.1) =
              insertSign F S i * minor v C t.1 := by
          intro t
          rw [hFrame, minor_insert_eq_insertSign_mul_quotientBracket v hS hi t.1, ← mul_assoc,
            insertSign_mul_self, one_mul]
        rw [prod_congr rfl fun t _ => hEach t, prod_mul_distrib, prod_const]
        have hCardErase : (univ.erase a).card = d + e + 1 := by
          rw [card_erase_of_mem (mem_univ a), card_univ, hCardα]
          omega
        rw [hCardErase]
        rfl
      rw [hFullEq] at hcAt
      dsimp [z, a] at hcAt
      have hSignCancel :
          (insertSign F S i) ^ (d + 1) *
              (((insertSign F S i) ^ e * y C) *
                ((insertSign F S i) ^ (d + e + 1) * complementMinorProd v C)) =
            rescaledWeight v y C := by
        unfold rescaledWeight
        have hExp :
            (insertSign F S i) ^ (d + 1) * (insertSign F S i) ^ e *
                (insertSign F S i) ^ (d + e + 1) =
              ((insertSign F S i) ^ 2) ^ (d + e + 1) := by
          rw [← pow_add, ← pow_add, ← pow_mul]
          congr 1
          omega
        calc
          (insertSign F S i) ^ (d + 1) *
              (((insertSign F S i) ^ e * y C) *
                ((insertSign F S i) ^ (d + e + 1) * complementMinorProd v C))
            = ((insertSign F S i) ^ (d + 1) * (insertSign F S i) ^ e *
                (insertSign F S i) ^ (d + e + 1)) * (y C * complementMinorProd v C) := by ring
          _ = ((insertSign F S i) ^ 2) ^ (d + e + 1) * (y C * complementMinorProd v C) := by
                rw [hExp]
          _ = y C * complementMinorProd v C := by simp
      rw [← hSignCancel, hcAt]
    refine ⟨g, ⟨hgForm, hgEval⟩, ?_⟩
    rintro gOther ⟨hgOtherForm, hgOtherEval⟩
    exact isQuotientBinaryForm_ext_on_complement hv (by omega) hS hgOtherForm hgForm fun i hi => by
      have hEq₁ := hgOtherEval i hi
      have hEq₂ := hgEval i hi
      rw [hEq₁] at hEq₂
      exact mul_left_cancel₀ (pow_ne_zero (d + 1) (insertSign_ne_zero S i)) hEq₂
  · intro hLocal
    ext ⟨⟨U, S⟩, hU, hS, hDisj⟩
    dsimp at hU hS hDisj
    simp only [Pi.zero_apply]
    rw [hColumnEq S hS U hU hDisj]
    obtain ⟨ξ, η, hFrame⟩ := exists_isQuotientFrame hv hS
    obtain ⟨g, ⟨hgForm, hgEval⟩, _⟩ := hLocal S hS
    obtain ⟨c, hc⟩ := hgForm hFrame
    let α := {i : Fin m // i ∈ Sᶜ}
    have hCardα : Fintype.card α = d + e + 2 := by
      rw [Fintype.card_coe, card_compl, Fintype.card_fin]
      omega
    have hDistα : ∀ ⦃a b : α⦄, a ≠ b →
        ξ (v b.1) * η (v a.1) - ξ (v a.1) * η (v b.1) ≠ 0 := by
      intro a b hab
      rw [hFrame]
      exact quotientBracket_arc_ne_zero hv hS (mem_compl.mp b.2) (mem_compl.mp a.2)
        (Subtype.coe_ne_coe.mpr hab).symm
    let z : α → F := fun a =>
      (insertSign F S a.1) ^ e *
        y ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩
    have hzProd : ∀ a : α,
        z a * fullBracketProd (fun t : α => ξ (v t.1)) (fun t : α => η (v t.1)) a =
          evalBinaryForm c (ξ (v a.1)) (η (v a.1)) := by
      intro a
      let C : Row m b := ⟨insert a.1 S, by rw [card_insert_of_notMem (mem_compl.mp a.2), hS]⟩
      have hFullEq :
          fullBracketProd (fun t : α => ξ (v t.1)) (fun t : α => η (v t.1)) a =
            (insertSign F S a.1) ^ (d + e + 1) * complementMinorProd v C := by
        unfold fullBracketProd complementMinorProd
        have hComplMap :
            C.valᶜ = (univ.erase a).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext j
          simp only [C, mem_compl, mem_insert, not_or, mem_map, mem_erase, mem_univ, and_true,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨hja, hjNotS⟩
            exact ⟨⟨j, mem_compl.mpr hjNotS⟩, fun hEq => hja (congrArg Subtype.val hEq), rfl⟩
          · rintro ⟨t, hta, rfl⟩
            exact ⟨fun hEq => hta (Subtype.ext hEq), mem_compl.mp t.2⟩
        rw [hComplMap, prod_map]
        have hEach : ∀ t : α,
            ξ (v t.1) * η (v a.1) - ξ (v a.1) * η (v t.1) =
              insertSign F S a.1 * minor v C t.1 := by
          intro t
          rw [hFrame, minor_insert_eq_insertSign_mul_quotientBracket v hS (mem_compl.mp a.2) t.1,
            ← mul_assoc, insertSign_mul_self, one_mul]
        rw [prod_congr rfl fun t _ => hEach t, prod_mul_distrib, prod_const]
        have hCardErase : (univ.erase a).card = d + e + 1 := by
          rw [card_erase_of_mem (mem_univ a), card_univ, hCardα]
          omega
        rw [hCardErase]
        rfl
      rw [hFullEq]
      dsimp [z]
      have hExp :
          (insertSign F S a.1) ^ e * (insertSign F S a.1) ^ (d + e + 1) =
            (insertSign F S a.1) ^ (d + 1) * ((insertSign F S a.1) ^ 2) ^ e := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      calc
        ((insertSign F S a.1) ^ e * y C) *
            ((insertSign F S a.1) ^ (d + e + 1) * complementMinorProd v C)
          = ((insertSign F S a.1) ^ e * (insertSign F S a.1) ^ (d + e + 1)) *
              rescaledWeight v y C := by
              unfold rescaledWeight; ring
        _ = (insertSign F S a.1) ^ (d + 1) * rescaledWeight v y C := by
              rw [hExp]; simp
        _ = (insertSign F S a.1) ^ (d + 1) * ((insertSign F S a.1) ^ (d + 1) * g (v a.1)) := by
              rw [hgEval a.1 (mem_compl.mp a.2)]
        _ = ((insertSign F S a.1) ^ 2) ^ (d + 1) * g (v a.1) := by
              rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        _ = evalBinaryForm c (ξ (v a.1)) (η (v a.1)) := by
              simp [hc (v a.1)]
    let Usub : Finset α := U.preimage (Subtype.val : α → Fin m) Subtype.val_injective.injOn
    have hMapUsub : Usub.map ⟨Subtype.val, Subtype.val_injective⟩ = U := by
      ext u
      simp only [Usub, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hu
        exact ⟨⟨u, mem_compl.mpr (disjoint_left.mp hDisj hu)⟩, hu, rfl⟩
    have hUsubCard : Usub.card = e := by
      rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hMapUsub, hU]
    have hVanish := projective_grs_duality_forward hDistα hCardα hzProd hUsubCard
    rw [← hVanish]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    exact prod_congr rfl fun u _ => (hFrame (v u.1) (v a.1)).symm

/-- **Overlapping-Center Plane Reciprocity**: for any `(b - 2)`-face `T` (`T.card + 2 = b`), any
distinct points `p ≠ q` outside `T`, and local binary forms `gLeft` on `insert p T` and `gRight` on
`insert q T` representing the same rescaled weight function `Y`, the sign-normalized forms satisfy
`(insertSign F T p)^{d+1} gLeft (v q) = (-1)^{d+1} (insertSign F T q)^{d+1} gRight (v p)`. -/
theorem local_binaryForm_plane_reciprocity {F : Type*} [Field F] {m b d : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    {T : Finset (Fin m)} (hT : T.card + 2 = b)
    {p q : Fin m} (hp : p ∉ T) (hq : q ∉ T) (hpq : p ≠ q)
    {gLeft gRight : (Fin (b + 1) → F) → F}
    (hLeft : rescaledWeight v y
      ⟨insert q (insert p T), by
        rw [card_insert_of_notMem (by simp [hq, hpq.symm]), card_insert_of_notMem hp, hT]⟩ =
      (insertSign F (insert p T) q) ^ (d + 1) * gLeft (v q))
    (hRight : rescaledWeight v y
      ⟨insert p (insert q T), by
        rw [card_insert_of_notMem (by simp [hp, hpq]), card_insert_of_notMem hq, hT]⟩ =
      (insertSign F (insert q T) p) ^ (d + 1) * gRight (v p)) :
    (insertSign F T p) ^ (d + 1) * gLeft (v q) =
      (-1 : F) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) * gRight (v p)) := by
  have hRowEq :
      (⟨insert q (insert p T), by
        rw [card_insert_of_notMem (by simp [hq, hpq.symm]), card_insert_of_notMem hp, hT]⟩ : Row m b) =
      ⟨insert p (insert q T), by
        rw [card_insert_of_notMem (by simp [hp, hpq]), card_insert_of_notMem hq, hT]⟩ :=
    Subtype.ext (insert_comm q p T)
  rw [hRowEq] at hLeft
  have hCompare :
      (insertSign F (insert p T) q) ^ (d + 1) * gLeft (v q) =
        (insertSign F (insert q T) p) ^ (d + 1) * gRight (v p) :=
    hLeft.symm.trans hRight
  rw [insertSign_insert_comm F hp, insertSign_insert_comm F hq, mul_pow, mul_pow] at hCompare
  have hOrderSign :
      (if q < p then (-1 : F) else 1) = (-1 : F) * (if p < q then (-1 : F) else 1) := by
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hNot : ¬ q < p := not_lt_of_gt hlt
      simp [hlt, hNot]
    · exact absurd heq hpq
    · have hNot : ¬ p < q := not_lt_of_gt hgt
      simp [hgt, hNot]
  rw [hOrderSign, mul_pow] at hCompare
  have hOrderNe : (if p < q then (-1 : F) else 1) ^ (d + 1) ≠ 0 := by
    apply pow_ne_zero
    split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
  have hCancelOrder :
      (insertSign F T q) ^ (d + 1) * gLeft (v q) =
        (-1 : F) ^ (d + 1) * ((insertSign F T p) ^ (d + 1) * gRight (v p)) := by
    apply mul_left_cancel₀ hOrderNe
    calc
      (if p < q then (-1 : F) else 1) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) * gLeft (v q))
        = (if p < q then (-1 : F) else 1) ^ (d + 1) * (insertSign F T q) ^ (d + 1) * gLeft (v q) := by
            ring
      _ = (-1 : F) ^ (d + 1) * (if p < q then (-1 : F) else 1) ^ (d + 1) *
            (insertSign F T p) ^ (d + 1) * gRight (v p) := hCompare
      _ = (if p < q then (-1 : F) else 1) ^ (d + 1) *
            ((-1 : F) ^ (d + 1) * ((insertSign F T p) ^ (d + 1) * gRight (v p))) := by ring
  have hSqP : (insertSign F T p) ^ (d + 1) * (insertSign F T p) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, insertSign_sq, one_pow]
  have hSqQ : (insertSign F T q) ^ (d + 1) * (insertSign F T q) ^ (d + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, insertSign_sq, one_pow]
  calc
    (insertSign F T p) ^ (d + 1) * gLeft (v q)
      = (insertSign F T p) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) *
          ((insertSign F T q) ^ (d + 1) * gLeft (v q))) := by
            rw [← mul_assoc ((insertSign F T q) ^ (d + 1)), hSqQ, one_mul]
    _ = (insertSign F T p) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) *
          ((-1 : F) ^ (d + 1) * ((insertSign F T p) ^ (d + 1) * gRight (v p)))) := by
            rw [hCancelOrder]
    _ = ((insertSign F T p) ^ (d + 1) * (insertSign F T p) ^ (d + 1)) *
          ((-1 : F) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) * gRight (v p))) := by ring
    _ = (-1 : F) ^ (d + 1) * ((insertSign F T q) ^ (d + 1) * gRight (v p)) := by
            rw [hSqP, one_mul]

end ChowdhuryLocalDuality

end TruthMines.ChowdhuryBinaryFormDuality
