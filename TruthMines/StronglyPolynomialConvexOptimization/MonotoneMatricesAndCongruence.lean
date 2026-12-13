module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Matrices, Congruence Weighted-SOS Factorization, and Ordered-Field Persistence

Develops the ordered-field linear-algebraic calculus for monotone matrices (`M + Mᵀ ⪰ 0`) required
throughout Section 6 of *Strongly polynomial linear programming* (monotone linear complementarity,
affine variational inequalities, convex quadratic programming, and ordered-field transfer):

1. **Monotonicity and Symmetric-Part Equivalence (`IsMonotoneMatrix`,
   `isMonotoneMatrix_iff_symmPart`)**:
   Over any ordered field `K`, `∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)` is equivalent to positive semidefiniteness
   of `M + Mᵀ`.
2. **Isotropic Kernel Identity (`symm_quadForm_eq_zero_iff`, `monotone_quadForm_eq_zero_iff`)**:
   For a monotone matrix `M`, `v ⬝ᵥ (M *ᵥ v) = 0 ↔ (M + Mᵀ) *ᵥ v = 0`. In particular, a zero
   diagonal entry in a symmetric positive semidefinite matrix forces the entire corresponding row
   and column to vanish (`symm_psd_zero_row_col_of_diag_zero`).
3. **Convexity of Monotone Quadratic Forms (`monotone_quadForm_convex`)** and **Shifted PSD Cauchy
   Inequality (`symm_psd_cross_le`)**.
4. **Lagrange–Sylvester Congruence Weighted-SOS Factorization (`isSymm_weighted_sos_of_psd`) and
   Ordered-Field Extension Persistence (`isMonotoneMatrix_map_iff`)**:
   Every symmetric positive semidefinite matrix `S ∈ K^{N × N}` factors over `K` as
   `S = Cᵀ * Matrix.diagonal d * C` with `0 ≤ d`. Consequently, monotonicity of an arbitrary square
   matrix `M ∈ K^{N × N}` is preserved and reflected under **every** strictly monotone field
   embedding `f : K →+* L` (including non-Archimedean or non-dense extensions such as embedding an
   ordered field into its real closure).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix
open scoped BigOperators Matrix

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A square matrix `M` over an ordered field `K` is monotone if `0 ≤ vᵀ M v` for all `v`. -/
def IsMonotoneMatrix {N : Nat} (M : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ v : Fin N → K, 0 ≤ v ⬝ᵥ (M *ᵥ v)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic form invariance under transposition: `vᵀ Mᵀ v = vᵀ M v`. -/
theorem quadForm_transpose {N : Nat} (M : Matrix (Fin N) (Fin N) K) (v : Fin N → K) :
    v ⬝ᵥ (M.transpose *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Symmetric-part quadratic identity: `vᵀ (M + Mᵀ) v = 2 (vᵀ M v)`. -/
theorem quadForm_add_transpose {N : Nat} (M : Matrix (Fin N) (Fin N) K) (v : Fin N → K) :
    v ⬝ᵥ ((M + M.transpose) *ᵥ v) = 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.add_mulVec, dotProduct_add, quadForm_transpose, two_mul]

/-- `M` is monotone iff its symmetric part `M + Mᵀ` is positive semidefinite. -/
theorem isMonotoneMatrix_iff_symmPart {N : Nat} (M : Matrix (Fin N) (Fin N) K) :
    IsMonotoneMatrix M ↔ IsMonotoneMatrix (M + M.transpose) := by
  constructor <;> intro h v
  · rw [quadForm_add_transpose]
    exact mul_nonneg zero_le_two (h v)
  · have hv := h v
    rw [quadForm_add_transpose] at hv
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Bilinear symmetry for a symmetric matrix: `uᵀ S w = wᵀ S u`. -/
theorem symm_dotProduct_mulVec_comm {N : Nat} {S : Matrix (Fin N) (Fin N) K} (hS : S.IsSymm)
    (u w : Fin N → K) : u ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ u) := by
  calc
    u ⬝ᵥ (S *ᵥ w) = (u ᵥ* S) ⬝ᵥ w := Matrix.dotProduct_mulVec u S w
    _ = (S.transpose *ᵥ u) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
    _ = (S *ᵥ u) ⬝ᵥ w := by rw [hS.eq]
    _ = w ⬝ᵥ (S *ᵥ u) := dotProduct_comm _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Quadratic expansion `(u + t • w)ᵀ S (u + t • w)` for symmetric `S`. -/
theorem symm_quadForm_add_smul {N : Nat} {S : Matrix (Fin N) (Fin N) K} (hS : S.IsSymm)
    (u w : Fin N → K) (t : K) :
    (u + t • w) ⬝ᵥ (S *ᵥ (u + t • w)) =
      u ⬝ᵥ (S *ᵥ u) + 2 * t * (u ⬝ᵥ (S *ᵥ w)) + t ^ 2 * (w ⬝ᵥ (S *ᵥ w)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    symm_dotProduct_mulVec_comm hS w u]
  simp only [smul_eq_mul]
  ring

/-- For a symmetric positive semidefinite matrix `S`, `uᵀ S u = 0 ↔ S u = 0`. -/
theorem symm_quadForm_eq_zero_iff {N : Nat} {S : Matrix (Fin N) (Fin N) K}
    (hS : S.IsSymm) (hPSD : IsMonotoneMatrix S) (u : Fin N → K) :
    u ⬝ᵥ (S *ᵥ u) = 0 ↔ S *ᵥ u = 0 := by
  constructor
  · intro hu
    let w : Fin N → K := S *ᵥ u
    let a : K := w ⬝ᵥ w
    let b : K := w ⬝ᵥ (S *ᵥ w)
    have hwa : u ⬝ᵥ (S *ᵥ w) = a := by
      calc
        u ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ u) := symm_dotProduct_mulVec_comm hS u w
        _ = a := rfl
    have hb0 : 0 ≤ b := hPSD w
    have hb1 : 0 < b + 1 := by linarith
    let t : K := -(a / (b + 1))
    have hq : 0 ≤ (u + t • w) ⬝ᵥ (S *ᵥ (u + t • w)) := hPSD (u + t • w)
    rw [symm_quadForm_add_smul hS u w t, hu, hwa, zero_add] at hq
    have hmul : 0 ≤ (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 :=
      mul_nonneg hq (sq_nonneg (b + 1))
    have hsimp : (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 = -(a ^ 2 * (b + 2)) := by
      dsimp [t]
      field_simp [hb1.ne']
      ring
    rw [hsimp] at hmul
    have hb2 : 0 < b + 2 := by linarith
    have ha2 : a ^ 2 ≤ 0 := by
      by_contra hpos
      have hapos : 0 < a ^ 2 := lt_of_not_ge hpos
      have : 0 < a ^ 2 * (b + 2) := mul_pos hapos hb2
      linarith
    have ha0 : a = 0 := sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
    funext i
    have hsum : (∑ j : Fin N, w j * w j) = 0 := ha0
    have hterm : w i * w i ≤ ∑ j : Fin N, w j * w j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    have hwi : w i * w i = 0 := le_antisymm (hterm.trans_eq hsum) (mul_self_nonneg (w i))
    exact mul_self_eq_zero.mp hwi
  · intro hSu
    rw [hSu, dotProduct_zero]

/-- For any monotone matrix `M`, `uᵀ M u = 0 ↔ (M + Mᵀ) u = 0`. -/
theorem monotone_quadForm_eq_zero_iff {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) (u : Fin N → K) :
    u ⬝ᵥ (M *ᵥ u) = 0 ↔ (M + M.transpose) *ᵥ u = 0 := by
  have hSymm : (M + M.transpose).IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, add_comm]
  have hPSD : IsMonotoneMatrix (M + M.transpose) := (isMonotoneMatrix_iff_symmPart M).mp hM
  rw [← symm_quadForm_eq_zero_iff hSymm hPSD u, quadForm_add_transpose]
  constructor <;> intro h <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem single_dotProduct_mulVec_single {N : Nat} (S : Matrix (Fin N) (Fin N) K)
    (i : Fin N) :
    (Pi.single i (1 : K)) ⬝ᵥ (S *ᵥ Pi.single i (1 : K)) = S i i := by
  classical
  rw [single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]

/-- Zero diagonal entry in a symmetric PSD matrix forces its entire row and column to vanish. -/
theorem symm_psd_zero_row_col_of_diag_zero {N : Nat} {S : Matrix (Fin N) (Fin N) K}
    (hS : S.IsSymm) (hPSD : IsMonotoneMatrix S) (i : Fin N) (hii : S i i = 0) :
    ∀ j : Fin N, S i j = 0 ∧ S j i = 0 := by
  classical
  have he : (Pi.single i (1 : K)) ⬝ᵥ (S *ᵥ Pi.single i (1 : K)) = 0 := by
    rw [single_dotProduct_mulVec_single, hii]
  have hcol : S *ᵥ Pi.single i (1 : K) = 0 := (symm_quadForm_eq_zero_iff hS hPSD _).mp he
  intro j
  have hji : S j i = 0 := by
    have h1 := congrFun hcol j
    rw [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at h1
    exact h1
  have hij : S i j = 0 := by
    have : S.transpose i j = S i j := congrFun (congrFun hS.eq i) j
    rw [← this, Matrix.transpose_apply, hji]
  exact ⟨hij, hji⟩

/-- Convexity of `v ↦ vᵀ M v` for any monotone matrix `M` over an ordered field `K`. -/
theorem monotone_quadForm_convex {N : Nat} {M : Matrix (Fin N) (Fin N) K}
    (hM : IsMonotoneMatrix M) (u w : Fin N → K) {t s : K}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    (t • u + s • w) ⬝ᵥ (M *ᵥ (t • u + s • w)) ≤
      t * (u ⬝ᵥ (M *ᵥ u)) + s * (w ⬝ᵥ (M *ᵥ w)) := by
  have hdiff :
      t * (u ⬝ᵥ (M *ᵥ u)) + s * (w ⬝ᵥ (M *ᵥ w)) -
        (t • u + s • w) ⬝ᵥ (M *ᵥ (t • u + s • w)) =
        t * s * ((u - w) ⬝ᵥ (M *ᵥ (u - w))) := by
    have hs' : s = 1 - t := by linarith
    subst hs'
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hnonneg : 0 ≤ t * s * ((u - w) ⬝ᵥ (M *ᵥ (u - w))) :=
    mul_nonneg (mul_nonneg ht hs) (hM (u - w))
  linarith

/-- Square-root-free symmetric-PSD cross bound: if `v₁ᵀ S v₁ ≤ a₁ b₁` and `v₂ᵀ S v₂ ≤ a₂ b₂`
with `0 ≤ a₁, b₁, a₂, b₂`, then `2 (v₁ᵀ S v₂) ≤ a₁ b₂ + a₂ b₁`. -/
theorem symm_psd_cross_le {N : Nat} {S : Matrix (Fin N) (Fin N) K}
    (hS : S.IsSymm) (hPSD : IsMonotoneMatrix S)
    {v₁ v₂ : Fin N → K} {a₁ b₁ a₂ b₂ : K}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hv₁ : v₁ ⬝ᵥ (S *ᵥ v₁) ≤ a₁ * b₁) (hv₂ : v₂ ⬝ᵥ (S *ᵥ v₂) ≤ a₂ * b₂) :
    2 * (v₁ ⬝ᵥ (S *ᵥ v₂)) ≤ a₁ * b₂ + a₂ * b₁ := by
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁pos
  · have hv₁0 : v₁ ⬝ᵥ (S *ᵥ v₁) = 0 := le_antisymm (by simpa using hv₁) (hPSD v₁)
    have hSv₁ : S *ᵥ v₁ = 0 := (symm_quadForm_eq_zero_iff hS hPSD v₁).mp hv₁0
    rw [symm_dotProduct_mulVec_comm hS v₁ v₂, hSv₁, dotProduct_zero]
    nlinarith
  · rcases eq_or_lt_of_le ha₂ with rfl | ha₂pos
    · have hv₂0 : v₂ ⬝ᵥ (S *ᵥ v₂) = 0 := le_antisymm (by simpa using hv₂) (hPSD v₂)
      have hSv₂ : S *ᵥ v₂ = 0 := (symm_quadForm_eq_zero_iff hS hPSD v₂).mp hv₂0
      rw [hSv₂, dotProduct_zero]
      nlinarith
    · have hcomb : 0 ≤ (a₂ • v₁ - a₁ • v₂) ⬝ᵥ (S *ᵥ (a₂ • v₁ - a₁ • v₂)) :=
        hPSD (a₂ • v₁ - a₁ • v₂)
      have hexp :
          (a₂ • v₁ - a₁ • v₂) ⬝ᵥ (S *ᵥ (a₂ • v₁ - a₁ • v₂)) =
            a₂ ^ 2 * (v₁ ⬝ᵥ (S *ᵥ v₁)) - 2 * (a₁ * a₂) * (v₁ ⬝ᵥ (S *ᵥ v₂)) +
              a₁ ^ 2 * (v₂ ⬝ᵥ (S *ᵥ v₂)) := by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [symm_dotProduct_mulVec_comm hS v₂ v₁]
        ring
      rw [hexp] at hcomb
      have h1 : a₂ ^ 2 * (v₁ ⬝ᵥ (S *ᵥ v₁)) ≤ a₂ ^ 2 * (a₁ * b₁) :=
        mul_le_mul_of_nonneg_left hv₁ (sq_nonneg a₂)
      have h2 : a₁ ^ 2 * (v₂ ⬝ᵥ (S *ᵥ v₂)) ≤ a₁ ^ 2 * (a₂ * b₂) :=
        mul_le_mul_of_nonneg_left hv₂ (sq_nonneg a₁)
      have hprod : 0 < a₁ * a₂ := mul_pos ha₁pos ha₂pos
      have hbound : (a₁ * a₂) * (2 * (v₁ ⬝ᵥ (S *ᵥ v₂))) ≤ (a₁ * a₂) * (a₁ * b₂ + a₂ * b₁) := by
        nlinarith
      exact le_of_mul_le_mul_left hbound hprod

/-! ## Lagrange–Sylvester Congruence Factorization and Ordered-Field Persistence -/

/-- **Lagrange–Sylvester Congruence Weighted-SOS Theorem**:
Every symmetric positive semidefinite matrix `S ∈ K^{N × N}` over an ordered field `K` admits
nonnegative weights `d : Fin N → K` (`0 ≤ d`) and a matrix `C ∈ K^{N × N}` such that
`S = Cᵀ * Matrix.diagonal d * C` (equivalently `S i j = ∑ k, d k * C k i * C k j`). -/
theorem isSymm_weighted_sos_of_psd :
    ∀ {N : Nat} (S : Matrix (Fin N) (Fin N) K),
      S.IsSymm → IsMonotoneMatrix S →
      ∃ (d : Fin N → K) (C : Matrix (Fin N) (Fin N) K),
        0 ≤ d ∧ S = C.transpose * Matrix.diagonal d * C
  | 0, S, _, _ =>
      ⟨0, 0, le_rfl, by ext i j; exact Fin.elim0 i⟩
  | N + 1, S, hS, hPSD => by
      have ha0 : 0 ≤ S 0 0 := by
        have h := hPSD (Pi.single 0 (1 : K))
        rwa [single_dotProduct_mulVec_single] at h
      rcases eq_or_lt_of_le ha0 with ha_zero | ha_pos
      · have hzero := symm_psd_zero_row_col_of_diag_zero hS hPSD 0 ha_zero.symm
        let S' : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => S i.succ j.succ
        have hS'_symm : S'.IsSymm := by
          ext i j
          have := congrFun (congrFun hS.eq i.succ) j.succ
          simpa [S', Matrix.transpose_apply] using this
        have hS'_psd : IsMonotoneMatrix S' := by
          intro u'
          have h := hPSD (Fin.cons 0 u' : Fin (N + 1) → K)
          have heq :
              (Fin.cons 0 u' : Fin (N + 1) → K) ⬝ᵥ (S *ᵥ (Fin.cons 0 u' : Fin (N + 1) → K)) =
                u' ⬝ᵥ (S' *ᵥ u') := by
            simp only [dotProduct, Matrix.mulVec]
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_succ]
            simp [S', (hzero i.succ).2]
          rwa [← heq]
        obtain ⟨d', C', hd', hfac'⟩ := isSymm_weighted_sos_of_psd S' hS'_symm hS'_psd
        let d : Fin (N + 1) → K := Fin.cons 0 d'
        let C : Matrix (Fin (N + 1)) (Fin (N + 1)) K := Matrix.of fun r c =>
          Fin.cases (fun _ => (0 : K)) (fun k => Fin.cases (0 : K) (fun j => C' k j)) r c
        refine ⟨d, C, fun r => Fin.cases le_rfl hd' r, ?_⟩
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
        · simp [C, d, ha_zero.symm]
        · simp [C, d, (hzero j.succ).1]
        · simp [C, d, (hzero i.succ).2]
        · have hentry := congrFun (congrFun hfac' i) j
          simp only [S', Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true] at hentry
          simpa [C, d] using hentry
      · let a : K := S 0 0
        have ha_ne : a ≠ 0 := ha_pos.ne'
        let b : Fin N → K := fun i => S 0 i.succ
        have hb_symm (i : Fin N) : S i.succ 0 = b i := by
          have := congrFun (congrFun hS.eq 0) i.succ
          simpa [b, Matrix.transpose_apply] using this
        let S' : Matrix (Fin N) (Fin N) K :=
          Matrix.of fun i j => S i.succ j.succ - b i * b j / a
        have hS'_symm : S'.IsSymm := by
          ext i j
          have := congrFun (congrFun hS.eq i.succ) j.succ
          simp only [S', Matrix.of_apply, Matrix.transpose_apply] at this ⊢
          rw [this, mul_comm (b j) (b i)]
        have hschur_id (u₀ : K) (u' : Fin N → K) :
            (Fin.cons u₀ u' : Fin (N + 1) → K) ⬝ᵥ (S *ᵥ (Fin.cons u₀ u' : Fin (N + 1) → K)) =
              a * (u₀ + (b ⬝ᵥ u') / a) ^ 2 + u' ⬝ᵥ (S' *ᵥ u') := by
          let v : Fin (N + 1) → K := Fin.cons u₀ u'
          change v ⬝ᵥ (S *ᵥ v) = _
          simp only [dotProduct, Matrix.mulVec]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [v, Fin.cons_zero, Fin.cons_succ]
          have htail :
              (∑ i : Fin N, u' i * ∑ j : Fin (N + 1), S i.succ j * (Fin.cons u₀ u' : Fin (N + 1) → K) j) =
                u₀ * (∑ i : Fin N, u' i * b i) +
                  ∑ i : Fin N, u' i * ∑ j : Fin N, S i.succ j.succ * u' j := by
            trans ∑ i : Fin N, (u' i * (b i * u₀) +
                u' i * ∑ j : Fin N, S i.succ j.succ * u' j)
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fin.sum_univ_succ, Fin.cons_zero, hb_symm i, mul_add]
              simp
            · rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
          rw [htail]
          have hS'quad :
              (∑ i : Fin N, u' i * ∑ j : Fin N, S' i j * u' j) =
                (∑ i : Fin N, u' i * ∑ j : Fin N, S i.succ j.succ * u' j) -
                  (∑ i : Fin N, b i * u' i) ^ 2 / a := by
            have hsub :
                (∑ i : Fin N, u' i * ∑ j : Fin N, S' i j * u' j) =
                  (∑ i : Fin N, u' i * ∑ j : Fin N, S i.succ j.succ * u' j) -
                    ∑ i : Fin N, u' i * ∑ j : Fin N, (b i * b j / a) * u' j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              refine congrArg (u' i * ·) (Finset.sum_congr rfl fun j _ => ?_)
              simp [S', sub_mul]
            rw [hsub]
            congr 1
            have hfac_b :
                (∑ i : Fin N, u' i * ∑ j : Fin N, (b i * b j / a) * u' j) =
                  ((∑ i : Fin N, b i * u' i) * (∑ j : Fin N, b j * u' j)) / a := by
              simp only [div_eq_mul_inv]
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            rw [hfac_b, sq]
          rw [hS'quad]
          have hcomm_b : (∑ i : Fin N, u' i * b i) = ∑ i : Fin N, b i * u' i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hcomm_b]
          change u₀ * (a * u₀ + ∑ j : Fin N, b j * u' j) +
            (u₀ * ∑ i : Fin N, b i * u' i +
              ∑ i : Fin N, u' i * ∑ j : Fin N, S i.succ j.succ * u' j) = _
          field_simp [ha_ne]
          ring
        have hS'_psd : IsMonotoneMatrix S' := by
          intro u'
          let u₀ : K := -((b ⬝ᵥ u') / a)
          have h := hPSD (Fin.cons u₀ u' : Fin (N + 1) → K)
          rw [hschur_id u₀ u'] at h
          have hz : u₀ + (b ⬝ᵥ u') / a = 0 := by dsimp [u₀]; ring
          simpa [hz] using h
        obtain ⟨d', C', hd', hfac'⟩ := isSymm_weighted_sos_of_psd S' hS'_symm hS'_psd
        let d : Fin (N + 1) → K := Fin.cons a d'
        let C : Matrix (Fin (N + 1)) (Fin (N + 1)) K := Matrix.of fun r c =>
          Fin.cases
            (fun c => Fin.cases (1 : K) (fun j => b j / a) c)
            (fun k c => Fin.cases (0 : K) (fun j => C' k j) c)
            r c
        refine ⟨d, C, fun r => Fin.cases ha_pos.le hd' r, ?_⟩
        ext p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i => ?_) p <;> refine Fin.cases ?_ (fun j => ?_) q
        · simp [C, d, a]
        · simp only [C, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
            Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
          change b j = 1 * a * (b j / a)
          field_simp [ha_ne]
        · simp only [C, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
            Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero, hb_symm i]
          field_simp [ha_ne]
        · have hentry := congrFun (congrFun hfac' i) j
          simp only [S', Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true] at hentry
          simp only [C, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
            Fin.cons_succ]
          rw [← hentry]
          field_simp [ha_ne]
          ring

/-- **Ordered-Field Extension Persistence of Matrix Monotonicity**:
For any strictly monotone field embedding `f : K →+* L` between ordered fields and any square
matrix `M ∈ K^{N × N}`, `M.map f` is monotone over `L` if and only if `M` is monotone over `K`. -/
theorem isMonotoneMatrix_map_iff {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) {N : Nat} (M : Matrix (Fin N) (Fin N) K) :
    IsMonotoneMatrix (M.map f) ↔ IsMonotoneMatrix M := by
  constructor
  · intro hL v
    have hv := hL (f ∘ v)
    have hmap : (f ∘ v) ⬝ᵥ ((M.map f) *ᵥ (f ∘ v)) = f (v ⬝ᵥ (M *ᵥ v)) := by
      simp [dotProduct, Matrix.mulVec, Function.comp_apply, map_sum, map_mul]
    rw [hmap, ← map_zero f] at hv
    exact hf.le_iff_le.mp hv
  · intro hK
    rw [isMonotoneMatrix_iff_symmPart] at hK ⊢
    have hmap_symm : M.map f + (M.map f).transpose = (M + M.transpose).map f := by
      ext i j
      simp [Matrix.transpose_apply]
    rw [hmap_symm]
    let S := M + M.transpose
    have hS_symm : S.IsSymm := by
      ext i j
      simp [S, Matrix.transpose_apply, add_comm]
    obtain ⟨d, C, hd, hfac⟩ := isSymm_weighted_sos_of_psd S hS_symm hK
    intro w
    have hS_map :
        S.map f = (C.map f).transpose * Matrix.diagonal (f ∘ d) * (C.map f) := by
      ext i j
      rw [hfac]
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Function.comp_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k = k <;> simp [apply_ite f]
    let y : Fin N → L := (C.map f) *ᵥ w
    have hquad : w ⬝ᵥ ((S.map f) *ᵥ w) = ∑ k : Fin N, f (d k) * (y k) ^ 2 := by
      rw [hS_map, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      change y ⬝ᵥ (Matrix.diagonal (f ∘ d) *ᵥ y) = _
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Function.comp_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hquad]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
    rw [← map_zero f]
    exact hf.le_iff_le.mpr (hd k)

end OrderedField

end TruthMines.StronglyPolynomialConvexOptimization
