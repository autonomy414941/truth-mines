module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Projective arc configurations and projection

The original ordered-minor configuration predicate, explicit coordinate-elimination
projection, its determinant formula and coordinate-change equivalence, and the
homogeneous moment model over an arbitrary field. The distinction between a
vacuous ordered-minor condition and a genuine arc with at least as many labels as
the ambient vector dimension is preserved explicitly. The homogeneous determinant
formula reuses Mathlib's native projective Vandermonde determinant.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

open Finset Matrix

section GeneralArcs

variable {K : Type*} [Field K]

/-- The ordered-minor condition on a point configuration: any `k` distinct vectors
are independent. This predicate itself can be vacuous when `m < k`; the native
matrix arc predicate additionally requires `k ≤ m`. -/
def IsArc {m k : ℕ} (v : Fin m → Fin k → K) : Prop :=
  ∀ idx : Fin k → Fin m, Function.Injective idx → (Matrix.of fun r => v (idx r)).det ≠ 0

/-- Explicit coordinate-elimination linear map `K^{k+1} → K^k` with kernel `K • u₀`
(provided `u₀ c₀ ≠ 0`). -/
def elimCoord {k : ℕ} (u₀ : Fin (k + 1) → K) (c₀ : Fin (k + 1)) (u : Fin (k + 1) → K) :
    Fin k → K :=
  fun j => u (c₀.succAbove j) - (u c₀ * (u₀ c₀)⁻¹) * u₀ (c₀.succAbove j)

/-- Projection of an `(m + 1)`-point configuration in `PG(k, K)` from point `x₀`, using a chosen
nonzero coordinate of `v x₀`. -/
noncomputable def projectFrom {m k : ℕ} (v : Fin (m + 1) → Fin (k + 1) → K) (x₀ : Fin (m + 1)) :
    Fin m → Fin k → K := by
  classical
  exact if h : ∃ c : Fin (k + 1), v x₀ c ≠ 0 then
    fun i => elimCoord (v x₀) (Classical.choose h) (v (x₀.succAbove i))
  else 0

/-- Homogeneous moment vector `j ↦ u^j * w^(k - 1 - j)` on the degree-`(k - 1)` rational normal
curve in `PG(k - 1, K)`. -/
def homMomentVec (k : ℕ) (u w : K) : Fin k → K :=
  fun j => u ^ (j : ℕ) * w ^ (k - 1 - (j : ℕ))

/-- A point configuration `v : Fin m → Fin k → K` lies on a normal rational curve (NRC) in
`PG(k - 1, K)` if it is projectively equivalent to `m` distinct points of the degree-`(k - 1)`
homogeneous moment curve. -/
def LiesOnNRC {m k : ℕ} (v : Fin m → Fin k → K) : Prop :=
  ∃ (P : Matrix (Fin k) (Fin k) K) (s u w : Fin m → K),
    P.det ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
    (∀ i j, i ≠ j → u i * w j - u j * w i ≠ 0) ∧
    ∀ i, s i • P.mulVec (v i) = homMomentVec k (u i) (w i)

end GeneralArcs

/-- Curried `IsArc` agrees with `TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc` whenever `k ≤ m`. -/
theorem isArc_iff_core_isArc {K : Type*} [Field K] {m k : ℕ}
    (hkm : k ≤ m) (v : Fin m → Fin k → K) :
    IsArc v ↔ TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (Matrix.of v) := by
  constructor
  · intro hv
    exact ⟨hkm, fun i => hv i i.injective⟩
  · rintro ⟨_, hv⟩ idx hidx
    exact hv ⟨idx, hidx⟩

/-- The matrix of the homogeneous moment rows is the native rectangular projective
Vandermonde matrix, with the same coordinate order. -/
theorem homMomentMatrix_eq_rectVandermonde {K : Type*} [Field K] {m k : ℕ} (u w : Fin m → K) :
    (Matrix.of fun r : Fin m => homMomentVec k (u r) (w r)) = Matrix.rectVandermonde u w k := by
  ext r c
  simp only [Matrix.of_apply, homMomentVec, Matrix.rectVandermonde_apply, Fin.val_rev]
  rw [show k - ((c : ℕ) + 1) = k - 1 - (c : ℕ) by omega]

/-- The existing homogeneous moment determinant in the native projective
Vandermonde convention. The original projective-distinctness assumption is retained
in this interface; the native determinant formula itself holds without it. -/
theorem det_homMomentVec {K : Type*} [Field K] {k : ℕ} (u w : Fin k → K)
    (_hpd : ∀ a b : Fin k, a ≠ b → u a * w b - u b * w a ≠ 0) :
    (Matrix.of fun r : Fin k => homMomentVec k (u r) (w r)).det =
      ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (u b * w a - u a * w b) := by
  rw [homMomentMatrix_eq_rectVandermonde]
  exact Matrix.det_projVandermonde u w

section GeneralArcs

variable {K : Type*} [Field K]

theorem isArc_comp_emb {m n k : ℕ} {v : Fin m → Fin k → K} (hv : IsArc v) (f : Fin n ↪ Fin m) :
    IsArc (fun i => v (f i)) := by
  intro idx hidx
  exact hv (f ∘ idx) (f.injective.comp hidx)

theorem isArc_comp_equiv {m k : ℕ} {v : Fin m → Fin k → K} (hv : IsArc v) (e : Fin m ≃ Fin m) :
    IsArc (fun i => v (e i)) :=
  isArc_comp_emb hv e.toEmbedding

theorem matrix_of_smul_mulVec {k : ℕ} (P : Matrix (Fin k) (Fin k) K) (s : Fin k → K)
    (w : Fin k → Fin k → K) :
    (Matrix.of fun r => s r • P.mulVec (w r)) =
      Matrix.diagonal s * Matrix.of w * Pᵀ := by
  ext r c
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem det_of_smul_mulVec {k : ℕ} (P : Matrix (Fin k) (Fin k) K) (s : Fin k → K)
    (w : Fin k → Fin k → K) :
    (Matrix.of fun r => s r • P.mulVec (w r)).det =
      (∏ r : Fin k, s r) * (Matrix.of w).det * P.det := by
  rw [matrix_of_smul_mulVec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose]

theorem isArc_transform {m k : ℕ} {v : Fin m → Fin k → K}
    {P : Matrix (Fin k) (Fin k) K} {s : Fin m → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) (hv : IsArc v) :
    IsArc (fun i => s i • P.mulVec (v i)) := by
  intro idx hidx
  rw [det_of_smul_mulVec P (fun r => s (idx r)) (fun r => v (idx r))]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => hs (idx r))
    (hv idx hidx)) hP

theorem isArc_transform_iff {m k : ℕ} {v : Fin m → Fin k → K}
    {P : Matrix (Fin k) (Fin k) K} {s : Fin m → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    IsArc (fun i => s i • P.mulVec (v i)) ↔ IsArc v := by
  constructor
  · intro h
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPinv : P⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hP
    have hback : (fun i => (s i)⁻¹ • P⁻¹.mulVec (s i • P.mulVec (v i))) = v := by
      funext i
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hs i), one_smul]
    rw [← hback]
    exact isArc_transform hPinv (fun i => inv_ne_zero (hs i)) h
  · exact isArc_transform hP hs

/-- Every point of an `m`-arc in `PG(k - 1, K)` with `k ≤ m` and `1 ≤ k` has a nonzero coordinate. -/
theorem isArc_exists_coord_ne_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {v : Fin m → Fin k → K} (hv : IsArc v) (x : Fin m) :
    ∃ c : Fin k, v x c ≠ 0 := by
  by_contra h
  push Not at h
  -- Build an injection `idx : Fin k → Fin m` with `idx ⟨0, hk⟩ = x`.
  let e : Fin m ≃ Fin m := Equiv.swap ⟨0, by omega⟩ x
  let idx : Fin k → Fin m := fun r => e ⟨r.val, by omega⟩
  have hidx : Function.Injective idx := by
    intro a b hab
    have := e.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hdet := hv idx hidx
  apply hdet
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk⟩
  intro c
  simp only [Matrix.of_apply, idx, e, Equiv.swap_apply_left]
  exact h c

end GeneralArcs

section Projection

variable {K : Type*} [Field K]

theorem elimCoord_self {k : ℕ} {u₀ : Fin (k + 1) → K} {c₀ : Fin (k + 1)} (hc : u₀ c₀ ≠ 0) :
    elimCoord u₀ c₀ u₀ = 0 := by
  funext j
  simp [elimCoord, mul_inv_cancel₀ hc]

theorem elimCoord_add {k : ℕ} (u₀ : Fin (k + 1) → K) (c₀ : Fin (k + 1))
    (u w : Fin (k + 1) → K) :
    elimCoord u₀ c₀ (u + w) = elimCoord u₀ c₀ u + elimCoord u₀ c₀ w := by
  funext j
  simp only [elimCoord, Pi.add_apply]
  ring

theorem elimCoord_smul {k : ℕ} (u₀ : Fin (k + 1) → K) (c₀ : Fin (k + 1))
    (a : K) (u : Fin (k + 1) → K) :
    elimCoord u₀ c₀ (a • u) = a • elimCoord u₀ c₀ u := by
  funext j
  simp only [elimCoord, Pi.smul_apply, smul_eq_mul]
  ring

theorem elimCoord_stdBasis_zero {k : ℕ} (u : Fin (k + 1) → K) :
    elimCoord (Pi.single (0 : Fin (k + 1)) (1 : K)) 0 u = fun j => u j.succ := by
  funext j
  simp [elimCoord, Pi.single_apply, Fin.succAbove_zero, Fin.succ_ne_zero]

/-- Exact determinant identity for `elimCoord`: eliminating coordinate `c₀` via `u₀` multiplies the
determinant of `(u₀, w_0, ..., w_{k-1})` by `(-1)^{c₀} * (u₀ c₀)⁻¹`. -/
theorem det_elimCoord {k : ℕ} {u₀ : Fin (k + 1) → K} {c₀ : Fin (k + 1)} (hc : u₀ c₀ ≠ 0)
    (w : Fin k → Fin (k + 1) → K) :
    (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det =
      ((-1 : K) ^ (c₀ : ℕ)) * (u₀ c₀)⁻¹ * (Matrix.of (Fin.cons u₀ w)).det := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of (Fin.cons u₀ w)
  -- Build E' cleanly using Fin.cases on rows.
  let E' : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    Matrix.of fun i j =>
      Fin.cases (if j = 0 then (1 : K) else 0)
        (fun r => if j = 0 then -(w r c₀ * (u₀ c₀)⁻¹) else if j = r.succ then 1 else 0) i
  have hE'_tri : E'.IsLowerTriangular := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      have hj0 : j ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hij
      simp [E', hj0]
    | succ r =>
      have hj0 : j ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hij
      have hjr : j ≠ r.succ := by intro h; subst h; exact lt_irrefl _ hij
      simp [E', hj0, hjr]
  have hE'_det : E'.det = 1 := by
    rw [Matrix.det_of_lowerTriangular E' hE'_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Fin.cases ?_ ?_ i
    · simp [E']
    · intro r
      simp [E', Fin.succ_ne_zero]
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K := E' * A
  have hBA : B.det = A.det := by
    rw [Matrix.det_mul, hE'_det, one_mul]
  have hB0 : ∀ c : Fin (k + 1), B 0 c = u₀ c := by
    intro c
    simp only [B, Matrix.mul_apply, E', A, Matrix.of_apply, Fin.cases_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.cons_zero]
  have hBsucc : ∀ (r : Fin k) (c : Fin (k + 1)),
      B r.succ c = w r c - (w r c₀ * (u₀ c₀)⁻¹) * u₀ c := by
    intro r c
    simp only [B, Matrix.mul_apply, E', A, Matrix.of_apply, Fin.cases_succ]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.cons_zero, Fin.succ_ne_zero, Fin.cons_succ]
    have hsum : ∑ x : Fin k, (if x.succ = r.succ then (1 : K) else 0) * w x c = w r c := by
      simp only [Fin.succ_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [hsum]
    ring
  have hBcol : ∀ r : Fin k, B r.succ c₀ = 0 := by
    intro r
    rw [hBsucc r c₀]
    field_simp [hc]
    ring
  have hBsub : B.submatrix Fin.succ c₀.succAbove =
      Matrix.of (fun r : Fin k => elimCoord u₀ c₀ (w r)) := by
    ext r j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, elimCoord, hBsucc]
  -- Expand Bᵀ along row c₀.
  have hBdet : B.det = ((-1 : K) ^ (c₀ : ℕ)) * u₀ c₀ *
      (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row Bᵀ c₀]
    rw [Fin.sum_univ_succ]
    have hrest : ∑ x : Fin k, (-1 : K) ^ ((c₀ : ℕ) + (x.succ : ℕ)) * Bᵀ c₀ x.succ *
        (Bᵀ.submatrix c₀.succAbove x.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [Matrix.transpose_apply, hBcol x, mul_zero, zero_mul]
    rw [hrest, add_zero]
    simp only [Fin.val_zero, add_zero, Matrix.transpose_apply, hB0 c₀]
    have hsub : (Bᵀ.submatrix c₀.succAbove (0 : Fin (k + 1)).succAbove).det =
        (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det := by
      have hsub' : Bᵀ.submatrix c₀.succAbove (0 : Fin (k + 1)).succAbove =
          (B.submatrix Fin.succ c₀.succAbove)ᵀ := by
        ext r j
        simp [Fin.succAbove_zero]
      rw [hsub', Matrix.det_transpose, hBsub]
    rw [hsub]
  rw [← hBA, hBdet]
  have hsign : ((-1 : K) ^ (c₀ : ℕ)) * ((-1 : K) ^ (c₀ : ℕ)) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det
      = 1 * 1 * (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det := by ring
    _ = (((-1 : K) ^ (c₀ : ℕ)) * ((-1 : K) ^ (c₀ : ℕ))) * ((u₀ c₀)⁻¹ * u₀ c₀) *
          (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det := by
        rw [hsign, inv_mul_cancel₀ hc]
    _ = ((-1 : K) ^ (c₀ : ℕ)) * (u₀ c₀)⁻¹ *
          (((-1 : K) ^ (c₀ : ℕ)) * u₀ c₀ *
            (Matrix.of fun r : Fin k => elimCoord u₀ c₀ (w r)).det) := by ring

/-- Decomposition of any vector `u ∈ K^{k+1}` along `u₀` and the remaining coordinate basis vectors. -/
theorem vec_decomp_elimCoord {k : ℕ} {u₀ : Fin (k + 1) → K} {c₀ : Fin (k + 1)} (hc : u₀ c₀ ≠ 0)
    (u : Fin (k + 1) → K) :
    u = (u c₀ * (u₀ c₀)⁻¹) • u₀ +
      ∑ j : Fin k, elimCoord u₀ c₀ u j • Pi.single (c₀.succAbove j) (1 : K) := by
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply]
  by_cases hcc : c = c₀
  · subst hcc
    have hsum : ∑ j : Fin k, elimCoord u₀ c u j * (if c = c.succAbove j then (1 : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm (Fin.succAbove_ne c j)]
    rw [hsum, add_zero]
    field_simp [hc]
  · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hcc
    have hsum : ∑ j : Fin k, elimCoord u₀ c₀ u j *
        (if c₀.succAbove j₀ = c₀.succAbove j then (1 : K) else 0) = elimCoord u₀ c₀ u j₀ := by
      have h1 : ∀ j : Fin k,
          (if c₀.succAbove j₀ = c₀.succAbove j then (1 : K) else 0) =
            (if j = j₀ then (1 : K) else 0) := by
        intro j
        by_cases h : j = j₀
        · subst h; simp
        · have hne : c₀.succAbove j₀ ≠ c₀.succAbove j := fun heq => h ((Fin.succAbove_right_injective heq).symm)
          simp [h, hne]
      simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    simp only [elimCoord]
    ring

/-- Any two coordinate-elimination projections of `u₀` and `P • u₀` (`P ∈ GL_{k+1}(K)`) differ by
an invertible `k × k` matrix `Q ∈ GL_k(K)`. -/
theorem elimCoord_equiv {k : ℕ} {u₀ : Fin (k + 1) → K} {c₀ c₁ : Fin (k + 1)}
    {P : Matrix (Fin (k + 1)) (Fin (k + 1)) K} (hP : P.det ≠ 0)
    (hc₀ : u₀ c₀ ≠ 0) (hc₁ : P.mulVec u₀ c₁ ≠ 0) :
    ∃ Q : Matrix (Fin k) (Fin k) K, Q.det ≠ 0 ∧
      ∀ u : Fin (k + 1) → K,
        elimCoord (P.mulVec u₀) c₁ (P.mulVec u) = Q.mulVec (elimCoord u₀ c₀ u) := by
  let L : (Fin (k + 1) → K) → (Fin k → K) := fun u => elimCoord (P.mulVec u₀) c₁ (P.mulVec u)
  let Q : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r j => L (Pi.single (c₀.succAbove j) (1 : K)) r
  have hL_add : ∀ a b, L (a + b) = L a + L b := by
    intro a b; simp [L, Matrix.mulVec_add, elimCoord_add]
  have hL_smul : ∀ (a : K) (u : Fin (k + 1) → K), L (a • u) = a • L u := by
    intro a u; simp [L, Matrix.mulVec_smul, elimCoord_smul]
  have hL_sum : ∀ (f : Fin k → Fin (k + 1) → K),
      L (∑ j : Fin k, f j) = ∑ j : Fin k, L (f j) := by
    intro f
    have : ∀ (s : Finset (Fin k)), L (∑ j ∈ s, f j) = ∑ j ∈ s, L (f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        funext r
        simp [L, elimCoord, Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_add, ih]
    exact this Finset.univ
  have hQ_apply : ∀ u : Fin (k + 1) → K, L u = Q.mulVec (elimCoord u₀ c₀ u) := by
    intro u
    conv_lhs => rw [vec_decomp_elimCoord hc₀ u]
    rw [hL_add, hL_smul, hL_sum]
    have hLu₀ : L u₀ = 0 := elimCoord_self hc₁
    rw [hLu₀, smul_zero, zero_add]
    funext r
    simp only [Finset.sum_apply, hL_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Q, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨Q, ?_, hQ_apply⟩
  -- Compute Qᵀ.det via det_elimCoord on the remaining basis vectors.
  have hQt : Qᵀ = Matrix.of (fun r : Fin k => elimCoord (P.mulVec u₀) c₁
      (P.mulVec (Pi.single (c₀.succAbove r) (1 : K)))) := by
    ext r c; rfl
  have hQdet : Q.det ≠ 0 := by
    rw [← Matrix.det_transpose, hQt, det_elimCoord hc₁]
    have hcons : Matrix.of (Fin.cons (P.mulVec u₀)
        (fun r : Fin k => P.mulVec (Pi.single (c₀.succAbove r) (1 : K)))) =
        Matrix.of (Fin.cons u₀ (fun r : Fin k => Pi.single (c₀.succAbove r) (1 : K))) * Pᵀ := by
      ext r c
      refine Fin.cases ?_ ?_ r
      · simp only [Matrix.of_apply, Fin.cons_zero, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ => by ring
      · intro i
        simp only [Matrix.of_apply, Fin.cons_succ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcons, Matrix.det_mul, Matrix.det_transpose]
    -- Determinant of (u₀, e_{c₀.succAbove 0}, ..., e_{c₀.succAbove (k-1)}) via det_elimCoord!
    have hbase : (Matrix.of fun r : Fin k =>
        elimCoord u₀ c₀ (Pi.single (c₀.succAbove r) (1 : K))).det = 1 := by
      have hid : (Matrix.of fun r : Fin k =>
          elimCoord u₀ c₀ (Pi.single (c₀.succAbove r) (1 : K))) = (1 : Matrix (Fin k) (Fin k) K) := by
        ext r j
        simp only [Matrix.of_apply, elimCoord, Pi.single_apply, Matrix.one_apply]
        have hne : c₀ ≠ c₀.succAbove r := Ne.symm (Fin.succAbove_ne c₀ r)
        simp only [hne, ↓reduceIte, zero_mul, sub_zero]
        by_cases hrj : r = j
        · subst hrj; simp
        · have hne2 : c₀.succAbove j ≠ c₀.succAbove r :=
            fun heq => hrj ((Fin.succAbove_right_injective heq).symm)
          simp [hrj, hne2]
      rw [hid, Matrix.det_one]
    have hbase_eq := det_elimCoord hc₀ (fun r : Fin k => Pi.single (c₀.succAbove r) (1 : K))
    rw [hbase] at hbase_eq
    have hbase_ne : (Matrix.of (Fin.cons u₀
        (fun r : Fin k => Pi.single (c₀.succAbove r) (1 : K)))).det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hbase_eq
      exact one_ne_zero hbase_eq
    have hsign_ne : ((-1 : K) ^ (c₁ : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_ne_zero (mul_ne_zero hsign_ne (inv_ne_zero hc₁)) (mul_ne_zero hbase_ne hP)
  exact hQdet

theorem projectFrom_eq_elimCoord {m k : ℕ} {v : Fin (m + 1) → Fin (k + 1) → K} {x₀ : Fin (m + 1)}
    {c₀ : Fin (k + 1)} (hc : v x₀ c₀ ≠ 0) :
    ∃ Q : Matrix (Fin k) (Fin k) K, Q.det ≠ 0 ∧
      ∀ i : Fin m, projectFrom v x₀ i = Q.mulVec (elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
  classical
  have hex : ∃ c : Fin (k + 1), v x₀ c ≠ 0 := ⟨c₀, hc⟩
  have hc' : v x₀ (Classical.choose hex) ≠ 0 := Classical.choose_spec hex
  obtain ⟨Q, hQ, hQeq⟩ := elimCoord_equiv (P := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K))
    (by simp) hc (by simpa using hc')
  refine ⟨Q, hQ, fun i => ?_⟩
  simp only [projectFrom, dif_pos hex]
  simpa using hQeq (v (x₀.succAbove i))

theorem isArc_elimCoord {m k : ℕ} {v : Fin (m + 1) → Fin (k + 1) → K}
    (hv : IsArc v) {x₀ : Fin (m + 1)} {c₀ : Fin (k + 1)} (hc : v x₀ c₀ ≠ 0) :
    IsArc (fun i : Fin m => elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
  intro idx hidx
  rw [det_elimCoord hc]
  let idx' : Fin (k + 1) → Fin (m + 1) := Fin.cons x₀ (fun r => x₀.succAbove (idx r))
  have hidx' : Function.Injective idx' := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ r =>
        simp only [idx', Fin.cons_zero, Fin.cons_succ] at hab
        exact (Fin.succAbove_ne x₀ (idx r) hab.symm).elim
    | succ r =>
      cases b using Fin.cases with
      | zero =>
        simp only [idx', Fin.cons_zero, Fin.cons_succ] at hab
        exact (Fin.succAbove_ne x₀ (idx r) hab).elim
      | succ s =>
        simp only [idx', Fin.cons_succ] at hab
        exact congrArg Fin.succ (hidx (Fin.succAbove_right_injective hab))
  have hmat : Matrix.of (Fin.cons (v x₀) (fun r => v (x₀.succAbove (idx r)))) =
      Matrix.of (fun r => v (idx' r)) := by
    ext r c
    refine Fin.cases rfl (fun _ => rfl) r
  rw [hmat]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hc)) (hv idx' hidx')

theorem isArc_projectFrom {m k : ℕ} (hk : k ≤ m) {v : Fin (m + 1) → Fin (k + 1) → K}
    (hv : IsArc v) (x₀ : Fin (m + 1)) :
    IsArc (projectFrom v x₀) := by
  obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (Nat.succ_pos k) (Nat.succ_le_succ hk) hv x₀
  obtain ⟨Q, hQ, hQeq⟩ := projectFrom_eq_elimCoord hc₀
  have hfn : projectFrom v x₀ =
      fun i => (1 : K) • Q.mulVec (elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
    funext i; simp [hQeq i]
  rw [hfn]
  exact isArc_transform hQ (fun _ => one_ne_zero) (isArc_elimCoord hv hc₀)

end Projection

end TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs
