import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.FanSystemConicRigidity.ProjectiveConicRigidity

/-!
# Projective Arcs, Normal Rational Curves, Projections, and All-Dimension NRC Gluing

This module develops the general projective geometry infrastructure for arcs and normal rational
curves (NRCs) in `PG(k - 1, K)` over an arbitrary field `K`:

1. `IsArc v`: every `k` distinct points of `v : Fin m → Fin k → K` have nonzero determinant.
2. `elimCoord` and `projectFrom`: explicit linear projection from a point of an arc, with exact
   determinant identity `det_elimCoord` and `GL_k`-uniqueness `elimCoord_equiv`.
3. `LiesOnNRC v`: coordinate-free definition of lying on a degree-`(k - 1)` normal rational curve
   via homogeneous moment coordinates `(u_i^j w_i^{k - 1 - j})`.
4. `framed_liesOnNRC_iff_cremona_collinear`: for any `k ≥ 3` and `m ≥ k + 2`, a framed `m`-arc
   lies on an NRC if and only if the Cremona images `j ↦ (v r j)⁻¹` (`r ≥ k + 1`) are collinear
   with `(1, ..., 1)`.
5. `liesOnConic_iff_liesOnNRC`: exact equivalence with `FanSystemConicRigidity.LiesOnConic` at
   `k = 3, m = 6`.
6. `nrc_gluing_of_two_projections`: **All-Dimension NRC Gluing Lemma** — over any field `K`, for
   any `k ≥ 4` and `m ≥ k + 2`, if an `m`-arc `v` in `PG(k - 1, K)` has two distinct points whose
   projections both lie on NRCs in `PG(k - 2, K)`, then `v` itself lies on an NRC in `PG(k - 1, K)`.
-/

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix Polynomial

section GeneralArcs

variable {K : Type*} [Field K]

/-- An `m`-arc in `PG(k - 1, K)`: any `k` distinct vectors are linearly independent. -/
def IsArc {m k : ℕ} (v : Fin m → Fin k → K) : Prop :=
  ∀ idx : Fin k → Fin m, Function.Injective idx → (Matrix.of fun r => v (idx r)).det ≠ 0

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

/-- Equivalence between `IsArc` (at `m = 6, k = 3`) and `FanSystemConicRigidity.IsArc6`. -/
theorem isArc_iff_isArc6 {v : Fin 6 → Fin 3 → K} :
    IsArc v ↔ TruthMines.FanSystemConicRigidity.IsArc6 v := by
  constructor
  · intro hv i j k hij hik hjk
    rw [TruthMines.FanSystemConicRigidity.det3_eq_matrix_det]
    let idx : Fin 3 → Fin 6 := ![i, j, k]
    have hidx : Function.Injective idx := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [idx] at hab ⊢
      · exact (hij hab).elim
      · exact (hik hab).elim
      · exact (hij hab.symm).elim
      · exact (hjk hab).elim
      · exact (hik hab.symm).elim
      · exact (hjk hab.symm).elim
    have hmat : Matrix.of ![v i, v j, v k] = Matrix.of (fun r => v (idx r)) := by
      ext r c; fin_cases r <;> rfl
    rw [hmat]
    exact hv idx hidx
  · intro hv idx hidx
    have hmat : Matrix.of (fun r => v (idx r)) = Matrix.of ![v (idx 0), v (idx 1), v (idx 2)] := by
      ext r c; fin_cases r <;> rfl
    rw [hmat, ← TruthMines.FanSystemConicRigidity.det3_eq_matrix_det]
    exact hv (idx 0) (idx 1) (idx 2)
      (hidx.ne (by decide)) (hidx.ne (by decide)) (hidx.ne (by decide))

end GeneralArcs

section Projection

variable {K : Type*} [Field K]

/-- Explicit coordinate-elimination linear map `K^{k+1} → K^k` with kernel `K • u₀`
(provided `u₀ c₀ ≠ 0`). -/
def elimCoord {k : ℕ} (u₀ : Fin (k + 1) → K) (c₀ : Fin (k + 1)) (u : Fin (k + 1) → K) :
    Fin k → K :=
  fun j => u (c₀.succAbove j) - (u c₀ * (u₀ c₀)⁻¹) * u₀ (c₀.succAbove j)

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

/-- Projection of an `(m + 1)`-point configuration in `PG(k, K)` from point `x₀`, using a chosen
nonzero coordinate of `v x₀`. -/
noncomputable def projectFrom {m k : ℕ} (v : Fin (m + 1) → Fin (k + 1) → K) (x₀ : Fin (m + 1)) :
    Fin m → Fin k → K := by
  classical
  exact if h : ∃ c : Fin (k + 1), v x₀ c ≠ 0 then
    fun i => elimCoord (v x₀) (Classical.choose h) (v (x₀.succAbove i))
  else 0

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

section NormalRationalCurves

variable {K : Type*} [Field K]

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

theorem liesOnNRC_transform_iff {m k : ℕ} {v : Fin m → Fin k → K}
    {P : Matrix (Fin k) (Fin k) K} {s : Fin m → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    LiesOnNRC (fun i => s i • P.mulVec (v i)) ↔ LiesOnNRC v := by
  constructor
  · rintro ⟨Q, t, u, w, hQ, ht, hpd, heq⟩
    refine ⟨Q * P, fun i => t i * s i, u, w, by rw [Matrix.det_mul]; exact mul_ne_zero hQ hP,
      fun i => mul_ne_zero (ht i) (hs i), hpd, fun i => ?_⟩
    rw [← heq i, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]
  · rintro ⟨Q, t, u, w, hQ, ht, hpd, heq⟩
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPinv : P⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hP
    refine ⟨Q * P⁻¹, fun i => t i * (s i)⁻¹, u, w,
      by rw [Matrix.det_mul]; exact mul_ne_zero hQ hPinv,
      fun i => mul_ne_zero (ht i) (inv_ne_zero (hs i)), hpd, fun i => ?_⟩
    dsimp only
    rw [← heq i, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P hPu, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ (hs i), mul_one]

theorem liesOnNRC_comp_emb {m n k : ℕ} {v : Fin m → Fin k → K} (h : LiesOnNRC v)
    (f : Fin n ↪ Fin m) : LiesOnNRC (fun i => v (f i)) := by
  rcases h with ⟨P, s, u, w, hP, hs, hpd, heq⟩
  exact ⟨P, fun i => s (f i), fun i => u (f i), fun i => w (f i), hP,
    fun i => hs (f i), fun i j hij => hpd (f i) (f j) (f.injective.ne hij), fun i => heq (f i)⟩

theorem liesOnNRC_comp_equiv {m k : ℕ} {v : Fin m → Fin k → K} (h : LiesOnNRC v)
    (e : Fin m ≃ Fin m) : LiesOnNRC (fun i => v (e i)) :=
  liesOnNRC_comp_emb h e.toEmbedding

theorem liesOnNRC_projectFrom_iff_elimCoord {m k : ℕ} {v : Fin (m + 1) → Fin (k + 1) → K}
    {x₀ : Fin (m + 1)} {c₀ : Fin (k + 1)} (hc : v x₀ c₀ ≠ 0) :
    LiesOnNRC (projectFrom v x₀) ↔
      LiesOnNRC (fun i : Fin m => elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
  obtain ⟨Q, hQ, hQeq⟩ := projectFrom_eq_elimCoord hc
  have hfn : projectFrom v x₀ =
      fun i => (1 : K) • Q.mulVec (elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
    funext i; simp [hQeq i]
  rw [hfn]
  exact liesOnNRC_transform_iff hQ (fun _ => one_ne_zero)

theorem liesOnNRC_projectFrom_transform_iff {m k : ℕ} {v : Fin (m + 1) → Fin (k + 1) → K}
    {P : Matrix (Fin (k + 1)) (Fin (k + 1)) K} {s : Fin (m + 1) → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) (hk : k ≤ m) (hv : IsArc v) (x₀ : Fin (m + 1)) :
    LiesOnNRC (projectFrom (fun i => s i • P.mulVec (v i)) x₀) ↔
      LiesOnNRC (projectFrom v x₀) := by
  have hv' := isArc_transform hP hs hv
  obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (Nat.succ_pos k) (Nat.succ_le_succ hk) hv x₀
  obtain ⟨c₁, hc₁⟩ := isArc_exists_coord_ne_zero (Nat.succ_pos k) (Nat.succ_le_succ hk) hv' x₀
  have hc₁' : P.mulVec (v x₀) c₁ ≠ 0 := by
    intro h0
    apply hc₁
    simp [Pi.smul_apply, h0]
  rw [liesOnNRC_projectFrom_iff_elimCoord hc₁, liesOnNRC_projectFrom_iff_elimCoord hc₀]
  obtain ⟨Q, hQ, hQeq⟩ := elimCoord_equiv hP hc₀ hc₁'
  have hrel : (fun i : Fin m => elimCoord (s x₀ • P.mulVec (v x₀)) c₁
        (s (x₀.succAbove i) • P.mulVec (v (x₀.succAbove i)))) =
      fun i : Fin m => s (x₀.succAbove i) • Q.mulVec (elimCoord (v x₀) c₀ (v (x₀.succAbove i))) := by
    funext i
    have hscale : elimCoord (s x₀ • P.mulVec (v x₀)) c₁
        (s (x₀.succAbove i) • P.mulVec (v (x₀.succAbove i))) =
        s (x₀.succAbove i) • elimCoord (P.mulVec (v x₀)) c₁ (P.mulVec (v (x₀.succAbove i))) := by
      funext j
      simp only [elimCoord, Pi.smul_apply, smul_eq_mul]
      field_simp [hs x₀, hc₁']
    rw [hscale, hQeq (v (x₀.succAbove i))]
  rw [hrel]
  exact liesOnNRC_transform_iff hQ (fun i => hs (x₀.succAbove i))

/-- Homogenized polynomial evaluation identity: for `P = ∏_{l ∈ S} (X - a_l)`,
`∑_{c=0}^{|S|} P.coeff c * u^c * w^{|S| - c} = ∏_{l ∈ S} (u - a_l * w)`. -/
theorem homEval_prod_X_sub_C {ι : Type*} [DecidableEq ι] (a : ι → K) (S : Finset ι) (u w : K) :
    ∑ c ∈ Finset.range (S.card + 1),
        (∏ l ∈ S, (Polynomial.X - Polynomial.C (a l))).coeff c * u ^ c * w ^ (S.card - c) =
      ∏ l ∈ S, (u - a l * w) := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.prod_insert hi]
    set P : K[X] := ∏ l ∈ S, (Polynomial.X - Polynomial.C (a l))
    have hdeg : P.natDegree ≤ S.card := by
      calc P.natDegree
          ≤ ∑ l ∈ S, (Polynomial.X - Polynomial.C (a l)).natDegree :=
            Polynomial.natDegree_prod_le S (fun l => Polynomial.X - Polynomial.C (a l))
        _ ≤ ∑ _l ∈ S, 1 := Finset.sum_le_sum (f := fun l => (Polynomial.X - Polynomial.C (a l)).natDegree)
            fun l _ => (Polynomial.natDegree_X_sub_C (a l)).le
        _ = S.card := by simp
    have hcoeff_hi : P.coeff (S.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul : (Polynomial.X - Polynomial.C (a i)) * P = Polynomial.X * P - Polynomial.C (a i) * P := by
      ring
    rw [hmul]
    -- Split sum into X * P part and -a_i * P part
    have hsplit : ∀ c ∈ Finset.range (S.card + 1 + 1),
        (Polynomial.X * P - Polynomial.C (a i) * P).coeff c * u ^ c * w ^ (S.card + 1 - c) =
          (Polynomial.X * P).coeff c * u ^ c * w ^ (S.card + 1 - c) -
            a i * (P.coeff c * u ^ c * w ^ (S.card + 1 - c)) := by
      intro c _
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ c ∈ Finset.range (S.card + 1 + 1),
        (Polynomial.X * P).coeff c * u ^ c * w ^ (S.card + 1 - c) =
        u * ∑ c ∈ Finset.range (S.card + 1), P.coeff c * u ^ c * w ^ (S.card - c) := by
      rw [Finset.sum_range_succ']
      simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul,
        Nat.add_sub_add_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    have h2 : ∑ c ∈ Finset.range (S.card + 1 + 1),
        a i * (P.coeff c * u ^ c * w ^ (S.card + 1 - c)) =
        a i * w * ∑ c ∈ Finset.range (S.card + 1), P.coeff c * u ^ c * w ^ (S.card - c) := by
      rw [Finset.sum_range_succ, hcoeff_hi, zero_mul, zero_mul, mul_zero, add_zero,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcle : c ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hpow : w ^ (S.card + 1 - c) = w * w ^ (S.card - c) := by
        rw [Nat.sub_add_comm hcle, pow_succ']
      rw [hpow]
      ring
    rw [h1, h2, ih]
    ring

/-- The Lagrange coefficient matrix for `k` distinct nodes `a : Fin k → K`: row `i` holds the
coefficients of `L_i(X) = ∏_{l ≠ i} (X - a_l)` in the monomial basis `1, X, ..., X^{k-1}`. -/
noncomputable def lagrangeMat {k : ℕ} (a : Fin k → K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i c =>
    (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a l))).coeff c.val

theorem lagrangeMat_mulVec_homMomentVec {k : ℕ} (hk : 1 ≤ k) (a : Fin k → K) (u w : K) :
    (lagrangeMat a).mulVec (homMomentVec k u w) =
      fun i => ∏ l ∈ Finset.univ.erase i, (u - a l * w) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, lagrangeMat, Matrix.of_apply, homMomentVec]
  have hcard : (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hrange : ∑ c : Fin k,
      (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a l))).coeff c.val *
        (u ^ (c : ℕ) * w ^ (k - 1 - (c : ℕ))) =
      ∑ c ∈ Finset.range ((Finset.univ.erase i : Finset (Fin k)).card + 1),
        (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a l))).coeff c *
          u ^ c * w ^ ((Finset.univ.erase i : Finset (Fin k)).card - c) := by
    rw [hcard, Nat.sub_add_cancel hk]
    trans ∑ c ∈ Finset.range k,
        (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a l))).coeff c *
          (u ^ c * w ^ (k - 1 - c))
    · exact Fin.sum_univ_eq_sum_range (fun c =>
        (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a l))).coeff c *
          (u ^ c * w ^ (k - 1 - c))) k
    · refine Finset.sum_congr rfl fun c _ => by ring
  rw [hrange, homEval_prod_X_sub_C]

theorem lagrangeMat_det_ne_zero {k : ℕ} (hk : 1 ≤ k) {a : Fin k → K}
    (ha : Function.Injective a) : (lagrangeMat a).det ≠ 0 := by
  let V : Matrix (Fin k) (Fin k) K := Matrix.of fun r c => (a r) ^ (c : ℕ)
  have hprod : lagrangeMat a * Vᵀ =
      Matrix.diagonal (fun i => ∏ l ∈ Finset.univ.erase i, (a i - a l)) := by
    ext i r
    have hmul : (lagrangeMat a * Vᵀ) i r =
        (lagrangeMat a).mulVec (homMomentVec k (a r) 1) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Matrix.transpose_apply,
        Matrix.of_apply, homMomentVec, one_pow, mul_one]
    rw [hmul, lagrangeMat_mulVec_homMomentVec hk a (a r) 1]
    simp only [mul_one, Matrix.diagonal_apply]
    by_cases hir : i = r
    · subst hir; simp
    · rw [if_neg hir]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r⟩) (sub_self _)
  have hdet : (lagrangeMat a * Vᵀ).det ≠ 0 := by
    rw [hprod, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hl).1.symm)
  rw [Matrix.det_mul] at hdet
  exact left_ne_zero_of_mul hdet

/-- A configuration `v : Fin m → Fin k → K` is in standard projective frame if its first `k`
points are the standard basis vectors `e_0, ..., e_{k-1}` and point `k` is `(1, ..., 1)`. -/
def IsFramed {m k : ℕ} (hkm : k + 1 ≤ m) (v : Fin m → Fin k → K) : Prop :=
  (∀ j : Fin k, v ⟨j.val, by omega⟩ = Pi.single j (1 : K)) ∧
  v ⟨k, by omega⟩ = fun _ => 1

/-- Every `m`-arc (`m ≥ k + 1`) can be put into standard projective frame by `GL_k(K)` and
nonzero point scalings. -/
theorem exists_standard_frame {m k : ℕ} (hkm : k + 1 ≤ m) {v : Fin m → Fin k → K}
    (hv : IsArc v) :
    ∃ (P : Matrix (Fin k) (Fin k) K) (s : Fin m → K),
      P.det ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
      IsFramed hkm (fun i => s i • P.mulVec (v i)) := by
  let A : Matrix (Fin k) (Fin k) K := (Matrix.of fun r : Fin k => v ⟨r.val, by omega⟩)ᵀ
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hv (fun r => ⟨r.val, by omega⟩) (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAinv : A⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  let w : Fin m → Fin k → K := fun i => A⁻¹.mulVec (v i)
  have hw_arc : IsArc w := by
    have : w = fun i => (1 : K) • A⁻¹.mulVec (v i) := by funext i; simp [w]
    rw [this]
    exact isArc_transform hAinv (fun _ => one_ne_zero) hv
  have hw_basis : ∀ j : Fin k, w ⟨j.val, by omega⟩ = Pi.single j (1 : K) := by
    intro j
    have hcol : A.mulVec (Pi.single j (1 : K)) = v ⟨j.val, by omega⟩ := by
      funext r
      simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
    calc w ⟨j.val, by omega⟩ = A⁻¹.mulVec (A.mulVec (Pi.single j (1 : K))) := by rw [hcol]
      _ = Pi.single j (1 : K) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAu, Matrix.one_mulVec]
  have hwk_ne : ∀ j : Fin k, w ⟨k, by omega⟩ j ≠ 0 := by
    intro j h0
    let idx : Fin k → Fin m := fun r =>
      if r = j then ⟨k, by omega⟩ else ⟨r.val, by omega⟩
    have hidx : Function.Injective idx := by
      intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · exact ha.trans hb.symm
      · simp only [idx, ha, hb, ↓reduceIte] at hab
        have hval := congrArg Fin.val hab; dsimp at hval; omega
      · simp only [idx, ha, hb, ↓reduceIte] at hab
        have hval := congrArg Fin.val hab; dsimp at hval; omega
      · simp only [idx, ha, hb, ↓reduceIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    apply hw_arc idx hidx
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro r
    simp only [Matrix.of_apply, idx]
    by_cases hr : r = j
    · subst hr; simp [h0]
    · simp only [hr, ↓reduceIte, hw_basis r, Pi.single_apply]
      rw [if_neg (Ne.symm hr)]
  let D : Matrix (Fin k) (Fin k) K := Matrix.diagonal (fun j => (w ⟨k, by omega⟩ j)⁻¹)
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hwk_ne j)
  let P : Matrix (Fin k) (Fin k) K := D * A⁻¹
  let s : Fin m → K := fun i => if h : i.val < k then w ⟨k, by omega⟩ ⟨i.val, h⟩ else 1
  refine ⟨P, s, by rw [Matrix.det_mul]; exact mul_ne_zero hD hAinv, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i.val < k
    · simp [s, h, hwk_ne ⟨i.val, h⟩]
    · simp [s, h]
  · intro j
    funext c
    simp only [P, s, j.isLt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    change w ⟨k, by omega⟩ j * (D.mulVec (w ⟨j.val, by omega⟩)) c = (Pi.single j (1 : K) : Fin k → K) c
    rw [hw_basis j]
    simp only [D, Matrix.mulVec_diagonal, Pi.single_apply]
    by_cases hcj : c = j
    · subst hcj; simp [mul_inv_cancel₀ (hwk_ne c)]
    · simp [hcj]
  · funext c
    have hnot : ¬ (k < k) := lt_irrefl k
    simp only [P, s, hnot, ↓reduceDIte, one_smul, ← Matrix.mulVec_mulVec]
    change (D.mulVec (w ⟨k, by omega⟩)) c = 1
    simp [D, Matrix.mulVec_diagonal, inv_mul_cancel₀ (hwk_ne c)]

/-- Basic coordinate properties of a framed `m`-arc (`k + 1 ≤ m`, `2 ≤ k`): every non-frame point
`r ≥ k + 1` has all coordinates nonzero and pairwise distinct, and distinct non-frame points are
non-proportional. -/
theorem framed_arc_coords_ne_zero {m k : ℕ} (hkm : k + 1 ≤ m) {v : Fin m → Fin k → K}
    (hv : IsArc v) (hfr : IsFramed hkm v) {r : Fin m} (hr : k + 1 ≤ r.val) (j : Fin k) :
    v r j ≠ 0 := by
  intro h0
  let idx : Fin k → Fin m := fun c => if c = j then r else ⟨c.val, by omega⟩
  have hidx : Function.Injective idx := by
    intro a b hab
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact ha.trans hb.symm
    · simp only [idx, ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab; dsimp at hval; omega
    · simp only [idx, ha, hb, ↓reduceIte] at hab
      have hval := congrArg Fin.val hab; dsimp at hval; omega
    · simp only [idx, ha, hb, ↓reduceIte] at hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  apply hv idx hidx
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro c
  simp only [Matrix.of_apply, idx]
  by_cases hc : c = j
  · subst hc; simp [h0]
  · simp only [hc, ↓reduceIte, hfr.1 c, Pi.single_apply]
    rw [if_neg (Ne.symm hc)]

theorem framed_arc_coords_injective {m k : ℕ} (hkm : k + 1 ≤ m) {v : Fin m → Fin k → K}
    (hv : IsArc v) (hfr : IsFramed hkm v) {r : Fin m} (hr : k + 1 ≤ r.val) :
    Function.Injective (v r) := by
  intro j₁ j₂ heq
  by_contra hne
  let idx : Fin k → Fin m := fun c =>
    if c = j₁ then ⟨k, by omega⟩ else if c = j₂ then r else ⟨c.val, by omega⟩
  have hidx : Function.Injective idx := by
    intro a b hab
    have hval : (idx a).val = (idx b).val := congrArg Fin.val hab
    have hcase : ∀ c : Fin k,
        (c = j₁ ∧ (idx c).val = k) ∨
        (c ≠ j₁ ∧ c = j₂ ∧ (idx c).val = r.val) ∨
        (c ≠ j₁ ∧ c ≠ j₂ ∧ (idx c).val = c.val) := by
      intro c
      by_cases h1 : c = j₁
      · exact Or.inl ⟨h1, by dsimp only [idx]; simp [h1]⟩
      · by_cases h2 : c = j₂
        · exact Or.inr (Or.inl ⟨h1, h2, by dsimp only [idx]; rw [if_neg h1, if_pos h2]⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by dsimp only [idx]; rw [if_neg h1, if_neg h2]⟩)
    have ha_lt : a.val < k := a.isLt
    have hb_lt : b.val < k := b.isLt
    rcases hcase a with ⟨ha1, hxa⟩ | ⟨_, ha2, hxa⟩ | ⟨_, _, hxa⟩ <;>
      rcases hcase b with ⟨hb1, hxb⟩ | ⟨_, hb2, hxb⟩ | ⟨_, _, hxb⟩
    · exact ha1.trans hb1.symm
    · omega
    · omega
    · omega
    · exact ha2.trans hb2.symm
    · omega
    · omega
    · omega
    · exact Fin.ext (by omega)
  apply hv idx hidx
  -- Columns j₁ and j₂ of Matrix.of (fun c => v (idx c)) are equal!
  apply Matrix.det_zero_of_column_eq hne
  intro c
  simp only [Matrix.of_apply, idx]
  by_cases hc1 : c = j₁
  · subst hc1; simp [hfr.2]
  · by_cases hc2 : c = j₂
    · subst hc2; simp [hc1, heq]
    · simp only [hc1, hc2, ↓reduceIte, hfr.1 c, Pi.single_apply]
      rw [if_neg (Ne.symm hc1), if_neg (Ne.symm hc2)]

theorem framed_arc_not_proportional {m k : ℕ} (hk : 2 ≤ k) (hkm : k + 1 ≤ m)
    {v : Fin m → Fin k → K} (hv : IsArc v) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) (c : K) :
    v r₁ ≠ c • v r₂ := by
  intro heq
  -- Build an injection idx : Fin k → Fin m with idx 0 = r₁ and idx 1 = r₂.
  let e1 : Fin m ≃ Fin m := Equiv.swap ⟨0, by omega⟩ r₁
  let r₂' : Fin m := e1.symm r₂
  have hr₂'0 : r₂' ≠ ⟨0, by omega⟩ := by
    intro h0
    apply hr
    have := congrArg e1 h0
    simpa [r₂', e1] using this.symm
  let e2 : Fin m ≃ Fin m := Equiv.swap ⟨1, by omega⟩ r₂'
  let e : Fin m ≃ Fin m := e2.trans e1
  let idx : Fin k → Fin m := fun i => e ⟨i.val, by omega⟩
  have hidx : Function.Injective idx := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val (e.injective h))
  have h0 : idx ⟨0, by omega⟩ = r₁ := by
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have h0r : (⟨0, by omega⟩ : Fin m) ≠ r₂' := hr₂'0.symm
    simp [idx, e, e2, e1, Equiv.swap_apply_of_ne_of_ne h01 h0r]
  have h1 : idx ⟨1, by omega⟩ = r₂ := by
    simp [idx, e, e2, r₂']
  apply hv idx hidx
  have hrow : (Matrix.of fun i => v (idx i)) ⟨0, by omega⟩ =
      c • (Matrix.of fun i => v (idx i)) ⟨1, by omega⟩ := by
    funext j
    simp [Matrix.of_apply, h0, h1, heq]
  have hne01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have hzero : (Matrix.of fun i => v (idx i)).updateRow ⟨0, by omega⟩
      ((Matrix.of fun i => v (idx i)) ⟨0, by omega⟩ -
        c • (Matrix.of fun i => v (idx i)) ⟨1, by omega⟩) =
      (Matrix.of fun i => v (idx i)).updateRow ⟨0, by omega⟩ 0 := by
    rw [hrow, sub_self]
  have hdet := Matrix.det_updateRow_add_smul_self (Matrix.of fun i => v (idx i)) hne01 (-c)
  rw [neg_smul, ← sub_eq_add_neg] at hdet
  rw [← hdet, hzero]
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ (fun j => by simp)

/-- **Cremona Collinearity Characterization of NRCs in Standard Frame** (`k ≥ 2`, `m ≥ k + 2`).
A framed `m`-arc `v` lies on an NRC if and only if for every `r` with `k + 1 ≤ r < m`, the
Cremona image `j ↦ (v r j)⁻¹` is an affine-linear combination `α + β * (v (k+1) j)⁻¹` of `1`
and the Cremona image of point `k + 1`. -/
theorem framed_liesOnNRC_iff_cremona_collinear {m k : ℕ} (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
    {v : Fin m → Fin k → K} (hv : IsArc v) (hfr : IsFramed (by omega) v) :
    LiesOnNRC v ↔
      ∀ r : Fin m, k + 1 ≤ r.val →
        ∃ α β : K, ∀ j : Fin k, (v r j)⁻¹ = α + β * (v ⟨k + 1, by omega⟩ j)⁻¹ := by
  constructor
  · classical
    rintro ⟨P, s, u, w, hP, hs, hpd, heq⟩
    -- Put point k at infinity via a Möbius transformation M ∈ GL_2(K) sending (u_k, w_k) ↦ (1, 0).
    let uk : K := u ⟨k, by omega⟩
    let wk : K := w ⟨k, by omega⟩
    have hnot00 : uk ≠ 0 ∨ wk ≠ 0 := by
      by_contra h
      push Not at h
      have hne : (⟨k, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro he; simp [Fin.ext_iff] at he; omega
      have := hpd ⟨k, by omega⟩ ⟨0, by omega⟩ hne
      simp [uk, wk, h.1, h.2] at this
    -- Pick (p, q) with uk * q - wk * p ≠ 0 (e.g. (0, 1) if uk ≠ 0, else (-1, 0)).
    let a0 : K := if uk ≠ 0 then 1 else 0
    let b0 : K := if uk ≠ 0 then 0 else 1
    let c0 : K := -wk
    let d0 : K := uk
    have hmob_det : a0 * d0 - b0 * c0 ≠ 0 := by
      by_cases huk : uk ≠ 0
      · simp [a0, b0, c0, d0, huk]
      · push Not at huk
        have hwk : wk ≠ 0 := hnot00.resolve_left (not_not.mpr huk)
        simp [a0, b0, c0, d0, huk, hwk]
    let u' : Fin m → K := fun i => a0 * u i + b0 * w i
    let w' : Fin m → K := fun i => c0 * u i + d0 * w i
    have hpd' : ∀ i j, i ≠ j → u' i * w' j - u' j * w' i ≠ 0 := by
      intro i j hij
      have hident : u' i * w' j - u' j * w' i = (a0 * d0 - b0 * c0) * (u i * w j - u j * w i) := by
        simp only [u', w']; ring
      rw [hident]
      exact mul_ne_zero hmob_det (hpd i j hij)
    have hwk' : w' ⟨k, by omega⟩ = 0 := by
      simp only [w', c0, d0, uk, wk]; ring
    have huk' : u' ⟨k, by omega⟩ ≠ 0 := by
      have hne : (⟨k, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
        intro he; simp [Fin.ext_iff] at he; omega
      have h := hpd' ⟨k, by omega⟩ ⟨0, by omega⟩ hne
      rw [hwk', mul_zero, sub_zero] at h
      exact left_ne_zero_of_mul h
    have hw'_ne : ∀ i : Fin m, i ≠ ⟨k, by omega⟩ → w' i ≠ 0 := by
      intro i hi h0
      have h := hpd' i ⟨k, by omega⟩ hi
      rw [hwk', h0, mul_zero, mul_zero, sub_zero] at h
      exact h rfl
    -- The induced GL_k(K) action on Sym^{k-1}(K^2): write (u' i)^j (w' i)^{k-1-j} as linear
    -- combination of (u i)^c (w i)^{k-1-c}.
    -- Instead of constructing Sym^{k-1}(M) explicitly, compose with the Lagrange matrix for
    -- nodes t_j = u' j / w' j (j < k) directly on homMomentVec (u' i) (w' i)!
    -- Wait: we need the linear relation between homMomentVec k (u i) (w i) and homMomentVec k (u' i) (w' i).
    -- Every (u' i)^j (w' i)^{k-1-j} = ∑_c B_{j,c} (u i)^c (w i)^{k-1-c} where B is the
    -- binomial expansion matrix of M! Even simpler: define B using Polynomial!
    let B : Matrix (Fin k) (Fin k) K := Matrix.of fun j c =>
      ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (j : ℕ) *
        (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ (k - 1 - (j : ℕ))).coeff c.val
    have hB_apply : ∀ (u0 w0 : K), B.mulVec (homMomentVec k u0 w0) = homMomentVec k (a0 * u0 + b0 * w0) (c0 * u0 + d0 * w0) := by
      intro u0 w0
      funext j
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, homMomentVec]
      -- Homogenized evaluation of (a0 X + b0)^j * (c0 X + d0)^{k-1-j} at (u0, w0).
      have hhom : ∀ (d₁ d₂ : ℕ),
          ∑ c ∈ Finset.range (d₁ + d₂ + 1),
            ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ d₁ *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ d₂).coeff c *
              u0 ^ c * w0 ^ (d₁ + d₂ - c) =
            (a0 * u0 + b0 * w0) ^ d₁ * (c0 * u0 + d0 * w0) ^ d₂ := by
        -- Prove general homogenized evaluation of products of linear forms by induction on d₁, d₂!
        have hstep : ∀ (α β : K) (d : ℕ) (Q : K[X]), Q.natDegree ≤ d →
            ∑ c ∈ Finset.range (d + 1 + 1),
              ((Polynomial.C α * Polynomial.X + Polynomial.C β) * Q).coeff c *
                u0 ^ c * w0 ^ (d + 1 - c) =
              (α * u0 + β * w0) *
                ∑ c ∈ Finset.range (d + 1), Q.coeff c * u0 ^ c * w0 ^ (d - c) := by
          intro α β d Q hQd
          have hQhi : Q.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hlin : (Polynomial.C α * Polynomial.X + Polynomial.C β) * Q =
              Polynomial.C α * (Polynomial.X * Q) + Polynomial.C β * Q := by ring
          rw [hlin]
          have hsp : ∀ c ∈ Finset.range (d + 1 + 1),
              (Polynomial.C α * (Polynomial.X * Q) + Polynomial.C β * Q).coeff c *
                u0 ^ c * w0 ^ (d + 1 - c) =
              α * ((Polynomial.X * Q).coeff c * u0 ^ c * w0 ^ (d + 1 - c)) +
                β * (Q.coeff c * u0 ^ c * w0 ^ (d + 1 - c)) := by
            intro c _
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
            ring
          rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
          have h1 : ∑ c ∈ Finset.range (d + 1 + 1),
              α * ((Polynomial.X * Q).coeff c * u0 ^ c * w0 ^ (d + 1 - c)) =
              α * u0 * ∑ c ∈ Finset.range (d + 1), Q.coeff c * u0 ^ c * w0 ^ (d - c) := by
            rw [Finset.sum_range_succ']
            simp only [Polynomial.coeff_X_mul_zero, zero_mul, mul_zero, add_zero,
              Polynomial.coeff_X_mul, Nat.add_sub_add_right, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          have h2 : ∑ c ∈ Finset.range (d + 1 + 1),
              β * (Q.coeff c * u0 ^ c * w0 ^ (d + 1 - c)) =
              β * w0 * ∑ c ∈ Finset.range (d + 1), Q.coeff c * u0 ^ c * w0 ^ (d - c) := by
            rw [Finset.sum_range_succ, hQhi, zero_mul, zero_mul, mul_zero, add_zero,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcle : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            rw [Nat.sub_add_comm hcle, pow_succ']; ring
          rw [h1, h2]; ring
        have hdeg_lin : ∀ (α β : K) (n : ℕ),
            ((Polynomial.C α * Polynomial.X + Polynomial.C β) ^ n).natDegree ≤ n := by
          intro α β n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ']
            calc ((Polynomial.C α * Polynomial.X + Polynomial.C β) *
                  (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ n).natDegree
                ≤ (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree +
                  ((Polynomial.C α * Polynomial.X + Polynomial.C β) ^ n).natDegree :=
                Polynomial.natDegree_mul_le
              _ ≤ 1 + n := Nat.add_le_add
                  (le_trans (Polynomial.natDegree_add_le _ _)
                    (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))) ih
              _ = n + 1 := by omega
        intro d₁ d₂
        induction d₁ with
        | zero =>
          simp only [zero_add, pow_zero, one_mul]
          induction d₂ with
          | zero => simp
          | succ d₂ ih₂ =>
            rw [pow_succ', hstep c0 d0 d₂ _ (hdeg_lin c0 d0 d₂), ih₂]
            ring
        | succ d₁ ih₁ =>
          have hdeg_prod : ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ d₁ *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ d₂).natDegree ≤ d₁ + d₂ :=
            le_trans Polynomial.natDegree_mul_le
              (Nat.add_le_add (hdeg_lin a0 b0 d₁) (hdeg_lin c0 d0 d₂))
          have hrw : (Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (d₁ + 1) *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ d₂ =
              (Polynomial.C a0 * Polynomial.X + Polynomial.C b0) *
                ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ d₁ *
                  (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ d₂) := by ring
          have hadd : d₁ + 1 + d₂ = d₁ + d₂ + 1 := by omega
          rw [hrw, hadd, hstep a0 b0 (d₁ + d₂) _ hdeg_prod, ih₁]
          ring
      have hsum_eq : ∑ c : Fin k,
          ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (j : ℕ) *
            (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ (k - 1 - (j : ℕ))).coeff c.val *
            (u0 ^ (c : ℕ) * w0 ^ (k - 1 - (c : ℕ))) =
          ∑ c ∈ Finset.range ((j : ℕ) + (k - 1 - (j : ℕ)) + 1),
            ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (j : ℕ) *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ (k - 1 - (j : ℕ))).coeff c *
              u0 ^ c * w0 ^ ((j : ℕ) + (k - 1 - (j : ℕ)) - c) := by
        have hjk : (j : ℕ) + (k - 1 - (j : ℕ)) = k - 1 := by omega
        rw [hjk, Nat.sub_add_cancel (by omega)]
        trans ∑ c ∈ Finset.range k,
            ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (j : ℕ) *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ (k - 1 - (j : ℕ))).coeff c *
              (u0 ^ c * w0 ^ (k - 1 - c))
        · exact Fin.sum_univ_eq_sum_range (fun c =>
            ((Polynomial.C a0 * Polynomial.X + Polynomial.C b0) ^ (j : ℕ) *
              (Polynomial.C c0 * Polynomial.X + Polynomial.C d0) ^ (k - 1 - (j : ℕ))).coeff c *
              (u0 ^ c * w0 ^ (k - 1 - c))) k
        · refine Finset.sum_congr rfl fun c _ => by ring
      rw [hsum_eq, hhom]
    -- Now compose with the Lagrange matrix L for nodes a j = u' j / w' j (j : Fin k).
    let a : Fin k → K := fun j => u' ⟨j.val, by omega⟩ * (w' ⟨j.val, by omega⟩)⁻¹
    have ha_inj : Function.Injective a := by
      intro i j hij
      by_contra hne
      have hiw : w' ⟨i.val, by omega⟩ ≠ 0 :=
        hw'_ne ⟨i.val, by omega⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
      have hjw : w' ⟨j.val, by omega⟩ ≠ 0 :=
        hw'_ne ⟨j.val, by omega⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
      have hne' : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      apply hpd' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hne'
      have h1 : u' ⟨i.val, by omega⟩ * (w' ⟨i.val, by omega⟩)⁻¹ =
          u' ⟨j.val, by omega⟩ * (w' ⟨j.val, by omega⟩)⁻¹ := hij
      have h2 : u' ⟨i.val, by omega⟩ * w' ⟨j.val, by omega⟩ =
          u' ⟨j.val, by omega⟩ * w' ⟨i.val, by omega⟩ := by
        calc u' ⟨i.val, by omega⟩ * w' ⟨j.val, by omega⟩
            = (u' ⟨i.val, by omega⟩ * (w' ⟨i.val, by omega⟩)⁻¹) *
                w' ⟨i.val, by omega⟩ * w' ⟨j.val, by omega⟩ := by field_simp [hiw]
          _ = (u' ⟨j.val, by omega⟩ * (w' ⟨j.val, by omega⟩)⁻¹) *
                w' ⟨i.val, by omega⟩ * w' ⟨j.val, by omega⟩ := by rw [h1]
          _ = u' ⟨j.val, by omega⟩ * w' ⟨i.val, by omega⟩ := by field_simp [hjw]
      exact sub_eq_zero.mpr h2
    let M : Matrix (Fin k) (Fin k) K := lagrangeMat a * B * P
    have hM_apply : ∀ i : Fin m,
        s i • M.mulVec (v i) = fun j : Fin k => ∏ l ∈ Finset.univ.erase j, (u' i - a l * w' i) := by
      intro i
      calc s i • M.mulVec (v i)
          = (lagrangeMat a).mulVec (B.mulVec (s i • P.mulVec (v i))) := by
            simp only [M, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
        _ = (lagrangeMat a).mulVec (B.mulVec (homMomentVec k (u i) (w i))) := by rw [heq i]
        _ = (lagrangeMat a).mulVec (homMomentVec k (u' i) (w' i)) := by rw [hB_apply]
        _ = fun j => ∏ l ∈ Finset.univ.erase j, (u' i - a l * w' i) :=
            lagrangeMat_mulVec_homMomentVec (by omega) a (u' i) (w' i)
    -- Evaluating M on the standard basis v j = e_j (j < k) shows M is diagonal!
    have hM_diag : ∀ j c : Fin k, c ≠ j → M c j = 0 := by
      intro j c hcj
      have h1 := congrFun (hM_apply ⟨j.val, by omega⟩) c
      rw [hfr.1 j] at h1
      have hmv_single : M.mulVec (Pi.single j (1 : K)) c = M c j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hmv_single] at h1
      have hprod0 : ∏ l ∈ Finset.univ.erase c,
          (u' ⟨j.val, by omega⟩ - a l * w' ⟨j.val, by omega⟩) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hcj.symm, Finset.mem_univ j⟩) ?_
        have hjw : w' ⟨j.val, by omega⟩ ≠ 0 :=
          hw'_ne ⟨j.val, by omega⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
        simp only [a]
        field_simp [hjw]
        ring
      rw [hprod0] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hs ⟨j.val, by omega⟩)
    -- Evaluating M on v k = (1, ..., 1) shows all diagonal entries of M are EQUAL (to c_diag)!
    let cdiag : K := (s ⟨k, by omega⟩)⁻¹ * (u' ⟨k, by omega⟩) ^ (k - 1)
    have hcdiag_ne : cdiag ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hs ⟨k, by omega⟩)) (pow_ne_zero _ huk')
    have hM_eq_smul : ∀ j : Fin k, M j j = cdiag := by
      intro j
      have h1 := congrFun (hM_apply ⟨k, by omega⟩) j
      rw [hfr.2] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have hmv : M.mulVec (fun _ => (1 : K)) j = M j j := by
        simp only [Matrix.mulVec, dotProduct, mul_one]
        rw [Finset.sum_eq_single j]
        · intro c _ hcj; exact hM_diag c j hcj.symm
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hmv] at h1
      have hprod : ∏ l ∈ Finset.univ.erase j,
          (u' ⟨k, by omega⟩ - a l * w' ⟨k, by omega⟩) = (u' ⟨k, by omega⟩) ^ (k - 1) := by
        simp only [hwk', mul_zero, sub_zero, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      rw [hprod] at h1
      simp only [cdiag]
      rw [← h1, inv_mul_cancel_left₀ (hs ⟨k, by omega⟩)]
    -- Hence M.mulVec (v r) = cdiag • v r for EVERY r!
    have hMv : ∀ (r : Fin m) (j : Fin k),
        s r * cdiag * v r j = ∏ l ∈ Finset.univ.erase j, (u' r - a l * w' r) := by
      intro r j
      have h1 := congrFun (hM_apply r) j
      have hmv : M.mulVec (v r) j = cdiag * v r j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · rw [hM_eq_smul j]
        · intro c _ hcj; rw [hM_diag c j hcj.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ j)).elim
      simpa [Pi.smul_apply, smul_eq_mul, hmv, mul_assoc] using h1
    -- For every r ≥ k + 1, set t_r = u' r / w' r; then (v r j)⁻¹ = λ_r * (t_r - a j)!
    have hinv_formula : ∀ (r : Fin m), k + 1 ≤ r.val →
        ∃ lam t : K, lam ≠ 0 ∧ ∀ j : Fin k, (v r j)⁻¹ = lam * (t - a j) := by
      intro r hr
      have hrk : r ≠ ⟨k, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
      have hwr : w' r ≠ 0 := hw'_ne r hrk
      let tr : K := u' r * (w' r)⁻¹
      have htr_ne : ∀ l : Fin k, tr - a l ≠ 0 := by
        intro l h0
        have hrl : r ≠ ⟨l.val, by omega⟩ := by intro h; simp [Fin.ext_iff] at h; omega
        have hwl : w' ⟨l.val, by omega⟩ ≠ 0 :=
          hw'_ne ⟨l.val, by omega⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
        apply hpd' r ⟨l.val, by omega⟩ hrl
        have htr_eq : tr = a l := sub_eq_zero.mp h0
        have : u' r * w' ⟨l.val, by omega⟩ = u' ⟨l.val, by omega⟩ * w' r := by
          calc u' r * w' ⟨l.val, by omega⟩
              = tr * w' r * w' ⟨l.val, by omega⟩ := by
                dsimp only [tr]; field_simp [hwr]
            _ = a l * w' r * w' ⟨l.val, by omega⟩ := by rw [htr_eq]
            _ = u' ⟨l.val, by omega⟩ * w' r := by
                dsimp only [a]; field_simp [hwl]
        exact sub_eq_zero.mpr this
      let Pfull : K := ∏ l : Fin k, (u' r - a l * w' r)
      have hPfull_ne : Pfull ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
        have hfac : u' r - a l * w' r = w' r * (tr - a l) := by
          dsimp only [tr]; field_simp [hwr]
        rw [hfac]
        exact mul_ne_zero hwr (htr_ne l)
      refine ⟨s r * cdiag * w' r * Pfull⁻¹, tr,
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hs r) hcdiag_ne) hwr) (inv_ne_zero hPfull_ne), ?_⟩
      intro j
      have hvrj := framed_arc_coords_ne_zero (by omega) hv hfr hr j
      have hmul := hMv r j
      have hprod_split : Pfull = (u' r - a j * w' r) * ∏ l ∈ Finset.univ.erase j, (u' r - a l * w' r) :=
        (Finset.mul_prod_erase Finset.univ (fun l => u' r - a l * w' r) (Finset.mem_univ j)).symm
      rw [← hmul] at hprod_split
      have hfac : u' r - a j * w' r = w' r * (tr - a j) := by
        dsimp only [tr]; field_simp [hwr]
      rw [hfac] at hprod_split
      have h1 : (v r j)⁻¹ * Pfull = s r * cdiag * w' r * (tr - a j) := by
        rw [hprod_split]
        field_simp [hvrj]
      calc (v r j)⁻¹ = ((v r j)⁻¹ * Pfull) * Pfull⁻¹ := by field_simp [hPfull_ne]
        _ = s r * cdiag * w' r * Pfull⁻¹ * (tr - a j) := by rw [h1]; ring
    -- Express a j linearly in terms of y j = (v (k+1) j)⁻¹ and substitute!
    obtain ⟨lam0, t0, hlam0, h0eq⟩ := hinv_formula ⟨k + 1, by omega⟩ (le_refl _)
    intro r hr
    obtain ⟨lam, t, _, hreq⟩ := hinv_formula r hr
    refine ⟨lam * (t - t0), lam * lam0⁻¹, fun j => ?_⟩
    rw [hreq j, h0eq j]
    field_simp [hlam0]
    ring
  · -- Converse: Cremona collinearity implies LiesOnNRC v!
    intro hcoll
    let y : Fin k → K := fun j => (v ⟨k + 1, by omega⟩ j)⁻¹
    have hy_inj : Function.Injective y := by
      intro i j hij
      exact framed_arc_coords_injective (by omega) hv hfr (r := ⟨k + 1, by omega⟩) (le_refl (k + 1))
        (inv_injective hij)
    let a : Fin k → K := fun j => -y j
    have ha_inj : Function.Injective a := fun i j hij => hy_inj (neg_inj.mp hij)
    -- Choose α_r, β_r for r ≥ k + 1.
    let α : Fin m → K := fun r =>
      if h : k + 1 ≤ r.val then Classical.choose (hcoll r h) else 0
    let β : Fin m → K := fun r =>
      if h : k + 1 ≤ r.val then Classical.choose (Classical.choose_spec (hcoll r h)) else 1
    have hαβ : ∀ (r : Fin m) (h : k + 1 ≤ r.val) (j : Fin k),
        (v r j)⁻¹ = α r + β r * y j := by
      intro r h j
      simpa only [α, β, h, ↓reduceDIte] using
        Classical.choose_spec (Classical.choose_spec (hcoll r h)) j
    have hβ_ne : ∀ (r : Fin m), k + 1 ≤ r.val → β r ≠ 0 := by
      intro r hr h0
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
      have heq0 := hαβ r hr ⟨0, by omega⟩
      have heq1 := hαβ r hr ⟨1, by omega⟩
      rw [h0, zero_mul, add_zero] at heq0 heq1
      exact h01 (framed_arc_coords_injective (by omega) hv hfr hr
        (inv_injective (heq0.trans heq1.symm)))
    -- Define homogeneous parameters (u_i, w_i):
    -- i < k: (a_i, 1); i = k: (1, 0); i ≥ k + 1: (α_i, β_i)!
    let u : Fin m → K := fun i =>
      if h1 : i.val < k then a ⟨i.val, h1⟩
      else if i.val = k then 1
      else α i
    let w : Fin m → K := fun i =>
      if h1 : i.val < k then 1
      else if i.val = k then 0
      else β i
    -- Prove projective distinctness u i * w j - u j * w i ≠ 0!
    have hpd : ∀ i j : Fin m, i ≠ j → u i * w j - u j * w i ≠ 0 := by
      intro i j hij
      by_cases hi1 : i.val < k <;> by_cases hj1 : j.val < k
      · simp only [u, w, hi1, hj1, ↓reduceDIte, mul_one]
        exact sub_ne_zero.mpr (ha_inj.ne (by
          intro h; apply hij; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
      · by_cases hj2 : j.val = k
        · simp [u, w, hi1, hj1, hj2]
        · have hj3 : k + 1 ≤ j.val := by omega
          simp only [u, w, hi1, hj1, hj2, ↓reduceDIte, ↓reduceIte, mul_one]
          intro h0
          have hvj := framed_arc_coords_ne_zero (by omega) hv hfr hj3 ⟨i.val, hi1⟩
          have hinv := hαβ j hj3 ⟨i.val, hi1⟩
          apply inv_ne_zero hvj
          rw [hinv]
          have : a ⟨i.val, hi1⟩ * β j - α j = 0 := h0
          simp only [a] at this
          linear_combination -this
      · by_cases hi2 : i.val = k
        · simp [u, w, hi1, hi2, hj1]
        · have hi3 : k + 1 ≤ i.val := by omega
          simp only [u, w, hi1, hi2, hj1, ↓reduceDIte, ↓reduceIte, mul_one]
          intro h0
          have hvi := framed_arc_coords_ne_zero (by omega) hv hfr hi3 ⟨j.val, hj1⟩
          have hinv := hαβ i hi3 ⟨j.val, hj1⟩
          apply inv_ne_zero hvi
          rw [hinv]
          have : α i - a ⟨j.val, hj1⟩ * β i = 0 := h0
          simp only [a] at this
          linear_combination this
      · by_cases hi2 : i.val = k <;> by_cases hj2 : j.val = k
        · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
        · have hj3 : k + 1 ≤ j.val := by omega
          simp [u, w, hi1, hi2, hj1, hj2, hβ_ne j hj3]
        · have hi3 : k + 1 ≤ i.val := by omega
          simp [u, w, hi1, hi2, hj1, hj2, hβ_ne i hi3]
        · have hi3 : k + 1 ≤ i.val := by omega
          have hj3 : k + 1 ≤ j.val := by omega
          simp only [u, w, hi1, hi2, hj1, hj2, ↓reduceDIte, ↓reduceIte]
          intro h0
          -- If α i * β j = α j * β i, then v i and v j are proportional!
          have hprop : v i = (β j * (β i)⁻¹) • v j := by
            funext c
            simp only [Pi.smul_apply, smul_eq_mul]
            have hvi := framed_arc_coords_ne_zero (by omega) hv hfr hi3 c
            have hvj := framed_arc_coords_ne_zero (by omega) hv hfr hj3 c
            have hbi := hβ_ne i hi3
            have hbj := hβ_ne j hj3
            have h1 := hαβ i hi3 c
            have h2 := hαβ j hj3 c
            apply inv_injective
            rw [mul_inv, mul_inv, inv_inv, h1, h2]
            field_simp [hbi, hbj]
            linear_combination h0
          exact framed_arc_not_proportional hk (by omega) hv hij (β j * (β i)⁻¹) hprop
    -- Use P = (lagrangeMat a)⁻¹!
    let L : Matrix (Fin k) (Fin k) K := lagrangeMat a
    have hLdet : L.det ≠ 0 := lagrangeMat_det_ne_zero (by omega) ha_inj
    have hLu : IsUnit L.det := isUnit_iff_ne_zero.mpr hLdet
    have hLinv_det : L⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hLdet
    -- Scale each v i so that s i • v i = L.mulVec (homMomentVec k (u i) (w i))!
    let s : Fin m → K := fun i =>
      if h1 : i.val < k then ∏ l ∈ Finset.univ.erase ⟨i.val, h1⟩, (a ⟨i.val, h1⟩ - a l)
      else if i.val = k then 1
      else ∏ l : Fin k, (α i + β i * y l)
    have hs : ∀ i : Fin m, s i ≠ 0 := by
      intro i
      by_cases h1 : i.val < k
      · simp only [s, h1, ↓reduceDIte]
        refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
        exact sub_ne_zero.mpr (ha_inj.ne (Finset.mem_erase.mp hl).1.symm)
      · by_cases h2 : i.val = k
        · simp [s, h1, h2]
        · have h3 : k + 1 ≤ i.val := by omega
          simp only [s, h1, h2, ↓reduceDIte, ↓reduceIte]
          refine Finset.prod_ne_zero_iff.mpr fun l _ => ?_
          rw [← hαβ i h3 l]
          exact inv_ne_zero (framed_arc_coords_ne_zero (by omega) hv hfr h3 l)
    refine ⟨L⁻¹, s, u, w, hLinv_det, hs, hpd, fun i => ?_⟩
    -- Equivalent to s i • v i = L.mulVec (homMomentVec k (u i) (w i))
    have htarget : s i • v i = L.mulVec (homMomentVec k (u i) (w i)) := by
      rw [lagrangeMat_mulVec_homMomentVec (by omega) a (u i) (w i)]
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h1 : i.val < k
      · have hi_eq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
        have hv_i : v i = Pi.single ⟨i.val, h1⟩ (1 : K) := hfr.1 ⟨i.val, h1⟩
        simp only [s, u, w, h1, ↓reduceDIte, hv_i, Pi.single_apply, mul_one]
        by_cases hj : j = ⟨i.val, h1⟩
        · subst hj; simp
        · rw [if_neg hj, mul_zero]
          symm
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) (sub_self _)
      · by_cases h2 : i.val = k
        · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext h2
          rw [hi_eq, hfr.2]
          simp [s, u, w, h1, h2]
        · have h3 : k + 1 ≤ i.val := by omega
          simp only [s, u, w, h1, h2, ↓reduceDIte, ↓reduceIte]
          have hfac : ∀ l : Fin k, α i - a l * β i = α i + β i * y l := by
            intro l; simp only [a]; ring
          simp only [hfac]
          have hsplit := (Finset.mul_prod_erase Finset.univ (fun l : Fin k => α i + β i * y l)
            (Finset.mem_univ j)).symm
          rw [hsplit, ← hαβ i h3 j]
          have hvij := framed_arc_coords_ne_zero (by omega) hv hfr h3 j
          field_simp [hvij]
    calc s i • L⁻¹.mulVec (v i)
        = L⁻¹.mulVec (s i • v i) := by rw [Matrix.mulVec_smul]
      _ = L⁻¹.mulVec (L.mulVec (homMomentVec k (u i) (w i))) := by rw [htarget]
      _ = homMomentVec k (u i) (w i) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLu, Matrix.one_mulVec]

/-- Exact equivalence between `LiesOnConic` (from `FanSystemConicRigidity`) and `LiesOnNRC` for
6-arcs in `PG(2, K)`. -/
theorem liesOnConic_iff_liesOnNRC {v : Fin 6 → Fin 3 → K} (hv : IsArc v) :
    TruthMines.FanSystemConicRigidity.LiesOnConic v ↔ LiesOnNRC v := by
  obtain ⟨P, s, hP, hs, hfr⟩ := exists_standard_frame (by omega : 3 + 1 ≤ 6) hv
  set v' : Fin 6 → Fin 3 → K := fun i => s i • P.mulVec (v i)
  have hv' : IsArc v' := isArc_transform hP hs hv
  rw [← TruthMines.FanSystemConicRigidity.liesOnConic_transform hP hs,
    ← liesOnNRC_transform_iff hP hs]
  -- Normalize points 4 and 5 so coordinate 0 is 1 (matching framed6 a b c d).
  have h40 := framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) hv' hfr (by decide : 4 ≤ (4 : Fin 6).val) 0
  have h50 := framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) hv' hfr (by decide : 4 ≤ (5 : Fin 6).val) 0
  let t : Fin 6 → K := fun i => if i = 4 then (v' 4 0)⁻¹ else if i = 5 then (v' 5 0)⁻¹ else 1
  have ht : ∀ i : Fin 6, t i ≠ 0 := by
    intro i; fin_cases i <;> simp [t, h40, h50]
  let a : K := v' 4 1 * (v' 4 0)⁻¹
  let b : K := v' 4 2 * (v' 4 0)⁻¹
  let c : K := v' 5 1 * (v' 5 0)⁻¹
  let d : K := v' 5 2 * (v' 5 0)⁻¹
  have hfeq : (fun i => t i • (1 : Matrix (Fin 3) (Fin 3) K).mulVec (v' i)) =
      TruthMines.FanSystemConicRigidity.framed6 a b c d := by
    funext i m
    fin_cases i
    · have h0 : v' 0 = Pi.single 0 (1 : K) := hfr.1 0
      fin_cases m <;> simp [t, h0, TruthMines.FanSystemConicRigidity.framed6]
    · have h1 : v' 1 = Pi.single 1 (1 : K) := hfr.1 1
      fin_cases m <;> simp [t, h1, TruthMines.FanSystemConicRigidity.framed6]
    · have h2 : v' 2 = Pi.single 2 (1 : K) := hfr.1 2
      fin_cases m <;> simp [t, h2, TruthMines.FanSystemConicRigidity.framed6]
    · have h3 : v' 3 = fun _ => 1 := hfr.2
      fin_cases m <;> simp [t, h3, TruthMines.FanSystemConicRigidity.framed6]
    · fin_cases m <;> simp [t, a, b, TruthMines.FanSystemConicRigidity.framed6, inv_mul_cancel₀ h40, mul_comm]
    · fin_cases m <;> simp [t, c, d, TruthMines.FanSystemConicRigidity.framed6, inv_mul_cancel₀ h50, mul_comm]
  rw [← TruthMines.FanSystemConicRigidity.liesOnConic_transform (P := (1 : Matrix (Fin 3) (Fin 3) K)) (by simp) ht,
    ← liesOnNRC_transform_iff (P := (1 : Matrix (Fin 3) (Fin 3) K)) (by simp) ht, hfeq]
  have hfr_f6 : IsFramed (by omega : 3 + 1 ≤ 6) (TruthMines.FanSystemConicRigidity.framed6 a b c d) := by
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> funext m <;> fin_cases m <;> simp [TruthMines.FanSystemConicRigidity.framed6]
    · funext m; fin_cases m <;> simp [TruthMines.FanSystemConicRigidity.framed6]
  have harc_f6 : IsArc (TruthMines.FanSystemConicRigidity.framed6 a b c d) := by
    rw [← hfeq]; exact isArc_transform (by simp) ht hv'
  have harc6_f6 : TruthMines.FanSystemConicRigidity.IsArc6 (TruthMines.FanSystemConicRigidity.framed6 a b c d) :=
    isArc_iff_isArc6.mp harc_f6
  rw [TruthMines.FanSystemConicRigidity.framed6_liesOnConic_iff_det_eq_zero harc6_f6,
    framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) harc_f6 hfr_f6]
  have ha0 : a ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val) 1
  have hb0 : b ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val) 2
  have hc0 : c ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (5 : Fin 6).val) 1
  have hd0 : d ≠ 0 := by
    simpa [TruthMines.FanSystemConicRigidity.framed6] using
      framed_arc_coords_ne_zero (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (5 : Fin 6).val) 2
  have ha1 : a ≠ 1 := by
    intro h
    have := framed_arc_coords_injective (by omega : 3 + 1 ≤ 6) harc_f6 hfr_f6 (by decide : 4 ≤ (4 : Fin 6).val)
      (show TruthMines.FanSystemConicRigidity.framed6 a b c d 4 1 =
        TruthMines.FanSystemConicRigidity.framed6 a b c d 4 0 by simpa [TruthMines.FanSystemConicRigidity.framed6] using h)
    exact absurd this (by decide)
  constructor
  · intro hdet r hr
    have hr45 : r = 4 ∨ r = 5 := by fin_cases r <;> simp at hr ⊢
    rcases hr45 with rfl | rfl
    · exact ⟨0, 1, fun j => by simp⟩
    · have ha1' : a⁻¹ - 1 ≠ 0 := by
        intro h0
        apply ha1
        have : a⁻¹ = 1 := sub_eq_zero.mp h0
        exact inv_injective (by simpa using this)
      let β : K := (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹
      let α : K := 1 - β
      refine ⟨α, β, fun j => ?_⟩
      fin_cases j
      · simp [TruthMines.FanSystemConicRigidity.framed6, α]
      · simp only [TruthMines.FanSystemConicRigidity.framed6, Matrix.cons_val_one, Matrix.head_cons,
          α, β]
        have : (1 - (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹) + (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * a⁻¹ = c⁻¹ := by
          have : (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (a⁻¹ - 1) = c⁻¹ - 1 := by
            rw [mul_assoc, inv_mul_cancel₀ ha1', mul_one]
          linear_combination this
        exact this.symm
      · change d⁻¹ = α + β * b⁻¹
        simp only [TruthMines.FanSystemConicRigidity.framedConicDet] at hdet
        have hstep : (d⁻¹ - 1) * (a⁻¹ - 1) = (c⁻¹ - 1) * (b⁻¹ - 1) := by
          have h1 : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) =
              a * d * (b - 1) * (c - 1) - b * c * (a - 1) * (d - 1) := by
            field_simp [ha0, hb0, hc0, hd0]; ring
          rw [hdet] at h1
          have habcd : a * b * c * d ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0
          exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left habcd)).symm
        have hstep2 : d⁻¹ - 1 = (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (b⁻¹ - 1) := by
          calc d⁻¹ - 1 = ((d⁻¹ - 1) * (a⁻¹ - 1)) * (a⁻¹ - 1)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ ha1', mul_one]
            _ = (c⁻¹ - 1) * (b⁻¹ - 1) * (a⁻¹ - 1)⁻¹ := by rw [hstep]
            _ = (c⁻¹ - 1) * (a⁻¹ - 1)⁻¹ * (b⁻¹ - 1) := by ring
        dsimp only [α, β]
        linear_combination hstep2
  · intro hcoll
    obtain ⟨α, β, h5⟩ := hcoll 5 (by decide)
    have h50' : (1 : K) = α + β := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 0
    have h51' : c⁻¹ = α + β * a⁻¹ := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 1
    have h52' : d⁻¹ = α + β * b⁻¹ := by
      simpa [TruthMines.FanSystemConicRigidity.framed6] using h5 2
    have hmul : (c⁻¹ - 1) * (b⁻¹ - 1) = (d⁻¹ - 1) * (a⁻¹ - 1) := by
      linear_combination (b⁻¹ - 1) * (h51' - h50') - (a⁻¹ - 1) * (h52' - h50')
    simp only [TruthMines.FanSystemConicRigidity.framedConicDet]
    have hclear : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) = 0 := by
      rw [sub_eq_zero.mpr hmul, mul_zero]
    have hident : (a * b * c * d) * ((c⁻¹ - 1) * (b⁻¹ - 1) - (d⁻¹ - 1) * (a⁻¹ - 1)) =
        a * d * (b - 1) * (c - 1) - b * c * (a - 1) * (d - 1) := by
      field_simp [ha0, hb0, hc0, hd0]
      ring
    rw [← hident]
    exact hclear

/-- **All-Dimension NRC Gluing Lemma.**
Over any field `K`, for any `k ≥ 4` and `m ≥ k + 2`, if an `m`-arc `v` in `PG(k - 1, K)` has two
distinct points `x₁ ≠ x₂` whose projections `projectFrom v x₁` and `projectFrom v x₂` both lie on
NRCs in `PG(k - 2, K)`, then `v` itself lies on an NRC in `PG(k - 1, K)`. -/
theorem nrc_gluing_of_two_projections {m k : ℕ} (hk : 3 ≤ k) (hkm : k + 2 ≤ m)
    {v : Fin (m + 1) → Fin (k + 1) → K} (hv : IsArc v)
    {x₁ x₂ : Fin (m + 1)} (hx : x₁ ≠ x₂)
    (h1 : LiesOnNRC (projectFrom v x₁)) (h2 : LiesOnNRC (projectFrom v x₂)) :
    LiesOnNRC v := by
  -- Permute indices so x₁ moves to 0 and x₂ moves to 1.
  let e1 : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 x₁
  let x₂' : Fin (m + 1) := e1.symm x₂
  have hx₂'0 : x₂' ≠ 0 := by
    intro h0
    apply hx
    have := congrArg e1 h0
    simpa [x₂', e1] using this.symm
  let e2 : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap ⟨1, by omega⟩ x₂'
  let e : Fin (m + 1) ≃ Fin (m + 1) := e2.trans e1
  let v₀ : Fin (m + 1) → Fin (k + 1) → K := fun i => v (e i)
  have hv₀ : IsArc v₀ := isArc_comp_equiv hv e
  have he0 : e 0 = x₁ := by
    have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    simp [e, e2, e1, Equiv.swap_apply_of_ne_of_ne h01 hx₂'0.symm]
  have he1 : e ⟨1, by omega⟩ = x₂ := by simp [e, e2, x₂']
  -- Projecting v₀ from 0 (resp. 1) is an index permutation of projecting v from x₁ (resp. x₂).
  have hproj_perm : ∀ (y : Fin (m + 1)), LiesOnNRC (projectFrom v (e y)) →
      LiesOnNRC (projectFrom v₀ y) := by
    intro y hpy
    obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (Nat.succ_pos k) (by omega) hv₀ y
    have hc₀' : v (e y) c₀ ≠ 0 := hc₀
    rw [liesOnNRC_projectFrom_iff_elimCoord hc₀]
    rw [liesOnNRC_projectFrom_iff_elimCoord hc₀'] at hpy
    -- Build the bijection f : Fin m ≃ Fin m such that e (y.succAbove i) = (e y).succAbove (f i).
    have hne : ∀ i : Fin m, e (y.succAbove i) ≠ e y :=
      fun i => e.injective.ne (Fin.succAbove_ne y i)
    let f : Fin m → Fin m := fun i => Classical.choose (Fin.exists_succAbove_eq (hne i))
    have hf_spec : ∀ i : Fin m, (e y).succAbove (f i) = e (y.succAbove i) :=
      fun i => Classical.choose_spec (Fin.exists_succAbove_eq (hne i))
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1' := congrArg (e y).succAbove hab
      rw [hf_spec a, hf_spec b] at h1'
      exact Fin.succAbove_right_injective (e.injective h1')
    have hfn : (fun i : Fin m => elimCoord (v₀ y) c₀ (v₀ (y.succAbove i))) =
        fun i : Fin m => elimCoord (v (e y)) c₀ (v ((e y).succAbove (f i))) := by
      funext i; simp only [v₀, hf_spec]
    rw [hfn]
    exact liesOnNRC_comp_emb hpy ⟨f, hf_inj⟩
  have hp0 : LiesOnNRC (projectFrom v₀ 0) := hproj_perm 0 (by rwa [he0])
  have hp1 : LiesOnNRC (projectFrom v₀ ⟨1, by omega⟩) := hproj_perm ⟨1, by omega⟩ (by rwa [he1])
  -- Put v₀ into standard projective frame!
  obtain ⟨P, s, hP, hs, hfr⟩ := exists_standard_frame (by omega : (k + 1) + 1 ≤ m + 1) hv₀
  set v' : Fin (m + 1) → Fin (k + 1) → K := fun i => s i • P.mulVec (v₀ i)
  have hv' : IsArc v' := isArc_transform hP hs hv₀
  have hp0' : LiesOnNRC (projectFrom v' 0) :=
    (liesOnNRC_projectFrom_transform_iff hP hs (by omega) hv₀ 0).mpr hp0
  have hp1' : LiesOnNRC (projectFrom v' ⟨1, by omega⟩) :=
    (liesOnNRC_projectFrom_transform_iff hP hs (by omega) hv₀ ⟨1, by omega⟩).mpr hp1
  -- Suffices to show LiesOnNRC v'!
  suffices hgoal : LiesOnNRC v' by
    have hv₀_nrc : LiesOnNRC v₀ := (liesOnNRC_transform_iff hP hs).mp hgoal
    have hback : v = fun i => v₀ (e.symm i) := by funext i; simp [v₀]
    rw [hback]
    exact liesOnNRC_comp_equiv hv₀_nrc e.symm
  -- Projection from 0 = e_0 simply drops coordinate 0!
  have h0_coord : v' 0 0 ≠ 0 := by
    have h0 : v' 0 = Pi.single 0 (1 : K) := hfr.1 0
    simp [h0]
  have h1_coord : v' ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
    have h1' : v' ⟨1, by omega⟩ = Pi.single ⟨1, by omega⟩ (1 : K) := hfr.1 ⟨1, by omega⟩
    simp [h1']
  rw [liesOnNRC_projectFrom_iff_elimCoord h0_coord] at hp0'
  rw [liesOnNRC_projectFrom_iff_elimCoord h1_coord] at hp1'
  let w0 : Fin m → Fin k → K := fun i j => v' i.succ j.succ
  let w1 : Fin m → Fin k → K := fun i j =>
    v' ((⟨1, by omega⟩ : Fin (m + 1)).succAbove i) ((⟨1, by omega⟩ : Fin (k + 1)).succAbove j)
  have hw0_eq : (fun i : Fin m => elimCoord (v' 0) 0 (v' ((0 : Fin (m + 1)).succAbove i))) = w0 := by
    funext i j
    have h0 : v' 0 = Pi.single 0 (1 : K) := hfr.1 0
    rw [h0, elimCoord_stdBasis_zero]
    simp only [Fin.succAbove_zero, w0]
  have hw1_eq : (fun i : Fin m => elimCoord (v' ⟨1, by omega⟩) ⟨1, by omega⟩
      (v' ((⟨1, by omega⟩ : Fin (m + 1)).succAbove i))) = w1 := by
    funext i j
    have h1' : v' ⟨1, by omega⟩ = Pi.single ⟨1, by omega⟩ (1 : K) := hfr.1 ⟨1, by omega⟩
    rw [h1']
    simp only [elimCoord, Pi.single_apply, ↓reduceIte,
      Fin.succAbove_ne (⟨1, by omega⟩ : Fin (k + 1)) j, mul_zero, sub_zero, w1]
  rw [hw0_eq] at hp0'
  rw [hw1_eq] at hp1'
  have hw0_arc : IsArc w0 := by rw [← hw0_eq]; exact isArc_elimCoord hv' h0_coord
  have hw1_arc : IsArc w1 := by rw [← hw1_eq]; exact isArc_elimCoord hv' h1_coord
  -- Both w0 and w1 are ALREADY in standard projective frame in PG(k - 1, K)!
  have hw0_fr : IsFramed (by omega : k + 1 ≤ m) w0 := by
    refine ⟨fun j => ?_, ?_⟩
    · funext c
      have h := hfr.1 j.succ
      simp only [w0]
      change v' ⟨j.succ.val, by omega⟩ c.succ = (Pi.single j (1 : K) : Fin k → K) c
      rw [h]
      simp [Pi.single_apply, Fin.succ_inj]
    · funext c
      simp only [w0]
      change v' ⟨k + 1, by omega⟩ c.succ = 1
      rw [hfr.2]
  have hw1_fr : IsFramed (by omega : k + 1 ≤ m) w1 := by
    refine ⟨fun j => ?_, ?_⟩
    · funext c
      simp only [w1]
      have hidx : (⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨j.val, by omega⟩ =
          ⟨((⟨1, by omega⟩ : Fin (k + 1)).succAbove j).val, by omega⟩ := by
        apply Fin.ext
        by_cases hj : j.val = 0
        · have hlt1 : (⟨j.val, by omega⟩ : Fin m).castSucc < (⟨1, by omega⟩ : Fin (m + 1)) := by
            simp [Fin.lt_def]; omega
          have hlt2 : j.castSucc < (⟨1, by omega⟩ : Fin (k + 1)) := by
            simp [Fin.lt_def]; omega
          have heq1 := Fin.succAbove_of_castSucc_lt _ _ hlt1
          have heq2 := Fin.succAbove_of_castSucc_lt _ _ hlt2
          simp [heq1, heq2]
        · have hle1 : (⟨1, by omega⟩ : Fin (m + 1)) ≤ (⟨j.val, by omega⟩ : Fin m).castSucc := by
            simp [Fin.le_def]; omega
          have hle2 : (⟨1, by omega⟩ : Fin (k + 1)) ≤ j.castSucc := by
            simp [Fin.le_def]; omega
          have heq1 := Fin.succAbove_of_le_castSucc _ _ hle1
          have heq2 := Fin.succAbove_of_le_castSucc _ _ hle2
          simp [heq1, heq2]
      rw [hidx, hfr.1 ((⟨1, by omega⟩ : Fin (k + 1)).succAbove j)]
      simp only [Pi.single_apply]
      by_cases hcj : c = j
      · subst hcj; simp
      · rw [if_neg hcj, if_neg (fun h => hcj (Fin.succAbove_right_injective h))]
    · funext c
      simp only [w1]
      have hidx : (⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
        have hle : (⟨1, by omega⟩ : Fin (m + 1)) ≤ (⟨k, by omega⟩ : Fin m).castSucc := by
          simp [Fin.le_def]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        rfl
      rw [hidx, hfr.2]
  -- Apply Cremona collinearity to w0 and w1!
  rw [framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) hw0_arc hw0_fr] at hp0'
  rw [framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) hw1_arc hw1_fr] at hp1'
  rw [framed_liesOnNRC_iff_cremona_collinear (by omega) (by omega) hv' hfr]
  intro r hr
  -- Note r ≥ k + 2 ≥ 5, so r = r'.succ = succAbove 1 r' for r' = ⟨r - 1, _⟩ ≥ k + 1!
  let r' : Fin m := ⟨r.val - 1, by omega⟩
  have hr' : k + 1 ≤ r'.val := by dsimp [r']; omega
  have hr0 : r'.succ = r := Fin.ext (by dsimp [r']; omega)
  have hr1 : (⟨1, by omega⟩ : Fin (m + 1)).succAbove r' = r := by
    have hle : (⟨1, by omega⟩ : Fin (m + 1)) ≤ r'.castSucc := by
      simp [Fin.le_def, r']; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact hr0
  have hk0 : (⟨k + 1, by omega⟩ : Fin m).succ = ⟨k + 2, by omega⟩ := Fin.ext rfl
  have hk1 : (⟨1, by omega⟩ : Fin (m + 1)).succAbove ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ := by
    have hle : (⟨1, by omega⟩ : Fin (m + 1)) ≤ (⟨k + 1, by omega⟩ : Fin m).castSucc := by
      simp [Fin.le_def]
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact hk0
  obtain ⟨α₀, β₀, hcol0⟩ := hp0' r' hr'
  obtain ⟨α₁, β₁, hcol1⟩ := hp1' r' hr'
  -- Since k + 1 ≥ 4, indices 2 and 3 lie in the overlap {j : j ≠ 0 ∧ j ≠ 1}!
  have heq_j0 : ∀ j : Fin (k + 1), j ≠ 0 →
      (v' r j)⁻¹ = α₀ + β₀ * (v' ⟨k + 2, by omega⟩ j)⁻¹ := by
    intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    have h := hcol0 j'
    simpa only [w0, hr0, hk0] using h
  have heq_j1 : ∀ j : Fin (k + 1), j ≠ ⟨1, by omega⟩ →
      (v' r j)⁻¹ = α₁ + β₁ * (v' ⟨k + 2, by omega⟩ j)⁻¹ := by
    intro j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    have h := hcol1 j'
    simpa only [w1, hr1, hk1] using h
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  let j₃ : Fin (k + 1) := ⟨3, by omega⟩
  have hj₂0 : j₂ ≠ 0 := by intro h; simp [Fin.ext_iff, j₂] at h
  have hj₃0 : j₃ ≠ 0 := by intro h; simp [Fin.ext_iff, j₃] at h
  have hj₂1 : j₂ ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff, j₂] at h
  have hj₃1 : j₃ ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff, j₃] at h
  have hj₂₃ : j₂ ≠ j₃ := by intro h; simp [Fin.ext_iff, j₂, j₃] at h
  have hy_ne : (v' ⟨k + 2, by omega⟩ j₂)⁻¹ ≠ (v' ⟨k + 2, by omega⟩ j₃)⁻¹ := by
    intro heq
    exact hj₂₃ (framed_arc_coords_injective (by omega) hv' hfr (le_refl _) (inv_injective heq))
  have h2_eq : α₀ + β₀ * (v' ⟨k + 2, by omega⟩ j₂)⁻¹ = α₁ + β₁ * (v' ⟨k + 2, by omega⟩ j₂)⁻¹ :=
    (heq_j0 j₂ hj₂0).symm.trans (heq_j1 j₂ hj₂1)
  have h3_eq : α₀ + β₀ * (v' ⟨k + 2, by omega⟩ j₃)⁻¹ = α₁ + β₁ * (v' ⟨k + 2, by omega⟩ j₃)⁻¹ :=
    (heq_j0 j₃ hj₃0).symm.trans (heq_j1 j₃ hj₃1)
  have hβ_eq : β₀ = β₁ := by
    have hmul : (β₀ - β₁) * ((v' ⟨k + 2, by omega⟩ j₂)⁻¹ - (v' ⟨k + 2, by omega⟩ j₃)⁻¹) = 0 := by
      linear_combination h2_eq - h3_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hy_ne))
  have hα_eq : α₀ = α₁ := by
    linear_combination h2_eq - (v' ⟨k + 2, by omega⟩ j₂)⁻¹ * hβ_eq
  refine ⟨α₀, β₀, fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj
    have h01 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    rw [hα_eq, hβ_eq]
    exact heq_j1 0 h01
  · exact heq_j0 j hj

end NormalRationalCurves

end TruthMines.ArcMatrixKernelRigidity
