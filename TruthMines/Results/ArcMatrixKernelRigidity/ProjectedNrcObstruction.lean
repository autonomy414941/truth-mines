module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import TruthMines.Results.ArcMatrixKernelRigidity.ArcAndNrc
public import TruthMines.Results.ArcMatrixKernelRigidity.ChowdhuryMatrix
public import TruthMines.Results.ArcMatrixKernelRigidity.H4StarFiveRigidity

/-!
# Projected-NRC Obstruction and Unconditional Refutation of Conjecture D(j)

This module constructs the monomial projected normal rational curve
`projCurve k t i = (1, t_i, t_i^2, ..., t_i^{k-2}, t_i^k)` in `PG(k - 1, K)` (obtained by
projecting a degree-`k` rational normal curve in `PG(k, K)` from the coordinate point `e_{k-1}`)
and proves three main theorems:

1. **Universal Characteristic-`p` Kernel Obstruction** (`projCurve_chowdhury_kernel_nonzero`):
   Over any field `K` of prime characteristic `p`, for any `r, e` with `2 * e + 1 ≤ r + 2` and
   `m ≥ (r + 1) + (p - 1) * (2 * e + 1)`, if `projCurve (r + 2) t` is an `m`-arc in
   `PG(r + 1, K)`, then Chowdhury's lifted matrix `M_v^{↑e}` admits a **nonzero** left-kernel
   vector. The construction uses a pure combinatorial assignment-sum kernel `assignSum` at the
   sharp threshold `m₀ = (r + 1) + (p - 1) * (2 * e + 1)`, proved nonzero via Lagrange-basis
   factorization and greedy root-avoidance, and lifted to all `m ≥ m₀` by the Universal
   Zero-Extension Theorem.

2. **All-Characteristic Non-NRC Rigidity** (`projCurve_no_nrc_subarc`):
   Over **any** field `K` (including characteristic `2`), for any `k ≥ 4`, no `(k + 3)`-subarc of
   `projCurve k t` lies on a normal rational curve (`¬ LiesOnNRC`). Thus `projCurve k t` contains
   no NRC subarc of size `k + 3` at all, even though it produces a full-dimensional left-kernel
   obstruction in `M_v^{↑e}`.

3. **Unconditional Refutation of Conjecture D(j) at `j = 3` and MDS Slope Barrier**:
   - `disproof_of_nrc_defect_stratification_j3`: exhibits an explicit `12`-arc in
     `PG(6, GaloisField 3 12)` (`k = 7, e = 1, m = 12 = 2k - 3 + e`, `j = 3`) whose Chowdhury
     matrix `M_v^{↑1}` has a nonzero left kernel, yet **no** `10`-subarc lies on an NRC —
     unconditionally refuting the NRC-defect stratification conjecture D(3) (`m - (j - 1) = 10`).
   - `projected_nrc_mds_slope_barrier`: at `m = q + 2` and `2k + e = q + 5`, the inequality
     `(4p - 5) k ≥ (2p - 3) q + 11p - 14` implies the two numerical hypotheses of
     `projCurve_chowdhury_kernel_nonzero`. Applying the kernel theorem also requires an arc
     of the form `projCurve k t` over a characteristic-`p` field with `q + 2` distinct nodes.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix Polynomial

section ProjectedNrcDeterminant

variable {K : Type*} [Field K]

/-- Monomial projected normal rational curve `v(t_i) = (1, t_i, ..., t_i^{k-2}, t_i^k)` in
`PG(k - 1, K)` (missing the degree `k - 1` coordinate). -/
def projCurve {m : ℕ} (k : ℕ) (t : Fin m → K) (i : Fin m) (j : Fin k) : K :=
  if j.val + 1 < k then (t i) ^ j.val else (t i) ^ k

/-- Degree, leading coefficient, and sub-leading coefficient of `∏_{i ∈ S} (X - a_i)`. -/
theorem coeff_prod_X_sub_C_pred {ι : Type*} [DecidableEq ι] (a : ι → K) (S : Finset ι) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (a i))).natDegree ≤ S.card ∧
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (a i))).coeff S.card = 1 ∧
    (S.Nonempty →
      (∏ i ∈ S, (Polynomial.X - Polynomial.C (a i))).coeff (S.card - 1) = -∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun h => (Finset.not_nonempty_empty h).elim⟩
  | insert x S hx ih =>
    obtain ⟨hdeg, hlead, hpred⟩ := ih
    set P : K[X] := ∏ i ∈ S, (Polynomial.X - Polynomial.C (a i))
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    have hmul : (Polynomial.X - Polynomial.C (a x)) * P =
        Polynomial.X * P - Polynomial.C (a x) * P := by ring
    have hdeg_ins : ((Polynomial.X - Polynomial.C (a x)) * P).natDegree ≤ S.card + 1 := by
      calc ((Polynomial.X - Polynomial.C (a x)) * P).natDegree
          ≤ (Polynomial.X - Polynomial.C (a x)).natDegree + P.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + S.card := Nat.add_le_add (Polynomial.natDegree_X_sub_C (a x)).le hdeg
        _ = S.card + 1 := Nat.add_comm 1 S.card
    have hP_hi : P.coeff (S.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hlead_ins : ((Polynomial.X - Polynomial.C (a x)) * P).coeff (S.card + 1) = 1 := by
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        hlead, hP_hi, mul_zero, sub_zero]
    refine ⟨hdeg_ins, hlead_ins, fun _ => ?_⟩
    rw [Nat.add_sub_cancel, Finset.sum_insert hx, hmul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, hlead, mul_one]
    by_cases hS : S.Nonempty
    · have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hS
      have hcard_eq : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hSpos).symm
      have hX : (Polynomial.X * P).coeff ((S.card - 1) + 1) = P.coeff (S.card - 1) :=
        Polynomial.coeff_X_mul P (S.card - 1)
      rw [← hcard_eq] at hX
      rw [hX, hpred hS]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp [P]

/-- **Schur–Vandermonde determinant for `projCurve`**:
for `k ≥ 2`, `det(projCurve k t (idx r)) = (∏_{r < s} (t (idx s) - t (idx r))) * ∑ r, t (idx r)`. -/
theorem det_projCurve {m k : ℕ} (hk : 2 ≤ k) (t : Fin m → K) (idx : Fin k → Fin m) :
    (Matrix.of fun r : Fin k => projCurve k t (idx r)).det =
      (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r))) * ∑ r : Fin k, t (idx r) := by
  -- Build the `(k + 1) × (k + 1)` Vandermonde matrix over `K[X]` with last node `X`.
  let w : Fin (k + 1) → K[X] := Fin.snoc (fun r : Fin k => Polynomial.C (t (idx r))) Polynomial.X
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] := Matrix.vandermonde w
  -- Way 1: Vandermonde factorization of `M.det`.
  have hway1 : M.det =
      Polynomial.C (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r))) *
        ∏ r : Fin k, (Polynomial.X - Polynomial.C (t (idx r))) := by
    rw [Matrix.det_vandermonde w, Fin.prod_univ_castSucc]
    have hlast : ∏ b ∈ Finset.Ioi (Fin.last k), (w b - w (Fin.last k)) = 1 := by
      have hempty : Finset.Ioi (Fin.last k) = ∅ := by
        ext x; simp [Finset.mem_Ioi, not_lt.mpr (Fin.le_last x)]
      rw [hempty, Finset.prod_empty]
    rw [hlast, mul_one]
    have hinner : ∀ r : Fin k,
        ∏ b ∈ Finset.Ioi r.castSucc, (w b - w r.castSucc) =
          (Polynomial.X - Polynomial.C (t (idx r))) *
            Polynomial.C (∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r))) := by
      intro r
      have hIoi : Finset.Ioi r.castSucc =
          insert (Fin.last k) ((Finset.Ioi r).map (Fin.castSuccEmb)) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hx
          by_cases hxl : x = Fin.last k
          · exact Or.inl hxl
          · right
            obtain ⟨s, rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
            exact ⟨s, Fin.castSucc_lt_castSucc_iff.mp hx, rfl⟩
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact Fin.castSucc_lt_last r
          · exact Fin.castSucc_lt_castSucc_iff.mpr hs
      have hnot : Fin.last k ∉ (Finset.Ioi r).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro s _ h; exact Fin.castSucc_ne_last s h
      rw [hIoi, Finset.prod_insert hnot, Finset.prod_map]
      simp only [w, Fin.snoc_last, Fin.castSuccEmb_apply, Fin.snoc_castSucc, map_prod, map_sub]
    rw [Finset.prod_congr rfl fun r _ => hinner r, Finset.prod_mul_distrib, ← map_prod, mul_comm]
  have hcoeff1 : M.det.coeff (k - 1) =
      -((∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r))) * ∑ r : Fin k, t (idx r)) := by
    rw [hway1, Polynomial.coeff_C_mul]
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    have hpred := (coeff_prod_X_sub_C_pred (fun r : Fin k => t (idx r)) Finset.univ).2.2 hne
    rw [Finset.card_univ, Fintype.card_fin] at hpred
    rw [hpred]
    ring
  -- Way 2: Laplace expansion of `M.det` along the last row `Fin.last k`.
  have hcoeff2 : M.det.coeff (k - 1) =
      -(Matrix.of fun r : Fin k => projCurve k t (idx r)).det := by
    rw [Matrix.det_succ_row M (Fin.last k), Polynomial.finsetSum_coeff]
    let c₀ : Fin (k + 1) := ⟨k - 1, by omega⟩
    have hterm : ∀ c : Fin (k + 1),
        (((-1 : K[X]) ^ ((Fin.last k : ℕ) + (c : ℕ)) * M (Fin.last k) c *
          (M.submatrix (Fin.last k).succAbove c.succAbove).det).coeff (k - 1)) =
        if c = c₀ then -(Matrix.of fun r : Fin k => projCurve k t (idx r)).det else 0 := by
      intro c
      let A : Matrix (Fin k) (Fin k) K :=
        Matrix.of fun r j => (t (idx r)) ^ ((c.succAbove j : Fin (k + 1)) : ℕ)
      have hsub : M.submatrix (Fin.last k).succAbove c.succAbove =
          (Polynomial.C : K →+* K[X]).mapMatrix A := by
        ext r j
        simp only [Matrix.submatrix_apply, M, Matrix.vandermonde_apply, w, Fin.succAbove_last,
          Fin.snoc_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply,
          map_pow]
      have hdet_sub : (M.submatrix (Fin.last k).succAbove c.succAbove).det =
          Polynomial.C A.det := by
        rw [hsub, ← RingHom.map_det]
      have hMlast : M (Fin.last k) c = Polynomial.X ^ (c : ℕ) := by
        simp [M, Matrix.vandermonde_apply, w, Fin.snoc_last]
      have hpoly : (-1 : K[X]) ^ ((Fin.last k : ℕ) + (c : ℕ)) * M (Fin.last k) c *
          (M.submatrix (Fin.last k).succAbove c.succAbove).det =
          Polynomial.C (((-1 : K) ^ (k + (c : ℕ))) * A.det) * Polynomial.X ^ (c : ℕ) := by
        rw [hMlast, hdet_sub]
        simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]
        ring
      rw [hpoly, Polynomial.coeff_C_mul_X_pow]
      by_cases hc : c = c₀
      · subst hc
        have hval : (c₀ : ℕ) = k - 1 := rfl
        simp only [hval, ↓reduceIte]
        have hodd : (-1 : K) ^ (k + (k - 1)) = -1 := by
          have : k + (k - 1) = 2 * (k - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]; norm_num
        rw [hodd, neg_one_mul]
        congr 1
        have hAeq : A = Matrix.of fun r : Fin k => projCurve k t (idx r) := by
          ext r j
          simp only [A, Matrix.of_apply, projCurve]
          by_cases hj : j.val + 1 < k
          · rw [if_pos hj]
            have hlt : j.castSucc < c₀ := by simp [Fin.lt_def, c₀]; omega
            rw [Fin.succAbove_of_castSucc_lt c₀ j hlt]
            rfl
          · rw [if_neg hj]
            have hle : c₀ ≤ j.castSucc := by simp [Fin.le_def, c₀]; omega
            rw [Fin.succAbove_of_le_castSucc c₀ j hle]
            congr 1
            simp only [Fin.val_succ]
            omega
        rw [hAeq]
      · have hval : k - 1 ≠ (c : ℕ) := fun h => hc (Fin.ext h.symm)
        simp only [hc, hval, ↓reduceIte]
    rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have heq : -(Matrix.of fun r : Fin k => projCurve k t (idx r)).det =
      -((∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r))) * ∑ r : Fin k, t (idx r)) :=
    hcoeff2.symm.trans hcoeff1
  exact neg_injective heq

/-- Sufficient condition for `projCurve k t` (`k ≥ 2`) to be an `m`-arc: `t` is injective and no
`k`-subset sums to `0`. -/
theorem isArc_projCurve_of {m k : ℕ} (hk : 2 ≤ k) {t : Fin m → K}
    (hinj : Function.Injective t)
    (hsum : ∀ S : Finset (Fin m), S.card = k → ∑ i ∈ S, t i ≠ 0) :
    IsArc (projCurve k t) := by
  intro idx hidx
  rw [det_projCurve hk t idx]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    exact sub_ne_zero.mpr (hinj.ne (hidx.ne (ne_of_gt (Finset.mem_Ioi.mp hs))))
  · let S : Finset (Fin m) := Finset.univ.image idx
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
    have hSsum : ∑ i ∈ S, t i = ∑ r : Fin k, t (idx r) := by
      rw [Finset.sum_image (fun a _ b _ h => hidx h)]
    rw [← hSsum]
    exact hsum S hScard

/-- Necessary conditions for `projCurve k t` (`2 ≤ k ≤ m`) to be an `m`-arc. -/
theorem isArc_projCurve_imp {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {t : Fin m → K}
    (harc : IsArc (projCurve k t)) :
    Function.Injective t ∧ ∀ S : Finset (Fin m), S.card = k → ∑ i ∈ S, t i ≠ 0 := by
  constructor
  · intro a b hab
    by_contra hne
    -- Build an injection `idx : Fin k → Fin m` with `idx 0 = a` and `idx 1 = b`.
    let e1 : Fin m ≃ Fin m := Equiv.swap ⟨0, by omega⟩ a
    let b' : Fin m := e1.symm b
    have hb'0 : b' ≠ ⟨0, by omega⟩ := by
      intro h0
      apply hne
      have := congrArg e1 h0
      simpa [b', e1] using this.symm
    let e2 : Fin m ≃ Fin m := Equiv.swap ⟨1, by omega⟩ b'
    let e : Fin m ≃ Fin m := e2.trans e1
    let idx : Fin k → Fin m := fun r => e ⟨r.val, by omega⟩
    have hidx : Function.Injective idx := by
      intro x y hxy
      exact Fin.ext (by simpa using congrArg Fin.val (e.injective hxy))
    have h0 : idx ⟨0, by omega⟩ = a := by
      have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
      simp [idx, e, e2, e1, Equiv.swap_apply_of_ne_of_ne h01 hb'0.symm]
    have h1 : idx ⟨1, by omega⟩ = b := by simp [idx, e, e2, b']
    have hdet := harc idx hidx
    rw [det_projCurve hk t idx] at hdet
    apply hdet
    have hprod0 : ∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (t (idx s) - t (idx r)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr (by simp [Fin.lt_def] : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩)) ?_
      rw [h0, h1, hab, sub_self]
    rw [hprod0, zero_mul]
  · intro S hS h0
    let idx : Fin k → Fin m := fun r => S.orderEmbOfFin hS r
    have hidx : Function.Injective idx := (S.orderEmbOfFin hS).injective
    have hdet := harc idx hidx
    rw [det_projCurve hk t idx] at hdet
    have hsum_eq : ∑ r : Fin k, t (idx r) = ∑ i ∈ S, t i := by
      have hbij : ∑ r : Fin k, t (S.orderEmbOfFin hS r) = ∑ i ∈ S, t i := by
        refine Finset.sum_bij (fun r _ => S.orderEmbOfFin hS r)
          (fun r _ => Finset.orderEmbOfFin_mem S hS r)
          (fun _ _ _ _ h => (S.orderEmbOfFin hS).injective h) ?_ (fun _ _ => rfl)
        intro i hi
        have hmem : i ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨r, rfl⟩ := hmem
        exact ⟨r, Finset.mem_univ r, rfl⟩
      exact hbij
    rw [hsum_eq, h0, mul_zero] at hdet
    exact hdet rfl

/-- Ordered Vandermonde product `∏_{a < b} (t (C_b) - t (C_a))` on any subset `C ⊆ Fin m`. -/
noncomputable def ordVandermonde {m : ℕ} (t : Fin m → K) (C : Finset (Fin m)) : K :=
  ∏ a : Fin C.card, ∏ b ∈ Finset.Ioi a,
    (t (C.orderEmbOfFin rfl b) - t (C.orderEmbOfFin rfl a))

theorem ordVandermonde_eq_of_card {m n : ℕ} (t : Fin m → K) {C : Finset (Fin m)} (hC : C.card = n) :
    ordVandermonde t C =
      ∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
        (t (C.orderEmbOfFin hC b) - t (C.orderEmbOfFin hC a)) := by
  subst hC; rfl

theorem ordVandermonde_ne_zero {m : ℕ} {t : Fin m → K} (hinj : Function.Injective t)
    (C : Finset (Fin m)) :
    ordVandermonde t C ≠ 0 := by
  unfold ordVandermonde
  refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
  exact sub_ne_zero.mpr (hinj.ne ((C.orderEmbOfFin rfl).injective.ne (ne_of_gt (Finset.mem_Ioi.mp hb))))

/-- Exact factorization of `detRow (projCurve (r + 2) t) u (insert i S)` (`|S| = r`, `i ∉ S`) as
`ordVandermonde t (insert i S) * (∏ s ∈ S, (t s - t u)) * ((t i - t u) * (t i + (t u + ∑ s ∈ S, t s)))`.
Holds unconditionally for all `u : Fin m`, including `u ∈ insert i S`. -/
theorem detRow_projCurve_insert {m r : ℕ} (t : Fin m → K) (u : Fin m)
    {S : Finset (Fin m)} (hS : S.card = r) {i : Fin m} (hiS : i ∉ S) :
    detRow (projCurve (r + 2) t) u (insert i S) =
      ordVandermonde t (insert i S) * (∏ s ∈ S, (t s - t u)) *
        ((t i - t u) * (t i + (t u + ∑ s ∈ S, t s))) := by
  have hC : (insert i S).card = r + 1 := by rw [Finset.card_insert_of_notMem hiS, hS]
  by_cases hu : u ∈ insert i S
  · rw [detRow_of_mem _ hu]
    rcases Finset.mem_insert.mp hu with rfl | huS
    · simp
    · have h0 : ∏ s ∈ S, (t s - t u) = 0 := Finset.prod_eq_zero huS (sub_self _)
      rw [h0, mul_zero, zero_mul]
  · simp only [detRow, hC, ↓reduceDIte]
    let idx : Fin (r + 2) → Fin m := Fin.cons u (fun j => (insert i S).orderEmbOfFin hC j)
    have hmat :
        Matrix.of (Fin.cons (projCurve (r + 2) t u)
          (fun j : Fin (r + 1) => projCurve (r + 2) t ((insert i S).orderEmbOfFin hC j))) =
        Matrix.of (fun a : Fin (r + 2) => projCurve (r + 2) t (idx a)) := by
      ext a c; cases a using Fin.cases <;> rfl
    rw [hmat, det_projCurve (by omega) t idx, Fin.prod_univ_succ]
    have h0 : ∏ b ∈ Finset.Ioi (0 : Fin (r + 2)), (t (idx b) - t (idx 0)) =
        (t i - t u) * ∏ s ∈ S, (t s - t u) := by
      have hIoi : Finset.Ioi (0 : Fin (r + 2)) = Finset.univ.map (Fin.succEmb (r + 1)) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.succEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hx); exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩; exact Fin.succ_pos j
      rw [hIoi, Finset.prod_map]
      have hprod := prod_orderEmbOfFin hC (fun c => t c - t u)
      rw [Finset.prod_insert hiS] at hprod
      simpa [idx, Fin.succEmb] using hprod
    have hsucc : ∏ a' : Fin (r + 1), ∏ b ∈ Finset.Ioi a'.succ, (t (idx b) - t (idx a'.succ)) =
        ordVandermonde t (insert i S) := by
      rw [ordVandermonde_eq_of_card t hC]
      refine Finset.prod_congr rfl fun a' _ => ?_
      have hIoi : Finset.Ioi a'.succ = (Finset.Ioi a').map (Fin.succEmb (r + 1)) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hx))
          exact ⟨j, Fin.succ_lt_succ_iff.mp hx, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hj
      rw [hIoi, Finset.prod_map]
      rfl
    have hsum : ∑ a : Fin (r + 2), t (idx a) = t i + (t u + ∑ s ∈ S, t s) := by
      rw [Fin.sum_univ_succ]
      have hsum_emb : ∑ j : Fin (r + 1), t ((insert i S).orderEmbOfFin hC j) =
          ∑ c ∈ insert i S, t c := by
        refine Finset.sum_bij (fun j _ => (insert i S).orderEmbOfFin hC j)
          (fun j _ => Finset.orderEmbOfFin_mem (insert i S) hC j)
          (fun _ _ _ _ h => (insert i S).orderEmbOfFin hC |>.injective h) ?_ (fun _ _ => rfl)
        intro c hc
        have hmem : c ∈ Set.range ((insert i S).orderEmbOfFin hC) := by
          rw [Finset.range_orderEmbOfFin]; exact hc
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, Finset.mem_univ j, rfl⟩
      simp only [idx, Fin.cons_zero, Fin.cons_succ, hsum_emb, Finset.sum_insert hiS]
      ring
    rw [h0, hsucc, hsum]
    ring

end ProjectedNrcDeterminant

section AssignmentSumKernel

variable {K : Type*} [Field K]

/-- Assignments `φ : E → Fin d` whose color fiber cardinalities match the multiplicity vector `μ`. -/
def assignSet {m d : ℕ} (μ : Fin d → ℕ) (E : Finset (Fin m)) : Finset (E → Fin d) :=
  Finset.univ.filter fun φ => ∀ j : Fin d, (Finset.univ.filter fun x : E => φ x = j).card = μ j

/-- Assignment sum `∑_{φ ∈ assignSet μ E} ∏_{x ∈ E} f (φ x) x`. -/
def assignSum {m d : ℕ} (f : Fin d → Fin m → K) (μ : Fin d → ℕ) (E : Finset (Fin m)) : K :=
  ∑ φ ∈ assignSet μ E, ∏ x : E, f (φ x) x.1

/-- On the empty set with zero multiplicities, `assignSum` equals `1`. -/
theorem assignSum_empty {m d : ℕ} (f : Fin d → Fin m → K) :
    assignSum f (fun _ => 0) (∅ : Finset (Fin m)) = 1 := by
  unfold assignSum assignSet
  have huniv : (Finset.univ.filter fun φ : (∅ : Finset (Fin m)) → Fin d =>
      ∀ j : Fin d, (Finset.univ.filter fun x : (∅ : Finset (Fin m)) => φ x = j).card = 0) =
      Finset.univ := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j
    rw [Finset.card_eq_zero]
    ext x; exact (Finset.notMem_empty x.1 x.2).elim
  rw [huniv]
  haveI : Unique ((∅ : Finset (Fin m)) → Fin d) :=
    ⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩,
      fun φ => funext fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  rw [Finset.univ_unique, Finset.sum_singleton]
  refine Finset.prod_eq_one fun x _ => (Finset.notMem_empty x.1 x.2).elim

/-- Helper: extending a map `φ : E.erase y → Fin d` by sending `y ↦ l` shifts the fiber count at
`l` by `+1` and preserves all other fiber counts. -/
private theorem card_fiber_extend {m d : ℕ} {E : Finset (Fin m)} {y : Fin m} (hy : y ∈ E)
    (l : Fin d) (φ : (E.erase y) → Fin d) (j : Fin d) :
    (Finset.univ.filter fun x : E =>
      (if h : x.1 = y then l else φ ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩) = j).card =
    (Finset.univ.filter fun x : E.erase y => φ x = j).card + (if l = j then 1 else 0) := by
  let ψ : E → Fin d := fun x => if h : x.1 = y then l else φ ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
  let S_big : Finset E := Finset.univ.filter fun x : E => ψ x = j
  let S_small : Finset (E.erase y) := Finset.univ.filter fun x : E.erase y => φ x = j
  let emb : (E.erase y) ↪ E := ⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
    fun a b h => Subtype.ext (congrArg (Subtype.val : E → Fin m) h)⟩
  have hnot : (⟨y, hy⟩ : E) ∉ S_small.map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro x _ hx
    exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hx)
  by_cases hlj : l = j
  · subst hlj
    rw [if_pos rfl]
    have hset : S_big = insert ⟨y, hy⟩ (S_small.map emb) := by
      ext ⟨z, hz⟩
      simp only [S_big, S_small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, emb, Function.Embedding.coeFn_mk, Subtype.mk.injEq]
      by_cases hzy : z = y
      · subst hzy; simp [ψ]
      · simp only [ψ, dif_neg hzy, hzy, false_or]
        constructor
        · intro hφ; exact ⟨⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩, hφ, rfl⟩
        · rintro ⟨⟨z', hz'⟩, hφ, hzz'⟩
          have hzeq : z' = z := congrArg Subtype.val hzz'
          subst hzeq; exact hφ
    change S_big.card = S_small.card + 1
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]
  · rw [if_neg hlj, add_zero]
    have hset : S_big = S_small.map emb := by
      ext ⟨z, hz⟩
      simp only [S_big, S_small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        emb, Function.Embedding.coeFn_mk, Subtype.mk.injEq]
      by_cases hzy : z = y
      · subst hzy
        simp only [ψ, dif_pos rfl, hlj, false_iff, not_exists, not_and]
        intro ⟨z', hz'⟩ _ hz'y
        exact (Finset.mem_erase.mp hz').1 (congrArg Subtype.val hz'y)
      · simp only [ψ, dif_neg hzy]
        constructor
        · intro hφ; exact ⟨⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩, hφ, rfl⟩
        · rintro ⟨⟨z', hz'⟩, hφ, hzz'⟩
          have hzeq : z' = z := congrArg Subtype.val hzz'
          subst hzeq; exact hφ
    change S_big.card = S_small.card
    rw [hset, Finset.card_map]

/-- Helper: product of `f (ψ x) x` over `E` splits at `y ∈ E` as `f (ψ y) y * ∏_{x ∈ E.erase y} ...`. -/
private theorem prod_subtype_erase {m d : ℕ} (f : Fin d → Fin m → K)
    {E : Finset (Fin m)} {y : Fin m} (hy : y ∈ E) (ψ : E → Fin d) :
    (∏ x : E, f (ψ x) x.1) =
      f (ψ ⟨y, hy⟩) y * ∏ x : E.erase y, f (ψ ⟨x.1, Finset.mem_of_mem_erase x.2⟩) x.1 := by
  rw [← Finset.mul_prod_erase Finset.univ (fun x : E => f (ψ x) x.1) (Finset.mem_univ ⟨y, hy⟩)]
  congr 1
  refine Finset.prod_bij (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨?_, x.2⟩⟩) ?_ ?_ ?_ ?_
  · intro h; exact (Finset.mem_erase.mp (by assumption : x ∈ Finset.univ.erase ⟨y, hy⟩)).1 (Subtype.ext h)
  · intro x _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : E.erase y → Fin m) h)
  · intro x _
    refine ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
      Subtype.ext rfl⟩
  · intro x _; rfl

/-- **Insertion recurrence for `assignSum`**: for `y ∉ Y`,
`assignSum f μ (insert y Y) = ∑_{l : 1 ≤ μ l} assignSum f (update μ l (μ l - 1)) Y * f l y`. -/
theorem assignSum_insert {m d : ℕ} (f : Fin d → Fin m → K) (μ : Fin d → ℕ)
    {y : Fin m} {Y : Finset (Fin m)} (hyY : y ∉ Y) :
    assignSum f μ (insert y Y) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin d => 1 ≤ μ l),
        assignSum f (Function.update μ l (μ l - 1)) Y * f l y := by
  let E : Finset (Fin m) := insert y Y
  have hy_mem : y ∈ E := Finset.mem_insert_self y Y
  have herase : E.erase y = Y := Finset.erase_insert hyY
  -- Rewrite RHS as a sigma sum over `(l, φ)` with `1 ≤ μ l` and `φ ∈ assignSet (update μ l (μ l - 1)) Y`.
  have hRHS :
      ∑ l ∈ Finset.univ.filter (fun l : Fin d => 1 ≤ μ l),
        assignSum f (Function.update μ l (μ l - 1)) Y * f l y =
      ∑ p ∈ (Finset.univ.filter (fun l : Fin d => 1 ≤ μ l)).sigma
        (fun l => assignSet (Function.update μ l (μ l - 1)) Y),
        (∏ x : Y, f (p.2 x) x.1) * f p.1 y := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [assignSum, Finset.sum_mul]
  rw [hRHS]
  change assignSum f μ E = _
  unfold assignSum
  symm
  refine Finset.sum_bij
    (fun p _ => fun x : E =>
      if h : x.1 = y then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨l, φ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, assignSet] at hp ⊢
    obtain ⟨hl, hφ⟩ := hp
    intro j
    let φ' : (E.erase y) → Fin d := fun x => φ ⟨x.1, by rw [← herase]; exact x.2⟩
    have hcard := card_fiber_extend hy_mem l φ' j
    have hfilt_eq :
        (Finset.univ.filter fun x : E =>
          (if h : x.1 = y then l else φ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩) = j) =
        (Finset.univ.filter fun x : E =>
          (if h : x.1 = y then l else φ' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩) = j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : x.1 = y <;> simp [φ', h]
    rw [hfilt_eq, hcard]
    have hcard_φ' : (Finset.univ.filter fun x : E.erase y => φ' x = j).card =
        (Finset.univ.filter fun x : Y => φ x = j).card := by
      refine Finset.card_bij (fun x _ => ⟨x.1, by rw [← herase]; exact x.2⟩) ?_ ?_ ?_
      · intro x hx; simpa [φ'] using hx
      · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : Y → Fin m) h)
      · intro x hx
        refine ⟨⟨x.1, by rw [herase]; exact x.2⟩, ?_, Subtype.ext rfl⟩
        simpa [φ'] using hx
    rw [hcard_φ', hφ j]
    by_cases hlj : l = j
    · subst hlj; simp only [Function.update_self, ↓reduceIte]; omega
    · simp [Function.update_of_ne (Ne.symm hlj), hlj]
  · rintro ⟨l₁, φ₁⟩ _ ⟨l₂, φ₂⟩ _ heq
    have hl : l₁ = l₂ := by
      have := congrFun heq ⟨y, hy_mem⟩
      simpa using this
    subst hl
    have hφ : φ₁ = φ₂ := by
      funext ⟨z, hz⟩
      have hzy : z ≠ y := fun h => hyY (h ▸ hz)
      have := congrFun heq ⟨z, Finset.mem_insert_of_mem hz⟩
      simpa [hzy] using this
    subst hφ; rfl
  · intro ψ hψ
    simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    let l : Fin d := ψ ⟨y, hy_mem⟩
    let φ : Y → Fin d := fun x => ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    let φ' : (E.erase y) → Fin d := fun x => ψ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hψ_ext : ψ = fun x : E =>
        if h : x.1 = y then l else φ' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩ := by
      funext ⟨z, hz⟩
      by_cases hzy : z = y
      · subst hzy; simp [l]
      · simp [φ', hzy]
    have hcard_eq : ∀ j : Fin d,
        (Finset.univ.filter fun x : Y => φ x = j).card + (if l = j then 1 else 0) = μ j := by
      intro j
      have h1 := hψ j
      rw [hψ_ext] at h1
      rw [card_fiber_extend hy_mem l φ' j] at h1
      have hcard_φ' : (Finset.univ.filter fun x : E.erase y => φ' x = j).card =
          (Finset.univ.filter fun x : Y => φ x = j).card := by
        refine Finset.card_bij (fun x _ => ⟨x.1, by rw [← herase]; exact x.2⟩) ?_ ?_ ?_
        · intro x hx; simpa [φ', φ] using hx
        · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : Y → Fin m) h)
        · intro x hx
          refine ⟨⟨x.1, by rw [herase]; exact x.2⟩, ?_, Subtype.ext rfl⟩
          simpa [φ', φ] using hx
      rwa [hcard_φ'] at h1
    have hl_ge : 1 ≤ μ l := by
      have := hcard_eq l; simp at this; omega
    refine ⟨⟨l, φ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, assignSet]
      refine ⟨hl_ge, fun j => ?_⟩
      have hj := hcard_eq j
      by_cases hlj : l = j
      · subst hlj; simp only [Function.update_self, ↓reduceIte] at hj ⊢; omega
      · simp only [Function.update_of_ne (Ne.symm hlj), hlj, ↓reduceIte, add_zero] at hj ⊢; exact hj
    · funext ⟨z, hz⟩
      by_cases hzy : z = y
      · subst hzy; simp [l]
      · simp [φ, hzy]
  · rintro ⟨l, φ⟩ _
    rw [prod_subtype_erase f hy_mem]
    simp only [↓reduceDIte]
    rw [mul_comm]
    congr 1
    refine Finset.prod_bij
      (fun (x : Y) _ =>
        (⟨x.1, Finset.mem_erase.mpr ⟨fun h => hyY (h ▸ x.2), Finset.mem_insert_of_mem x.2⟩⟩ :
          E.erase y))
      ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : E.erase y → Fin m) h)
    · intro x _
      exact ⟨⟨x.1, (Finset.mem_insert.mp (Finset.mem_of_mem_erase x.2)).resolve_left
        (Finset.mem_erase.mp x.2).1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro x _
      have hxy : x.1 ≠ y := fun h => hyY (h ▸ x.2)
      simp [hxy]

/-- **Double-counting identity for `assignSum`**: for any `D`, `μ`, and `j₀`,
`∑ i ∈ D, assignSum f μ (D.erase i) * f j₀ i = ((μ j₀ + 1 : ℕ) : K) * assignSum f (update μ j₀ (μ j₀ + 1)) D`. -/
theorem sum_assignSum_erase_mul {m d : ℕ} (f : Fin d → Fin m → K) (μ : Fin d → ℕ)
    (D : Finset (Fin m)) (j₀ : Fin d) :
    ∑ i ∈ D, assignSum f μ (D.erase i) * f j₀ i =
      ((μ j₀ + 1 : ℕ) : K) * assignSum f (Function.update μ j₀ (μ j₀ + 1)) D := by
  let μ' : Fin d → ℕ := Function.update μ j₀ (μ j₀ + 1)
  have hLHS : ∑ i ∈ D, assignSum f μ (D.erase i) * f j₀ i =
      ∑ p ∈ D.sigma (fun i => assignSet μ (D.erase i)),
        (∏ x : D.erase p.1, f (p.2 x) x.1) * f j₀ p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [assignSum, Finset.sum_mul]
  have hRHS : ((μ j₀ + 1 : ℕ) : K) * assignSum f μ' D =
      ∑ q ∈ (assignSet μ' D).sigma (fun ψ => Finset.univ.filter fun x : D => ψ x = j₀),
        ∏ z : D, f (q.1 z) z.1 := by
    rw [Finset.sum_sigma, assignSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [assignSet, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    have hcard : (Finset.univ.filter fun x : D => ψ x = j₀).card = μ j₀ + 1 := by
      simpa [μ'] using hψ j₀
    rw [hcard]
  rw [hLHS, hRHS]
  refine Finset.sum_bij
    (fun p hp =>
      let i : Fin m := p.1
      let hi : i ∈ D := (Finset.mem_sigma.mp hp).1
      ⟨fun z : D => if h : z.1 = i then j₀ else p.2 ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩, ⟨i, hi⟩⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨i, φ⟩ hp
    simp only [Finset.mem_sigma, assignSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hiD, hφ⟩ := hp
    refine ⟨fun j => ?_, by simp⟩
    rw [card_fiber_extend hiD j₀ φ j, hφ j]
    by_cases hj : j = j₀
    · subst hj; simp [μ']
    · simp [μ', Function.update_of_ne hj, Ne.symm hj]
  · rintro ⟨i₁, φ₁⟩ hp₁ ⟨i₂, φ₂⟩ hp₂ heq
    have hi : i₁ = i₂ := congrArg (fun q : (Σ _ : D → Fin d, D) => q.2.1) heq
    subst hi
    have hfun : (fun z : D => if h : z.1 = i₁ then j₀ else φ₁ ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩) =
        (fun z : D => if h : z.1 = i₁ then j₀ else φ₂ ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩) := by
      simpa using congrArg Sigma.fst heq
    have hφ : φ₁ = φ₂ := by
      funext ⟨z, hz⟩
      have hzi : z ≠ i₁ := (Finset.mem_erase.mp hz).1
      have := congrFun hfun ⟨z, Finset.mem_of_mem_erase hz⟩
      simpa [hzi] using this
    subst hφ; rfl
  · rintro ⟨ψ, ⟨i, hiD⟩⟩ hq
    simp only [Finset.mem_sigma, assignSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨hψ, hψi⟩ := hq
    let φ : (D.erase i) → Fin d := fun x => ψ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hψ_ext : ψ = fun z : D =>
        if h : z.1 = i then j₀ else φ ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩ := by
      funext ⟨z, hz⟩
      by_cases hzi : z = i
      · subst hzi; simp [hψi]
      · simp [φ, hzi]
    refine ⟨⟨i, φ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, assignSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hiD, fun j => ?_⟩
      have h1 := hψ j
      rw [hψ_ext, card_fiber_extend hiD j₀ φ j] at h1
      by_cases hj : j = j₀
      · subst hj; simp only [μ', Function.update_self, ↓reduceIte] at h1; omega
      · simp only [μ', Function.update_of_ne hj, if_neg (Ne.symm hj), add_zero] at h1; exact h1
    · exact Sigma.ext hψ_ext.symm (heq_of_eq rfl)
  · rintro ⟨i, φ⟩ hp
    have hiD : i ∈ D := (Finset.mem_sigma.mp hp).1
    dsimp only
    rw [prod_subtype_erase f hiD, mul_comm]
    simp only [dif_pos rfl]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    have hxi : x.1 ≠ i := (Finset.mem_erase.mp x.2).1
    simp [hxi]

/-- In prime characteristic `p`, `assignSum f (fun _ => p - 1) (D.erase ·)` annihilates every
basis column `f j₀`. -/
theorem sum_assignSum_erase_mul_eq_zero {p m d : ℕ} [Fact p.Prime] [CharP K p]
    (f : Fin d → Fin m → K) (D : Finset (Fin m)) (j₀ : Fin d) :
    ∑ i ∈ D, assignSum f (fun _ => p - 1) (D.erase i) * f j₀ i = 0 := by
  rw [sum_assignSum_erase_mul]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.sub_add_cancel hp, CharP.cast_eq_zero K p, zero_mul]

/-- Lagrange interpolation basis on `d` distinct nodes `x : Fin d → K`: every polynomial `Q : K[X]`
with `Q.natDegree < d` is a `K`-linear combination of `L_j(X) = ∏_{l ≠ j} (X - x_l)`. -/
theorem poly_eq_sum_lagrange {d : ℕ} (hd : 1 ≤ d) {x : Fin d → K} (hx : Function.Injective x)
    (Q : K[X]) (hdeg : Q.natDegree < d) :
    Q = ∑ j : Fin d,
      Polynomial.C (Q.eval (x j) * ((∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹)) *
        (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l))) := by
  classical
  let L : Fin d → K[X] := fun j => ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (x l))
  let R : K[X] := ∑ j : Fin d,
    Polynomial.C (Q.eval (x j) * ((∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹)) * L j
  have hLeval : ∀ j k : Fin d, (L j).eval (x k) =
      if k = j then ∏ l ∈ Finset.univ.erase j, (x j - x l) else 0 := by
    intro j k
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl]
    · rw [if_neg hkj]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (sub_self _)
  have hLdeg : ∀ j : Fin d, (L j).natDegree ≤ d - 1 := by
    intro j
    have h := (coeff_prod_X_sub_C_pred x (Finset.univ.erase j)).1
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hRdeg : R.natDegree < d := by
    have hle : R.natDegree ≤ d - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hLdeg j)
    omega
  have hdiff_deg : (Q - R).natDegree < d :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le Q R) (max_lt hdeg hRdeg)
  have hdiff_eval : ∀ k : Fin d, (Q - R).eval (x k) = 0 := by
    intro k
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
    have hsum : ∑ j : Fin d,
        (Polynomial.C (Q.eval (x j) * (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹) * L j).eval (x k) =
        Q.eval (x k) := by
      have hterm : ∀ j : Fin d,
          (Polynomial.C (Q.eval (x j) * (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹) * L j).eval (x k) =
          if j = k then Q.eval (x k) else 0 := by
        intro j
        rw [Polynomial.eval_mul, Polynomial.eval_C, hLeval j k]
        by_cases hjk : j = k
        · subst hjk
          rw [if_pos rfl, if_pos rfl, mul_assoc, inv_mul_cancel₀, mul_one]
          refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
          exact sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hl).1.symm)
        · rw [if_neg hjk, if_neg (Ne.symm hjk), mul_zero]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsum, sub_self]
  by_contra hne
  have hQR : Q - R ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.univ.image x) ⊆ (Q - R).roots.toFinset := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQR, Polynomial.IsRoot]
    exact hdiff_eval k
  have hcard : d ≤ (Q - R).roots.card := by
    calc d = (Finset.univ.image x).card := by
          rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      _ ≤ (Q - R).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (Q - R).roots.card := Multiset.toFinset_card_le _
  have hbound : (Q - R).roots.card ≤ (Q - R).natDegree := Polynomial.card_roots' (Q - R)
  omega

/-- Factorization of `assignSum` on the union of the Lagrange node set `E₁` and a disjoint set `Y`:
each `E₁ j` is forced to receive color `j`, reducing multiplicities from `p - 1` to `p - 2`. -/
theorem assignSum_union_lagrange {p m d : ℕ} [Fact p.Prime]
    (E₁ : Fin d ↪ Fin m) (f : Fin d → Fin m → K)
    (hdiag : ∀ l j : Fin d, l ≠ j → f l (E₁ j) = 0)
    (T : Finset (Fin d)) {Y : Finset (Fin m)} (hdisj : Disjoint (T.map E₁) Y) :
    assignSum f (fun j => if j ∈ T then p - 1 else p - 2) (T.map E₁ ∪ Y) =
      (∏ j ∈ T, f j (E₁ j)) * assignSum f (fun _ => p - 2) Y := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction T using Finset.induction_on with
  | empty =>
    simp
  | insert j₀ T hj₀ ih =>
    have hdisjT : Disjoint (T.map E₁) Y :=
      hdisj.mono_left (Finset.map_subset_map.mpr (Finset.subset_insert j₀ T))
    have hnot : E₁ j₀ ∉ T.map E₁ ∪ Y := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨j, hjT, heq⟩ := Finset.mem_map.mp h1
        exact hj₀ (E₁.injective heq ▸ hjT)
      · exact Finset.disjoint_left.mp hdisj
          (Finset.mem_map.mpr ⟨j₀, Finset.mem_insert_self j₀ T, rfl⟩) h2
    have hunion : (insert j₀ T).map E₁ ∪ Y = insert (E₁ j₀) (T.map E₁ ∪ Y) := by
      rw [Finset.map_insert, Finset.insert_union]
    rw [hunion, assignSum_insert f _ hnot]
    have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin d =>
          1 ≤ (if l ∈ insert j₀ T then p - 1 else p - 2)),
        assignSum f (Function.update (fun j => if j ∈ insert j₀ T then p - 1 else p - 2) l
          ((if l ∈ insert j₀ T then p - 1 else p - 2) - 1)) (T.map E₁ ∪ Y) * f l (E₁ j₀) =
        if l = j₀ then
          assignSum f (fun j => if j ∈ T then p - 1 else p - 2) (T.map E₁ ∪ Y) * f j₀ (E₁ j₀)
        else 0 := by
      intro l _
      by_cases hlj : l = j₀
      · subst hlj
        rw [if_pos rfl]
        congr 2
        funext j
        by_cases hjj : j = l
        · subst hjj; simp [hj₀]; omega
        · simp [Function.update_of_ne hjj, hjj]
      · rw [if_neg hlj, hdiag l j₀ hlj, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun l : Fin d =>
        1 ≤ (if l ∈ insert j₀ T then p - 1 else p - 2)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert_self, ↓reduceIte, true_and]
      omega
    rw [if_pos hj₀_mem, ih hdisjT, Finset.prod_insert hj₀]
    ring

/-- **Greedy nonvanishing lemma**: under `d ≤ m₀ - (p - 1) * d + 1` (i.e., `d ≤ r + 2` at
`m₀ = (r + 1) + (p - 1) * d`), there exists a subset `Y ⊆ univ \ E₁` of size `(p - 2) * d` with
`assignSum f (fun _ => p - 2) Y ≠ 0`. -/
theorem exists_assignSum_ne_zero {p m₀ d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hm₀ : (p - 1) * d + d - 1 ≤ m₀)
    {t : Fin m₀ → K} (ht : Function.Injective t) (E₁ : Fin d ↪ Fin m₀) :
    let L : Fin d → K[X] := fun j =>
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t (E₁ l)))
    let f : Fin d → Fin m₀ → K := fun j x => (L j).eval (t x)
    ∃ Y : Finset (Fin m₀),
      Disjoint (Finset.univ.map E₁) Y ∧ Y.card = (p - 2) * d ∧
        assignSum f (fun _ => p - 2) Y ≠ 0 := by
  intro L f
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf_diag : ∀ j : Fin d, f j (E₁ j) ≠ 0 := by
    intro j
    simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero.mpr (ht.ne (E₁.injective.ne (Finset.mem_erase.mp hl).1.symm))
  have hf_off : ∀ l j : Fin d, l ≠ j → f l (E₁ j) = 0 := by
    intro l j hlj
    simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩) (sub_self _)
  -- Induct on `s ≤ (p - 2) * d`.
  have hind : ∀ s : ℕ, s ≤ (p - 2) * d →
      ∃ (Y : Finset (Fin m₀)) (μ : Fin d → ℕ),
        Disjoint (Finset.univ.map E₁) Y ∧ Y.card = s ∧
        (∀ j, μ j ≤ p - 2) ∧ (∑ j : Fin d, μ j = s) ∧ assignSum f μ Y ≠ 0 := by
    intro s hs
    induction s with
    | zero =>
      exact ⟨∅, fun _ => 0, Finset.disjoint_empty_right _, rfl, fun _ => Nat.zero_le _, by simp,
        by rw [assignSum_empty]; exact one_ne_zero⟩
    | succ s ih =>
      obtain ⟨Y, μ, hdisj, hYcard, hμle, hμsum, hne⟩ := ih (by omega)
      -- Pick a color `j₀` with `μ j₀ < p - 2`.
      have hex_j : ∃ j₀ : Fin d, μ j₀ < p - 2 := by
        by_contra hall
        push Not at hall
        have hge : ∑ j : Fin d, (p - 2) ≤ ∑ j : Fin d, μ j :=
          Finset.sum_le_sum fun j _ => hall j
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, hμsum] at hge
        omega
      obtain ⟨j₀, hj₀⟩ := hex_j
      let μ' : Fin d → ℕ := Function.update μ j₀ (μ j₀ + 1)
      let G : K[X] := ∑ l ∈ Finset.univ.filter (fun l : Fin d => 1 ≤ μ' l),
        Polynomial.C (assignSum f (Function.update μ' l (μ' l - 1)) Y) * L l
      have hG_deg : G.natDegree < d := by
        have hle : G.natDegree ≤ d - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          refine Finset.sup_le fun l _ => ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          have h := (coeff_prod_X_sub_C_pred (fun k => t (E₁ k)) (Finset.univ.erase l)).1
          rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin] at h
          exact h
        omega
      have hG_eval_j₀ : G.eval (t (E₁ j₀)) = assignSum f μ Y * f j₀ (E₁ j₀) := by
        rw [Polynomial.eval_finsetSum]
        have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin d => 1 ≤ μ' l),
            (Polynomial.C (assignSum f (Function.update μ' l (μ' l - 1)) Y) * L l).eval (t (E₁ j₀)) =
            if l = j₀ then assignSum f μ Y * f j₀ (E₁ j₀) else 0 := by
          intro l _
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          by_cases hlj : l = j₀
          · subst hlj
            rw [if_pos rfl]
            have hupd : Function.update μ' l (μ' l - 1) = μ := by
              funext j
              by_cases hjl : j = l
              · subst hjl; simp [μ']
              · simp [μ', Function.update_of_ne hjl]
            rw [hupd]
          · rw [if_neg hlj, show (L l).eval (t (E₁ j₀)) = f l (E₁ j₀) from rfl,
              hf_off l j₀ hlj, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun l : Fin d => 1 ≤ μ' l) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ', Function.update_self]; omega
        rw [if_pos hj₀_mem]
      have hG_ne : G ≠ 0 := by
        intro h0
        have hev := mul_ne_zero hne (hf_diag j₀)
        rw [← hG_eval_j₀, h0, Polynomial.eval_zero] at hev
        exact hev rfl
      -- Available pool `R := univ \ (E₁ ∪ Y)` has cardinality `≥ d > G.natDegree ≥ #roots(G)`.
      let R : Finset (Fin m₀) := Finset.univ \ (Finset.univ.map E₁ ∪ Y)
      have hR_card : d ≤ R.card := by
        have hunion_card : (Finset.univ.map E₁ ∪ Y).card = d + s := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
            Fintype.card_fin, hYcard]
        have hsub : Finset.univ.map E₁ ∪ Y ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hunion_card]
        have hstep : (p - 2) * d + d = (p - 1) * d := by
          have : p - 2 + 1 = p - 1 := by omega
          calc (p - 2) * d + d = (p - 2 + 1) * d := by ring
            _ = (p - 1) * d := by rw [this]
        have hle_m : d + s + d ≤ m₀ := by
          calc d + s + d = (s + 1) + d + (d - 1) := by omega
            _ ≤ (p - 2) * d + d + (d - 1) :=
                Nat.add_le_add_right (Nat.add_le_add_right hs d) (d - 1)
            _ = (p - 1) * d + (d - 1) := by rw [hstep]
            _ = (p - 1) * d + d - 1 := (Nat.add_sub_assoc hd ((p - 1) * d)).symm
            _ ≤ m₀ := hm₀
        omega
      have hex_y : ∃ y ∈ R, G.eval (t y) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : R.image t ⊆ G.roots.toFinset := by
          intro x hx
          obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne, Polynomial.IsRoot]
          exact hall y hyR
        have hle1 : R.card ≤ G.roots.card := by
          calc R.card = (R.image t).card := (Finset.card_image_of_injective R ht).symm
            _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ G.roots.card := Multiset.toFinset_card_le _
        have hle2 : G.roots.card ≤ G.natDegree := Polynomial.card_roots' G
        omega
      obtain ⟨y, hyR, hGy⟩ := hex_y
      have hy_not_union : y ∉ Finset.univ.map E₁ ∪ Y := (Finset.mem_sdiff.mp hyR).2
      have hyE₁ : y ∉ Finset.univ.map E₁ := fun h => hy_not_union (Finset.mem_union_left Y h)
      have hyY : y ∉ Y := fun h => hy_not_union (Finset.mem_union_right _ h)
      have hG_eval_y : assignSum f μ' (insert y Y) = G.eval (t y) := by
        rw [assignSum_insert f μ' hyY, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C]
      refine ⟨insert y Y, μ', Finset.disjoint_insert_right.mpr ⟨hyE₁, hdisj⟩,
        by rw [Finset.card_insert_of_notMem hyY, hYcard], ?_, ?_, by rw [hG_eval_y]; exact hGy⟩
      · intro j
        by_cases hjj : j = j₀
        · subst hjj; simp only [μ', Function.update_self]; omega
        · simp only [μ', Function.update_of_ne hjj]; exact hμle j
      · have hsplit := Finset.add_sum_erase Finset.univ μ' (Finset.mem_univ j₀)
        have hsplit0 := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j₀)
        have hrest : ∑ j ∈ Finset.univ.erase j₀, μ' j = ∑ j ∈ Finset.univ.erase j₀, μ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ μ
        rw [← hsplit, hrest]
        simp only [μ', Function.update_self]
        omega
  obtain ⟨Y, μ, hdisj, hYcard, hμle, hμsum, hne⟩ := hind ((p - 2) * d) (le_refl _)
  have hμ_eq : μ = fun _ => p - 2 := by
    funext j
    by_contra hne_j
    have hlt : μ j < p - 2 := lt_of_le_of_ne (hμle j) hne_j
    have hsum_lt : ∑ i : Fin d, μ i < ∑ _i : Fin d, (p - 2) :=
      Finset.sum_lt_sum (fun i _ => hμle i) ⟨j, Finset.mem_univ j, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, hμsum] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rw [hμ_eq] at hne
  exact ⟨Y, hdisj, hYcard, hne⟩

/-- **Boundary Projected-NRC Kernel Theorem**:
Over any field `K` of prime characteristic `p`, at `m₀ = (r + 1) + (p - 1) * (2 * e + 1)` with
`2 * e + 1 ≤ r + 2`, for ANY injective `t : Fin m₀ → K`, Chowdhury's matrix `M_v^{↑e}` on
`v = projCurve (r + 2) t` has a nonzero left-kernel vector. -/
theorem projCurve_chowdhury_kernel_nonzero_boundary {p r e : ℕ} [Fact p.Prime] [CharP K p]
    (hdle : 2 * e + 1 ≤ r + 2)
    {t : Fin ((r + 1) + (p - 1) * (2 * e + 1)) → K} (ht : Function.Injective t) :
    ∃ y : Finset (Fin ((r + 1) + (p - 1) * (2 * e + 1))) → K,
      (∃ C : Finset (Fin ((r + 1) + (p - 1) * (2 * e + 1))), C.card = r + 1 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (projCurve (r + 2) t) e y := by
  let d : ℕ := 2 * e + 1
  let m₀ : ℕ := (r + 1) + (p - 1) * d
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_le_m₀ : d ≤ m₀ := by
    have : 1 * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
    dsimp [m₀]; omega
  let E₁ : Fin d ↪ Fin m₀ := ⟨fun j => ⟨j.val, by omega⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let L : Fin d → K[X] := fun j =>
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t (E₁ l)))
  let f : Fin d → Fin m₀ → K := fun j x => (L j).eval (t x)
  let μstar : Fin d → ℕ := fun _ => p - 1
  let y : Finset (Fin m₀) → K := fun C =>
    ((ordVandermonde t C) ^ e)⁻¹ * assignSum f μstar (Finset.univ \ C)
  refine ⟨y, ?_, ?_⟩
  · -- Nonvanishing via `exists_assignSum_ne_zero` + `assignSum_union_lagrange`.
    have hm₀_cond : (p - 1) * d + d - 1 ≤ m₀ := by dsimp [m₀, d]; omega
    obtain ⟨Y, hdisj, hYcard, hYne⟩ := exists_assignSum_ne_zero (p := p) hd_pos hm₀_cond ht E₁
    let D : Finset (Fin m₀) := Finset.univ.map E₁ ∪ Y
    have hDcard : D.card = (p - 1) * d := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        hYcard]
      have : p - 2 + 1 = p - 1 := by omega
      calc d + (p - 2) * d = (p - 2 + 1) * d := by ring
        _ = (p - 1) * d := by rw [this]
    let C₀ : Finset (Fin m₀) := Finset.univ \ D
    have hC₀_card : C₀.card = r + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
        hDcard]
      dsimp [m₀]; omega
    have hcomp : Finset.univ \ C₀ = D := by ext x; simp [C₀]
    have hf_off : ∀ l j : Fin d, l ≠ j → f l (E₁ j) = 0 := by
      intro l j hlj
      simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_univ j⟩) (sub_self _)
    have hassign_D : assignSum f μstar D = (∏ j : Fin d, f j (E₁ j)) * assignSum f (fun _ => p - 2) Y := by
      have h := assignSum_union_lagrange (p := p) E₁ f hf_off Finset.univ hdisj
      simpa [μstar, D] using h
    have hf_diag_prod : (∏ j : Fin d, f j (E₁ j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      simp only [f, L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      exact sub_ne_zero.mpr (ht.ne (E₁.injective.ne (Finset.mem_erase.mp hl).1.symm))
    refine ⟨C₀, hC₀_card, ?_⟩
    simp only [y, hcomp, hassign_D]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero e (ordVandermonde_ne_zero ht C₀)))
      (mul_ne_zero hf_diag_prod hYne)
  · -- Kernel verification for all `|S| = r`, `|U| = e`, `Disjoint S U`.
    intro S U hS hU _
    let D : Finset (Fin m₀) := Finset.univ \ S
    let Q : K[X] := ∏ u ∈ U,
      ((Polynomial.X - Polynomial.C (t u)) *
        (Polynomial.X + Polynomial.C (t u + ∑ s ∈ S, t s)))
    have hQ_deg : Q.natDegree < d := by
      have hle : Q.natDegree ≤ 2 * e := by
        calc Q.natDegree
            ≤ ∑ u ∈ U, ((Polynomial.X - Polynomial.C (t u)) *
                (Polynomial.X + Polynomial.C (t u + ∑ s ∈ S, t s))).natDegree :=
              Polynomial.natDegree_prod_le U _
          _ ≤ ∑ _u ∈ U, 2 := by
              refine Finset.sum_le_sum fun u _ => ?_
              calc ((Polynomial.X - Polynomial.C (t u)) *
                    (Polynomial.X + Polynomial.C (t u + ∑ s ∈ S, t s))).natDegree
                  ≤ (Polynomial.X - Polynomial.C (t u)).natDegree +
                      (Polynomial.X + Polynomial.C (t u + ∑ s ∈ S, t s)).natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 1 + 1 := Nat.add_le_add (Polynomial.natDegree_X_sub_C _).le
                    ((Polynomial.natDegree_add_le _ _).trans
                      (max_le Polynomial.natDegree_X_le
                        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)))
                _ = 2 := rfl
          _ = 2 * e := by rw [Finset.sum_const, hU, smul_eq_mul, mul_comm]
      dsimp [d]; omega
    let pref : K := ∏ u ∈ U, ∏ s ∈ S, (t s - t u)
    have hterm : ∀ i ∈ D,
        y (insert i S) * ∏ u ∈ U, detRow (projCurve (r + 2) t) u (insert i S) =
        pref * (assignSum f μstar (D.erase i) * Q.eval (t i)) := by
      intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hcomp : Finset.univ \ insert i S = D.erase i := by
        ext z; simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      have hprod : ∏ u ∈ U, detRow (projCurve (r + 2) t) u (insert i S) =
          (ordVandermonde t (insert i S)) ^ e * pref * Q.eval (t i) := by
        have hrew : ∀ u ∈ U, detRow (projCurve (r + 2) t) u (insert i S) =
            ordVandermonde t (insert i S) * (∏ s ∈ S, (t s - t u)) *
              ((t i - t u) * (t i + (t u + ∑ s ∈ S, t s))) :=
          fun u _ => detRow_projCurve_insert t u hS hiS
        rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, hU]
        simp only [pref, Q, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [hprod]
      simp only [y, hcomp]
      have hov_ne : (ordVandermonde t (insert i S)) ^ e ≠ 0 :=
        pow_ne_zero e (ordVandermonde_ne_zero ht (insert i S))
      calc ((ordVandermonde t (insert i S)) ^ e)⁻¹ * assignSum f μstar (D.erase i) *
            ((ordVandermonde t (insert i S)) ^ e * pref * Q.eval (t i))
          = (((ordVandermonde t (insert i S)) ^ e)⁻¹ * (ordVandermonde t (insert i S)) ^ e) *
              (pref * (assignSum f μstar (D.erase i) * Q.eval (t i))) := by ring
        _ = pref * (assignSum f μstar (D.erase i) * Q.eval (t i)) := by
            rw [inv_mul_cancel₀ hov_ne, one_mul]
    change ∑ i ∈ D, y (insert i S) * ∏ u ∈ U, detRow (projCurve (r + 2) t) u (insert i S) = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hQ_lag := poly_eq_sum_lagrange hd_pos (ht.comp E₁.injective) Q hQ_deg
    have hsum0 : ∑ i ∈ D, assignSum f μstar (D.erase i) * Q.eval (t i) = 0 := by
      have heval : ∀ i ∈ D,
          assignSum f μstar (D.erase i) * Q.eval (t i) =
          ∑ j : Fin d,
            (Q.eval (t (E₁ j)) * (∏ l ∈ Finset.univ.erase j, (t (E₁ j) - t (E₁ l)))⁻¹) *
              (assignSum f μstar (D.erase i) * f j i) := by
        intro i _
        conv_lhs => rw [hQ_lag]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        change assignSum f μstar (D.erase i) * _ = _
        dsimp only [f, L, Function.comp_apply]
        ring
      rw [Finset.sum_congr rfl heval, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, sum_assignSum_erase_mul_eq_zero (p := p) f D j, mul_zero]
    rw [hsum0, mul_zero]

/-- **Universal Characteristic-`p` Projected-NRC Kernel Obstruction**:
Over any field `K` of prime characteristic `p`, for any `r, e, m` satisfying `2 * e + 1 ≤ r + 2`
and `(r + 1) + (p - 1) * (2 * e + 1) ≤ m`, whenever `projCurve (r + 2) t` is an `m`-arc in
`PG(r + 1, K)`, Chowdhury's lifted matrix `M_v^{↑e}` admits a **nonzero** left-kernel vector. -/
theorem projCurve_chowdhury_kernel_nonzero {p m r e : ℕ} [Fact p.Prime] [CharP K p]
    (hdle : 2 * e + 1 ≤ r + 2)
    (hm : (r + 1) + (p - 1) * (2 * e + 1) ≤ m)
    {t : Fin m → K} (harc : IsArc (projCurve (r + 2) t)) :
    ∃ y : Finset (Fin m) → K,
      (∃ C : Finset (Fin m), C.card = r + 1 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (projCurve (r + 2) t) e y := by
  let m₀ : ℕ := (r + 1) + (p - 1) * (2 * e + 1)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm₀_ge : r + 1 + e ≤ m₀ := by
    have h1 : 1 * (2 * e + 1) ≤ (p - 1) * (2 * e + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp [m₀]; omega
  let emb : Fin m₀ ↪o Fin m := Fin.castLEOrderEmb hm
  have hm_ge : r + 2 ≤ m := by
    have h1 : 1 * (2 * e + 1) ≤ (p - 1) * (2 * e + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have ht_inj : Function.Injective t := (isArc_projCurve_imp (by omega) hm_ge harc).1
  have ht₀_inj : Function.Injective (fun i : Fin m₀ => t (emb i)) := ht_inj.comp emb.injective
  obtain ⟨y₀, ⟨C₀, hC₀_card, hy₀_ne⟩, hy₀_ker⟩ :=
    projCurve_chowdhury_kernel_nonzero_boundary (p := p) (r := r) (e := e) hdle ht₀_inj
  have hcomp_eq : (fun i : Fin m₀ => projCurve (r + 2) t (emb i)) =
      projCurve (r + 2) (fun i : Fin m₀ => t (emb i)) := rfl
  rw [← hcomp_eq] at hy₀_ker
  obtain ⟨y, hy_ker, hy_map⟩ := chowdhury_zero_extension_orderEmb hm₀_ge harc emb hy₀_ker
  refine ⟨y, ⟨C₀.map emb.toEmbedding, ?_, ?_⟩, hy_ker⟩
  · rw [Finset.card_map, hC₀_card]
  · rw [hy_map C₀]; exact hy₀_ne

end AssignmentSumKernel

section NonNrcRigidity

variable {K : Type*} [Field K]

/-- Projecting a configuration on a normal rational curve in `PG(k, K)` from one of its points
yields a configuration on a normal rational curve in `PG(k - 1, K)`. -/
theorem liesOnNRC_projectFrom {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {v : Fin (m + 1) → Fin (k + 1) → K} (hv : IsArc v) (hnrc : LiesOnNRC v) (x₀ : Fin (m + 1)) :
    LiesOnNRC (projectFrom v x₀) := by
  rcases hnrc with ⟨P, s, u, w, hP, hs, hpd, heq⟩
  set v' : Fin (m + 1) → Fin (k + 1) → K := fun i => s i • P.mulVec (v i)
  have hv'_arc : IsArc v' := isArc_transform hP hs hv
  have hv'_eq : ∀ i, v' i = homMomentVec (k + 1) (u i) (w i) := heq
  rw [← liesOnNRC_projectFrom_transform_iff hP hs hkm hv x₀]
  obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (Nat.succ_pos k) (Nat.succ_le_succ hkm) hv'_arc x₀
  rw [liesOnNRC_projectFrom_iff_elimCoord hc₀]
  -- Define the `k × (k + 1)` projection matrix `L` killing `v' x₀ = homMomentVec (k + 1) (u x₀) (w x₀)`.
  let L : Matrix (Fin k) (Fin (k + 1)) K :=
    Matrix.of fun r c => if c = r.castSucc then -(u x₀) else if c = r.succ then w x₀ else 0
  have hL_hom : ∀ U W : K,
      L.mulVec (homMomentVec (k + 1) U W) =
        (w x₀ * U - u x₀ * W) • homMomentVec k U W := by
    intro U W
    funext r
    simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      homMomentVec]
    have hsplit : ∑ c : Fin (k + 1),
        (if c = r.castSucc then -(u x₀) else if c = r.succ then w x₀ else 0) *
          (U ^ (c : ℕ) * W ^ (k - (c : ℕ))) =
        -(u x₀) * (U ^ (r : ℕ) * W ^ (k - (r : ℕ))) +
          w x₀ * (U ^ ((r : ℕ) + 1) * W ^ (k - ((r : ℕ) + 1))) := by
      have hne : r.castSucc ≠ r.succ := ne_of_lt r.castSucc_lt_succ
      have hsum := (Finset.add_sum_erase Finset.univ
        (fun c : Fin (k + 1) =>
          (if c = r.castSucc then -(u x₀) else if c = r.succ then w x₀ else 0) *
            (U ^ (c : ℕ) * W ^ (k - (c : ℕ))))
        (Finset.mem_univ r.castSucc)).symm
      rw [hsum, if_pos rfl]
      have hr_mem : r.succ ∈ Finset.univ.erase r.castSucc :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.succ⟩
      rw [← Finset.add_sum_erase _ _ hr_mem, if_neg hne.symm, if_pos rfl]
      have hrest : ∑ c ∈ (Finset.univ.erase r.castSucc).erase r.succ,
          (if c = r.castSucc then -(u x₀) else if c = r.succ then w x₀ else 0) *
            (U ^ (c : ℕ) * W ^ (k - (c : ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have h1 : c ≠ r.succ := (Finset.mem_erase.mp hc).1
        have h2 : c ≠ r.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [h1, h2]
      rw [hrest, add_zero]
      rfl
    have hrew : (k + 1 - 1) = k := Nat.add_sub_cancel k 1
    simp only [hrew]
    rw [hsplit]
    have hpowW : k - (r : ℕ) = (k - 1 - (r : ℕ)) + 1 := by omega
    have hpowW2 : k - ((r : ℕ) + 1) = k - 1 - (r : ℕ) := by omega
    rw [hpowW, hpowW2, pow_succ, pow_succ]
    ring
  have hL_zero : L.mulVec (v' x₀) = 0 := by
    rw [hv'_eq x₀, hL_hom]
    have : w x₀ * u x₀ - u x₀ * w x₀ = 0 := by ring
    rw [this, zero_smul]
  -- Factor `L` through `elimCoord (v' x₀) c₀` via `Q := L.submatrix id c₀.succAbove`.
  let Q : Matrix (Fin k) (Fin k) K := L.submatrix id c₀.succAbove
  have hLQ : ∀ z : Fin (k + 1) → K,
      L.mulVec z = Q.mulVec (elimCoord (v' x₀) c₀ z) := by
    intro z
    conv_lhs => rw [vec_decomp_elimCoord hc₀ z]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL_zero, smul_zero, zero_add]
    funext r
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Q, Matrix.submatrix_apply, id_eq]
    calc ∑ c : Fin (k + 1), L r c * ∑ j : Fin k, elimCoord (v' x₀) c₀ z j *
            (if c = c₀.succAbove j then (1 : K) else 0)
        = ∑ c : Fin (k + 1), ∑ j : Fin k, L r c *
            (elimCoord (v' x₀) c₀ z j * (if c = c₀.succAbove j then (1 : K) else 0)) := by
          refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin k, ∑ c : Fin (k + 1),
            (if c = c₀.succAbove j then L r c * elimCoord (v' x₀) c₀ z j else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
      _ = ∑ j : Fin k, L r (c₀.succAbove j) * elimCoord (v' x₀) c₀ z j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
  let sc : Fin m → K := fun i => (w x₀ * u (x₀.succAbove i) - u x₀ * w (x₀.succAbove i))⁻¹
  have hsc_ne : ∀ i : Fin m, sc i ≠ 0 := by
    intro i
    apply inv_ne_zero
    have hne := hpd (x₀.succAbove i) x₀ (Fin.succAbove_ne x₀ i)
    have heq' : w x₀ * u (x₀.succAbove i) - u x₀ * w (x₀.succAbove i) =
        u (x₀.succAbove i) * w x₀ - u x₀ * w (x₀.succAbove i) := by ring
    rwa [heq']
  have hQ_apply : ∀ i : Fin m,
      sc i • Q.mulVec (elimCoord (v' x₀) c₀ (v' (x₀.succAbove i))) =
        homMomentVec k (u (x₀.succAbove i)) (w (x₀.succAbove i)) := by
    intro i
    rw [← hLQ, hv'_eq, hL_hom, smul_smul, inv_mul_cancel₀, one_smul]
    have hne := hpd (x₀.succAbove i) x₀ (Fin.succAbove_ne x₀ i)
    have heq' : w x₀ * u (x₀.succAbove i) - u x₀ * w (x₀.succAbove i) =
        u (x₀.succAbove i) * w x₀ - u x₀ * w (x₀.succAbove i) := by ring
    rwa [heq']
  -- Prove `Q.det ≠ 0` by evaluating on the first `k` projected points and invoking `det_homMomentVec`.
  have hQ_det : Q.det ≠ 0 := by
    let idx : Fin k → Fin m := fun j => ⟨j.val, by omega⟩
    have hidx : Function.Injective idx := fun a b h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
    have hmat_eq :
        (Matrix.of fun r : Fin k => sc (idx r) • Q.mulVec (elimCoord (v' x₀) c₀ (v' (x₀.succAbove (idx r))))) =
        Matrix.of fun r : Fin k => homMomentVec k (u (x₀.succAbove (idx r))) (w (x₀.succAbove (idx r))) := by
      ext r c; exact congrFun (hQ_apply (idx r)) c
    have hdet_lhs := det_of_smul_mulVec Q (fun r => sc (idx r))
      (fun r => elimCoord (v' x₀) c₀ (v' (x₀.succAbove (idx r))))
    rw [hmat_eq] at hdet_lhs
    have hpd' : ∀ a b : Fin k, a ≠ b →
        u (x₀.succAbove (idx a)) * w (x₀.succAbove (idx b)) -
          u (x₀.succAbove (idx b)) * w (x₀.succAbove (idx a)) ≠ 0 :=
      fun a b hab => hpd _ _ (Fin.succAbove_right_injective.ne (hidx.ne hab))
    have hdet_rhs_ne :
        (Matrix.of fun r : Fin k => homMomentVec k (u (x₀.succAbove (idx r))) (w (x₀.succAbove (idx r)))).det ≠ 0 := by
      rw [det_homMomentVec _ _ hpd']
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      exact hpd' b a (ne_of_gt (Finset.mem_Ioi.mp hb))
    intro hQ0
    rw [hQ0, mul_zero] at hdet_lhs
    exact hdet_rhs_ne hdet_lhs
  exact ⟨Q, sc, fun i => u (x₀.succAbove i), fun i => w (x₀.succAbove i), hQ_det, hsc_ne,
    fun i j hij => hpd _ _ (Fin.succAbove_right_injective.ne hij), hQ_apply⟩

/-- Iterated linear projection of an arc lying on an NRC from `d` points of the arc still lies on
an NRC, provided the linear map `L : Matrix (Fin r) (Fin (r + d)) K` kills those `d` points and
sends the remaining `m` points to an `m`-arc. -/
theorem liesOnNRC_of_linear_projection :
    ∀ {d r m : ℕ} (_hr : 1 ≤ r) (_hrm : r ≤ m)
      {v : Fin (m + d) → Fin (r + d) → K} (_hv : IsArc v) (_hnrc : LiesOnNRC v)
      {B : Finset (Fin (m + d))} (_hB : B.card = d)
      {L : Matrix (Fin r) (Fin (r + d)) K} (_hLB : ∀ b ∈ B, L.mulVec (v b) = 0)
      {emb : Fin m ↪ Fin (m + d)} (_hemb : ∀ i, emb i ∉ B)
      (_hw_arc : IsArc (fun i => L.mulVec (v (emb i)))),
      LiesOnNRC (fun i => L.mulVec (v (emb i))) := by
  intro d
  induction d with
  | zero =>
    intro r m hr hrm v hv hnrc B hB L _ emb _ hw_arc
    have hLdet : L.det ≠ 0 := by
      let idx : Fin r → Fin m := fun j => ⟨j.val, by omega⟩
      have hidx : Function.Injective idx :=
        fun a b h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
      have hdet := hw_arc idx hidx
      have hfac : (Matrix.of fun j : Fin r => L.mulVec (v (emb (idx j)))).det =
          (Matrix.of fun j : Fin r => v (emb (idx j))).det * L.det := by
        simpa using det_of_smul_mulVec L (fun _ => (1 : K)) (fun j => v (emb (idx j)))
      rw [hfac] at hdet
      exact right_ne_zero_of_mul hdet
    have hsub : LiesOnNRC (fun i : Fin m => v (emb i)) := liesOnNRC_comp_emb hnrc emb
    have hfn : (fun i : Fin m => L.mulVec (v (emb i))) =
        fun i : Fin m => (1 : K) • L.mulVec (v (emb i)) := by funext i; simp
    rw [hfn]
    exact (liesOnNRC_transform_iff hLdet (fun _ => one_ne_zero)).mpr hsub
  | succ d ih =>
    intro r m hr hrm v hv hnrc B hB L hLB emb hemb hw_arc
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (by omega) (by omega) hv b₀
    have hLb₀ : L.mulVec (v b₀) = 0 := hLB b₀ hb₀
    let L' : Matrix (Fin r) (Fin (r + d)) K := L.submatrix id c₀.succAbove
    have hLL' : ∀ z : Fin (r + d + 1) → K, L.mulVec z = L'.mulVec (elimCoord (v b₀) c₀ z) := by
      intro z
      conv_lhs => rw [vec_decomp_elimCoord hc₀ z]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hLb₀, smul_zero, zero_add]
      funext a
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, L', Matrix.submatrix_apply, id_eq]
      calc ∑ c : Fin (r + d + 1), L a c * ∑ j : Fin (r + d), elimCoord (v b₀) c₀ z j *
              (if c = c₀.succAbove j then (1 : K) else 0)
          = ∑ c : Fin (r + d + 1), ∑ j : Fin (r + d), L a c *
              (elimCoord (v b₀) c₀ z j * (if c = c₀.succAbove j then (1 : K) else 0)) := by
            refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin (r + d), ∑ c : Fin (r + d + 1),
              (if c = c₀.succAbove j then L a c * elimCoord (v b₀) c₀ z j else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
            split_ifs <;> ring
        _ = ∑ j : Fin (r + d), L a (c₀.succAbove j) * elimCoord (v b₀) c₀ z j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
    obtain ⟨Q, hQdet, hQeq⟩ := projectFrom_eq_elimCoord (v := v) (x₀ := b₀) hc₀
    have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
    let L₁ : Matrix (Fin r) (Fin (r + d)) K := L' * Q⁻¹
    have hL₁_apply : ∀ j : Fin (m + d),
        L₁.mulVec (projectFrom v b₀ j) = L.mulVec (v (b₀.succAbove j)) := by
      intro j
      rw [hQeq j, hLL', Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQu,
        Matrix.mul_one]
    let B₁ : Finset (Fin (m + d)) :=
      (B.erase b₀).preimage b₀.succAbove b₀.succAbove_right_injective.injOn
    have hB₁_map : B₁.map b₀.succAboveEmb = B.erase b₀ := by
      ext x
      simp only [B₁, Finset.mem_map, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
      · intro hx
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
        exact ⟨j, Finset.mem_preimage.mpr hx, rfl⟩
    have hB₁_card : B₁.card = d := by
      rw [← Finset.card_map b₀.succAboveEmb, hB₁_map, Finset.card_erase_of_mem hb₀, hB]
      omega
    have hL₁B₁ : ∀ b ∈ B₁, L₁.mulVec (projectFrom v b₀ b) = 0 := by
      intro b hb
      rw [hL₁_apply b]
      exact hLB (b₀.succAbove b) (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hb))
    have hemb_ne : ∀ i : Fin m, emb i ≠ b₀ := fun i h => hemb i (h ▸ hb₀)
    let emb₁_fn : Fin m → Fin (m + d) := fun i => Classical.choose (Fin.exists_succAbove_eq (hemb_ne i))
    have hemb₁_spec : ∀ i : Fin m, b₀.succAbove (emb₁_fn i) = emb i :=
      fun i => Classical.choose_spec (Fin.exists_succAbove_eq (hemb_ne i))
    let emb₁ : Fin m ↪ Fin (m + d) :=
      ⟨emb₁_fn, fun a b hab => emb.injective (by rw [← hemb₁_spec a, ← hemb₁_spec b, hab])⟩
    have hemb₁_not : ∀ i : Fin m, emb₁ i ∉ B₁ := by
      intro i hi
      exact hemb i (hemb₁_spec i ▸ Finset.mem_of_mem_erase (Finset.mem_preimage.mp hi))
    have hfn_eq : (fun i : Fin m => L₁.mulVec (projectFrom v b₀ (emb₁ i))) =
        fun i : Fin m => L.mulVec (v (emb i)) := by
      funext i; rw [hL₁_apply (emb₁ i)]; exact congrArg (fun x => L.mulVec (v x)) (hemb₁_spec i)
    rw [← hfn_eq]
    exact ih hr hrm (isArc_projectFrom (Nat.add_le_add_right hrm d) hv b₀)
      (liesOnNRC_projectFrom (Nat.le_trans hr (Nat.le_add_right r d)) (Nat.add_le_add_right hrm d)
        hv hnrc b₀)
      hB₁_card hL₁B₁ hemb₁_not (by rwa [hfn_eq])

/-- **All-Characteristic Non-NRC Rigidity of `projCurve`**:
Over **any** field `K` (of any characteristic, including `char 2`), for any `k ≥ 4`, if
`projCurve k t` is a `(k + 3)`-arc in `PG(k - 1, K)`, then it does NOT lie on a normal rational
curve (`¬ LiesOnNRC (projCurve k t)`). -/
theorem projCurve_no_nrc_subarc {k : ℕ} (hk : 4 ≤ k) {t : Fin (k + 3) → K}
    (harc : IsArc (projCurve k t)) :
    ¬ LiesOnNRC (projCurve k t) := by
  intro hnrc
  classical
  obtain ⟨ht_inj, hsum_ne⟩ := isArc_projCurve_imp (by omega) (by omega) harc
  -- Write `k = 3 + d` with `d = k - 3 ≥ 1` so `Fin (k + 3)` and `Fin k` match `Fin (6 + d)` / `Fin (3 + d)`.
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hk
  -- Now `k` is `4 + d'`, `k + 3` is `4 + d' + 3`. Reindex via `Fin.cast` to `6 + (d' + 1)` and `3 + (d' + 1)`.
  let d : ℕ := d' + 1
  have hkd : 4 + d' = 3 + d := by dsimp [d]; omega
  have hmd : 4 + d' + 3 = 6 + d := by dsimp [d]; omega
  -- Helper: for every `d`-subset `B ⊆ Fin (4 + d' + 3)`, `∑ b ∈ B, t b = -∑ i, t i`.
  have hsum_B_const : ∀ B : Finset (Fin (4 + d' + 3)), B.card = d →
      ∑ b ∈ B, t b = -∑ i : Fin (4 + d' + 3), t i := by
    intro B hB
    let σB : K := ∑ b ∈ B, t b
    let PB : K[X] := ∏ b ∈ B, (Polynomial.X - Polynomial.C (t b))
    have hPB := coeff_prod_X_sub_C_pred t B
    have hPB_deg : PB.natDegree ≤ d := by simpa [PB, hB] using hPB.1
    have hPB_lead : PB.coeff d = 1 := by simpa [PB, hB] using hPB.2.1
    have hPB_pred : PB.coeff (d - 1) = -σB := by
      have hne : B.Nonempty := Finset.card_pos.mp (by rw [hB]; dsimp [d]; omega)
      simpa [PB, σB, hB] using hPB.2.2 hne
    let q0 : K[X] := PB
    let q1 : K[X] := Polynomial.X * PB
    let q2 : K[X] := (Polynomial.X ^ 3 + Polynomial.C σB * Polynomial.X ^ 2) * PB
    let qs : Fin 3 → K[X] := ![q0, q1, q2]
    have hqs_deg : ∀ r : Fin 3, (qs r).natDegree ≤ 3 + d := by
      intro r
      fin_cases r
      · exact hPB_deg.trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by simp; omega)
      · calc q2.natDegree
            ≤ (Polynomial.X ^ 3 + Polynomial.C σB * Polynomial.X ^ 2).natDegree + PB.natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 3 + d := by
              refine Nat.add_le_add ?_ hPB_deg
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · simp
              · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hqs_van : ∀ r : Fin 3, (qs r).coeff (2 + d) = 0 := by
      intro r
      fin_cases r
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [qs, q0]; omega)
      · have : q1.natDegree ≤ d + 1 := Polynomial.natDegree_mul_le.trans (by simp; omega)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [qs]; omega)
      · change q2.coeff (2 + d) = 0
        dsimp only [q2]
        rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
        have h3 : (Polynomial.X ^ 3 * PB).coeff (2 + d) = PB.coeff (d - 1) := by
          have heq : 2 + d = (d - 1) + 3 := by dsimp [d]; omega
          rw [heq, Polynomial.coeff_X_pow_mul]
        have h2 : (Polynomial.X ^ 2 * PB).coeff (2 + d) = PB.coeff d := by
          have heq : 2 + d = d + 2 := Nat.add_comm 2 d
          rw [heq, Polynomial.coeff_X_pow_mul]
        rw [h3, h2, hPB_pred, hPB_lead]
        ring
    -- Evaluation via dot product with `projCurve (3 + d) t`.
    let degIdx : Fin (3 + d) → ℕ := fun j => if j.val + 1 < 3 + d then j.val else 3 + d
    let L : Matrix (Fin 3) (Fin (3 + d)) K := Matrix.of fun r j => (qs r).coeff (degIdx j)
    have hL_eval : ∀ (x : Fin (4 + d' + 3)) (r : Fin 3),
        L.mulVec (projCurve (3 + d) t x) r = (qs r).eval (t x) := by
      intro x r
      have hvan : (qs r).coeff (2 + d) = 0 := hqs_van r
      have hrange : ∑ n ∈ Finset.range (3 + d), (qs r).coeff n * t x ^ n =
          (∑ n ∈ Finset.range (2 + d), (qs r).coeff n * t x ^ n) +
            (qs r).coeff (2 + d) * t x ^ (2 + d) := by
        rw [show 3 + d = (2 + d) + 1 by omega, Finset.sum_range_succ]
      have hev : (qs r).eval (t x) =
          (∑ n ∈ Finset.range (2 + d), (qs r).coeff n * t x ^ n) +
            (qs r).coeff (3 + d) * t x ^ (3 + d) := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (hqs_deg r) (Nat.lt_succ_self (3 + d))),
          Finset.sum_range_succ, hrange, hvan, zero_mul, add_zero]
      rw [hev]
      simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, projCurve, degIdx]
      let e : Fin (3 + d) ≃ Fin ((2 + d) + 1) := finCongr (by omega)
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
      have hlast : (qs r).coeff (if (e.symm (Fin.last (2 + d))).val + 1 < 3 + d then
            (e.symm (Fin.last (2 + d))).val else 3 + d) *
          (if (e.symm (Fin.last (2 + d))).val + 1 < 3 + d then
            t x ^ (e.symm (Fin.last (2 + d))).val else t x ^ (3 + d)) =
          (qs r).coeff (3 + d) * t x ^ (3 + d) := by
        have hv : (e.symm (Fin.last (2 + d))).val = 2 + d := by
          simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last]
        rw [hv, if_neg (by omega), if_neg (by omega)]
      have hinit : ∑ j : Fin (2 + d),
          (qs r).coeff (if (e.symm j.castSucc).val + 1 < 3 + d then
            (e.symm j.castSucc).val else 3 + d) *
          (if (e.symm j.castSucc).val + 1 < 3 + d then
            t x ^ (e.symm j.castSucc).val else t x ^ (3 + d)) =
          ∑ n ∈ Finset.range (2 + d), (qs r).coeff n * t x ^ n := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hv : (e.symm j.castSucc).val = j.val := by simp [e]
        have hlt : j.val + 1 < 3 + d := by omega
        rw [hv, if_pos hlt, if_pos hlt]
      rw [hlast, hinit]
    -- Reindex `t` and `projCurve` to `Fin (6 + d)` and `Fin (3 + d)` cleanly.
    let eM : Fin (6 + d) ≃ Fin (4 + d' + 3) := finCongr hmd.symm
    let eK : Fin (3 + d) ≃ Fin (4 + d') := finCongr hkd.symm
    let t' : Fin (6 + d) → K := fun i => t (eM i)
    let v' : Fin (6 + d) → Fin (3 + d) → K := projCurve (3 + d) t'
    have hv'_eq : ∀ i : Fin (6 + d), v' i = fun j => projCurve (4 + d') t (eM i) (eK j) := by
      intro i; funext j
      simp only [v', projCurve, t', eK, finCongr_apply, Fin.val_cast, hkd]
    have hv'_arc : IsArc v' := by
      intro idx hidx
      have hmat : Matrix.of (fun r : Fin (3 + d) => v' (idx r)) =
          (Matrix.of fun r : Fin (4 + d') => projCurve (4 + d') t (eM (idx (eK.symm r)))).submatrix eK eK := by
        ext r c; simp [hv'_eq]
      rw [hmat, Matrix.det_submatrix_equiv_self eK]
      exact harc (fun r => eM (idx (eK.symm r))) (eM.injective.comp (hidx.comp eK.symm.injective))
    have hv'_nrc : LiesOnNRC v' := by
      rcases hnrc with ⟨P, s, u, w, hP, hs, hpd, heq⟩
      let P' : Matrix (Fin (3 + d)) (Fin (3 + d)) K := P.submatrix eK eK
      have hP' : P'.det ≠ 0 := by rw [Matrix.det_submatrix_equiv_self eK]; exact hP
      refine ⟨P', fun i => s (eM i), fun i => u (eM i), fun i => w (eM i), hP',
        fun i => hs (eM i), fun i j hij => hpd _ _ (eM.injective.ne hij), fun i => ?_⟩
      funext r
      have h1 := congrFun (heq (eM i)) (eK r)
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, P', Matrix.submatrix_apply,
        homMomentVec] at h1 ⊢
      have hsum : ∑ c : Fin (3 + d), P (eK r) (eK c) * v' i c =
          ∑ c : Fin (4 + d'), P (eK r) c * projCurve (4 + d') t (eM i) c := by
        rw [← Equiv.sum_comp eK]
        refine Finset.sum_congr rfl fun c _ => by rw [hv'_eq]
      rw [hsum]
      simpa [eK, hkd] using h1
    let B' : Finset (Fin (6 + d)) := B.map eM.symm.toEmbedding
    have hB'_card : B'.card = d := by rw [Finset.card_map, hB]
    have hLB' : ∀ b ∈ B', L.mulVec (v' b) = 0 := by
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
      funext r
      have hveq : v' (eM.symm.toEmbedding b0) = projCurve (3 + d) t b0 := by
        change projCurve (3 + d) t (eM (eM.symm b0)) = projCurve (3 + d) t b0
        rw [eM.apply_symm_apply]
      have hev : L.mulVec (v' (eM.symm.toEmbedding b0)) r = (qs r).eval (t b0) := by
        rw [hveq]; exact hL_eval b0 r
      rw [hev]
      have hPB0 : PB.eval (t b0) = 0 := by
        simp only [PB, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero hb0 (sub_self _)
      fin_cases r <;> simp [qs, q0, q1, q2, hPB0]
    let A : Finset (Fin (4 + d' + 3)) := Finset.univ \ B
    have hA_card : A.card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
      dsimp [d]; omega
    let embA : Fin 6 ↪ Fin (4 + d' + 3) := (A.orderEmbOfFin hA_card).toEmbedding
    let emb' : Fin 6 ↪ Fin (6 + d) := embA.trans eM.symm.toEmbedding
    have hemb'_not : ∀ j : Fin 6, emb' j ∉ B' := by
      intro j hj
      obtain ⟨b0, hb0, heq⟩ := Finset.mem_map.mp hj
      have hb_eq : b0 = embA j := eM.symm.injective heq
      have hmemA : embA j ∈ A := Finset.orderEmbOfFin_mem A hA_card j
      exact (Finset.mem_sdiff.mp hmemA).2 (hb_eq ▸ hb0)
    -- Compute `L.mulVec (v' (emb' j)) = PB.eval (t (embA j)) • wB j`.
    let wB : Fin 6 → Fin 3 → K := fun j =>
      ![1, t (embA j), t (embA j) ^ 3 + σB * t (embA j) ^ 2]
    have hLwB : ∀ j : Fin 6, L.mulVec (v' (emb' j)) = PB.eval (t (embA j)) • wB j := by
      intro j
      funext r
      have hveq : v' (emb' j) = projCurve (3 + d) t (embA j) := by
        change projCurve (3 + d) t (eM (eM.symm (embA j))) = projCurve (3 + d) t (embA j)
        rw [eM.apply_symm_apply]
      have hev : L.mulVec (v' (emb' j)) r = (qs r).eval (t (embA j)) := by
        rw [hveq]; exact hL_eval (embA j) r
      rw [hev]
      fin_cases r <;> simp [qs, q0, q1, q2, wB] <;> ring
    have hPB_ne : ∀ j : Fin 6, PB.eval (t (embA j)) ≠ 0 := by
      intro j
      have hnotB : embA j ∉ B := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem A hA_card j)).2
      simp only [PB, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      exact sub_ne_zero.mpr (ht_inj.ne (fun h => hnotB (h ▸ hb)))
    have hwB_arc : IsArc wB := by
      rw [isArc_iff_isArc6]
      intro a0 a1 a2 h01 h02 h12
      have hdet_alg : TruthMines.FanSystemConicRigidity.det3 (wB a0) (wB a1) (wB a2) =
          (t (embA a1) - t (embA a0)) * (t (embA a2) - t (embA a0)) *
            (t (embA a2) - t (embA a1)) *
            (t (embA a0) + t (embA a1) + t (embA a2) + σB) := by
        simp [TruthMines.FanSystemConicRigidity.det3, wB]; ring
      rw [hdet_alg]
      have hnot0 : embA a0 ∉ B := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem A hA_card a0)).2
      have hnot1 : embA a1 ∉ B := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem A hA_card a1)).2
      have hnot2 : embA a2 ∉ B := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem A hA_card a2)).2
      let S3 : Finset (Fin (4 + d' + 3)) := insert (embA a0) (insert (embA a1) (insert (embA a2) B))
      have h01' : embA a0 ≠ embA a1 := embA.injective.ne h01
      have h02' : embA a0 ≠ embA a2 := embA.injective.ne h02
      have h12' : embA a1 ≠ embA a2 := embA.injective.ne h12
      have hS3_card : S3.card = 4 + d' := by
        rw [Finset.card_insert_of_notMem (by simp [h01', h02', hnot0]),
          Finset.card_insert_of_notMem (by simp [h12', hnot1]),
          Finset.card_insert_of_notMem hnot2, hB]
        dsimp [d]; omega
      have hS3_sum : ∑ x ∈ S3, t x = t (embA a0) + t (embA a1) + t (embA a2) + σB := by
        rw [Finset.sum_insert (by simp [h01', h02', hnot0]),
          Finset.sum_insert (by simp [h12', hnot1]),
          Finset.sum_insert hnot2]
        dsimp [σB]; ring
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact sub_ne_zero.mpr (ht_inj.ne h01'.symm)
      · exact sub_ne_zero.mpr (ht_inj.ne h02'.symm)
      · exact sub_ne_zero.mpr (ht_inj.ne h12'.symm)
      · rw [← hS3_sum]; exact hsum_ne S3 hS3_card
    have hL_arc : IsArc (fun j => L.mulVec (v' (emb' j))) := by
      have hfn : (fun j => L.mulVec (v' (emb' j))) =
          fun j => PB.eval (t (embA j)) • (1 : Matrix (Fin 3) (Fin 3) K).mulVec (wB j) := by
        funext j; simp [hLwB j]
      rw [hfn]
      exact isArc_transform (by simp) hPB_ne hwB_arc
    have hL_nrc : LiesOnNRC (fun j => L.mulVec (v' (emb' j))) :=
      liesOnNRC_of_linear_projection (by omega) (by omega) hv'_arc hv'_nrc hB'_card hLB' hemb'_not hL_arc
    have hwB_nrc : LiesOnNRC wB := by
      have hfn : (fun j => L.mulVec (v' (emb' j))) =
          fun j => PB.eval (t (embA j)) • (1 : Matrix (Fin 3) (Fin 3) K).mulVec (wB j) := by
        funext j; simp [hLwB j]
      rw [hfn] at hL_nrc
      exact (liesOnNRC_transform_iff (by simp) hPB_ne).mp hL_nrc
    have hwB_conic : TruthMines.FanSystemConicRigidity.LiesOnConic wB :=
      (liesOnConic_iff_liesOnNRC hwB_arc).mpr hwB_nrc
    rcases hwB_conic with ⟨Q, hQ_nz, hQ_eval⟩
    -- Substitute `(1, X, X^3 + σB * X^2)` into `Q` to obtain a degree-6 polynomial `F` vanishing on `t '' A`.
    let F : K[X] :=
      Polynomial.C Q.q00 +
      Polynomial.C Q.q01 * Polynomial.X +
      Polynomial.C (Q.q11 + σB * Q.q02) * Polynomial.X ^ 2 +
      Polynomial.C (Q.q02 + σB * Q.q12) * Polynomial.X ^ 3 +
      Polynomial.C (Q.q12 + σB ^ 2 * Q.q22) * Polynomial.X ^ 4 +
      Polynomial.C (2 * σB * Q.q22) * Polynomial.X ^ 5 +
      Polynomial.C Q.q22 * Polynomial.X ^ 6
    have hF_eval : ∀ x : K, F.eval x = Q.eval ![1, x, x ^ 3 + σB * x ^ 2] := by
      intro x
      simp only [F, TruthMines.FanSystemConicRigidity.QuadForm3.eval,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    have hF_deg : F.natDegree ≤ 6 := by
      dsimp only [F]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · simp
                · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
              · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hF_c0 : F.coeff 0 = Q.q00 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X_zero,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero]
    have hF_c1 : F.coeff 1 = Q.q01 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_c2 : F.coeff 2 = Q.q11 + σB * Q.q02 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_c3 : F.coeff 3 = Q.q02 + σB * Q.q12 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_c4 : F.coeff 4 = Q.q12 + σB ^ 2 * Q.q22 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_c5 : F.coeff 5 = 2 * σB * Q.q22 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_c6 : F.coeff 6 = Q.q22 := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    have hF_ne : F ≠ 0 := by
      intro h0
      have hc6 : Q.q22 = 0 := by rw [← hF_c6, h0, Polynomial.coeff_zero]
      have hc4 : Q.q12 = 0 := by
        have := (hF_c4.symm.trans (by rw [h0, Polynomial.coeff_zero]))
        simpa [hc6] using this
      have hc3 : Q.q02 = 0 := by
        have := (hF_c3.symm.trans (by rw [h0, Polynomial.coeff_zero]))
        simpa [hc4] using this
      have hc2 : Q.q11 = 0 := by
        have := (hF_c2.symm.trans (by rw [h0, Polynomial.coeff_zero]))
        simpa [hc3] using this
      have hc1 : Q.q01 = 0 := by rw [← hF_c1, h0, Polynomial.coeff_zero]
      have hc0 : Q.q00 = 0 := by rw [← hF_c0, h0, Polynomial.coeff_zero]
      rcases hQ_nz with h | h | h | h | h | h
      · exact h hc0
      · exact h hc2
      · exact h hc6
      · exact h hc1
      · exact h hc3
      · exact h hc4
    have hF_roots : ∀ a ∈ A, F.eval (t a) = 0 := by
      intro a ha
      have hmem : a ∈ Set.range (A.orderEmbOfFin hA_card) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨j, rfl⟩ := hmem
      rw [hF_eval]
      exact hQ_eval j
    have hq22_ne : Q.q22 ≠ 0 := by
      intro h0
      have hdeg5 : F.natDegree ≤ 5 := by
        by_contra hgt
        push Not at hgt
        have h6 : F.natDegree = 6 := by omega
        have hlc : F.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, h6, hF_c6, h0]
        exact hF_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
      have hsub : A.image t ⊆ F.roots.toFinset := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot]
        exact hF_roots a ha
      have hle : 6 ≤ F.roots.card := by
        calc 6 = (A.image t).card := by rw [Finset.card_image_of_injective A ht_inj, hA_card]
          _ ≤ F.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ F.roots.card := Multiset.toFinset_card_le _
      have hbd := Polynomial.card_roots' F
      omega
    -- Compare `F` with `C Q.q22 * ∏ a ∈ A, (X - C (t a))`.
    let PA : K[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C (t a))
    have hPA := coeff_prod_X_sub_C_pred t A
    have hPA_deg : PA.natDegree ≤ 6 := by simpa [PA, hA_card] using hPA.1
    have hPA_lead : PA.coeff 6 = 1 := by simpa [PA, hA_card] using hPA.2.1
    have hPA_pred : PA.coeff 5 = -∑ a ∈ A, t a := by
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      simpa [PA, hA_card] using hPA.2.2 hne
    let H : K[X] := F - Polynomial.C Q.q22 * PA
    have hH_zero : H = 0 := by
      by_contra hH_ne
      have hH_deg6 : H.natDegree ≤ 6 :=
        (Polynomial.natDegree_sub_le F _).trans
          (max_le hF_deg ((Polynomial.natDegree_C_mul_le _ _).trans hPA_deg))
      have hH_c6 : H.coeff 6 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hF_c6, hPA_lead, mul_one, sub_self]
      have hH_deg5 : H.natDegree ≤ 5 := by
        by_contra hgt
        push Not at hgt
        have h6 : H.natDegree = 6 := by omega
        have hlc : H.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, h6, hH_c6]
        exact hH_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
      have hsub : A.image t ⊆ H.roots.toFinset := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hH_ne, Polynomial.IsRoot]
        have hPA0 : PA.eval (t a) = 0 := by
          simp only [PA, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact Finset.prod_eq_zero ha (sub_self _)
        simp [H, hF_roots a ha, hPA0]
      have hle : 6 ≤ H.roots.card := by
        calc 6 = (A.image t).card := by rw [Finset.card_image_of_injective A ht_inj, hA_card]
          _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ H.roots.card := Multiset.toFinset_card_le _
      have hbd := Polynomial.card_roots' H
      omega
    have hF_eq : F = Polynomial.C Q.q22 * PA := sub_eq_zero.mp hH_zero
    have hc5_eq : 2 * σB * Q.q22 = Q.q22 * (-∑ a ∈ A, t a) := by
      have := congrArg (fun p : K[X] => p.coeff 5) hF_eq
      rw [hF_c5, Polynomial.coeff_C_mul, hPA_pred] at this
      exact this
    have h2σ : 2 * σB = -∑ a ∈ A, t a := by
      have hmul : Q.q22 * (2 * σB - (-∑ a ∈ A, t a)) = 0 := by linear_combination hc5_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq22_ne)
    have hsum_all : (∑ a ∈ A, t a) + σB = ∑ i : Fin (4 + d' + 3), t i := by
      have hdisj : Disjoint A B := Finset.sdiff_disjoint
      have hunion : A ∪ B = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ B)
      rw [← Finset.sum_union hdisj, hunion]
    linear_combination h2σ - hsum_all
  -- Pick two `d`-subsets differing in one element to contradict injectivity of `t`.
  let B0 : Finset (Fin (4 + d' + 3)) := Finset.univ.filter fun i => i.val < d'
  have hB0_card : B0.card = d' := by
    refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range d')
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Fin.ext h
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  let x1 : Fin (4 + d' + 3) := ⟨d', by omega⟩
  let x2 : Fin (4 + d' + 3) := ⟨d' + 1, by omega⟩
  have hx1 : x1 ∉ B0 := by simp [B0, x1]
  have hx2 : x2 ∉ B0 := by simp [B0, x2]
  have h1 := hsum_B_const (insert x1 B0) (by rw [Finset.card_insert_of_notMem hx1, hB0_card])
  have h2 := hsum_B_const (insert x2 B0) (by rw [Finset.card_insert_of_notMem hx2, hB0_card])
  rw [Finset.sum_insert hx1] at h1
  rw [Finset.sum_insert hx2] at h2
  have hteq : t x1 = t x2 := by linear_combination h1 - h2
  have hxeq : x1 = x2 := ht_inj hteq
  have hval := congrArg Fin.val hxeq
  simp [x1, x2] at hval

end NonNrcRigidity

section RefutationAndMdsSlopeBarrier

/-- **Unconditional Refutation of Conjecture D(3) (NRC-Defect Stratification at `j = 3`)**:
In `PG(6, GaloisField 3 12)` (`k = 7, e = 1, m = 12 = 2k - 3 + e`, `j = 3`), there exists an
explicit `12`-arc `v : Fin 12 → Fin 7 → GaloisField 3 12` such that:
1. `IsArc v`,
2. Chowdhury's matrix `M_v^{↑1}` has a nonzero left-kernel vector (`∃ C, |C| = 6 ∧ y C ≠ 0`),
3. **No** `10`-subarc (`m - (j - 1) = 10`) lies on a normal rational curve (`∀ f : Fin 10 ↪ Fin 12, ¬ LiesOnNRC (v ∘ f)`). -/
theorem disproof_of_nrc_defect_stratification_j3 :
    ∃ v : Fin 12 → Fin 7 → GaloisField 3 12,
      IsArc v ∧
      (∃ y : Finset (Fin 12) → GaloisField 3 12,
        (∃ C : Finset (Fin 12), C.card = 6 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel v 1 y) ∧
      ∀ f : Fin 10 ↪ Fin 12, ¬ LiesOnNRC (fun i => v (f i)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 12
  have hfr : Module.finrank (ZMod 3) K = 12 := GaloisField.finrank (p := 3) (by decide : 12 ≠ 0)
  let b0 := Module.Basis.ofVectorSpace (ZMod 3) K
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 3) K) = 12 := by
    rw [← Module.finrank_eq_card_basis b0, hfr]
  let b : Module.Basis (Fin 12) (ZMod 3) K := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let t : Fin 12 → K := fun i => b i
  have ht_inj : Function.Injective t := b.injective
  have hsum_ne : ∀ S : Finset (Fin 12), S.card = 7 → ∑ i ∈ S, t i ≠ 0 := by
    intro S hS h0
    let c : Fin 12 → ZMod 3 := fun i => if i ∈ S then 1 else 0
    have hlin : ∑ i : Fin 12, c i • b i = 0 := by
      have hrew : ∑ i : Fin 12, c i • b i = ∑ i ∈ S, b i := by
        simp only [c, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrew]
      exact h0
    have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hlin
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h10 : (1 : ZMod 3) = 0 := by simpa [c, hi₀] using hc0 i₀
    exact one_ne_zero h10
  have harc : IsArc (projCurve 7 t) := isArc_projCurve_of (by omega) ht_inj hsum_ne
  obtain ⟨y, hsupp, hker⟩ :=
    projCurve_chowdhury_kernel_nonzero (p := 3) (m := 12) (r := 5) (e := 1)
      (by omega) (by omega) harc
  refine ⟨projCurve 7 t, harc, ⟨y, hsupp, hker⟩, fun f => ?_⟩
  have hsub_arc : IsArc (projCurve 7 (fun i => t (f i))) := isArc_comp_emb harc f
  exact projCurve_no_nrc_subarc (k := 7) (by omega) hsub_arc

/-- **MDS Slope Barrier for Projected-NRC Obstructions**:
For any odd prime `p ≥ 3`, field size `q`, dimension `k`, and Fan lift parameter `e` with
`2 * k + e = q + 5` (so `m = q + 2 = 2k - 3 + e` on a hypothetical `(q + 2)`-arc in `PG(k - 1)`),
whenever `(2 * p - 3) * q + 11 * p - 14 ≤ (4 * p - 5) * k`, both numerical hypotheses of
`projCurve_chowdhury_kernel_nonzero` hold at `m = q + 2` (`2 * e + 1 ≤ k` and
`(k - 1) + (p - 1) * (2 * e + 1) ≤ q + 2`). -/
theorem projected_nrc_mds_slope_barrier {p q k e : ℕ} (hp : 3 ≤ p) (he : 2 * k + e = q + 5)
    (hslope : (2 * p - 3) * q + 11 * p - 14 ≤ (4 * p - 5) * k) :
    2 * e + 1 ≤ k ∧ (k - 1) + (p - 1) * (2 * e + 1) ≤ q + 2 := by
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp only [mul_zero] at hslope
    have : 11 * p ≥ 33 := by omega
    omega
  -- First establish `2 * e + 1 ≤ k` (equivalently `2 * q + 11 ≤ 5 * k`).
  have h2q : 2 * q + 11 ≤ 5 * k := by
    have h1 : (4 * p - 5) * (2 * q + 11) ≤ 5 * ((2 * p - 3) * q + 11 * p - 14) := by
      zify [show 3 ≤ 2 * p by omega, show 5 ≤ 4 * p by omega,
        show 14 ≤ (2 * p - 3) * q + 11 * p by omega]
      nlinarith
    have h2 : (4 * p - 5) * (2 * q + 11) ≤ (4 * p - 5) * (5 * k) := by
      calc (4 * p - 5) * (2 * q + 11)
          ≤ 5 * ((2 * p - 3) * q + 11 * p - 14) := h1
        _ ≤ 5 * ((4 * p - 5) * k) := Nat.mul_le_mul_left 5 hslope
        _ = (4 * p - 5) * (5 * k) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hdle : 2 * e + 1 ≤ k := by omega
  -- Second establish `(k - 1) + (p - 1) * (2 * e + 1) ≤ q + 2`.
  have hm0 : (k - 1) + (p - 1) * (2 * e + 1) ≤ q + 2 := by
    zify [hk_ge1, show 1 ≤ p by omega, show 3 ≤ 2 * p by omega, show 5 ≤ 4 * p by omega,
      show 14 ≤ (2 * p - 3) * q + 11 * p by omega] at hslope he ⊢
    nlinarith
  exact ⟨hdle, hm0⟩

/-- Strict position of the projected-NRC barrier slope `(2p - 3) / (4p - 5)` strictly between
Fan's MDS slope `(p - 2) / (2p - 3)` and the duality midpoint `1 / 2` for every odd prime `p ≥ 3`. -/
theorem projected_nrc_slope_strictly_inside_open_band {p : ℕ} (hp : 3 ≤ p) :
    (p - 2) * (4 * p - 5) < (2 * p - 3) * (2 * p - 3) ∧
    2 * (2 * p - 3) < 4 * p - 5 := by
  constructor
  · zify [show 2 ≤ p by omega, show 5 ≤ 4 * p by omega, show 3 ≤ 2 * p by omega]
    nlinarith
  · omega

/-- Characteristic-3 specialization (`7 * k ≥ 3 * q + 19`), including the numerical instance `q = 81, k = 38, e = 10` (`m₀ = 79 ≤ 83 = q + 2`, strictly inside the open
half-band `[30, 41]`). -/
theorem projected_nrc_mds_barrier_char3 {q k e : ℕ} (he : 2 * k + e = q + 5)
    (hslope : 3 * q + 19 ≤ 7 * k) :
    2 * e + 1 ≤ k ∧ (k - 1) + 2 * (2 * e + 1) ≤ q + 2 :=
  projected_nrc_mds_slope_barrier (p := 3) (by omega) he (by simpa using hslope)

end RefutationAndMdsSlopeBarrier

end TruthMines.ArcMatrixKernelRigidity
