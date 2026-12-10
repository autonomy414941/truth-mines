import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TruthMines.ArcMatrixKernelRigidity.ArcAndNrc

/-!
# Chowdhury's Arc Matrix `M_v^{↑e}`, Universal Double-Projection, and Zero-Extension

This module formalizes the exact left-kernel equations of Chowdhury's matrix `M_v^{↑e}` and Fan's
higher matching system `D_r^{(e)}` for an arc `v : Fin m → Fin (r + 2) → K` over any field `K`,
and proves two universal structural theorems:

1. **Single- and Double-Projection Theorems** (`chowdhury_single_projection`,
   `chowdhury_double_projection_to_fan_and_chowdhury`):
   projecting an arc `v : Fin (m + 2) → Fin (r + 4) → K` from two distinct points `x₁ ≠ x₂`
   maps any left-kernel vector `y` of `M_v^{↑e}` to a vector `y₂` on the doubly-projected arc
   `v₂ : Fin m → Fin (r + 2) → K` lying simultaneously in:
   - `InChowdhuryLeftKernel v₂ e` (for all `m`), and
   - `InFanKernelD v₂ e` (whenever `(2 : K) ≠ 0` and `m = 2 * r + 3 + e`, i.e., `m + 2 = 2k - 3 + e`),
   with `y₂ A ≠ 0` iff `y (insert x₁ (insert x₂ (A.map emb))) ≠ 0`.
2. **Universal Zero-Extension Theorem** (`chowdhury_zero_extension`,
   `chowdhury_zero_extension_orderEmb`):
   over any field `K`, if `v : Fin m → Fin (r + 2) → K` is an arc and `Sub ⊆ Fin m` has size
   `|Sub| ≥ r + 1 + e`, then any left-kernel vector of `M_{v|_{Sub}}^{↑e}` extends by `0` outside
   `Sub` to a left-kernel vector of `M_v^{↑e}`.
-/

namespace TruthMines.ArcMatrixKernelRigidity

open Finset Matrix Polynomial

section DeterminantAndOrderHelpers

variable {K : Type*} [CommRing K]

/-- Two strictly monotone functions `Fin n → Fin m` with the same range are equal. -/
theorem strictMono_eq_of_range_eq {m n : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : ∀ x : Fin m, (∃ i, f i = x) ↔ (∃ i, g i = x)) :
    f = g := by
  funext i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have hle1 : g i ≤ f i := by
      obtain ⟨j, hj⟩ := (hrange (f i)).mp ⟨i, rfl⟩
      by_cases hji : j < i
      · have hfg : f j = g j := ih j.val (h ▸ hji) j rfl
        have : f j < f i := hf hji
        rw [hfg, hj] at this
        exact (lt_irrefl _ this).elim
      · exact (hg.monotone (le_of_not_gt hji)).trans hj.le
    have hle2 : f i ≤ g i := by
      obtain ⟨j, hj⟩ := (hrange (g i)).mpr ⟨i, rfl⟩
      by_cases hji : j < i
      · have hfg : f j = g j := ih j.val (h ▸ hji) j rfl
        have : g j < g i := hg hji
        rw [← hfg, hj] at this
        exact (lt_irrefl _ this).elim
      · exact (hf.monotone (le_of_not_gt hji)).trans hj.le
    exact le_antisymm hle2 hle1

/-- Product of `f` over `C.orderEmbOfFin hC` equals the product over `C`. -/
theorem prod_orderEmbOfFin {m n : ℕ} {C : Finset (Fin m)} (hC : C.card = n) (f : Fin m → K) :
    ∏ j : Fin n, f (C.orderEmbOfFin hC j) = ∏ c ∈ C, f c := by
  refine Finset.prod_bij (fun j _ => C.orderEmbOfFin hC j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.orderEmbOfFin_mem C hC j
  · intro a _ b _ hab
    exact (C.orderEmbOfFin hC).injective hab
  · intro c hc
    have hmem : c ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]
      exact hc
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro _ _; rfl

/-- Order embedding of `A.map f.toEmbedding` for a strictly monotone embedding `f : Fin m ↪o Fin m'`. -/
theorem orderEmbOfFin_map {m m' n : ℕ} (f : Fin m ↪o Fin m') {A : Finset (Fin m)}
    (hA : A.card = n) (hB : (A.map f.toEmbedding).card = n) (j : Fin n) :
    (A.map f.toEmbedding).orderEmbOfFin hB j = f (A.orderEmbOfFin hA j) := by
  have heq : ((A.map f.toEmbedding).orderEmbOfFin hB : Fin n → Fin m') =
      fun t => f (A.orderEmbOfFin hA t) := by
    apply strictMono_eq_of_range_eq
    · exact (A.map f.toEmbedding).orderEmbOfFin hB |>.strictMono
    · exact f.strictMono.comp (A.orderEmbOfFin hA).strictMono
    · intro x
      constructor
      · rintro ⟨t, rfl⟩
        have hmem := Finset.orderEmbOfFin_mem (A.map f.toEmbedding) hB t
        rw [Finset.mem_map] at hmem
        obtain ⟨a, ha, hfa⟩ := hmem
        have hrange : a ∈ Set.range (A.orderEmbOfFin hA) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        obtain ⟨t', rfl⟩ := hrange
        exact ⟨t', hfa⟩
      · rintro ⟨t, rfl⟩
        have hmem : f (A.orderEmbOfFin hA t) ∈ A.map f.toEmbedding :=
          Finset.mem_map.mpr ⟨A.orderEmbOfFin hA t, Finset.orderEmbOfFin_mem A hA t, rfl⟩
        have hrange : f (A.orderEmbOfFin hA t) ∈ Set.range ((A.map f.toEmbedding).orderEmbOfFin hB) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        exact hrange
  exact congrFun heq j

/-- Order embedding of `insert i S` in terms of `Fin.insertNth` at position `|(S.filter (· < i))|`. -/
theorem orderEmbOfFin_insert {m r : ℕ} {S : Finset (Fin m)} (hS : S.card = r)
    {i : Fin m} (hi : i ∉ S) (hC : (insert i S).card = r + 1) :
    let p : Fin (r + 1) :=
      ⟨(S.filter (· < i)).card, by
        have := Finset.card_le_card (Finset.filter_subset (· < i) S)
        omega⟩
    ((insert i S).orderEmbOfFin hC : Fin (r + 1) → Fin m) =
      Fin.insertNth p i (S.orderEmbOfFin hS) := by
  intro p
  let T : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => S.orderEmbOfFin hS j < i)
  have hT_card : T.card = p.val := by
    change T.card = (S.filter (· < i)).card
    refine Finset.card_bij (fun j _ => S.orderEmbOfFin hS j) ?_ ?_ ?_
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS j, hj⟩
    · intro a _ b _ hab
      exact (S.orderEmbOfFin hS).injective hab
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hrange : x ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨j, rfl⟩ := hrange
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx.2⟩, rfl⟩
  let L : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < p.val)
  have hL_card : L.card = p.val := by
    have hple : p.val ≤ r := by
      have := Finset.card_le_card (Finset.filter_subset (· < i) S)
      dsimp [p]; omega
    refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range p.val)
    · intro j hj
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hT_sub_L : T ⊆ L := by
    intro j hj
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push Not at hge
    -- Every j' ≤ j lies in T, giving ≥ j.val + 1 ≥ p.val + 1 elements in T.
    let Down : Finset (Fin r) := Finset.univ.filter (fun j' : Fin r => j'.val ≤ j.val)
    have hDown_sub : Down ⊆ T := by
      intro j' hj'
      simp only [Down, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ((S.orderEmbOfFin hS).monotone (Fin.le_def.mpr hj')).trans_lt hj
    have hDown_card : Down.card = j.val + 1 := by
      refine (Finset.card_bij (fun j' _ => j'.val) ?_ ?_ ?_).trans (Finset.card_range (j.val + 1))
      · intro j' hj'
        simp only [Down, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        exact Finset.mem_range.mpr (by omega)
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_range] at hk
        have hjlt : j.val < r := j.isLt
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ j.val by omega⟩, rfl⟩
    have hle := Finset.card_le_card hDown_sub
    omega
  have hTL : T = L := Finset.eq_of_subset_of_card_le hT_sub_L (by omega)
  have hlt_iff : ∀ j : Fin r, S.orderEmbOfFin hS j < i ↔ j.val < p.val := by
    intro j
    have hmem : j ∈ T ↔ j ∈ L := by rw [hTL]
    simpa [T, L] using hmem
  have hgt_of_ge : ∀ j : Fin r, p.val ≤ j.val → i < S.orderEmbOfFin hS j := by
    intro j hge
    have hnotlt : ¬ S.orderEmbOfFin hS j < i := by
      rw [hlt_iff]; omega
    have hne : S.orderEmbOfFin hS j ≠ i := fun heq =>
      hi (heq ▸ Finset.orderEmbOfFin_mem S hS j)
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
  have hf_mono : StrictMono (Fin.insertNth p i (S.orderEmbOfFin hS)) := by
    intro a b hab
    by_cases hap : a = p
    · subst hap
      have hbp : b ≠ p := ne_of_gt hab
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbp
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hle : p.val ≤ b'.val := by
        by_contra hlt
        push Not at hlt
        have hlt' : b'.castSucc < p := Fin.lt_def.mpr hlt
        have : p.succAbove b' = b'.castSucc := Fin.succAbove_of_castSucc_lt p b' hlt'
        rw [this] at hab
        exact (lt_asymm hab hlt').elim
      exact hgt_of_ge b' hle
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hap
      by_cases hbp : b = p
      · subst hbp
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have hlt : a'.val < p.val := by
          by_contra hge
          push Not at hge
          have hle' : p ≤ a'.castSucc := Fin.le_def.mpr hge
          have : p.succAbove a' = a'.succ := Fin.succAbove_of_le_castSucc p a' hle'
          rw [this] at hab
          exact absurd (Fin.lt_def.mp hab) (by simp; omega)
        exact (hlt_iff a').mpr hlt
      · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbp
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact (S.orderEmbOfFin hS).strictMono (p.succAboveOrderEmb.strictMono.lt_iff_lt.mp hab)
  apply strictMono_eq_of_range_eq ((insert i S).orderEmbOfFin hC).strictMono hf_mono
  intro x
  constructor
  · rintro ⟨q, rfl⟩
    have hmem := Finset.orderEmbOfFin_mem (insert i S) hC q
    rcases Finset.mem_insert.mp hmem with hqi | hxS
    · exact ⟨p, (Fin.insertNth_apply_same (α := fun _ => Fin m) p i (S.orderEmbOfFin hS)).trans hqi.symm⟩
    · have hrange : ((insert i S).orderEmbOfFin hC) q ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨j, hj⟩ := hrange
      exact ⟨p.succAbove j,
        (Fin.insertNth_apply_succAbove (α := fun _ => Fin m) p i (S.orderEmbOfFin hS) j).trans hj⟩
  · rintro ⟨q, rfl⟩
    have hmem : Fin.insertNth (α := fun _ => Fin m) p i (S.orderEmbOfFin hS) q ∈ insert i S := by
      by_cases hqp : q = p
      · subst hqp; rw [Fin.insertNth_apply_same]; exact Finset.mem_insert_self i S
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hqp
        rw [Fin.insertNth_apply_succAbove]
        exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S hS j)
    have hrange : Fin.insertNth (α := fun _ => Fin m) p i (S.orderEmbOfFin hS) q ∈
        Set.range ((insert i S).orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    exact hrange

/-- Moving row `p` of an `(n + 1) × (n + 1)` matrix to row `0` multiplies its determinant by `(-1)^p`. -/
theorem det_cons_succAbove {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (p : Fin (n + 1)) :
    (Matrix.of (Fin.cons (M p) (fun j : Fin n => M (p.succAbove j)))).det =
      (-1 : K) ^ (p : ℕ) * M.det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of (Fin.cons (M p) (fun j : Fin n => M (p.succAbove j)))
  change A.det = (-1 : K) ^ (p : ℕ) * M.det
  rw [Matrix.det_succ_row A 0, Matrix.det_succ_row M p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsub : A.submatrix (0 : Fin (n + 1)).succAbove c.succAbove =
      M.submatrix p.succAbove c.succAbove := by
    ext r j
    simp [A, Fin.succAbove_zero]
  have hrow0 : A 0 c = M p c := rfl
  rw [hsub, hrow0]
  have hsign : (-1 : K) ^ ((0 : Fin (n + 1)).val + (c : ℕ)) =
      (-1 : K) ^ (p : ℕ) * (-1 : K) ^ ((p : ℕ) + (c : ℕ)) := by
    rw [Fin.val_zero, zero_add, ← pow_add]
    have h2 : (p : ℕ) + ((p : ℕ) + (c : ℕ)) = 2 * (p : ℕ) + (c : ℕ) := by omega
    rw [h2, pow_add, pow_mul]
    norm_num
  rw [hsign]
  ring

/-- Swapping the first two rows of an `(n + 2) × (n + 2)` matrix negates its determinant. -/
theorem det_swap_first_two {n : ℕ} (u w : Fin (n + 2) → K) (rest : Fin n → Fin (n + 2) → K) :
    (Matrix.of (Fin.cons u (Fin.cons w rest))).det =
      -(Matrix.of (Fin.cons w (Fin.cons u rest))).det := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (Fin.cons w (Fin.cons u rest))
  let p1 : Fin (n + 2) := ⟨1, by omega⟩
  have hcons : Matrix.of (Fin.cons (M p1) (fun j : Fin (n + 1) => M (p1.succAbove j))) =
      Matrix.of (Fin.cons u (Fin.cons w rest)) := by
    ext r c
    cases r using Fin.cases with
    | zero =>
      have hp1 : p1 = (0 : Fin (n + 1)).succ := Fin.ext rfl
      simp [M, hp1]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have hlt : (0 : Fin (n + 1)).castSucc < p1 := Fin.lt_def.mpr (by simp [p1])
        rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero,
          Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      | succ t =>
        have hle : p1 ≤ t.succ.castSucc := Fin.le_def.mpr (by simp [p1])
        rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
          Fin.succAbove_of_le_castSucc _ _ hle]
        rfl
  rw [← hcons, det_cons_succAbove M p1]
  simp [p1, M]

/-- Moving row `p.succ` to row `1` while keeping row `0` fixed multiplies the determinant by
`(-1)^p`. -/
theorem det_cons_insertNth {n : ℕ} (u i : Fin (n + 2) → K) (rest : Fin n → Fin (n + 2) → K)
    (p : Fin (n + 1)) :
    (Matrix.of (Fin.cons u (Fin.insertNth p i rest))).det =
      (-1 : K) ^ (p : ℕ) * (Matrix.of (Fin.cons u (Fin.cons i rest))).det := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (Fin.cons u (Fin.insertNth p i rest))
  have h1 := det_cons_succAbove M p.succ
  have hM1 : Matrix.of (Fin.cons (M p.succ) (fun j : Fin (n + 1) => M (p.succ.succAbove j))) =
      Matrix.of (Fin.cons i (Fin.cons u rest)) := by
    ext r c
    cases r using Fin.cases with
    | zero =>
      simp [M, Fin.insertNth_apply_same]
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        have hlt : (0 : Fin (n + 1)).castSucc < p.succ := Fin.lt_def.mpr (by simp)
        rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero,
          Fin.succAbove_of_castSucc_lt _ _ hlt]
        rfl
      | succ t =>
        have hss : p.succ.succAbove t.succ = (p.succAbove t).succ := by
          by_cases htp : t.castSucc < p
          · have h1 : t.succ.castSucc < p.succ := Fin.lt_def.mpr (by
              have := Fin.lt_def.mp htp; simp at this ⊢; omega)
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ htp]
            exact Fin.ext (by simp)
          · have hle : p ≤ t.castSucc := le_of_not_gt htp
            have h1 : p.succ ≤ t.succ.castSucc := Fin.le_def.mpr (by
              have := Fin.le_def.mp hle; simp at this ⊢; omega)
            rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hle]
        rw [Matrix.of_apply, Matrix.of_apply, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, hss]
        simp [M, Fin.insertNth_apply_succAbove]
  rw [hM1, det_swap_first_two i u rest] at h1
  have hmul : (-1 : K) ^ (p : ℕ) * ((-1 : K) ^ ((p.succ : ℕ))) = -1 := by
    rw [Fin.val_succ, ← pow_add]
    have h2 : (p : ℕ) + ((p : ℕ) + 1) = 2 * (p : ℕ) + 1 := by omega
    rw [h2, pow_add, pow_mul]
    norm_num
  have hstep : (-1 : K) ^ (p : ℕ) * (-(Matrix.of (Fin.cons u (Fin.cons i rest))).det) =
      (-1 : K) ^ (p : ℕ) * ((-1 : K) ^ (p.succ : ℕ) * M.det) :=
    congrArg (fun x => (-1 : K) ^ (p : ℕ) * x) h1
  rw [← mul_assoc, hmul] at hstep
  linear_combination hstep

end DeterminantAndOrderHelpers

section ChowdhuryDefinitions

variable {K : Type*} [Field K]

/-- Determinant `det(v u, v_{C_0}, ..., v_{C_r})` with `C` in its inherited order from `Fin m`
(and `0` if `C.card ≠ r + 1`). Matches the exact sign-free row convention of Chowdhury's matrix. -/
noncomputable def detRow {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (u : Fin m) (C : Finset (Fin m)) : K :=
  if hC : C.card = r + 1 then
    (Matrix.of (Fin.cons (v u) (fun j : Fin (r + 1) => v (C.orderEmbOfFin hC j)))).det
  else 0

theorem detRow_of_card_ne {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (u : Fin m) {C : Finset (Fin m)} (hC : C.card ≠ r + 1) :
    detRow v u C = 0 := by
  simp [detRow, hC]

theorem detRow_of_mem {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    {u : Fin m} {C : Finset (Fin m)} (hu : u ∈ C) :
    detRow v u C = 0 := by
  by_cases hC : C.card = r + 1
  · simp only [detRow, dif_pos hC]
    have hrange : u ∈ Set.range (C.orderEmbOfFin hC) := by
      rw [Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨j, hj⟩ := hrange
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm ?_
    funext c
    simp [hj]
  · simp [detRow, hC]

theorem detRow_ne_zero_of_isArc {m r : ℕ} {v : Fin m → Fin (r + 2) → K} (hv : IsArc v)
    {u : Fin m} {C : Finset (Fin m)} (hC : C.card = r + 1) (hu : u ∉ C) :
    detRow v u C ≠ 0 := by
  simp only [detRow, dif_pos hC]
  let idx : Fin (r + 2) → Fin m := Fin.cons u (fun j => C.orderEmbOfFin hC j)
  have hidx : Function.Injective idx := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [idx, Fin.cons_zero, Fin.cons_succ] at hab
        exact (hu (hab ▸ Finset.orderEmbOfFin_mem C hC j)).elim
    | succ j =>
      cases b using Fin.cases with
      | zero =>
        simp only [idx, Fin.cons_zero, Fin.cons_succ] at hab
        exact (hu (hab.symm ▸ Finset.orderEmbOfFin_mem C hC j)).elim
      | succ j' =>
        simp only [idx, Fin.cons_succ] at hab
        exact congrArg Fin.succ ((C.orderEmbOfFin hC).injective hab)
  have hmat : Matrix.of (Fin.cons (v u) (fun j => v (C.orderEmbOfFin hC j))) =
      Matrix.of (fun t => v (idx t)) := by
    ext t c
    refine Fin.cases rfl (fun _ => rfl) t
  rw [hmat]
  exact hv idx hidx

theorem detRow_transform {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (P : Matrix (Fin (r + 2)) (Fin (r + 2)) K) (s : Fin m → K)
    (u : Fin m) (C : Finset (Fin m)) :
    detRow (fun i => s i • P.mulVec (v i)) u C =
      P.det * s u * (∏ c ∈ C, s c) * detRow v u C := by
  by_cases hC : C.card = r + 1
  · simp only [detRow, dif_pos hC]
    let w : Fin (r + 2) → Fin (r + 2) → K :=
      Fin.cons (v u) (fun j => v (C.orderEmbOfFin hC j))
    let sw : Fin (r + 2) → K := Fin.cons (s u) (fun j => s (C.orderEmbOfFin hC j))
    have hmat : Matrix.of (Fin.cons (s u • P.mulVec (v u))
        (fun j : Fin (r + 1) => s (C.orderEmbOfFin hC j) • P.mulVec (v (C.orderEmbOfFin hC j)))) =
        Matrix.of (fun t => sw t • P.mulVec (w t)) := by
      ext t c
      refine Fin.cases rfl (fun _ => rfl) t
    rw [hmat, det_of_smul_mulVec P sw w, Fin.prod_univ_succ]
    simp only [sw, Fin.cons_zero, Fin.cons_succ]
    rw [prod_orderEmbOfFin hC s]
    ring
  · simp [detRow, hC]

/-- Exact sign formula for `detRow v u (insert i S)` in terms of `det(v u, v i, v S₀, ..., v S_{r-1})`. -/
theorem detRow_insert {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (u : Fin m) {S : Finset (Fin m)} (hS : S.card = r) {i : Fin m} (hi : i ∉ S) :
    detRow v u (insert i S) =
      (-1 : K) ^ ((S.filter (· < i)).card) *
        (Matrix.of (Fin.cons (v u) (Fin.cons (v i)
          (fun j : Fin r => v (S.orderEmbOfFin hS j))))).det := by
  have hC : (insert i S).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hi, hS]
  simp only [detRow, dif_pos hC]
  have hemb := orderEmbOfFin_insert hS hi hC
  dsimp only at hemb
  let p : Fin (r + 1) :=
    ⟨(S.filter (· < i)).card, by
      have := Finset.card_le_card (Finset.filter_subset (· < i) S); omega⟩
  have hfun : (fun j : Fin (r + 1) => v ((insert i S).orderEmbOfFin hC j)) =
      Fin.insertNth p (v i) (fun j : Fin r => v (S.orderEmbOfFin hS j)) := by
    funext j
    have hj := congrFun hemb j
    rw [hj]
    change v (Fin.insertNth (α := fun _ => Fin m) p i (S.orderEmbOfFin hS) j) =
      Fin.insertNth (α := fun _ => Fin (r + 2) → K) p (v i)
        (fun t : Fin r => v (S.orderEmbOfFin hS t)) j
    by_cases hjp : j = p
    · subst hjp; simp [Fin.insertNth_apply_same]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjp
      simp [Fin.insertNth_apply_succAbove]
  rw [hfun, det_cons_insertNth]

/-- Order-preserving reindexing leaves `detRow` completely invariant (no sign change). -/
theorem detRow_orderEmb {m m' r : ℕ} (v : Fin m' → Fin (r + 2) → K) (f : Fin m ↪o Fin m')
    (u : Fin m) (A : Finset (Fin m)) :
    detRow (fun i => v (f i)) u A = detRow v (f u) (A.map f.toEmbedding) := by
  by_cases hA : A.card = r + 1
  · have hB : (A.map f.toEmbedding).card = r + 1 := by rw [Finset.card_map, hA]
    simp only [detRow, dif_pos hA, dif_pos hB]
    congr 1
    ext t c
    cases t using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Matrix.of_apply, Fin.cons_succ]
      rw [orderEmbOfFin_map f hA hB j]
  · have hB : (A.map f.toEmbedding).card ≠ r + 1 := by rw [Finset.card_map]; exact hA
    simp [detRow, hA, hB]

/-- Membership of `y : Finset (Fin m) → K` in the left kernel of Chowdhury's matrix `M_v^{↑e}`
(`k = r + 2`, rows indexed by `(r + 1)`-subsets, columns by disjoint `(S, U)` with `|S| = r, |U| = e`). -/
def InChowdhuryLeftKernel {m r : ℕ} (v : Fin m → Fin (r + 2) → K) (e : ℕ)
    (y : Finset (Fin m) → K) : Prop :=
  ∀ S U : Finset (Fin m), S.card = r → U.card = e → Disjoint S U →
    ∑ i ∈ Finset.univ \ S,
      y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0

/-- Projective invariance of `InChowdhuryLeftKernel` under `P ∈ GL_{r+2}(K)` and nonzero scalings `s`. -/
theorem inChowdhuryLeftKernel_transform {m r : ℕ} {v : Fin m → Fin (r + 2) → K}
    {P : Matrix (Fin (r + 2)) (Fin (r + 2)) K} {s : Fin m → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) {e : ℕ} {y : Finset (Fin m) → K}
    (hy : InChowdhuryLeftKernel v e y) :
    InChowdhuryLeftKernel (fun i => s i • P.mulVec (v i)) e
      (fun C => ((∏ c ∈ C, s c) ^ e)⁻¹ * y C) := by
  intro S U hS hU hdisj
  have hterm : ∀ i ∈ Finset.univ \ S,
      ((∏ c ∈ insert i S, s c) ^ e)⁻¹ * y (insert i S) *
        ∏ u ∈ U, detRow (fun t => s t • P.mulVec (v t)) u (insert i S) =
      (P.det ^ e * ∏ u ∈ U, s u) *
        (y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) := by
    intro i _
    have hprod : ∏ u ∈ U, detRow (fun t => s t • P.mulVec (v t)) u (insert i S) =
        (P.det ^ e * ∏ u ∈ U, s u) * (∏ c ∈ insert i S, s c) ^ e *
          ∏ u ∈ U, detRow v u (insert i S) := by
      have h1 : ∏ u ∈ U, detRow (fun t => s t • P.mulVec (v t)) u (insert i S) =
          ∏ u ∈ U, ((P.det * s u * ∏ c ∈ insert i S, s c) * detRow v u (insert i S)) := by
        refine Finset.prod_congr rfl fun u _ => detRow_transform v P s u (insert i S)
      rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hU]
    rw [hprod]
    have hsc : (∏ c ∈ insert i S, s c) ^ e ≠ 0 :=
      pow_ne_zero e (Finset.prod_ne_zero_iff.mpr fun c _ => hs c)
    field_simp [hsc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hy S U hS hU hdisj, mul_zero]

theorem inChowdhuryLeftKernel_transform_iff {m r : ℕ} {v : Fin m → Fin (r + 2) → K}
    {P : Matrix (Fin (r + 2)) (Fin (r + 2)) K} {s : Fin m → K}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) (e : ℕ) :
    (∃ y, (∃ C, C.card = r + 1 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel (fun i => s i • P.mulVec (v i)) e y) ↔
      (∃ y, (∃ C, C.card = r + 1 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel v e y) := by
  constructor
  · rintro ⟨y, ⟨C₀, hC₀, hy₀⟩, hy⟩
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPinv : P⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hP
    have hback : (fun i => (s i)⁻¹ • P⁻¹.mulVec (s i • P.mulVec (v i))) = v := by
      funext i
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hs i), one_smul]
    refine ⟨fun C => ((∏ c ∈ C, (s c)⁻¹) ^ e)⁻¹ * y C, ⟨C₀, hC₀, ?_⟩, ?_⟩
    · exact mul_ne_zero (inv_ne_zero (pow_ne_zero e (Finset.prod_ne_zero_iff.mpr fun c _ =>
        inv_ne_zero (hs c)))) hy₀
    · rw [← hback]
      exact inChowdhuryLeftKernel_transform hPinv (fun i => inv_ne_zero (hs i)) hy
  · rintro ⟨y, ⟨C₀, hC₀, hy₀⟩, hy⟩
    refine ⟨fun C => ((∏ c ∈ C, s c) ^ e)⁻¹ * y C, ⟨C₀, hC₀, ?_⟩,
      inChowdhuryLeftKernel_transform hP hs hy⟩
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero e (Finset.prod_ne_zero_iff.mpr fun c _ => hs c)))
      hy₀

/-- Transversal subset selected from an `n`-matching `p` by a Boolean choice vector `σ`. -/
def matchingTransversal {α : Type*} [DecidableEq α] {n : ℕ}
    (p : Fin n → α × α) (σ : Fin n → Bool) : Finset α :=
  Finset.univ.image (fun t : Fin n => if σ t then (p t).2 else (p t).1)

/-- Sign `(-1)^{|σ|}` of a Boolean choice vector `σ : Fin n → Bool`. -/
def matchingSign {n : ℕ} (σ : Fin n → Bool) : K :=
  (-1 : K) ^ ((Finset.univ.filter (fun t : Fin n => σ t = true)).card)

/-- Validity of an `n`-matching `p` inside a finite set `Y`: all `2n` endpoints lie in `Y`
and are pairwise distinct. -/
def IsMatchingIn {α : Type*} [DecidableEq α] {n : ℕ} (Y : Finset α) (p : Fin n → α × α) : Prop :=
  (∀ t : Fin n, (p t).1 ∈ Y ∧ (p t).2 ∈ Y ∧ (p t).1 ≠ (p t).2) ∧
  (∀ t₁ t₂ : Fin n, t₁ ≠ t₂ →
    (p t₁).1 ≠ (p t₂).1 ∧ (p t₁).1 ≠ (p t₂).2 ∧
    (p t₁).2 ≠ (p t₂).1 ∧ (p t₁).2 ≠ (p t₂).2)

/-- Membership of `y` in Fan's higher matching kernel `ker D_{r+1}^{(e)}(v)` (`k = r + 2`):
for every `e`-subset `U` and every `(r + 1)`-matching `p` in `Fin m \ U`, the alternating
transversal sum of `y(C) * ∏_{u ∈ U} detRow v u C` vanishes. -/
def InFanKernelD {m r : ℕ} (v : Fin m → Fin (r + 2) → K) (e : ℕ)
    (y : Finset (Fin m) → K) : Prop :=
  ∀ (U : Finset (Fin m)) (p : Fin (r + 1) → Fin m × Fin m),
    U.card = e → IsMatchingIn (Finset.univ \ U) p →
    ∑ σ : Fin (r + 1) → Bool,
      matchingSign (K := K) σ * y (matchingTransversal p σ) *
        ∏ u ∈ U, detRow v u (matchingTransversal p σ) = 0

end ChowdhuryDefinitions

section MatchingCancellationAndDoubleProjection

variable {K : Type*} [Field K]

/-- Flipping coordinate `t` of `σ : Fin n → Bool` negates `matchingSign σ`. -/
theorem matchingSign_update_not {n : ℕ} (σ : Fin n → Bool) (t : Fin n) :
    matchingSign (K := K) (Function.update σ t (!σ t)) = -matchingSign (K := K) σ := by
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun s => σ s = true)
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun s => Function.update σ t (!σ t) s = true)
  change (-1 : K) ^ S₁.card = -((-1 : K) ^ S₀.card)
  cases hσt : σ t with
  | false =>
    have ht0 : t ∉ S₀ := by simp [S₀, hσt]
    have hS1 : S₁ = insert t S₀ := by
      ext s
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hst : s = t
      · subst hst; simp [hσt]
      · simp [hst, Function.update_of_ne]
    rw [hS1, Finset.card_insert_of_notMem ht0, pow_succ]
    ring
  | true =>
    have ht0 : t ∈ S₀ := by simp [S₀, hσt]
    have hS0 : S₀ = insert t S₁ := by
      ext s
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hst : s = t
      · subst hst; simp [hσt]
      · simp [hst, Function.update_of_ne]
    rw [hS0, Finset.card_insert_of_notMem (by simp [S₁, hσt]), pow_succ]
    ring

/-- The set of all `2n` endpoints of an `n`-matching `p`. -/
def matchingSupport {α : Type*} [DecidableEq α] {n : ℕ} (p : Fin n → α × α) : Finset α :=
  Finset.univ.image (fun t => (p t).1) ∪ Finset.univ.image (fun t => (p t).2)

theorem card_matchingTransversal {α : Type*} [DecidableEq α] {n : ℕ} {Y : Finset α}
    {p : Fin n → α × α} (hp : IsMatchingIn Y p) (σ : Fin n → Bool) :
    (matchingTransversal p σ).card = n := by
  unfold matchingTransversal
  rw [Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    by_contra hne
    have hdis := hp.2 t₁ t₂ hne
    cases h1 : σ t₁ <;> cases h2 : σ t₂ <;> simp [h1, h2] at h
    · exact hdis.1 h
    · exact hdis.2.1 h
    · exact hdis.2.2.1 h
    · exact hdis.2.2.2 h

theorem matchingTransversal_subset_support {α : Type*} [DecidableEq α] {n : ℕ}
    (p : Fin n → α × α) (σ : Fin n → Bool) :
    matchingTransversal p σ ⊆ matchingSupport p := by
  intro x hx
  simp only [matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨t, rfl⟩ := hx
  cases h : σ t <;> simp [matchingSupport, h]

theorem card_matchingSupport {α : Type*} [DecidableEq α] {n : ℕ} {Y : Finset α}
    {p : Fin n → α × α} (hp : IsMatchingIn Y p) :
    (matchingSupport p).card = 2 * n := by
  unfold matchingSupport
  have hdisj : Disjoint (Finset.univ.image fun t => (p t).1) (Finset.univ.image fun t => (p t).2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨t₁, rfl⟩ := hx1
    obtain ⟨t₂, h2⟩ := hx2
    by_cases ht : t₁ = t₂
    · subst ht; exact (hp.1 t₁).2.2 h2.symm
    · exact (hp.2 t₁ t₂ ht).2.1 h2.symm
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (Finset.univ.image fun t => (p t).1).card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; by_contra hne; exact (hp.2 a b hne).1 hab
  have h2 : (Finset.univ.image fun t => (p t).2).card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; by_contra hne; exact (hp.2 a b hne).2.2.2 hab
  omega

/-- Pure combinatorial double-projection matching cancellation:
on a set `Y` of cardinality `2n + 3` over any field with `(2 : K) ≠ 0`, if `a : Finset α → K`
satisfies the boundary equation `∑ i ∈ Y \ S, a (insert i S) = 0` for every `(n + 1)`-subset
`S ⊆ Y`, then for any distinct `x₁ ≠ x₂` in `Y` and any `n`-matching `p` in `Y \ {x₁, x₂}`,
`∑ σ, (-1)^{|σ|} a (insert x₁ (insert x₂ (matchingTransversal p σ))) = 0`. -/
theorem doubleProjection_matching_sum_eq_zero {α : Type*} [DecidableEq α]
    (h2 : (2 : K) ≠ 0) {n : ℕ} {Y : Finset α} (hY : Y.card = 2 * n + 3)
    {a : Finset α → K}
    (hbdry : ∀ S ⊆ Y, S.card = n + 1 → ∑ i ∈ Y \ S, a (insert i S) = 0)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ Y) (hx₂ : x₂ ∈ Y) (hx12 : x₁ ≠ x₂)
    {p : Fin n → α × α} (hp : IsMatchingIn ((Y.erase x₁).erase x₂) p) :
    ∑ σ : Fin n → Bool,
      matchingSign (K := K) σ * a (insert x₁ (insert x₂ (matchingTransversal p σ))) = 0 := by
  have hpY : IsMatchingIn Y p := by
    refine ⟨fun t => ?_, hp.2⟩
    have h := hp.1 t
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.1),
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.2.1), h.2.2⟩
  have hsupp_sub : matchingSupport p ⊆ (Y.erase x₁).erase x₂ := by
    intro y hy
    simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (hp.1 t).1
    · exact (hp.1 t).2.1
  have hx₁_not : x₁ ∉ matchingSupport p := fun h =>
    (Finset.notMem_erase x₁ Y) (Finset.mem_of_mem_erase (hsupp_sub h))
  have hx₂_not : x₂ ∉ matchingSupport p := fun h =>
    (Finset.notMem_erase x₂ (Y.erase x₁)) (hsupp_sub h)
  -- The leftover set `((Y.erase x₁).erase x₂) \ matchingSupport p` has cardinality 1.
  have hrem_card : (((Y.erase x₁).erase x₂) \ matchingSupport p).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsupp_sub, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hx12.symm, hx₂⟩), Finset.card_erase_of_mem hx₁, hY,
      card_matchingSupport hpY]
    omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hz_mem : z ∈ ((Y.erase x₁).erase x₂) \ matchingSupport p := by rw [hz_eq]; exact Finset.mem_singleton_self z
  have hzY : z ∈ Y :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz_mem).1)
  have hzx₂ : z ≠ x₂ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz_mem).1).1
  have hzx₁ : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hz_mem).1)).1
  have hz_not : z ∉ matchingSupport p := (Finset.mem_sdiff.mp hz_mem).2
  -- Key pair-relation: for any permutation `(u, v, w)` of `{x₁, x₂, z}`, `F u v + F u w = 0`.
  let F : α → α → K := fun u v =>
    ∑ σ : Fin n → Bool, matchingSign (K := K) σ * a (insert u (insert v (matchingTransversal p σ)))
  have hF_symm : ∀ u v, F u v = F v u := by
    intro u v
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.insert_comm]
  have hpair : ∀ u v w : α,
      u ∈ Y → v ∈ Y → w ∈ Y → u ≠ v → u ≠ w → v ≠ w →
      u ∉ matchingSupport p → v ∉ matchingSupport p → w ∉ matchingSupport p →
      (∀ y ∈ Y, y = u ∨ y = v ∨ y = w ∨ y ∈ matchingSupport p) →
      F u v + F u w = 0 := by
    intro u v w huY hvY hwY huv huw hvw hu_not hv_not hw_not hYcov
    -- For each σ, apply the boundary equation to S(σ) = insert u (matchingTransversal p σ).
    have hstep : ∀ σ : Fin n → Bool,
        a (insert u (insert v (matchingTransversal p σ))) +
        a (insert u (insert w (matchingTransversal p σ))) +
        ∑ t : Fin n, a (insert (if σ t then (p t).1 else (p t).2)
          (insert u (matchingTransversal p σ))) = 0 := by
      intro σ
      let C := matchingTransversal p σ
      let S := insert u C
      have huC : u ∉ C := fun h => hu_not (matchingTransversal_subset_support p σ h)
      have hvC : v ∉ C := fun h => hv_not (matchingTransversal_subset_support p σ h)
      have hwC : w ∉ C := fun h => hw_not (matchingTransversal_subset_support p σ h)
      have hS_sub : S ⊆ Y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyC
        · exact huY
        · have := matchingTransversal_subset_support p σ hyC
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsupp_sub this))
      have hS_card : S.card = n + 1 := by
        rw [Finset.card_insert_of_notMem huC, card_matchingTransversal hpY σ]
      -- Identify Y \ S = insert v (insert w (other-endpoints of p)).
      let opp : Fin n → α := fun t => if σ t then (p t).1 else (p t).2
      have hopp_inj : Function.Injective opp := by
        intro t₁ t₂ h
        by_contra hne
        have hdis := hpY.2 t₁ t₂ hne
        cases h1 : σ t₁ <;> cases h2 : σ t₂ <;> simp [opp, h1, h2] at h
        · exact hdis.2.2.2 h
        · exact hdis.2.2.1 h
        · exact hdis.2.1 h
        · exact hdis.1 h
      have hopp_notS : ∀ t : Fin n, opp t ∉ S := by
        intro t hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · apply hu_not
          rw [← h1]
          cases h : σ t <;> simp [opp, h, matchingSupport]
        · simp only [C, matchingTransversal, Finset.mem_image, Finset.mem_univ, true_and] at h2
          obtain ⟨t', ht'⟩ := h2
          by_cases htt : t' = t
          · subst htt
            cases h : σ t' <;> simp [opp, h] at ht'
            · exact (hpY.1 t').2.2 ht'
            · exact (hpY.1 t').2.2 ht'.symm
          · have hdis := hpY.2 t' t htt
            cases h1 : σ t' <;> cases h2 : σ t <;> simp [opp, h1, h2] at ht'
            · exact hdis.2.1 ht'
            · exact hdis.1 ht'
            · exact hdis.2.2.2 ht'
            · exact hdis.2.2.1 ht'
      have hYsdiff : Y \ S = insert v (insert w (Finset.univ.image opp)) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyY, hyS⟩
          rcases hYcov y hyY with rfl | rfl | rfl | hysupp
          · exact (hyS (Finset.mem_insert_self y C)).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · right; right
            simp only [matchingSupport, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
              true_and] at hysupp
            rcases hysupp with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · cases hσt : σ t with
              | false =>
                exfalso; apply hyS; apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp [hσt]⟩
              | true => exact ⟨t, by simp [opp, hσt]⟩
            · cases hσt : σ t with
              | true =>
                exfalso; apply hyS; apply Finset.mem_insert_of_mem
                exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, by simp [hσt]⟩
              | false => exact ⟨t, by simp [opp, hσt]⟩
        · rintro (rfl | rfl | ⟨t, rfl⟩)
          · exact ⟨hvY, by simp [S, huv.symm, hvC]⟩
          · exact ⟨hwY, by simp [S, huw.symm, hwC]⟩
          · refine ⟨?_, hopp_notS t⟩
            cases hσt : σ t <;> simp [opp, hσt]
            · exact (hpY.1 t).2.1
            · exact (hpY.1 t).1
      have hv_not_rest : v ∉ insert w (Finset.univ.image opp) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨hvw, fun t ht => hv_not ?_⟩
        rw [← ht]
        cases hσt : σ t <;> simp [opp, hσt, matchingSupport]
      have hw_not_rest : w ∉ Finset.univ.image opp := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro t ht
        apply hw_not
        rw [← ht]
        cases hσt : σ t <;> simp [opp, hσt, matchingSupport]
      have hb := hbdry S hS_sub hS_card
      rw [hYsdiff, Finset.sum_insert hv_not_rest, Finset.sum_insert hw_not_rest,
        Finset.sum_image (fun a _ b _ h => hopp_inj h)] at hb
      have hcommv : insert v S = insert u (insert v C) := Finset.insert_comm v u C
      have hcommw : insert w S = insert u (insert w C) := Finset.insert_comm w u C
      rw [hcommv, hcommw] at hb
      linear_combination hb
    -- Sum `matchingSign σ * hstep σ` over all `σ : Fin n → Bool`.
    have hsum_zero :
        ∑ σ : Fin n → Bool, matchingSign (K := K) σ *
          (a (insert u (insert v (matchingTransversal p σ))) +
           a (insert u (insert w (matchingTransversal p σ))) +
           ∑ t : Fin n, a (insert (if σ t then (p t).1 else (p t).2)
             (insert u (matchingTransversal p σ)))) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hstep σ, mul_zero]
    -- The `∑ t` part vanishes identically by the sign-reversing involution `σ ↦ update σ t (!σ t)`.
    have htail_zero :
        ∑ t : Fin n, ∑ σ : Fin n → Bool,
          matchingSign (K := K) σ *
            a (insert (if σ t then (p t).1 else (p t).2)
              (insert u (matchingTransversal p σ))) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun σ => Function.update σ t (!σ t)
          invFun := fun σ => Function.update σ t (!σ t)
          left_inv := fun σ => by
            funext s
            by_cases hst : s = t
            · subst hst; simp
            · simp [hst, Function.update_of_ne]
          right_inv := fun σ => by
            funext s
            by_cases hst : s = t
            · subst hst; simp
            · simp [hst, Function.update_of_ne] }
      have hset_eq : ∀ σ : Fin n → Bool,
          insert (if flip σ t then (p t).1 else (p t).2)
            (insert u (matchingTransversal p (flip σ))) =
          insert (if σ t then (p t).1 else (p t).2)
            (insert u (matchingTransversal p σ)) := by
        intro σ
        ext y
        simp only [Finset.mem_insert, matchingTransversal, Finset.mem_image, Finset.mem_univ,
          true_and]
        have hft : flip σ t = !σ t := by simp [flip]
        have hfne : ∀ s ≠ t, flip σ s = σ s := fun s hs => Function.update_of_ne hs _ σ
        constructor
        · rintro (rfl | rfl | ⟨s, rfl⟩)
          · right; right; refine ⟨t, ?_⟩
            cases h : σ t <;> simp [hft, h]
          · exact Or.inr (Or.inl rfl)
          · by_cases hst : s = t
            · subst hst; left; cases h : σ s <;> simp [hft, h]
            · right; right; exact ⟨s, by simp [hfne s hst]⟩
        · rintro (rfl | rfl | ⟨s, rfl⟩)
          · right; right; refine ⟨t, ?_⟩
            cases h : σ t <;> simp [hft, h]
          · exact Or.inr (Or.inl rfl)
          · by_cases hst : s = t
            · subst hst; left; cases h : σ s <;> simp [hft, h]
            · right; right; exact ⟨s, by simp [hfne s hst]⟩
      let g : (Fin n → Bool) → K := fun σ =>
        matchingSign (K := K) σ *
          a (insert (if σ t then (p t).1 else (p t).2)
            (insert u (matchingTransversal p σ)))
      have hneg : ∑ σ : Fin n → Bool, g (flip σ) = -(∑ σ : Fin n → Bool, g σ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [g, hset_eq σ]
        rw [show flip σ = Function.update σ t (!σ t) from rfl, matchingSign_update_not]
        ring
      have heq : ∑ σ : Fin n → Bool, g (flip σ) = ∑ σ : Fin n → Bool, g σ :=
        Equiv.sum_comp flip g
      have h2sum : (2 : K) * (∑ σ : Fin n → Bool, g σ) = 0 := by
        linear_combination hneg - heq
      exact (mul_eq_zero.mp h2sum).resolve_left h2
    have hsplit :
        ∑ σ : Fin n → Bool, matchingSign (K := K) σ *
          (a (insert u (insert v (matchingTransversal p σ))) +
           a (insert u (insert w (matchingTransversal p σ))) +
           ∑ t : Fin n, a (insert (if σ t then (p t).1 else (p t).2)
             (insert u (matchingTransversal p σ)))) =
        F u v + F u w +
          ∑ t : Fin n, ∑ σ : Fin n → Bool,
            matchingSign (K := K) σ *
              a (insert (if σ t then (p t).1 else (p t).2)
                (insert u (matchingTransversal p σ))) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, F]
      congr 1
      exact Finset.sum_comm
    rw [hsplit, htail_zero, add_zero] at hsum_zero
    exact hsum_zero
  -- Check coverage of `Y` by `{x₁, x₂, z} ∪ matchingSupport p`.
  have hcov : ∀ y ∈ Y, y = x₁ ∨ y = x₂ ∨ y = z ∨ y ∈ matchingSupport p := by
    intro y hyY
    by_cases h1 : y = x₁
    · exact Or.inl h1
    · by_cases h2' : y = x₂
      · exact Or.inr (Or.inl h2')
      · by_cases hs : y ∈ matchingSupport p
        · exact Or.inr (Or.inr (Or.inr hs))
        · right; right; left
          have hmem : y ∈ ((Y.erase x₁).erase x₂) \ matchingSupport p :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, hyY⟩⟩, hs⟩
          rw [hz_eq, Finset.mem_singleton] at hmem
          exact hmem
  have h1 := hpair x₁ x₂ z hx₁ hx₂ hzY hx12 hzx₁.symm hzx₂.symm hx₁_not hx₂_not hz_not hcov
  have h2' := hpair x₂ x₁ z hx₂ hx₁ hzY hx12.symm hzx₂.symm hzx₁.symm hx₂_not hx₁_not hz_not
    (fun y hy => by rcases hcov y hy with rfl | rfl | rfl | hs <;> tauto)
  have h3 := hpair z x₁ x₂ hzY hx₁ hx₂ hzx₁ hzx₂ hx12 hz_not hx₁_not hx₂_not
    (fun y hy => by rcases hcov y hy with rfl | rfl | rfl | hs <;> tauto)
  have h2F : (2 : K) * F x₁ x₂ = 0 := by
    rw [hF_symm x₂ x₁] at h2'
    rw [hF_symm z x₁, hF_symm z x₂] at h3
    linear_combination h1 + h2' - h3
  exact (mul_eq_zero.mp h2F).resolve_left h2

/-- Determinant relation under a single projection `projectFrom w x₀`:
there exists a nonzero constant `c ≠ 0` (independent of `u'` and `A`) such that
`detRow w (x₀.succAbove u') (insert x₀ (A.map x₀.succAboveOrderEmb))` equals
`c * (-1)^{|(A.filter (x₀.succAbove · < x₀))|} * detRow (projectFrom w x₀) u' A`. -/
theorem detRow_projectFrom {n d : ℕ} (hnd : d + 2 ≤ n)
    {w : Fin (n + 1) → Fin (d + 3) → K} (hw : IsArc w) (x₀ : Fin (n + 1)) :
    ∃ c : K, c ≠ 0 ∧ ∀ (u' : Fin n) (A : Finset (Fin n)),
      detRow w (x₀.succAbove u') (insert x₀ (A.map x₀.succAboveOrderEmb.toEmbedding)) =
        c * (-1 : K) ^ ((A.filter (fun j : Fin n => x₀.succAbove j < x₀)).card) *
          detRow (projectFrom w x₀) u' A := by
  obtain ⟨c₀, hc₀⟩ := isArc_exists_coord_ne_zero (by omega) (by omega) hw x₀
  obtain ⟨Q, hQ, hQeq⟩ := projectFrom_eq_elimCoord hc₀
  let c : K := -(Q.det⁻¹ * (-1 : K) ^ (c₀ : ℕ) * w x₀ c₀)
  have hc_ne : c ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hQ) ?_) hc₀)
    exact pow_ne_zero _ (by norm_num)
  refine ⟨c, hc_ne, fun u' A => ?_⟩
  let B : Finset (Fin (n + 1)) := A.map x₀.succAboveOrderEmb.toEmbedding
  have hx₀B : x₀ ∉ B := by
    simp only [B, Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply,
      not_exists, not_and]
    intro j _
    exact Fin.succAbove_ne x₀ j
  by_cases hA : A.card = d + 1
  · have hB : B.card = d + 1 := by rw [Finset.card_map, hA]
    rw [detRow_insert w (x₀.succAbove u') hB hx₀B]
    have hcard_flt : (B.filter (· < x₀)).card =
        (A.filter (fun j : Fin n => x₀.succAbove j < x₀)).card := by
      refine (Finset.card_bij (fun j _ => x₀.succAbove j) ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_map.mpr ⟨j, hj.1, rfl⟩, hj.2⟩
      · intro a _ b _ hab
        exact Fin.succAbove_right_injective hab
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨j, hjA, rfl⟩ := Finset.mem_map.mp hy.1
        exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hy.2⟩, rfl⟩
    rw [hcard_flt]
    -- Compute `detRow (projectFrom w x₀) u' A` via `det_of_smul_mulVec` and `det_elimCoord`.
    have hproj_det :
        detRow (projectFrom w x₀) u' A =
          Q.det * ((-1 : K) ^ (c₀ : ℕ) * (w x₀ c₀)⁻¹) *
            (Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
              (fun j : Fin (d + 1) => w (B.orderEmbOfFin hB j))))).det := by
      simp only [detRow, dif_pos hA]
      let g : Fin (d + 2) → Fin n := Fin.cons u' (fun j => A.orderEmbOfFin hA j)
      have hmat1 :
          Matrix.of (Fin.cons (projectFrom w x₀ u')
            (fun j : Fin (d + 1) => projectFrom w x₀ (A.orderEmbOfFin hA j))) =
          Matrix.of (fun t : Fin (d + 2) =>
            (1 : K) • Q.mulVec (elimCoord (w x₀) c₀ (w (x₀.succAbove (g t))))) := by
        ext t j
        cases t using Fin.cases with
        | zero => simp [g, hQeq u']
        | succ r => simp [g, hQeq (A.orderEmbOfFin hA r)]
      rw [hmat1, det_of_smul_mulVec, Finset.prod_const_one, one_mul, det_elimCoord hc₀]
      have hmat2 :
          Matrix.of (Fin.cons (w x₀) (fun t : Fin (d + 2) => w (x₀.succAbove (g t)))) =
          Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
            (fun j : Fin (d + 1) => w (B.orderEmbOfFin hB j)))) := by
        ext t j
        cases t using Fin.cases with
        | zero => rfl
        | succ r =>
          cases r using Fin.cases with
          | zero => rfl
          | succ s =>
            simp only [Matrix.of_apply, Fin.cons_succ, g]
            rw [orderEmbOfFin_map x₀.succAboveOrderEmb hA hB s]
            rfl
      rw [hmat2]
      ring
    rw [det_swap_first_two (w (x₀.succAbove u')) (w x₀), hproj_det]
    have hmul : c * (Q.det * ((-1 : K) ^ (c₀ : ℕ) * (w x₀ c₀)⁻¹)) = -1 := by
      simp only [c]
      have hsign2 : ((-1 : K) ^ (c₀ : ℕ)) * ((-1 : K) ^ (c₀ : ℕ)) = 1 := by
        rw [← mul_pow]; norm_num
      calc -(Q.det⁻¹ * (-1 : K) ^ (c₀ : ℕ) * w x₀ c₀) *
            (Q.det * ((-1 : K) ^ (c₀ : ℕ) * (w x₀ c₀)⁻¹))
          = -((Q.det⁻¹ * Q.det) * (w x₀ c₀ * (w x₀ c₀)⁻¹) *
              (((-1 : K) ^ (c₀ : ℕ)) * ((-1 : K) ^ (c₀ : ℕ)))) := by ring
        _ = -(1 * 1 * 1) := by rw [inv_mul_cancel₀ hQ, mul_inv_cancel₀ hc₀, hsign2]
        _ = -1 := by ring
    calc (-1 : K) ^ (A.filter fun j => x₀.succAbove j < x₀).card *
          -(Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
            fun j => w (B.orderEmbOfFin hB j)))).det
        = (-1 : K) * (-1 : K) ^ (A.filter fun j => x₀.succAbove j < x₀).card *
            (Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
              fun j => w (B.orderEmbOfFin hB j)))).det := by ring
      _ = (c * (Q.det * ((-1 : K) ^ (c₀ : ℕ) * (w x₀ c₀)⁻¹))) *
            (-1 : K) ^ (A.filter fun j => x₀.succAbove j < x₀).card *
            (Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
              fun j => w (B.orderEmbOfFin hB j)))).det := by rw [hmul]
      _ = c * (-1 : K) ^ (A.filter fun j => x₀.succAbove j < x₀).card *
            (Q.det * ((-1 : K) ^ (c₀ : ℕ) * (w x₀ c₀)⁻¹) *
              (Matrix.of (Fin.cons (w x₀) (Fin.cons (w (x₀.succAbove u'))
                fun j => w (B.orderEmbOfFin hB j)))).det) := by ring
  · have hCne : (insert x₀ B).card ≠ d + 2 := by
      rw [Finset.card_insert_of_notMem hx₀B, Finset.card_map]; omega
    rw [detRow_of_card_ne _ _ hCne, detRow_of_card_ne _ _ hA, mul_zero]

/-- Single-projection theorem for Chowdhury's left kernel: projecting `w` from any point `x₀`
sends `y ∈ InChowdhuryLeftKernel w e` to `y₁ ∈ InChowdhuryLeftKernel (projectFrom w x₀) e`,
preserving nonvanishing on rows containing `x₀`. -/
theorem chowdhury_single_projection {n d e : ℕ} (hnd : d + 2 ≤ n)
    {w : Fin (n + 1) → Fin (d + 3) → K} (hw : IsArc w) (x₀ : Fin (n + 1))
    {y : Finset (Fin (n + 1)) → K} (hy : InChowdhuryLeftKernel w e y) :
    let y₁ : Finset (Fin n) → K := fun A =>
      ((-1 : K) ^ ((A.filter (fun j : Fin n => x₀.succAbove j < x₀)).card)) ^ e *
        y (insert x₀ (A.map x₀.succAboveOrderEmb.toEmbedding))
    InChowdhuryLeftKernel (projectFrom w x₀) e y₁ ∧
      ∀ A : Finset (Fin n), y₁ A ≠ 0 ↔ y (insert x₀ (A.map x₀.succAboveOrderEmb.toEmbedding)) ≠ 0 := by
  intro y₁
  obtain ⟨c, hc_ne, hdet⟩ := detRow_projectFrom hnd hw x₀
  refine ⟨?_, fun A => ?_⟩
  · intro S' U' hS' hU' hdisj'
    let emb := x₀.succAboveOrderEmb.toEmbedding
    let S : Finset (Fin (n + 1)) := insert x₀ (S'.map emb)
    let U : Finset (Fin (n + 1)) := U'.map emb
    have hx₀S' : x₀ ∉ S'.map emb := by
      simp [emb, Fin.succAbove_ne]
    have hS : S.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hx₀S', Finset.card_map, hS']
    have hU : U.card = e := by rw [Finset.card_map, hU']
    have hdisj : Disjoint S U := by
      rw [Finset.disjoint_insert_left]
      refine ⟨by simp [U, emb, Fin.succAbove_ne], ?_⟩
      rw [Finset.disjoint_map]
      exact hdisj'
    have houter := hy S U hS hU hdisj
    -- Reindex `univ \ S = (univ \ S').map emb`.
    have hdom : Finset.univ \ S = (Finset.univ \ S').map emb := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_map, not_or]
      constructor
      · rintro ⟨hz0, hzS'⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hz0
        refine ⟨j, fun hjS' => hzS' ⟨j, hjS', rfl⟩, rfl⟩
      · rintro ⟨j, hjS', rfl⟩
        refine ⟨Fin.succAbove_ne x₀ j, ?_⟩
        rintro ⟨j', hj', heq⟩
        exact hjS' (Fin.succAbove_right_injective heq ▸ hj')
    rw [hdom, Finset.sum_map] at houter
    have hprod_eq : ∀ i' ∈ Finset.univ \ S',
        y (insert (emb i') S) * ∏ u ∈ U, detRow w u (insert (emb i') S) =
        c ^ e * (y₁ (insert i' S') * ∏ u' ∈ U', detRow (projectFrom w x₀) u' (insert i' S')) := by
      intro i' _
      have hins : insert (emb i') S = insert x₀ ((insert i' S').map emb) := by
        simp [S, Finset.map_insert, Finset.insert_comm]
      rw [hins, Finset.prod_map]
      have hdet_each : ∀ u' ∈ U',
          detRow w (emb u') (insert x₀ ((insert i' S').map emb)) =
            c * (-1 : K) ^ (((insert i' S').filter (fun j : Fin n => x₀.succAbove j < x₀)).card) *
              detRow (projectFrom w x₀) u' (insert i' S') :=
        fun u' _ => hdet u' (insert i' S')
      rw [Finset.prod_congr rfl hdet_each, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hU']
      simp only [y₁]
      have hsignsq : (((-1 : K) ^ (((insert i' S').filter
          (fun j : Fin n => x₀.succAbove j < x₀)).card)) ^ e) *
          (((-1 : K) ^ (((insert i' S').filter
          (fun j : Fin n => x₀.succAbove j < x₀)).card)) ^ e) = 1 := by
        rw [← mul_pow, ← mul_pow]
        norm_num
      calc y (insert x₀ ((insert i' S').map emb)) *
            (c ^ e *
              ((-1 : K) ^ ((insert i' S').filter fun j => x₀.succAbove j < x₀).card) ^ e *
              ∏ u' ∈ U', detRow (projectFrom w x₀) u' (insert i' S'))
          = c ^ e * (y (insert x₀ ((insert i' S').map emb)) *
              (((-1 : K) ^ ((insert i' S').filter fun j => x₀.succAbove j < x₀).card) ^ e) *
              ∏ u' ∈ U', detRow (projectFrom w x₀) u' (insert i' S')) := by ring
        _ = c ^ e * ((((-1 : K) ^ ((insert i' S').filter fun j => x₀.succAbove j < x₀).card) ^ e *
              y (insert x₀ ((insert i' S').map emb))) *
              ∏ u' ∈ U', detRow (projectFrom w x₀) u' (insert i' S')) := by ring
    rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum] at houter
    exact (mul_eq_zero.mp houter).resolve_left (pow_ne_zero e hc_ne)
  · simp only [y₁]
    have hsn : (((-1 : K) ^ ((A.filter (fun j : Fin n => x₀.succAbove j < x₀)).card)) ^ e) ≠ 0 :=
      pow_ne_zero e (pow_ne_zero _ (by norm_num))
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hsn h⟩

/-- Restrict a row function to rows through a projection center with its orientation factor. -/
def projectedKernel {n : ℕ} (x : Fin (n + 1)) (e : ℕ)
    (y : Finset (Fin (n + 1)) → K) (A : Finset (Fin n)) : K :=
  ((-1 : K) ^ (A.filter (fun j => x.succAbove j < x)).card) ^ e *
    y (insert x (A.map x.succAboveOrderEmb.toEmbedding))

/-- The canonical twice-projected kernel satisfies both projection systems. -/
theorem projectedKernel_twice_mem
    {m r e : ℕ} (hmr : r + 2 ≤ m)
    {v : Fin (m + 2) → Fin (r + 4) → K} (hv : IsArc v)
    (x₁ : Fin (m + 2)) (x₂' : Fin (m + 1))
    {y : Finset (Fin (m + 2)) → K} (hy : InChowdhuryLeftKernel v e y) :
    let v₁ := projectFrom v x₁
    let v₂ := projectFrom v₁ x₂'
    let emb : Fin m ↪o Fin (m + 2) := x₂'.succAboveOrderEmb.trans x₁.succAboveOrderEmb
    let y₂ := projectedKernel x₂' e (projectedKernel x₁ e y)
    InChowdhuryLeftKernel v₂ e y₂ ∧
      ((2 : K) ≠ 0 → m = 2 * r + 3 + e → InFanKernelD v₂ e y₂) ∧
      ∀ A : Finset (Fin m),
        y₂ A ≠ 0 ↔ y (insert x₁ (insert (x₁.succAbove x₂') (A.map emb.toEmbedding))) ≠ 0 := by
  intro v₁ v₂ emb
  dsimp only
  have hv₁ : IsArc v₁ := isArc_projectFrom (by omega) hv x₁
  obtain ⟨hy₁, hy₁_nz⟩ := chowdhury_single_projection (n := m + 1) (d := r + 1) (by omega) hv x₁ hy
  obtain ⟨hy₂, hy₂_nz⟩ := chowdhury_single_projection (n := m) (d := r) (by omega) hv₁ x₂' hy₁
  let y₁ : Finset (Fin (m + 1)) → K := fun B =>
    ((-1 : K) ^ ((B.filter (fun j : Fin (m + 1) => x₁.succAbove j < x₁)).card)) ^ e *
      y (insert x₁ (B.map x₁.succAboveOrderEmb.toEmbedding))
  let y₂ : Finset (Fin m) → K := fun A =>
    ((-1 : K) ^ ((A.filter (fun j : Fin m => x₂'.succAbove j < x₂')).card)) ^ e *
      y₁ (insert x₂' (A.map x₂'.succAboveOrderEmb.toEmbedding))
  change InChowdhuryLeftKernel v₂ e y₂ ∧ (_ → _ → InFanKernelD v₂ e y₂) ∧ _
  refine ⟨hy₂, ?_, ?_⟩
  · intro h2 hm_eq U' p hU' hp
    obtain ⟨c₁, hc₁, hdet₁⟩ := detRow_projectFrom (n := m + 1) (d := r + 1) (by omega) hv x₁
    obtain ⟨c₂, hc₂, hdet₂⟩ := detRow_projectFrom (n := m) (d := r) (by omega) hv₁ x₂'
    let x₂ : Fin (m + 2) := x₁.succAbove x₂'
    let U : Finset (Fin (m + 2)) := U'.map emb.toEmbedding
    let Y : Finset (Fin (m + 2)) := Finset.univ \ U
    have hU_card : U.card = e := by rw [Finset.card_map, hU']
    have hY_card : Y.card = 2 * (r + 1) + 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
        hU_card]
      omega
    have hx₁U : x₁ ∉ U := by
      simp only [U, Finset.mem_map, RelEmbedding.coe_toEmbedding, emb, RelEmbedding.trans_apply,
        Fin.succAboveOrderEmb_apply, not_exists, not_and]
      intro j _
      exact Fin.succAbove_ne x₁ (x₂'.succAbove j)
    have hx₂U : x₂ ∉ U := by
      simp only [U, x₂, Finset.mem_map, RelEmbedding.coe_toEmbedding, emb, RelEmbedding.trans_apply,
        Fin.succAboveOrderEmb_apply, not_exists, not_and]
      intro j _ h
      exact Fin.succAbove_ne x₂' j (Fin.succAbove_right_injective h)
    have hx₁Y : x₁ ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁U⟩
    have hx₂Y : x₂ ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₂U⟩
    have hx12 : x₁ ≠ x₂ := (Fin.succAbove_ne x₁ x₂').symm
    let a : Finset (Fin (m + 2)) → K := fun C => y C * ∏ u ∈ U, detRow v u C
    have hbdry : ∀ S ⊆ Y, S.card = (r + 1) + 1 → ∑ i ∈ Y \ S, a (insert i S) = 0 := by
      intro S hSY hS_card
      have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
        (Finset.mem_sdiff.mp (hSY hxS)).2 hxU
      have houter := hy S U hS_card hU_card hdisj
      -- Terms `i ∈ U` have `detRow v i (insert i S) = 0` when `e ≥ 1`; if `e = 0`, `U = ∅` so `Y = univ`.
      have hsub_eq : ∑ i ∈ Finset.univ \ S, a (insert i S) = ∑ i ∈ Y \ S, a (insert i S) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro i hi
          rw [Finset.mem_sdiff] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i hi hnot
          rw [Finset.mem_sdiff] at hi
          have hiU : i ∈ U := by
            by_contra hnotU
            exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotU⟩, hi.2⟩)
          simp only [a]
          have hzero : ∏ u ∈ U, detRow v u (insert i S) = 0 :=
            Finset.prod_eq_zero hiU (detRow_of_mem v (Finset.mem_insert_self i S))
          rw [hzero, mul_zero]
      rw [← hsub_eq]
      exact houter
    let p_out : Fin (r + 1) → Fin (m + 2) × Fin (m + 2) := fun t => (emb (p t).1, emb (p t).2)
    have hp_out : IsMatchingIn ((Y.erase x₁).erase x₂) p_out := by
      have hmem_emb : ∀ j ∈ Finset.univ \ U', emb j ∈ (Y.erase x₁).erase x₂ := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · intro h
          exact Fin.succAbove_ne x₂' j (Fin.succAbove_right_injective h)
        · exact Fin.succAbove_ne x₁ (x₂'.succAbove j)
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hUmem
          obtain ⟨u', hu', heq⟩ := Finset.mem_map.mp hUmem
          exact hj.2 (emb.injective heq ▸ hu')
      refine ⟨fun t => ?_, fun t₁ t₂ ht => ?_⟩
      · have h := hp.1 t
        exact ⟨hmem_emb _ h.1, hmem_emb _ h.2.1, fun heq => h.2.2 (emb.injective heq)⟩
      · have h := hp.2 t₁ t₂ ht
        exact ⟨fun heq => h.1 (emb.injective heq), fun heq => h.2.1 (emb.injective heq),
          fun heq => h.2.2.1 (emb.injective heq), fun heq => h.2.2.2 (emb.injective heq)⟩
    have hcancel := doubleProjection_matching_sum_eq_zero h2 hY_card hbdry hx₁Y hx₂Y hx12 hp_out
    -- Relate every transversal term of `hcancel` to the inner `InFanKernelD v₂ e y₂` term.
    have hterm : ∀ σ : Fin (r + 1) → Bool,
        matchingSign (K := K) σ * a (insert x₁ (insert x₂ (matchingTransversal p_out σ))) =
          (c₁ * c₂) ^ e *
            (matchingSign (K := K) σ * y₂ (matchingTransversal p σ) *
              ∏ u' ∈ U', detRow v₂ u' (matchingTransversal p σ)) := by
      intro σ
      let A : Finset (Fin m) := matchingTransversal p σ
      have htr : matchingTransversal p_out σ = A.map emb.toEmbedding := by
        ext z
        simp only [matchingTransversal, A, p_out, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨if σ t then (p t).2 else (p t).1, ⟨t, rfl⟩, ?_⟩
          cases σ t <;> rfl
        · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
          refine ⟨t, ?_⟩
          cases σ t <;> rfl
      rw [htr]
      let B : Finset (Fin (m + 1)) := insert x₂' (A.map x₂'.succAboveOrderEmb.toEmbedding)
      have hC_eq : insert x₁ (insert x₂ (A.map emb.toEmbedding)) =
          insert x₁ (B.map x₁.succAboveOrderEmb.toEmbedding) := by
        simp [B, x₂, Finset.map_insert, Finset.map_map, emb]
        rfl
      simp only [a]
      rw [hC_eq, Finset.prod_map]
      have hdet_each : ∀ u' ∈ U',
          detRow v (emb.toEmbedding u') (insert x₁ (B.map x₁.succAboveOrderEmb.toEmbedding)) =
            (c₁ * c₂) *
              ((-1 : K) ^ ((B.filter (fun j : Fin (m + 1) => x₁.succAbove j < x₁)).card) *
               (-1 : K) ^ ((A.filter (fun j : Fin m => x₂'.succAbove j < x₂')).card)) *
              detRow v₂ u' A := by
        intro u' _
        have h1 := hdet₁ (x₂'.succAbove u') B
        have h2' := hdet₂ u' A
        change detRow v (x₁.succAbove (x₂'.succAbove u'))
            (insert x₁ (B.map x₁.succAboveOrderEmb.toEmbedding)) = _
        rw [h1]
        change c₁ * (-1 : K) ^ ((B.filter (fun j => x₁.succAbove j < x₁)).card) *
            detRow v₁ (x₂'.succAbove u') (insert x₂' (A.map x₂'.succAboveOrderEmb.toEmbedding)) = _
        rw [h2']
        ring
      rw [Finset.prod_congr rfl hdet_each, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hU']
      simp only [y₂, y₁, B]
      have hsignsq : ∀ s : K, s = 1 ∨ s = -1 → s ^ e * s ^ e = 1 := by
        rintro s (rfl | rfl)
        · simp
        · rw [← mul_pow]; norm_num
      have hs1 : ((-1 : K) ^ ((B.filter (fun j => x₁.succAbove j < x₁)).card)) ^ e *
          ((-1 : K) ^ ((B.filter (fun j => x₁.succAbove j < x₁)).card)) ^ e = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have hs2 : ((-1 : K) ^ ((A.filter (fun j => x₂'.succAbove j < x₂')).card)) ^ e *
          ((-1 : K) ^ ((A.filter (fun j => x₂'.succAbove j < x₂')).card)) ^ e = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [mul_pow]
      dsimp only [A]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.mul_sum] at hcancel
    exact (mul_eq_zero.mp hcancel).resolve_left (pow_ne_zero e (mul_ne_zero hc₁ hc₂))
  · intro A
    have hmap : insert x₁ ((insert x₂' (A.map x₂'.succAboveOrderEmb.toEmbedding)).map
        x₁.succAboveOrderEmb.toEmbedding) =
        insert x₁ (insert (x₁.succAbove x₂') (A.map emb.toEmbedding)) := by
      simp [Finset.map_insert, Finset.map_map, emb]
      rfl
    have h1 := hy₂_nz A
    have h2' := hy₁_nz (insert x₂' (A.map x₂'.succAboveOrderEmb.toEmbedding))
    rw [hmap] at h2'
    exact h1.trans h2'

/-- **Universal Double-Projection Theorem**:
Given an `(m + 2)`-arc `v` in `PG(r + 3, K)` with `r + 2 ≤ m`, projecting from `x₁` and then `x₂'`
gives `v₂ = projectFrom (projectFrom v x₁) x₂' : Fin m → Fin (r + 2) → K`.
Every `y ∈ InChowdhuryLeftKernel v e` induces a vector `y₂ : Finset (Fin m) → K` such that:
1. `InChowdhuryLeftKernel v₂ e y₂`;
2. if `(2 : K) ≠ 0` and `m = 2 * r + 3 + e` (i.e., `m + 2 = 2k - 3 + e`), then `InFanKernelD v₂ e y₂`;
3. `y₂ A ≠ 0 ↔ y (insert x₁ (insert (x₁.succAbove x₂') (A.map emb))) ≠ 0`, where
   `emb = x₂'.succAboveOrderEmb.trans x₁.succAboveOrderEmb`. -/
theorem chowdhury_double_projection_to_fan_and_chowdhury
    {m r e : ℕ} (hmr : r + 2 ≤ m)
    {v : Fin (m + 2) → Fin (r + 4) → K} (hv : IsArc v)
    (x₁ : Fin (m + 2)) (x₂' : Fin (m + 1))
    {y : Finset (Fin (m + 2)) → K} (hy : InChowdhuryLeftKernel v e y) :
    let v₁ := projectFrom v x₁
    let v₂ := projectFrom v₁ x₂'
    let emb : Fin m ↪o Fin (m + 2) := x₂'.succAboveOrderEmb.trans x₁.succAboveOrderEmb
    ∃ y₂ : Finset (Fin m) → K,
      InChowdhuryLeftKernel v₂ e y₂ ∧
      ((2 : K) ≠ 0 → m = 2 * r + 3 + e → InFanKernelD v₂ e y₂) ∧
      ∀ A : Finset (Fin m),
        y₂ A ≠ 0 ↔ y (insert x₁ (insert (x₁.succAbove x₂') (A.map emb.toEmbedding))) ≠ 0 := by
  exact ⟨_, projectedKernel_twice_mem hmr hv x₁ x₂' hy⟩

end MatchingCancellationAndDoubleProjection

section ZeroExtension

variable {K : Type*} [Field K]

/-- Determinant of a block-upper-triangular `(n + 2) × (n + 2)` matrix whose rows `2, ..., n + 1`
are standard basis vectors `e_2, ..., e_{n+1}` equals its `2 × 2` top-left determinant. -/
private theorem det_two_rows_stdBasis {n : ℕ} (a b : Fin (n + 2) → K) :
    (Matrix.of (Fin.cons a (Fin.cons b
      (fun t : Fin n => Pi.single t.succ.succ (1 : K))))).det =
      a 0 * b ⟨1, by omega⟩ - a ⟨1, by omega⟩ * b 0 := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_two]
    rfl
  | succ m ih =>
    let M : Matrix (Fin (m + 3)) (Fin (m + 3)) K :=
      Matrix.of (Fin.cons a (Fin.cons b
        (fun t : Fin (m + 1) => Pi.single t.succ.succ (1 : K))))
    change M.det = a 0 * b ⟨1, by omega⟩ - a ⟨1, by omega⟩ * b 0
    let last : Fin (m + 3) := Fin.last (m + 2)
    rw [Matrix.det_succ_row M last]
    have hrow : ∀ c : Fin (m + 3), M last c = if c = last then 1 else 0 := by
      intro c
      have hlast : last = (Fin.last m).succ.succ := Fin.ext (by simp [last])
      rw [hlast]
      simp [M, Pi.single_apply, eq_comm]
    rw [Finset.sum_eq_single last]
    · simp only [hrow last, ↓reduceIte, mul_one]
      have hsign : (-1 : K) ^ ((last : ℕ) + (last : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      have hsub : M.submatrix last.succAbove last.succAbove =
          Matrix.of (Fin.cons (fun c : Fin (m + 2) => a c.castSucc)
            (Fin.cons (fun c : Fin (m + 2) => b c.castSucc)
              (fun t : Fin m => Pi.single t.succ.succ (1 : K)))) := by
        ext r c
        have hsucc : ∀ x : Fin (m + 2), last.succAbove x = x.castSucc :=
          fun x => congrFun Fin.succAbove_last x
        simp only [Matrix.submatrix_apply, hsucc]
        cases r using Fin.cases with
        | zero => rfl
        | succ r1 =>
          cases r1 using Fin.cases with
          | zero => rfl
          | succ t =>
            simp only [M, Matrix.of_apply, Fin.castSucc_succ, Fin.cons_succ, Pi.single_apply]
            have h1 : (c.castSucc = t.castSucc.succ.succ) ↔ (c = t.succ.succ) := by
              simp [Fin.ext_iff]
            simp [h1]
      rw [hsub, ih]
      rfl
    · intro c _ hne
      simp [hrow c, hne]
    · intro h; exact (h (Finset.mem_univ last)).elim

/-- Exact Grassmann–Plücker determinant identity in `K^{r+2}`:
given `B = (va, vb, w₀, ..., w_{r-1})` with `D = B.det ≠ 0`, setting
`α x = det(va, x, w)` and `β x = det(vb, x, w)`, we have
`D * det(u, i, w) = α u * β i - β u * α i` for all `u, i ∈ K^{r+2}`. -/
theorem grassmann_det_identity {r : ℕ} (va vb : Fin (r + 2) → K)
    (w : Fin r → Fin (r + 2) → K)
    (hD : (Matrix.of (Fin.cons va (Fin.cons vb w))).det ≠ 0)
    (u i : Fin (r + 2) → K) :
    (Matrix.of (Fin.cons va (Fin.cons vb w))).det *
      (Matrix.of (Fin.cons u (Fin.cons i w))).det =
      (Matrix.of (Fin.cons va (Fin.cons u w))).det *
        (Matrix.of (Fin.cons vb (Fin.cons i w))).det -
      (Matrix.of (Fin.cons vb (Fin.cons u w))).det *
        (Matrix.of (Fin.cons va (Fin.cons i w))).det := by
  let B : Matrix (Fin (r + 2)) (Fin (r + 2)) K := Matrix.of (Fin.cons va (Fin.cons vb w))
  let D : K := B.det
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hD
  have hBt : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hBu
  -- For any `x`, `c x := Bᵀ⁻¹.mulVec x` satisfies `∑ j, c x j * B j k = x k`.
  let coord : (Fin (r + 2) → K) → Fin (r + 2) → K := fun x => Bᵀ⁻¹.mulVec x
  have hcoord : ∀ x : Fin (r + 2) → K, ∀ k : Fin (r + 2),
      ∑ j : Fin (r + 2), coord x j * B j k = x k := by
    intro x k
    have hmul : Bᵀ.mulVec (coord x) = x := by
      simp only [coord, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ hBt, Matrix.one_mulVec]
    have hk := congrFun hmul k
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hk
  have hdet_formula : ∀ x y : Fin (r + 2) → K,
      (Matrix.of (Fin.cons x (Fin.cons y w))).det =
        (coord x 0 * coord y ⟨1, by omega⟩ - coord x ⟨1, by omega⟩ * coord y 0) * D := by
    intro x y
    let C : Matrix (Fin (r + 2)) (Fin (r + 2)) K :=
      Matrix.of (Fin.cons (coord x) (Fin.cons (coord y)
        (fun t : Fin r => Pi.single t.succ.succ (1 : K))))
    have hCB : C * B = Matrix.of (Fin.cons x (Fin.cons y w)) := by
      ext row col
      rw [Matrix.mul_apply]
      cases row using Fin.cases with
      | zero =>
        simpa [C] using hcoord x col
      | succ row1 =>
        cases row1 using Fin.cases with
        | zero =>
          simpa [C] using hcoord y col
        | succ t =>
          simp only [C, Matrix.of_apply, Fin.cons_succ, Pi.single_apply, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
    rw [← hCB, Matrix.det_mul, det_two_rows_stdBasis]
  -- Evaluate `coord va` and `coord vb`.
  have hc_va : coord va = Pi.single (0 : Fin (r + 2)) (1 : K) := by
    have h1 : Bᵀ.mulVec (Pi.single (0 : Fin (r + 2)) (1 : K)) = va := by
      funext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, B]
    calc coord va = Bᵀ⁻¹.mulVec (Bᵀ.mulVec (Pi.single 0 1)) := by rw [h1]
      _ = Pi.single 0 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hBt, Matrix.one_mulVec]
  have hc_vb : coord vb = Pi.single (⟨1, by omega⟩ : Fin (r + 2)) (1 : K) := by
    have h1 : Bᵀ.mulVec (Pi.single (⟨1, by omega⟩ : Fin (r + 2)) (1 : K)) = vb := by
      funext k
      have h10 : (⟨1, by omega⟩ : Fin (r + 2)) = (0 : Fin (r + 1)).succ := Fin.ext rfl
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, B, h10]
    calc coord vb = Bᵀ⁻¹.mulVec (Bᵀ.mulVec (Pi.single ⟨1, by omega⟩ 1)) := by rw [h1]
      _ = Pi.single ⟨1, by omega⟩ 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bᵀ hBt, Matrix.one_mulVec]
  have hα : ∀ x : Fin (r + 2) → K,
      (Matrix.of (Fin.cons va (Fin.cons x w))).det = coord x ⟨1, by omega⟩ * D := by
    intro x
    rw [hdet_formula va x, hc_va]
    simp [Pi.single_apply, Fin.ext_iff]
  have hβ : ∀ x : Fin (r + 2) → K,
      (Matrix.of (Fin.cons vb (Fin.cons x w))).det = -(coord x 0 * D) := by
    intro x
    rw [hdet_formula vb x, hc_vb]
    simp [Pi.single_apply, Fin.ext_iff]
  rw [hdet_formula u i, hα u, hα i, hβ u, hβ i]
  ring

/-- Homogeneous Lagrange interpolation of degree `e` in two variables `(X, Y)`:
given `e + 1` pairwise non-proportional points `(α x, β x)` (`x ∈ E`, `|E| = e + 1`) with
`α a = 0` for one distinguished `a ∈ E`, every homogeneous degree-`e` product
`∏ u ∈ U, (α u * Y - β u * X)` (`|U| = e`) is a linear combination of the `e + 1` products
`∏ u' ∈ E.erase x, (α u' * Y - β u' * X)` (`x ∈ E`). -/
private theorem hom_degree_e_lagrange {ι : Type*} [DecidableEq ι] {e : ℕ}
    {E : Finset ι} (hE : E.card = e + 1)
    {α β : ι → K}
    (hnonprop : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → α x * β y - β x * α y ≠ 0)
    (a : ι) (ha : a ∈ E) (hαa : α a = 0) (hβa : β a ≠ 0)
    {U : Finset ι} (hU : U.card = e) :
    ∃ coeff : ι → K, ∀ X Y : K,
      ∏ u ∈ U, (α u * Y - β u * X) =
        ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, (α u' * Y - β u' * X) := by
  classical
  -- Define Lagrange coefficients `coeff x = (∏ u ∈ U, (α u * β x - β u * α x)) / (∏ u' ∈ E.erase x, ...)`.
  let denom : ι → K := fun x => ∏ u' ∈ E.erase x, (α u' * β x - β u' * α x)
  have hdenom_ne : ∀ x ∈ E, denom x ≠ 0 := by
    intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun u' hu' => ?_
    obtain ⟨hne, hu'E⟩ := Finset.mem_erase.mp hu'
    exact hnonprop u' hu'E x hx hne
  let coeff : ι → K := fun x => (∏ u ∈ U, (α u * β x - β u * α x)) * (denom x)⁻¹
  refine ⟨coeff, ?_⟩
  -- Express any product `∏ s ∈ T, (α s * Y - β s * X)` (|T| = e) as a degree-e polynomial in `X` and `Y`:
  -- Work directly with the polynomial `R(X) = ∑_{t=0}^e c_t X^t` evaluated at `(X, 1)` and homogenization!
  let Ppoly : K[X] :=
    (∏ u ∈ U, (Polynomial.C (α u) - Polynomial.C (β u) * Polynomial.X)) -
      ∑ x ∈ E, Polynomial.C (coeff x) *
        ∏ u' ∈ E.erase x, (Polynomial.C (α u') - Polynomial.C (β u') * Polynomial.X)
  -- For any `T` of card `e`, `Y^e * eval (X / Y) (∏_{s ∈ T} (C (α s) - C (β s) * X))` = `∏_{s ∈ T} (α s * Y - β s * X)`.
  have heval_hom : ∀ (T : Finset ι) (hT : T.card = e) (X Y : K), Y ≠ 0 →
      Y ^ e * (∏ s ∈ T, (Polynomial.C (α s) - Polynomial.C (β s) * Polynomial.X)).eval (X * Y⁻¹) =
        ∏ s ∈ T, (α s * Y - β s * X) := by
    intro T hT X Y hY
    rw [Polynomial.eval_prod]
    have hYpow : Y ^ e = ∏ _s ∈ T, Y := by rw [Finset.prod_const, hT]
    rw [hYpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hY]
  have hnatDeg_prod : ∀ T : Finset ι,
      (∏ s ∈ T, (Polynomial.C (α s) - Polynomial.C (β s) * Polynomial.X)).natDegree ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert s T hs ih =>
      rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs]
      have h1 : (Polynomial.C (α s) - Polynomial.C (β s) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hP_deg : Ppoly.natDegree ≤ e := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (hnatDeg_prod U).trans (le_of_eq hU)
    · refine Polynomial.natDegree_sum_le_of_forall_le E _ fun x hx => ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      exact (hnatDeg_prod (E.erase x)).trans (le_of_eq hcard)
  -- Show `Ppoly = 0`!
  -- First, for every `x ∈ E`, `R_hom(α x, β x) = 0`.
  have hR_zero_at : ∀ x ∈ E,
      ∏ u ∈ U, (α u * β x - β u * α x) -
        ∑ y ∈ E, coeff y * ∏ u' ∈ E.erase y, (α u' * β x - β u' * α x) = 0 := by
    intro x hx
    rw [Finset.sum_eq_single x]
    · simp only [coeff, denom]
      rw [mul_assoc, inv_mul_cancel₀ (hdenom_ne x hx), mul_one, sub_self]
    · intro y hy hne
      have hx_mem : x ∈ E.erase y := Finset.mem_erase.mpr ⟨hne.symm, hx⟩
      have hzero : ∏ u' ∈ E.erase y, (α u' * β x - β u' * α x) = 0 :=
        Finset.prod_eq_zero hx_mem (by ring)
      rw [hzero, mul_zero]
    · intro h; exact (h hx).elim
  -- Now inspect the e + 1 points of E: split into those with β x ≠ 0 and (at most one!) with β x = 0!
  -- Wait: EVEN CLEANER! Since α a = 0 and β a ≠ 0, for every x ∈ E.erase a we have α x ≠ 0!
  -- Wait: does β x ≠ 0 hold for ALL x ∈ E? Not necessarily (one x₀ ∈ E could have β x₀ = 0)!
  -- Instead, evaluate the SWAPPED polynomial `Qpoly(T) = ∏ (C(α u) * T - C(β u))` at `T = β x / α x`!
  -- For `x = a` (`α a = 0, β a ≠ 0`), the coefficient of `T^e` is `∏ α u - ∑ coeff x ∏ α u'` = `R_hom(0, β a) / β a^e = 0`!
  -- So `Qpoly.natDegree ≤ e - 1` (or `Qpoly = 0` if `e = 0`) and `Qpoly` vanishes at ALL `e` distinct points `β x / α x` (`x ∈ E.erase a`)!
  let Qpoly : K[X] :=
    (∏ u ∈ U, (Polynomial.C (α u) * Polynomial.X - Polynomial.C (β u))) -
      ∑ x ∈ E, Polynomial.C (coeff x) *
        ∏ u' ∈ E.erase x, (Polynomial.C (α u') * Polynomial.X - Polynomial.C (β u'))
  have hQ_hom : ∀ (T : Finset ι) (hT : T.card = e) (X Y : K), X ≠ 0 →
      X ^ e * (∏ s ∈ T, (Polynomial.C (α s) * Polynomial.X - Polynomial.C (β s))).eval (Y * X⁻¹) =
        ∏ s ∈ T, (α s * Y - β s * X) := by
    intro T hT X Y hX
    rw [Polynomial.eval_prod]
    have hXpow : X ^ e = ∏ _s ∈ T, X := by rw [Finset.prod_const, hT]
    rw [hXpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hX]
  have hQ_coeff_e : Qpoly.coeff e = 0 := by
    -- Coefficient of `X^e` in `∏_{s ∈ T} (C(α s) * X - C(β s))` is `∏_{s ∈ T} α s`!
    have hcoeff_prod : ∀ (T : Finset ι),
        (∏ s ∈ T, (Polynomial.C (α s) * Polynomial.X - Polynomial.C (β s))).coeff T.card =
          ∏ s ∈ T, α s := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert s T hs ih =>
        rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, Finset.prod_insert hs]
        let f := Polynomial.C (α s) * Polynomial.X - Polynomial.C (β s)
        let g := ∏ t ∈ T, (Polynomial.C (α t) * Polynomial.X - Polynomial.C (β t))
        have hnd_prod : ∀ T' : Finset ι,
            (∏ t ∈ T', (Polynomial.C (α t) * Polynomial.X - Polynomial.C (β t))).natDegree ≤ T'.card := by
          intro T'
          induction T' using Finset.induction_on with
          | empty => simp
          | insert t T'' ht'' ih' =>
            rw [Finset.prod_insert ht'', Finset.card_insert_of_notMem ht'']
            have hf1 : (Polynomial.C (α t) * Polynomial.X - Polynomial.C (β t)).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
              exact (Polynomial.natDegree_mul_le).trans (by simp)
            exact (Polynomial.natDegree_mul_le).trans (by omega)
        have hg_deg : g.natDegree ≤ T.card := hnd_prod T
        rw [← ih]
        change (f * g).coeff (T.card + 1) = α s * g.coeff T.card
        rw [Polynomial.coeff_mul]
        rw [Finset.sum_eq_single ((1 : ℕ), T.card)]
        · have hf1 : f.coeff 1 = α s := by simp [f]
          rw [hf1]
        · rintro ⟨i, j⟩ hij hne
          rw [Finset.mem_antidiagonal] at hij
          by_cases hi : 2 ≤ i
          · have hf0 : f.coeff i = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have : f.natDegree ≤ 1 := by
                refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
                exact (Polynomial.natDegree_mul_le).trans (by simp)
              omega
            rw [hf0, zero_mul]
          · have hj : T.card < j := by
              have : i ≠ 1 := fun h1 => hne (Prod.ext h1 (by omega))
              omega
            have hg0 : g.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hj)
            rw [hg0, mul_zero]
        · intro h; exact (h (Finset.mem_antidiagonal.mpr (by omega))).elim
    simp only [Qpoly, Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    have h1 := hcoeff_prod U
    rw [hU] at h1
    rw [h1]
    have h2 : ∀ x ∈ E,
        (∏ u' ∈ E.erase x, (Polynomial.C (α u') * Polynomial.X - Polynomial.C (β u'))).coeff e =
          ∏ u' ∈ E.erase x, α u' := by
      intro x hx
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      have hc := hcoeff_prod (E.erase x)
      rw [hcard] at hc
      exact hc
    rw [Finset.sum_congr rfl fun x hx => by rw [h2 x hx]]
    -- Compare with `hR_zero_at a ha` where `α a = 0` and `β a ≠ 0`!
    have ha0 := hR_zero_at a ha
    have hprod_a : ∀ (T : Finset ι), T.card = e →
        ∏ s ∈ T, (α s * β a - β s * α a) = (β a) ^ e * ∏ s ∈ T, α s := by
      intro T hT
      simp only [hαa, mul_zero, sub_zero, Finset.prod_mul_distrib, Finset.prod_const, hT]
      ring
    rw [hprod_a U hU] at ha0
    have hsum_a : ∑ y ∈ E, coeff y * ∏ u' ∈ E.erase y, (α u' * β a - β u' * α a) =
        (β a) ^ e * ∑ y ∈ E, coeff y * ∏ u' ∈ E.erase y, α u' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hcard : (E.erase y).card = e := by rw [Finset.card_erase_of_mem hy, hE]; omega
      rw [hprod_a (E.erase y) hcard]
      ring
    rw [hsum_a, ← mul_sub] at ha0
    exact (mul_eq_zero.mp ha0).resolve_left (pow_ne_zero e hβa)
  -- Show `Qpoly.natDegree < e` (or `Qpoly = 0` when `e = 0`), and `Qpoly` vanishes at `e` distinct roots!
  have hQ_deg_le : Qpoly.natDegree ≤ e := by
    have hnd_prod : ∀ T : Finset ι,
        (∏ s ∈ T, (Polynomial.C (α s) * Polynomial.X - Polynomial.C (β s))).natDegree ≤ T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert s T hs ih =>
        rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs]
        have hf1 : (Polynomial.C (α s) * Polynomial.X - Polynomial.C (β s)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_mul_le).trans (by simp)
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (hnd_prod U).trans (le_of_eq hU)
    · refine Polynomial.natDegree_sum_le_of_forall_le E _ fun x hx => ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      exact (hnd_prod (E.erase x)).trans (le_of_eq hcard)
  have hQ_zero : Qpoly = 0 := by
    by_contra hQne
    have hQ_lt : Qpoly.natDegree < e := by
      refine lt_of_le_of_ne hQ_deg_le fun heq => ?_
      have hlc : Qpoly.coeff Qpoly.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
      rw [heq] at hlc
      exact hlc hQ_coeff_e
    -- Every `x ∈ E.erase a` has `α x ≠ 0` and gives a distinct root `β x * (α x)⁻¹` of `Qpoly`!
    have hα_ne : ∀ x ∈ E.erase a, α x ≠ 0 := by
      intro x hx h0
      obtain ⟨hxa, hxE⟩ := Finset.mem_erase.mp hx
      have hnp := hnonprop x hxE a ha hxa
      rw [h0, hαa, zero_mul, mul_zero, sub_self] at hnp
      exact hnp rfl
    let rootMap : ι → K := fun x => β x * (α x)⁻¹
    have hroot_inj : Set.InjOn rootMap (E.erase a : Set ι) := by
      intro x hx y hy hxy
      by_contra hne
      have hxE := Finset.mem_of_mem_erase hx
      have hyE := Finset.mem_of_mem_erase hy
      have hnp := hnonprop x hxE y hyE hne
      have hαx := hα_ne x hx
      have hαy := hα_ne y hy
      apply hnp
      have hmul : β x * (α x)⁻¹ * (α x * α y) = β y * (α y)⁻¹ * (α x * α y) :=
        congrArg (fun t => t * (α x * α y)) hxy
      field_simp [hαx, hαy] at hmul
      linear_combination -hmul
    have hroot_mem : ∀ x ∈ E.erase a, rootMap x ∈ Qpoly.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      have hαx := hα_ne x hx
      have hxE := Finset.mem_of_mem_erase hx
      have heval : (α x) ^ e * Qpoly.eval (rootMap x) = 0 := by
        simp only [Qpoly, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
          Polynomial.eval_C, mul_sub, Finset.mul_sum]
        rw [hQ_hom U hU (α x) (β x) hαx]
        have hsum : ∑ y ∈ E, (α x) ^ e * (coeff y *
            (∏ u' ∈ E.erase y, (Polynomial.C (α u') * Polynomial.X - Polynomial.C (β u'))).eval
              (rootMap x)) =
            ∑ y ∈ E, coeff y * ∏ u' ∈ E.erase y, (α u' * β x - β u' * α x) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hcard : (E.erase y).card = e := by rw [Finset.card_erase_of_mem hy, hE]; omega
          rw [← mul_assoc, mul_comm ((α x) ^ e) (coeff y), mul_assoc,
            hQ_hom (E.erase y) hcard (α x) (β x) hαx]
        rw [hsum]
        exact hR_zero_at x hxE
      exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero e hαx)
    have hsub : (E.erase a).image rootMap ⊆ Qpoly.roots.toFinset := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact hroot_mem x hx
    have hcard_img : ((E.erase a).image rootMap).card = e := by
      rw [Finset.card_image_of_injOn hroot_inj, Finset.card_erase_of_mem ha, hE]
      omega
    have hle1 : e ≤ Qpoly.roots.toFinset.card := hcard_img ▸ Finset.card_le_card hsub
    have hle2 : Qpoly.roots.toFinset.card ≤ Qpoly.roots.card := Multiset.toFinset_card_le _
    have hle3 : Qpoly.roots.card ≤ Qpoly.natDegree := Polynomial.card_roots' Qpoly
    omega
  -- Conclude for all `(X, Y) ∈ K × K`!
  intro X Y
  by_cases hX : X = 0
  · subst hX
    have hprod_0 : ∀ (T : Finset ι), T.card = e →
        ∏ s ∈ T, (α s * Y - β s * 0) = Y ^ e * ∏ s ∈ T, α s := by
      intro T hT
      simp only [mul_zero, sub_zero, Finset.prod_mul_distrib, Finset.prod_const, hT]
      ring
    rw [hprod_0 U hU]
    have hsum_0 : ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, (α u' * Y - β u' * 0) =
        Y ^ e * ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, α u' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      rw [hprod_0 (E.erase x) hcard]
      ring
    rw [hsum_0]
    -- Use `hR_zero_at a ha` to see `∏ u ∈ U, α u = ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, α u'`.
    have ha0 := hR_zero_at a ha
    have hpa : ∀ (T : Finset ι), T.card = e →
        ∏ s ∈ T, (α s * β a - β s * α a) = (β a) ^ e * ∏ s ∈ T, α s := by
      intro T hT
      simp only [hαa, mul_zero, sub_zero, Finset.prod_mul_distrib, Finset.prod_const, hT]
      ring
    rw [hpa U hU] at ha0
    have hsa : ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, (α u' * β a - β u' * α a) =
        (β a) ^ e * ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, α u' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      rw [hpa (E.erase x) hcard]
      ring
    rw [hsa, ← mul_sub] at ha0
    have hcoeff_eq : ∏ u ∈ U, α u = ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, α u' :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left (pow_ne_zero e hβa))
    rw [hcoeff_eq]
  · have hQev : X ^ e * Qpoly.eval (Y * X⁻¹) = 0 := by rw [hQ_zero, Polynomial.eval_zero, mul_zero]
    simp only [Qpoly, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, mul_sub, Finset.mul_sum] at hQev
    rw [hQ_hom U hU X Y hX] at hQev
    have hsum : ∑ x ∈ E, X ^ e * (coeff x *
        (∏ u' ∈ E.erase x, (Polynomial.C (α u') * Polynomial.X - Polynomial.C (β u'))).eval
          (Y * X⁻¹)) =
        ∑ x ∈ E, coeff x * ∏ u' ∈ E.erase x, (α u' * Y - β u' * X) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hcard : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE]; omega
      rw [← mul_assoc, mul_comm (X ^ e) (coeff x), mul_assoc, hQ_hom (E.erase x) hcard X Y hX]
    rw [hsum] at hQev
    exact sub_eq_zero.mp hQev

/-- **Universal Zero-Extension Theorem**:
Over any field `K`, if `v : Fin m → Fin (r + 2) → K` is an arc and `Sub ⊆ Fin m` has size
`|Sub| ≥ r + 1 + e`, then any vector `y` supported on `Sub` that satisfies all Chowdhury equations
with `S, U ⊆ Sub` lies in the full left kernel `InChowdhuryLeftKernel v e y`. -/
theorem chowdhury_zero_extension {m r e : ℕ} {v : Fin m → Fin (r + 2) → K} (hv : IsArc v)
    {Sub : Finset (Fin m)} (hSub : r + 1 + e ≤ Sub.card)
    {y : Finset (Fin m) → K}
    (hsupp : ∀ C, ¬ C ⊆ Sub → y C = 0)
    (hsub_ker : ∀ S U : Finset (Fin m),
      S ⊆ Sub → U ⊆ Sub → S.card = r → U.card = e → Disjoint S U →
      ∑ i ∈ Sub \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0) :
    InChowdhuryLeftKernel v e y := by
  intro S U hS hU hdisj
  by_cases hSSub : S ⊆ Sub
  · -- Restrict the outer sum to `Sub \ S` using `hsupp`.
    have hsum_restrict :
        ∑ i ∈ Finset.univ \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) =
          ∑ i ∈ Sub \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro i hi
        rw [Finset.mem_sdiff] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i hi hnot
        rw [Finset.mem_sdiff] at hi
        have hiSub : i ∉ Sub := fun h => hnot (Finset.mem_sdiff.mpr ⟨h, hi.2⟩)
        have hnotSub : ¬ insert i S ⊆ Sub := fun h => hiSub (h (Finset.mem_insert_self i S))
        rw [hsupp _ hnotSub, zero_mul]
    rw [hsum_restrict]
    -- Case `e = 0`: `U = ∅ ⊆ Sub`, directly given by `hsub_ker`.
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · have hU_empty : U = ∅ := Finset.card_eq_zero.mp hU
      subst hU_empty
      exact hsub_ker S ∅ hSSub (Finset.empty_subset Sub) hS rfl (Finset.disjoint_empty_right S)
    -- Case `e ≥ 1`: choose an `(e + 1)`-subset `E ⊆ Sub \ S` (card ≥ 2) and pick `a ≠ b ∈ E`.
    have hW_card : e + 1 ≤ (Sub \ S).card := by
      rw [Finset.card_sdiff_of_subset hSSub, hS]; omega
    obtain ⟨E, hEW, hE_card⟩ := Finset.exists_subset_card_eq hW_card
    have hE_ge2 : 2 ≤ E.card := by omega
    obtain ⟨a, haE, b, hbE, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    let w : Fin r → Fin (r + 2) → K := fun j => v (S.orderEmbOfFin hS j)
    have hdisj_ES : Disjoint E S :=
      Finset.disjoint_left.mpr fun x hxE => (Finset.mem_sdiff.mp (hEW hxE)).2
    have hD_ne : (Matrix.of (Fin.cons (v a) (Fin.cons (v b) w))).det ≠ 0 := by
      let idx : Fin (r + 2) → Fin m := Fin.cons a (Fin.cons b (fun j => S.orderEmbOfFin hS j))
      have hidx : Function.Injective idx := by
        intro t₁ t₂ ht
        cases t₁ using Fin.cases with
        | zero =>
          cases t₂ using Fin.cases with
          | zero => rfl
          | succ s₂ =>
            cases s₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact (hab ht).elim
            | succ j =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact ((Finset.disjoint_left.mp hdisj_ES haE)
                (ht ▸ Finset.orderEmbOfFin_mem S hS j)).elim
        | succ s₁ =>
          cases s₁ using Fin.cases with
          | zero =>
            cases t₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact (hab ht.symm).elim
            | succ s₂ =>
              cases s₂ using Fin.cases with
              | zero => rfl
              | succ j =>
                simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
                exact ((Finset.disjoint_left.mp hdisj_ES hbE)
                  (ht ▸ Finset.orderEmbOfFin_mem S hS j)).elim
          | succ j₁ =>
            cases t₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact ((Finset.disjoint_left.mp hdisj_ES haE)
                (ht.symm ▸ Finset.orderEmbOfFin_mem S hS j₁)).elim
            | succ s₂ =>
              cases s₂ using Fin.cases with
              | zero =>
                simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
                exact ((Finset.disjoint_left.mp hdisj_ES hbE)
                  (ht.symm ▸ Finset.orderEmbOfFin_mem S hS j₁)).elim
              | succ j₂ =>
                simp only [idx, Fin.cons_succ] at ht
                exact congrArg (fun j => j.succ.succ) ((S.orderEmbOfFin hS).injective ht)
      have hmat : Matrix.of (Fin.cons (v a) (Fin.cons (v b) w)) =
          Matrix.of (fun t => v (idx t)) := by
        ext t c
        cases t using Fin.cases with
        | zero => rfl
        | succ s =>
          cases s using Fin.cases with
          | zero => rfl
          | succ j => rfl
      rw [hmat]
      exact hv idx hidx
    let D : K := (Matrix.of (Fin.cons (v a) (Fin.cons (v b) w))).det
    let α : Fin m → K := fun x => (Matrix.of (Fin.cons (v a) (Fin.cons (v x) w))).det
    let β : Fin m → K := fun x => (Matrix.of (Fin.cons (v b) (Fin.cons (v x) w))).det
    have hαa : α a = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero (0 : Fin (r + 1))).symm (by
        funext c; simp)
    have hβa : β a ≠ 0 := by
      change (Matrix.of (Fin.cons (v b) (Fin.cons (v a) w))).det ≠ 0
      rw [det_swap_first_two]
      exact neg_ne_zero.mpr hD_ne
    have hnonprop : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → α x * β x' - β x * α x' ≠ 0 := by
      intro x hxE x' hx'E hxx'
      rw [← grassmann_det_identity (v a) (v b) w hD_ne (v x) (v x')]
      refine mul_ne_zero hD_ne ?_
      let idx : Fin (r + 2) → Fin m := Fin.cons x (Fin.cons x' (fun j => S.orderEmbOfFin hS j))
      have hidx : Function.Injective idx := by
        intro t₁ t₂ ht
        cases t₁ using Fin.cases with
        | zero =>
          cases t₂ using Fin.cases with
          | zero => rfl
          | succ s₂ =>
            cases s₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact (hxx' ht).elim
            | succ j =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact ((Finset.disjoint_left.mp hdisj_ES hxE)
                (ht ▸ Finset.orderEmbOfFin_mem S hS j)).elim
        | succ s₁ =>
          cases s₁ using Fin.cases with
          | zero =>
            cases t₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact (hxx' ht.symm).elim
            | succ s₂ =>
              cases s₂ using Fin.cases with
              | zero => rfl
              | succ j =>
                simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
                exact ((Finset.disjoint_left.mp hdisj_ES hx'E)
                  (ht ▸ Finset.orderEmbOfFin_mem S hS j)).elim
          | succ j₁ =>
            cases t₂ using Fin.cases with
            | zero =>
              simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
              exact ((Finset.disjoint_left.mp hdisj_ES hxE)
                (ht.symm ▸ Finset.orderEmbOfFin_mem S hS j₁)).elim
            | succ s₂ =>
              cases s₂ using Fin.cases with
              | zero =>
                simp only [idx, Fin.cons_zero, Fin.cons_succ] at ht
                exact ((Finset.disjoint_left.mp hdisj_ES hx'E)
                  (ht.symm ▸ Finset.orderEmbOfFin_mem S hS j₁)).elim
              | succ j₂ =>
                simp only [idx, Fin.cons_succ] at ht
                exact congrArg (fun j => j.succ.succ) ((S.orderEmbOfFin hS).injective ht)
      have hmat : Matrix.of (Fin.cons (v x) (Fin.cons (v x') w)) =
          Matrix.of (fun t => v (idx t)) := by
        ext t c
        cases t using Fin.cases with
        | zero => rfl
        | succ s =>
          cases s using Fin.cases with
          | zero => rfl
          | succ j => rfl
      rw [hmat]
      exact hv idx hidx
    obtain ⟨coeff, hlag⟩ := hom_degree_e_lagrange hE_card hnonprop a haE hαa hβa hU
    -- For every `i ∈ Sub \ S` and every `T` of card `e`, relate `∏ u ∈ T, detRow v u (insert i S)` to `∏ u ∈ T, (α u * β i - β u * α i)`.
    have hprod_grass : ∀ (T : Finset (Fin m)) (hT : T.card = e) (i : Fin m), i ∉ S →
        D ^ e * ∏ u ∈ T, detRow v u (insert i S) =
          ((-1 : K) ^ ((S.filter (· < i)).card)) ^ e *
            ∏ u ∈ T, (α u * β i - β u * α i) := by
      intro T hT i hiS
      have hDpow : D ^ e = ∏ _u ∈ T, D := by rw [Finset.prod_const, hT]
      have hspow : ((-1 : K) ^ ((S.filter (· < i)).card)) ^ e =
          ∏ _u ∈ T, (-1 : K) ^ ((S.filter (· < i)).card) := by rw [Finset.prod_const, hT]
      rw [hDpow, hspow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [detRow_insert v u hS hiS]
      have hgr := grassmann_det_identity (v a) (v b) w hD_ne (v u) (v i)
      calc D * ((-1 : K) ^ (S.filter (· < i)).card *
              (Matrix.of (Fin.cons (v u) (Fin.cons (v i) w))).det)
          = (-1 : K) ^ (S.filter (· < i)).card *
              (D * (Matrix.of (Fin.cons (v u) (Fin.cons (v i) w))).det) := by ring
        _ = (-1 : K) ^ (S.filter (· < i)).card * (α u * β i - β u * α i) := by rw [hgr]
    have hscaled :
        D ^ e * ∑ i ∈ Sub \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) = 0 := by
      rw [Finset.mul_sum]
      have hrew : ∀ i ∈ Sub \ S,
          D ^ e * (y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) =
            ∑ x ∈ E, coeff x *
              (D ^ e * (y (insert i S) * ∏ u' ∈ E.erase x, detRow v u' (insert i S))) := by
        intro i hi
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        rw [← mul_assoc, mul_comm (D ^ e) (y (insert i S)), mul_assoc, hprod_grass U hU i hiS,
          hlag (α i) (β i), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hEx_card : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE_card]; omega
        rw [← mul_assoc (D ^ e), mul_comm (D ^ e) (y (insert i S)), mul_assoc,
          hprod_grass (E.erase x) hEx_card i hiS]
        ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hEx_sub : E.erase x ⊆ Sub := fun z hz =>
        (Finset.mem_sdiff.mp (hEW (Finset.mem_of_mem_erase hz))).1
      have hEx_card : (E.erase x).card = e := by rw [Finset.card_erase_of_mem hx, hE_card]; omega
      have hEx_disj : Disjoint S (E.erase x) :=
        (hdisj_ES.symm).mono_right (Finset.erase_subset x E)
      have h0 := hsub_ker S (E.erase x) hSSub hEx_sub hS hEx_card hEx_disj
      have hpull : ∑ i ∈ Sub \ S, coeff x *
          (D ^ e * (y (insert i S) * ∏ u' ∈ E.erase x, detRow v u' (insert i S))) =
          coeff x * (D ^ e * ∑ i ∈ Sub \ S,
            y (insert i S) * ∏ u' ∈ E.erase x, detRow v u' (insert i S)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hpull, h0, mul_zero, mul_zero]
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero e hD_ne)
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ insert i S ⊆ Sub := fun h => hSSub (Finset.subset_insert i S |>.trans h)
    rw [hsupp _ hnot, zero_mul]

/-- Order-embedding form of the Universal Zero-Extension Theorem:
given an order-preserving embedding `f : Fin m₀ ↪o Fin m` with `r + 1 + e ≤ m₀` and an arc
`v : Fin m → Fin (r + 2) → K`, any left-kernel vector `y₀` on the subarc `v ∘ f` extends by `0`
to a left-kernel vector `y` on `v` with `y (C₀.map f) = y₀ C₀`. -/
theorem chowdhury_zero_extension_orderEmb {m₀ m r e : ℕ} (hm₀ : r + 1 + e ≤ m₀)
    {v : Fin m → Fin (r + 2) → K} (hv : IsArc v) (f : Fin m₀ ↪o Fin m)
    {y₀ : Finset (Fin m₀) → K} (hy₀ : InChowdhuryLeftKernel (fun i => v (f i)) e y₀) :
    ∃ y : Finset (Fin m) → K,
      InChowdhuryLeftKernel v e y ∧
      ∀ C₀ : Finset (Fin m₀), y (C₀.map f.toEmbedding) = y₀ C₀ := by
  classical
  let Sub : Finset (Fin m) := Finset.univ.map f.toEmbedding
  have hSub_card : r + 1 + e ≤ Sub.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; exact hm₀
  let y : Finset (Fin m) → K := fun C =>
    if C ⊆ Sub then y₀ (C.preimage f f.injective.injOn) else 0
  have hy_map : ∀ C₀ : Finset (Fin m₀), y (C₀.map f.toEmbedding) = y₀ C₀ := by
    intro C₀
    have hsub : C₀.map f.toEmbedding ⊆ Sub := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
    simp only [y, if_pos hsub]
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp (Finset.mem_preimage.mp ha)
      exact f.injective hba ▸ hb
    · intro ha
      exact Finset.mem_preimage.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  refine ⟨y, ?_, hy_map⟩
  apply chowdhury_zero_extension hv hSub_card
  · intro C hnot; simp [y, hnot]
  · intro S U hSSub hUSub hS hU hdisj
    let S₀ : Finset (Fin m₀) := S.preimage f f.injective.injOn
    let U₀ : Finset (Fin m₀) := U.preimage f f.injective.injOn
    have hS_eq : S₀.map f.toEmbedding = S := by
      ext x
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha
      · intro hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hSSub hx)
        exact ⟨a, Finset.mem_preimage.mpr hx, rfl⟩
    have hU_eq : U₀.map f.toEmbedding = U := by
      ext x
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha
      · intro hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hUSub hx)
        exact ⟨a, Finset.mem_preimage.mpr hx, rfl⟩
    have hS₀ : S₀.card = r := by rw [← Finset.card_map f.toEmbedding, hS_eq, hS]
    have hU₀ : U₀.card = e := by rw [← Finset.card_map f.toEmbedding, hU_eq, hU]
    have hdisj₀ : Disjoint S₀ U₀ := by
      rw [← Finset.disjoint_map f.toEmbedding, hS_eq, hU_eq]
      exact hdisj
    have hdom : Sub \ S = (Finset.univ \ S₀).map f.toEmbedding := by
      ext x
      simp only [Sub, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨a, rfl⟩, hxS⟩
        exact ⟨a, fun ha => hxS (Finset.mem_preimage.mp ha), rfl⟩
      · rintro ⟨a, haS, rfl⟩
        exact ⟨⟨a, rfl⟩, fun hx => haS (Finset.mem_preimage.mpr hx)⟩
    rw [hdom, Finset.sum_map]
    have hinner := hy₀ S₀ U₀ hS₀ hU₀ hdisj₀
    rw [← hinner]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    have hins : insert (f.toEmbedding i₀) S = (insert i₀ S₀).map f.toEmbedding := by
      rw [Finset.map_insert, hS_eq]
    rw [hins, hy_map (insert i₀ S₀), ← hU_eq, Finset.prod_map]
    congr 1
    refine Finset.prod_congr rfl fun u₀ _ => ?_
    exact (detRow_orderEmb v f u₀ (insert i₀ S₀)).symm

end ZeroExtension

end TruthMines.ArcMatrixKernelRigidity
