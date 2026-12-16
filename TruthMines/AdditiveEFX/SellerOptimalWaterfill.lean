/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.SeparableWalrasian
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.List

/-!
# Multi-Item Seller-Optimal Bellman–Ford Walrasian Equilibrium and Discrete Water-Filling

Given any finite nonempty agent set `ι`, any `t`-type nonnegative integer valuation profile
`w : ι → Fin t → ℤ`, a numéraire good type `b : Fin t` with `∀ i, 0 < w i b` (scaled by
`σ i = ∏_{l ≠ i} w l b` so `w i b * σ i = D = ∏_l w l b > 0`), and *any* multi-item base bundle
family `y₀ : ι → Fin t → ℕ`, this module constructs an exact multi-item seller-optimal Walrasian
equilibrium and discrete water-filling extension:

1. **Scaled-Welfare-Maximizing Bundle Reassignment (`exists_max_scaled_welfare_perm`)**:
   Selecting `π : Equiv.Perm ι` to maximize `∑ i : ι, typeVal (w i) (y₀ (π i)) * σ i` eliminates
   all negative-cost simple cycles in the marginal trade difference graph
   `δ j i = v i i - v i j` (where `v i l = typeVal (w i) (y₀ (π l)) * σ i`).
2. **Seller-Optimal Bellman–Ford Prices (`exists_seller_optimal_walrasian_prices`)**:
   Running `Fintype.card ι` shortest-path relaxation steps from `P₀ i = v i i` yields exact
   integer bundle prices `P : ι → ℤ` satisfying:
   - Walrasian demand optimality: `∀ i j, v i j - P j ≤ v i i - P i`,
   - Nonnegative buyer surplus: `∀ i, P i ≤ v i i`, and
   - Seller-optimal reservation lower bound: `∀ i, ∃ j₀, v j₀ i ≤ P i`.
3. **Multi-Item Seller-Optimal Water-Filling (`exists_typeCount_efx0_seller_optimal_waterfill`)**:
   Pouring any count `u : ℕ` of copies of numéraire type `b` above `P` via discrete water-filling
   guarantees `typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)` for every `1 ≤ c j` and
   preserves `IsTypeCountEFX0 w` across all item removals satisfying the support or singleton
   reservation bound.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section SellerOptimalWaterfill

/-- Every finite permutation group `Equiv.Perm ι` admits a maximizer `π` of `∑ i : ι, v₀ i (π i)`. -/
theorem exists_max_scaled_welfare_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ : ι → ι → ℤ) :
    ∃ π : Equiv.Perm ι, ∀ τ : Equiv.Perm ι,
      (∑ i : ι, v₀ i (τ i)) ≤ ∑ i : ι, v₀ i (π i) := by
  rcases Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm ι))
    (fun τ : Equiv.Perm ι => ∑ i : ι, v₀ i (τ i)) Finset.univ_nonempty with ⟨π, _, hmax⟩
  exact ⟨π, fun τ => hmax τ (Finset.mem_univ τ)⟩

/-- Along any list `c : List ι`, if the identity maximizes `∑ x : ι, v x x` over `Equiv.Perm ι`,
then the cyclic shift `c.formPerm` has nonnegative total self-minus-next difference
`0 ≤ ∑ x ∈ c.toFinset, (v x x - v x (c.formPerm x))`. -/
private theorem nonneg_cycle_diff_of_max_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x)
    (c : List ι) :
    0 ≤ ∑ x ∈ c.toFinset, (v x x - v x (c.formPerm x)) := by
  let σ : Equiv.Perm ι := c.formPerm
  have htot : 0 ≤ ∑ x : ι, (v x x - v x (σ x)) := by
    rw [Finset.sum_sub_distrib]
    linarith [hmax σ]
  have heq : (∑ x : ι, (v x x - v x (σ x))) =
      ∑ x ∈ c.toFinset, (v x x - v x (σ x)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ c.toFinset) (fun x _ hx => ?_)
    have hx_not : x ∉ c := by simpa using hx
    have hfix : σ x = x := List.formPerm_apply_of_notMem hx_not
    simp [hfix]
  linarith

/-- Telescoping marginal self-minus-next difference along a chain `u → a₁ → ⋯ → aᵣ → target`. -/
private def pathDiff {ι : Type*} (v : ι → ι → ℤ) (target : ι) : List ι → ι → ℤ
  | [], u => v u u - v u target
  | a :: rest, u => (v u u - v u a) + pathDiff v target rest a

private theorem pathDiff_append_singleton {ι : Type*} (v : ι → ι → ℤ)
    (final j₀ : ι) :
    ∀ (init : List ι) (u : ι),
      pathDiff v final (init ++ [j₀]) u = pathDiff v j₀ init u + (v j₀ j₀ - v j₀ final)
  | [], u => by simp [pathDiff]
  | a :: rest, u => by
      simp only [List.cons_append, pathDiff, pathDiff_append_singleton v final j₀ rest a]
      ring

/-- Express `pathDiff v u₀ xs u` as the indexed sum over `u :: xs`. -/
private theorem pathDiff_eq_sum_getElem {ι : Type*} (v : ι → ι → ℤ) (u₀ : ι) :
    ∀ (xs : List ι) (u : ι),
      pathDiff v u₀ xs u =
        ∑ q : Fin (u :: xs).length,
          (v ((u :: xs)[q.val]'q.isLt) ((u :: xs)[q.val]'q.isLt) -
            v ((u :: xs)[q.val]'q.isLt)
              (if h : q.val + 1 < (u :: xs).length then (u :: xs)[q.val + 1]'h else u₀))
  | [], u => by
      simp [pathDiff]
  | a :: rest, u => by
      rw [pathDiff, pathDiff_eq_sum_getElem v u₀ rest a]
      symm
      let F : Fin ((a :: rest).length + 1) → ℤ := fun q =>
        v ((u :: a :: rest)[q.val]'q.isLt) ((u :: a :: rest)[q.val]'q.isLt) -
          v ((u :: a :: rest)[q.val]'q.isLt)
            (if h : q.val + 1 < (u :: a :: rest).length then (u :: a :: rest)[q.val + 1]'h else u₀)
      change (∑ q : Fin ((a :: rest).length + 1), F q) = _
      rw [Fin.sum_univ_succ]
      dsimp [F]
      simp
      rfl

/-- Any duplicate-free closed walk `u → pre → u` has nonnegative `pathDiff` when the identity
permutation maximizes `∑ x : ι, v x x`. -/
private theorem nonneg_pathDiff_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x)
    (u : ι) {pre : List ι} (hnd : (u :: pre).Nodup) :
    0 ≤ pathDiff v u pre u := by
  let c : List ι := u :: pre
  rw [pathDiff_eq_sum_getElem v u pre u]
  let f : ι → ℤ := fun x => v x x - v x (c.formPerm x)
  have hterm : ∀ q : Fin c.length,
      v (c[q.val]'q.isLt) (c[q.val]'q.isLt) -
        v (c[q.val]'q.isLt) (if h : q.val + 1 < c.length then c[q.val + 1]'h else u) =
      f (c[q.val]'q.isLt) := by
    intro q
    dsimp [f]
    congr 2
    have happ := List.formPerm_apply_getElem c hnd q.val q.isLt
    rw [happ]
    by_cases hlt : q.val + 1 < c.length
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have hEq : q.val + 1 = c.length := by omega
      simp [hEq, c]
  have hsum_fin : (∑ q : Fin c.length,
      (v (c[q.val]'q.isLt) (c[q.val]'q.isLt) -
        v (c[q.val]'q.isLt) (if h : q.val + 1 < c.length then c[q.val + 1]'h else u))) =
      ∑ q : Fin c.length, f (c[q.val]'q.isLt) :=
    Finset.sum_congr rfl (fun q _ => hterm q)
  rw [hsum_fin]
  have hinj : Function.Injective (fun q : Fin c.length => c[q.val]'q.isLt) := by
    intro q₁ q₂ hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
  have himg : Finset.univ.image (fun q : Fin c.length => c[q.val]'q.isLt) = c.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨q, rfl⟩
      exact List.getElem_mem q.isLt
    · intro hx
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨n, hn⟩, rfl⟩
  have hsum_toFinset : (∑ q : Fin c.length, f (c[q.val]'q.isLt)) = ∑ x ∈ c.toFinset, f x := by
    rw [← himg, Finset.sum_image (fun q₁ _ q₂ _ h => hinj h)]
  rw [hsum_toFinset]
  exact nonneg_cycle_diff_of_max_id hmax c

/-- Seller-optimal shortest-path walk cost ending at `i` along intermediate predecessors `xs`. -/
def sellerOptWalkCost {ι : Type*} (v : ι → ι → ℤ) : List ι → ι → ℤ
  | [], i => v i i
  | j :: rest, i => sellerOptWalkCost v rest j + v i i - v i j

private theorem sellerOptWalkCost_append_cons {ι : Type*} (v : ι → ι → ℤ)
    (target : ι) (suf : List ι) :
    ∀ (pre : List ι) (u : ι),
      sellerOptWalkCost v (pre ++ (target :: suf)) u =
        sellerOptWalkCost v suf target + pathDiff v target pre u
  | [], u => by
      simp only [List.nil_append, sellerOptWalkCost, pathDiff]
      ring
  | a :: rest, u => by
      simp only [List.cons_append, sellerOptWalkCost, pathDiff,
        sellerOptWalkCost_append_cons v target suf rest a]
      ring

/-- Terminal reservation bound along any duplicate-free walk `init ++ [j₀]` ending at `i`. -/
theorem terminal_le_sellerOptWalkCost_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x)
    (i j₀ : ι) (init : List ι) (hnd : (i :: (init ++ [j₀])).Nodup) :
    v j₀ i ≤ sellerOptWalkCost v (init ++ [j₀]) i := by
  have hcost_j₀ : sellerOptWalkCost v (init ++ [j₀]) i =
      v j₀ j₀ + pathDiff v j₀ init i := by
    simpa [sellerOptWalkCost] using sellerOptWalkCost_append_cons v j₀ [] init i
  have hcyc_eq : pathDiff v i (init ++ [j₀]) i =
      pathDiff v j₀ init i + (v j₀ j₀ - v j₀ i) :=
    pathDiff_append_singleton v i j₀ init i
  have hcyc_nn : 0 ≤ pathDiff v i (init ++ [j₀]) i :=
    nonneg_pathDiff_self hmax i hnd
  linarith

/-- Simple-cycle pruning: every walk `(xs, i)` can be pruned to a duplicate-free walk `(ys, i)`
with `i ∉ ys` and `sellerOptWalkCost v ys i ≤ sellerOptWalkCost v xs i`. -/
private theorem exists_nodup_sellerOptWalkCost_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x) :
    ∀ (xs : List ι) (i : ι),
      ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
        sellerOptWalkCost v ys i ≤ sellerOptWalkCost v xs i
  | [], i => ⟨[], List.nodup_nil, List.not_mem_nil, le_refl _⟩
  | j :: rest, i => by
      rcases exists_nodup_sellerOptWalkCost_le hmax rest j with ⟨ys₀, hnd₀, hj_not, hle₀⟩
      have hstep_le : sellerOptWalkCost v (j :: ys₀) i ≤ sellerOptWalkCost v (j :: rest) i := by
        simp only [sellerOptWalkCost]
        linarith
      have hnd_cons : (j :: ys₀).Nodup := List.nodup_cons.mpr ⟨hj_not, hnd₀⟩
      by_cases hi_mem : i ∈ j :: ys₀
      · obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hi_mem
        have hnd_split : (pre ++ (i :: suf)).Nodup := hsplit ▸ hnd_cons
        have hsuf_nd : (i :: suf).Nodup := hnd_split.sublist (List.sublist_append_right pre (i :: suf))
        have hi_not_suf : i ∉ suf := (List.nodup_cons.mp hsuf_nd).1
        have hsuf_only_nd : suf.Nodup := (List.nodup_cons.mp hsuf_nd).2
        have hpre_i_nd : (i :: pre).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, (List.nodup_append.mp hnd_split).1⟩
          intro hi_pre
          exact (List.nodup_append.mp hnd_split).2.2 i hi_pre i (List.mem_cons_self) rfl
        have hcost_eq : sellerOptWalkCost v (j :: ys₀) i =
            sellerOptWalkCost v suf i + pathDiff v i pre i := by
          rw [hsplit]
          exact sellerOptWalkCost_append_cons v i suf pre i
        have hcyc_nn : 0 ≤ pathDiff v i pre i := nonneg_pathDiff_self hmax i hpre_i_nd
        exact ⟨suf, hsuf_only_nd, hi_not_suf, by linarith⟩
      · exact ⟨j :: ys₀, hnd_cons, hi_mem, hstep_le⟩

/-- `d`-step Bellman–Ford shortest-path operator from `P₀ i = v i i`. -/
private def sellerOptBF {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ι → ℤ) : ℕ → ι → ℤ
  | 0, i => v i i
  | d + 1, i =>
      Finset.univ.inf' Finset.univ_nonempty (fun j : ι => sellerOptBF v d j + v i i - v i j)

private theorem sellerOptBF_succ_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ι → ℤ) (d : ℕ) (i : ι) :
    sellerOptBF v (d + 1) i ≤ sellerOptBF v d i := by
  have h := Finset.inf'_le (s := (Finset.univ : Finset ι))
    (f := fun j : ι => sellerOptBF v d j + v i i - v i j) (Finset.mem_univ i)
  change sellerOptBF v (d + 1) i ≤ _ at h
  linarith

private theorem sellerOptBF_le_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ι → ℤ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (i : ι) :
    sellerOptBF v d₂ i ≤ sellerOptBF v d₁ i := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans (sellerOptBF_succ_le v m i) ih

private theorem sellerOptBF_le_walkCost {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ι → ℤ) :
    ∀ (xs : List ι) (i : ι),
      sellerOptBF v xs.length i ≤ sellerOptWalkCost v xs i
  | [], i => le_refl _
  | j :: rest, i => by
      have ih := sellerOptBF_le_walkCost v rest j
      have hinf := Finset.inf'_le (s := (Finset.univ : Finset ι))
        (f := fun l : ι => sellerOptBF v rest.length l + v i i - v i l) (Finset.mem_univ j)
      change sellerOptBF v (rest.length + 1) i ≤ _ at hinf
      simp only [List.length_cons, sellerOptWalkCost]
      linarith

private theorem exists_walk_eq_sellerOptBF {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ι → ℤ) :
    ∀ (d : ℕ) (i : ι),
      ∃ xs : List ι, xs.length ≤ d ∧ sellerOptWalkCost v xs i = sellerOptBF v d i
  | 0, i => ⟨[], le_refl _, rfl⟩
  | d + 1, i => by
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : ι => sellerOptBF v d j + v i i - v i j) with ⟨j, _, hj_eq⟩
      rcases exists_walk_eq_sellerOptBF v d j with ⟨xs, hlen, hcost⟩
      refine ⟨j :: xs, Nat.succ_le_succ hlen, ?_⟩
      simp only [sellerOptWalkCost, hcost]
      exact hj_eq.symm

/-- **Multi-Item Seller-Optimal Bellman–Ford Walrasian Equilibrium Theorem**:
Whenever the identity bundle assignment maximizes `∑ x : ι, v x x` over `Equiv.Perm ι`, the
`Fintype.card ι`-step Bellman–Ford price vector `P := sellerOptBF v (Fintype.card ι)` satisfies:
1. Walrasian demand optimality: `∀ i j : ι, v i j - P j ≤ v i i - P i`,
2. Nonnegative buyer surplus: `∀ i : ι, P i ≤ v i i`, and
3. Seller-optimal reservation lower bound: `∀ i : ι, ∃ j₀ : ι, v j₀ i ≤ P i`. -/
theorem exists_seller_optimal_walrasian_prices {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x) :
    ∃ P : ι → ℤ,
      (∀ i j : ι, v i j - P j ≤ v i i - P i) ∧
      (∀ i : ι, P i ≤ v i i) ∧
      (∀ i : ι, ∃ j₀ : ι, v j₀ i ≤ P i) ∧
      (∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧ sellerOptWalkCost v ys i ≤ P i) := by
  let N : ℕ := Fintype.card ι
  let P : ι → ℤ := sellerOptBF v N
  have hfix : ∀ i : ι, sellerOptBF v (N + 1) i = P i := by
    intro i
    have hle1 : sellerOptBF v (N + 1) i ≤ P i := sellerOptBF_succ_le v N i
    rcases exists_walk_eq_sellerOptBF v (N + 1) i with ⟨xs, _, hxs_eq⟩
    rcases exists_nodup_sellerOptWalkCost_le hmax xs i with ⟨ys, hnd_ys, hi_not_ys, hys_le⟩
    have hnd_i : (i :: ys).Nodup := List.nodup_cons.mpr ⟨hi_not_ys, hnd_ys⟩
    have hlen_le : ys.length ≤ N := by
      have hc := hnd_i.length_le_card
      simp only [List.length_cons] at hc
      dsimp [N]
      omega
    have hbf_le : P i ≤ sellerOptWalkCost v ys i :=
      le_trans (sellerOptBF_le_of_le v hlen_le i) (sellerOptBF_le_walkCost v ys i)
    linarith
  have hwalk : ∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧ sellerOptWalkCost v ys i ≤ P i := by
    intro i
    rcases exists_walk_eq_sellerOptBF v N i with ⟨xs, _, hxs_eq⟩
    rcases exists_nodup_sellerOptWalkCost_le hmax xs i with ⟨ys, hnd_ys, hi_not_ys, hys_le⟩
    exact ⟨ys, hnd_ys, hi_not_ys, by linarith⟩
  refine ⟨P, ?_, ?_, ?_, hwalk⟩
  · intro i j
    have hinf := Finset.inf'_le (s := (Finset.univ : Finset ι))
      (f := fun l : ι => P l + v i i - v i l) (Finset.mem_univ j)
    change sellerOptBF v (N + 1) i ≤ P j + v i i - v i j at hinf
    rw [hfix i] at hinf
    linarith
  · intro i
    exact sellerOptBF_le_of_le v (Nat.zero_le N) i
  · intro i
    rcases hwalk i with ⟨ys, hnd_ys, hi_not_ys, hys_le⟩
    rcases List.eq_nil_or_concat ys with rfl | ⟨init, j₀, hconcat⟩
    · refine ⟨i, ?_⟩
      simp only [sellerOptWalkCost] at hys_le
      linarith
    · rw [List.concat_eq_append] at hconcat
      subst hconcat
      have hnd_i : (i :: (init ++ [j₀])).Nodup := List.nodup_cons.mpr ⟨hi_not_ys, hnd_ys⟩
      exact ⟨j₀, le_trans (terminal_le_sellerOptWalkCost_of_nodup hmax i j₀ init hnd_i) hys_le⟩

/-- **Multi-Item Seller-Optimal Water-Filling Verification & Existence Theorem**:
Given any `t`-type nonnegative integer valuation profile `w : ι → Fin t → ℤ`, a numéraire good type
`b : Fin t` with `∀ i, 0 < w i b`, any base allocation `y₀ : ι → Fin t → ℕ`, and any count `u : ℕ`
of additional copies of type `b`, permuting `y₀` by a scaled-welfare maximizer `π : Equiv.Perm ι`
(`y := y₀ ∘ π`), computing seller-optimal Walrasian prices `P`, and pouring `u` copies of type `b`
via discrete water-filling (`x i k = y i k + if k = b then c i else 0`) yields:
1. Column-sum conservation `∑ i, x i k = (∑ i, y₀ i k) + if k = b then u else 0`;
2. Exact numéraire `EFX₀` across all water-filled recipients:
   `∀ i j, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)`;
3. Nonnegative buyer surplus `∀ i, P i ≤ typeVal (w i) (y i) * σ i` and seller-optimal reservation
   bound `∀ j, ∃ j₀, typeVal (w j₀) (y j) * σ j₀ ≤ P j`; and
4. Full `IsTypeCountEFX0 w x` whenever zero-pour recipients satisfy base `EFX₀`
   (`c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)`) and positive-pour
   non-numéraire removals `k ≠ b` (`1 ≤ c j`, `1 ≤ y j k`) satisfy either `w i b ≤ w i k` or
   (`typeVal (w i) (y j) = w i k` and `D ≤ P j`). -/
theorem exists_seller_optimal_waterfill_bundle {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    {b : Fin t} (hwb_pos : ∀ i : ι, 0 < w i b)
    (y₀ : ι → Fin t → ℕ) (u : ℕ) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    ∃ (π : Equiv.Perm ι) (P : ι → ℤ) (c : ι → ℕ),
      let y : ι → Fin t → ℕ := fun i => y₀ (π i)
      let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
      (∑ i : ι, c i = u) ∧
      (∀ k : Fin t, ∑ i : ι, x i k = (∑ i : ι, y₀ i k) + if k = b then u else 0) ∧
      (∀ τ : Equiv.Perm ι,
        (∑ i : ι, typeVal (w i) (y (τ i)) * σ i) ≤ ∑ i : ι, typeVal (w i) (y i) * σ i) ∧
      (∀ i j : ι, typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i) ∧
      (∀ i : ι, P i ≤ typeVal (w i) (y i) * σ i) ∧
      (∀ j : ι, ∃ j₀ : ι, typeVal (w j₀) (y j) * σ j₀ ≤ P j) ∧
      (∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
        sellerOptWalkCost (fun a l => typeVal (w a) (y l) * σ a) ys i ≤ P i) ∧
      (∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : ι, ∀ k : Fin t,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ b → 1 ≤ y j k →
            w i b ≤ w i k ∨ (typeVal (w i) (y j) = w i k ∧ D ≤ P j))) →
        IsTypeCountEFX0 w x) := by
  intro D σ
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l b := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hwb_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i b * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l b) (Finset.mem_univ i)
  let v₀ : ι → ι → ℤ := fun i l => typeVal (w i) (y₀ l) * σ i
  rcases exists_max_scaled_welfare_perm v₀ with ⟨π, hπ_max⟩
  let y : ι → Fin t → ℕ := fun i => y₀ (π i)
  let v : ι → ι → ℤ := fun i j => typeVal (w i) (y j) * σ i
  have hv_max : ∀ τ : Equiv.Perm ι, (∑ i : ι, v i (τ i)) ≤ ∑ i : ι, v i i := by
    intro τ
    exact hπ_max (τ.trans π)
  rcases exists_seller_optimal_walrasian_prices hv_max with ⟨P, hwal, hsurp, hres, hwalk⟩
  rcases exists_discrete_waterfill P hD_pos u with ⟨c, hc_sum, hc_water⟩
  let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
  have hx_val : ∀ i l : ι, typeVal (w i) (x l) = typeVal (w i) (y l) + (c l : ℤ) * w i b := by
    intro i l
    change typeVal (w i) (fun k => y l k + if k = b then c l else 0) = _
    rw [typeVal_add]
    congr 1
    unfold typeVal
    simp
  have hx_scaled : ∀ i l : ι, typeVal (w i) (x l) * σ i = v i l + (c l : ℤ) * D := by
    intro i l
    rw [hx_val i l, add_mul, mul_assoc, hσD i]
  have hnum_efx : ∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i) := by
    intro i j hcj
    have hw_step := hc_water i j hcj
    have hwal_ij := hwal i j
    have hmul : (typeVal (w i) (x j) - w i b) * σ i ≤ typeVal (w i) (x i) * σ i := by
      rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
      have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
        have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
        rw [this, sub_mul, one_mul]
      linarith
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  refine ⟨π, P, c, hc_sum, ?_, hv_max, hwal, hsurp, hres, hwalk, hnum_efx, ?_⟩
  · intro k
    dsimp [x, y]
    rw [Finset.sum_add_distrib, Equiv.Perm.sum_comp π Finset.univ (fun l => y₀ l k) (by simp)]
    by_cases hkb : k = b
    · subst hkb; simp [hc_sum]
    · simp [hkb]
  · intro hcond i j k hxk
    by_cases hcj0 : c j = 0
    · have hyjk : 1 ≤ y j k := by
        dsimp [x] at hxk
        simp [hcj0] at hxk
        exact hxk
      have h0 := (hcond i j k).1 hcj0 hyjk
      have hx_eq : x j = y j := by
        funext r; dsimp [x]; simp [hcj0]
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      rwa [hx_eq]
    · have hcj_pos : 1 ≤ c j := by omega
      by_cases hkb : k = b
      · subst hkb
        exact hnum_efx i j hcj_pos
      · have hyjk : 1 ≤ y j k := by
          dsimp [x] at hxk
          simp [hkb] at hxk
          exact hxk
        rcases (hcond i j k).2 hcj_pos hkb hyjk with hw_le | ⟨hy_sing, hD_le_Pj⟩
        · linarith [hnum_efx i j hcj_pos]
        · have hw_step := hc_water i j hcj_pos
          have hsurp_i := hsurp i
          have hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i := by
            rw [hx_val i j, hy_sing, add_sub_cancel_left, mul_assoc, hσD i, hx_scaled i i]
            have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
              have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
              rw [this, sub_mul, one_mul]
            have h0 : 0 ≤ v i i - P i := by linarith
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos i)

/-- Pruning zero-bundle nodes (`∀ l, v l e = 0`) from any duplicate-free walk `(i :: ys)`:
whenever the identity maximizes `∑ x, v x x`, any walk `(i :: ys)` with `(i :: ys).Nodup` can be
truncated before its first zero-bundle node to obtain a duplicate-free prefix `ys'` avoiding all
zero-bundle nodes with `sellerOptWalkCost v ys' i ≤ sellerOptWalkCost v ys i`. -/
theorem exists_nonzero_nodup_walk_le_walkCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ι → ℤ}
    (hmax : ∀ σ : Equiv.Perm ι, (∑ x : ι, v x (σ x)) ≤ ∑ x : ι, v x x) :
    ∀ (ys : List ι) (i : ι),
      (i :: ys).Nodup →
      ∃ ys' : List ι, ys'.Sublist ys ∧ ys'.Nodup ∧ i ∉ ys' ∧
        (∀ u ∈ ys', ¬(∀ l : ι, v l u = 0)) ∧
        sellerOptWalkCost v ys' i ≤ sellerOptWalkCost v ys i
  | [], i, _ => ⟨[], List.Sublist.slnil, List.nodup_nil, List.not_mem_nil,
      fun _ h => False.elim (List.not_mem_nil h), le_refl _⟩
  | j :: rest, i, hnd => by
      have hi_not : i ∉ j :: rest := (List.nodup_cons.mp hnd).1
      have hnd_j : (j :: rest).Nodup := (List.nodup_cons.mp hnd).2
      by_cases hjz : ∀ l : ι, v l j = 0
      · have hcost_j_nn : 0 ≤ sellerOptWalkCost v rest j := by
          rcases List.eq_nil_or_concat rest with rfl | ⟨init, j₀, hconcat⟩
          · simp [sellerOptWalkCost, hjz j]
          · rw [List.concat_eq_append] at hconcat
            subst hconcat
            have hterm := terminal_le_sellerOptWalkCost_of_nodup hmax j j₀ init hnd_j
            rwa [hjz j₀] at hterm
        refine ⟨[], List.nil_sublist _, List.nodup_nil, List.not_mem_nil,
          fun _ h => False.elim (List.not_mem_nil h), ?_⟩
        simp only [sellerOptWalkCost, hjz i]
        linarith
      · rcases exists_nonzero_nodup_walk_le_walkCost hmax rest j hnd_j with
          ⟨ys', hsub', hnd', hj_not', hnz', hle'⟩
        have hsub_cons : (j :: ys').Sublist (j :: rest) := List.Sublist.cons_cons j hsub'
        refine ⟨j :: ys', hsub_cons, List.nodup_cons.mpr ⟨hj_not', hnd'⟩,
          fun hmem => hi_not (hsub_cons.subset hmem), ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hjz
          · exact hnz' u hu'
        · simp only [sellerOptWalkCost]
          linarith

/-- **Explicit-Price Priority-Tiebroken Walrasian Water-Filling Theorem**:
Given any base allocation `y : ι → Fin t → ℕ`, a primary non-numéraire type `a : Fin t`, a numéraire
type `b : Fin t` (`∀ i, 0 < w i b`), and any integer price vector `P : ι → ℤ` satisfying nonnegative
buyer surplus (`∀ i, P i ≤ typeVal (w i) (y i) * σ i`) and Walrasian optimality
(`∀ i j, typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i`), discrete water-filling
of `u` copies of `b` with `b`-preferring priority tie-breaking
(`P' i = 2 * P i + if w i b ≤ w i a then 1 else 0`) yields `c : ι → ℕ` satisfying `hc_water`,
strict priority tie-breaking (`w i a < w i b → w j b ≤ w j a → 1 ≤ c j → P j + (c j - 1) * D + 1 ≤ P i + c i * D`),
numéraire `EFX₀`, and multi-item `IsTypeCountEFX0 w`. -/
theorem exists_explicit_walrasian_waterfill {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    (a : Fin t) {b : Fin t} (hwb_pos : ∀ i : ι, 0 < w i b)
    (y : ι → Fin t → ℕ) (P : ι → ℤ) (u : ℕ)
    (hsurp : ∀ i : ι, P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b))
    (hwal : ∀ i j : ι,
      typeVal (w i) (y j) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b) - P j ≤
      typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b) - P i) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    ∃ c : ι → ℕ,
      let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
      (∑ i : ι, c i = u) ∧
      (∀ k : Fin t, ∑ i : ι, x i k = (∑ i : ι, y i k) + if k = b then u else 0) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : ι, ∀ k : Fin t,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ b → 1 ≤ y j k →
            w i b ≤ w i k ∨
            (typeVal (w i) (y j) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y i) * σ i - P i) ∨
            typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i))) →
        IsTypeCountEFX0 w x) := by
  intro D σ
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l b := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hwb_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i b * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l b) (Finset.mem_univ i)
  let bFlag : ι → ℤ := fun i => if w i b ≤ w i a then 1 else 0
  let P2 : ι → ℤ := fun i => 2 * P i + bFlag i
  have h2D_pos : 0 < 2 * D := by linarith
  rcases exists_discrete_waterfill P2 h2D_pos u with ⟨c, hc_sum, hc_w2⟩
  have hbFlag_bds : ∀ i : ι, 0 ≤ bFlag i ∧ bFlag i ≤ 1 := by
    intro i; dsimp [bFlag]; split_ifs <;> omega
  have hc_water : ∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := by
    intro i j hcj
    have hw2 := hc_w2 i j hcj
    dsimp [P2] at hw2
    have hbi := hbFlag_bds i
    have hbj := hbFlag_bds j
    have hid1 : ((c j - 1 : ℕ) : ℤ) * (2 * D) = 2 * (((c j - 1 : ℕ) : ℤ) * D) := by ring
    have hid2 : (c i : ℤ) * (2 * D) = 2 * ((c i : ℤ) * D) := by ring
    rw [hid1, hid2] at hw2
    omega
  have hc_prio : ∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D := by
    intro i j hi_lt hj_le hcj
    have hw2 := hc_w2 i j hcj
    have hfi : bFlag i = 0 := by dsimp [bFlag]; simp [not_le.mpr hi_lt]
    have hfj : bFlag j = 1 := by dsimp [bFlag]; simp [hj_le]
    dsimp [P2] at hw2
    rw [hfi, hfj] at hw2
    have hid1 : ((c j - 1 : ℕ) : ℤ) * (2 * D) = 2 * (((c j - 1 : ℕ) : ℤ) * D) := by ring
    have hid2 : (c i : ℤ) * (2 * D) = 2 * ((c i : ℤ) * D) := by ring
    rw [hid1, hid2] at hw2
    omega
  let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
  have hx_val : ∀ i l : ι, typeVal (w i) (x l) = typeVal (w i) (y l) + (c l : ℤ) * w i b := by
    intro i l
    change typeVal (w i) (fun k => y l k + if k = b then c l else 0) = _
    rw [typeVal_add]; congr 1; unfold typeVal; simp
  have hx_scaled : ∀ i l : ι,
      typeVal (w i) (x l) * σ i = typeVal (w i) (y l) * σ i + (c l : ℤ) * D := by
    intro i l; rw [hx_val i l, add_mul, mul_assoc, hσD i]
  have hnum_efx : ∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i) := by
    intro i j hcj
    have hw_step := hc_water i j hcj
    have hwal_ij := hwal i j
    change typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i at hwal_ij
    have hmul : (typeVal (w i) (x j) - w i b) * σ i ≤ typeVal (w i) (x i) * σ i := by
      rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
      have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
        have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
        rw [this, sub_mul, one_mul]
      linarith
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  refine ⟨c, hc_sum, ?_, hc_water, hc_prio, hnum_efx, ?_⟩
  · intro k
    dsimp [x]
    rw [Finset.sum_add_distrib]
    by_cases hkb : k = b
    · subst hkb; simp [hc_sum]
    · simp [hkb]
  · intro hcond i j k hxk
    by_cases hcj0 : c j = 0
    · have hyjk : 1 ≤ y j k := by dsimp [x] at hxk; simp [hcj0] at hxk; exact hxk
      have h0 := (hcond i j k).1 hcj0 hyjk
      have hx_eq : x j = y j := by funext r; dsimp [x]; simp [hcj0]
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      rwa [hx_eq]
    · have hcj_pos : 1 ≤ c j := by omega
      by_cases hkb : k = b
      · subst hkb; exact hnum_efx i j hcj_pos
      · have hyjk : 1 ≤ y j k := by dsimp [x] at hxk; simp [hkb] at hxk; exact hxk
        rcases (hcond i j k).2 hcj_pos hkb hyjk with hw_le | hprice_bd | hdirect
        · linarith [hnum_efx i j hcj_pos]
        · have hw_step := hc_water i j hcj_pos
          have hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i := by
            rw [sub_mul, hx_scaled i j, hx_scaled i i]
            have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
              have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
              rw [this, sub_mul, one_mul]
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos i)
        · exact hdirect

/-- **Priority-Tiebroken Multi-Item Seller-Optimal Water-Filling Theorem**:
Combines `exists_max_scaled_welfare_perm`, `exists_seller_optimal_walrasian_prices`,
`exists_nonzero_nodup_walk_le_walkCost`, and `exists_explicit_walrasian_waterfill`. -/
theorem exists_seller_optimal_waterfill_prio {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    (a : Fin t) {b : Fin t} (hwb_pos : ∀ i : ι, 0 < w i b)
    (y₀ : ι → Fin t → ℕ) (u : ℕ) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    ∃ (π : Equiv.Perm ι) (P : ι → ℤ) (c : ι → ℕ),
      let y : ι → Fin t → ℕ := fun i => y₀ (π i)
      let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
      (∑ i : ι, c i = u) ∧
      (∀ k : Fin t, ∑ i : ι, x i k = (∑ i : ι, y₀ i k) + if k = b then u else 0) ∧
      (∀ τ : Equiv.Perm ι,
        (∑ i : ι, typeVal (w i) (y (τ i)) * σ i) ≤ ∑ i : ι, typeVal (w i) (y i) * σ i) ∧
      (∀ i j : ι, typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i) ∧
      (∀ i : ι, P i ≤ typeVal (w i) (y i) * σ i) ∧
      (∀ j : ι, ∃ j₀ : ι, typeVal (w j₀) (y j) * σ j₀ ≤ P j) ∧
      (∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
        (∀ u ∈ ys, ¬(∀ l : ι, typeVal (w l) (y u) * σ l = 0)) ∧
        sellerOptWalkCost (fun r l => typeVal (w r) (y l) * σ r) ys i ≤ P i) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : ι, ∀ k : Fin t,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ b → 1 ≤ y j k →
            w i b ≤ w i k ∨
            (typeVal (w i) (y j) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y i) * σ i - P i) ∨
            typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i))) →
        IsTypeCountEFX0 w x) := by
  intro D σ
  let v₀ : ι → ι → ℤ := fun i l => typeVal (w i) (y₀ l) * σ i
  rcases exists_max_scaled_welfare_perm v₀ with ⟨π, hπ_max⟩
  let y : ι → Fin t → ℕ := fun i => y₀ (π i)
  let v : ι → ι → ℤ := fun i j => typeVal (w i) (y j) * σ i
  have hv_max : ∀ τ : Equiv.Perm ι, (∑ i : ι, v i (τ i)) ≤ ∑ i : ι, v i i :=
    fun τ => hπ_max (τ.trans π)
  rcases exists_seller_optimal_walrasian_prices hv_max with ⟨P, hwal, hsurp, hres, hwalk⟩
  have hwalk_nz : ∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
      (∀ u ∈ ys, ¬(∀ l : ι, v l u = 0)) ∧ sellerOptWalkCost v ys i ≤ P i := by
    intro i
    rcases hwalk i with ⟨ys, hnd_ys, hi_not_ys, hys_le⟩
    rcases exists_nonzero_nodup_walk_le_walkCost hv_max ys i
      (List.nodup_cons.mpr ⟨hi_not_ys, hnd_ys⟩) with ⟨ys', _, hnd', hi_not', hnz', hle'⟩
    exact ⟨ys', hnd', hi_not', hnz', le_trans hle' hys_le⟩
  rcases exists_explicit_walrasian_waterfill a hwb_pos y P u hsurp hwal with
    ⟨c, hc_sum, hx_alloc_y, hc_water, hc_prio, hnum_efx, hefx_mk⟩
  refine ⟨π, P, c, hc_sum, ?_, hv_max, hwal, hsurp, hres, hwalk_nz,
    hc_water, hc_prio, hnum_efx, hefx_mk⟩
  intro k
  rw [hx_alloc_y k, Equiv.Perm.sum_comp π Finset.univ (fun l => y₀ l k) (by simp)]

/-- Lower bound on `sellerOptWalkCost v ys i` for any duplicate-free walk `(i :: ys)` on `Fin 4`
whose tail nodes lie in `S : Finset (Fin 4)` (of length at most `3`). -/
theorem le_sellerOptWalkCost_fin4_of_subset {v : Fin 4 → Fin 4 → ℤ}
    {S : Finset (Fin 4)} {i : Fin 4} {X : ℤ} {ys : List (Fin 4)}
    (hnd : (i :: ys).Nodup) (hmem : ∀ u ∈ ys, u ∈ S)
    (h0 : X ≤ v i i)
    (h1 : ∀ j ∈ S, j ≠ i → X ≤ v j j + v i i - v i j)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j ≠ i → k ≠ i → k ≠ j →
      X ≤ v k k + v j j - v j k + v i i - v i j)
    (h3 : ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      j ≠ i → k ≠ i → l ≠ i → k ≠ j → l ≠ j → l ≠ k →
      X ≤ v l l + v k k - v k l + v j j - v j k + v i i - v i j) :
    X ≤ sellerOptWalkCost v ys i := by
  rcases ys with _ | ⟨j, _ | ⟨k, _ | ⟨l, _ | ⟨m, rest⟩⟩⟩⟩
  · simpa [sellerOptWalkCost] using h0
  · have hni := (List.nodup_cons.mp hnd).1
    have hj_ne : j ≠ i := fun h => hni (h ▸ List.mem_cons_self)
    have hjS : j ∈ S := hmem j List.mem_cons_self
    simpa [sellerOptWalkCost] using h1 j hjS hj_ne
  · have hni := (List.nodup_cons.mp hnd).1
    have hnj := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hj_ne : j ≠ i := fun h => hni (h ▸ List.mem_cons_self)
    have hk_ne_i : k ≠ i := fun h => hni (h ▸ List.mem_cons_of_mem j List.mem_cons_self)
    have hk_ne_j : k ≠ j := fun h => hnj (h ▸ List.mem_cons_self)
    have hjS : j ∈ S := hmem j List.mem_cons_self
    have hkS : k ∈ S := hmem k (List.mem_cons_of_mem j List.mem_cons_self)
    have hb := h2 j hjS k hkS hj_ne hk_ne_i hk_ne_j
    simp only [sellerOptWalkCost]
    linarith
  · have hni := (List.nodup_cons.mp hnd).1
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hnj := (List.nodup_cons.mp hnd1).1
    have hnk := (List.nodup_cons.mp (List.nodup_cons.mp hnd1).2).1
    have hj_ne : j ≠ i := fun h => hni (h ▸ List.mem_cons_self)
    have hk_ne_i : k ≠ i := fun h => hni (h ▸ List.mem_cons_of_mem j List.mem_cons_self)
    have hl_ne_i : l ≠ i := fun h =>
      hni (h ▸ List.mem_cons_of_mem j (List.mem_cons_of_mem k List.mem_cons_self))
    have hk_ne_j : k ≠ j := fun h => hnj (h ▸ List.mem_cons_self)
    have hl_ne_j : l ≠ j := fun h => hnj (h ▸ List.mem_cons_of_mem k List.mem_cons_self)
    have hl_ne_k : l ≠ k := fun h => hnk (h ▸ List.mem_cons_self)
    have hjS : j ∈ S := hmem j List.mem_cons_self
    have hkS : k ∈ S := hmem k (List.mem_cons_of_mem j List.mem_cons_self)
    have hlS : l ∈ S :=
      hmem l (List.mem_cons_of_mem j (List.mem_cons_of_mem k List.mem_cons_self))
    have hb := h3 j hjS k hkS l hlS hj_ne hk_ne_i hl_ne_i hk_ne_j hl_ne_j hl_ne_k
    simp only [sellerOptWalkCost]
    linarith
  · exfalso
    have hc := hnd.length_le_card
    simp only [List.length_cons, Fintype.card_fin] at hc
    omega

/-- Discrete water-step integer count bound under strict price gap `P i - P j < k * D`. -/
theorem waterfill_count_le_of_lt {D Pi Pj : ℤ} {ci cj : ℕ} {k : ℤ}
    (hD : 0 < D)
    (hw : Pj + ((cj - 1 : ℕ) : ℤ) * D ≤ Pi + (ci : ℤ) * D)
    (hcj : 1 ≤ cj)
    (hgap : Pi - Pj < k * D) :
    (cj : ℤ) ≤ (ci : ℤ) + k := by
  by_contra hgt
  push Not at hgt
  have hle : (ci : ℤ) + k ≤ ((cj - 1 : ℕ) : ℤ) := by omega
  have hm : ((ci : ℤ) + k) * D ≤ ((cj - 1 : ℕ) : ℤ) * D :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hD)
  rw [add_mul] at hm
  linarith

/-- Discrete water-step integer count bound under strict priority tie-break
`Pj + (cj - 1) * D + 1 ≤ Pi + ci * D` and weak price gap `Pi - Pj ≤ k * D`. -/
theorem waterfill_count_le_of_strict {D Pi Pj : ℤ} {ci cj : ℕ} {k : ℤ}
    (hD : 0 < D)
    (hstrict : Pj + ((cj - 1 : ℕ) : ℤ) * D + 1 ≤ Pi + (ci : ℤ) * D)
    (hcj : 1 ≤ cj)
    (hgap : Pi - Pj ≤ k * D) :
    (cj : ℤ) ≤ (ci : ℤ) + k := by
  by_contra hgt
  push Not at hgt
  have hle : (ci : ℤ) + k ≤ ((cj - 1 : ℕ) : ℤ) := by omega
  have hm : ((ci : ℤ) + k) * D ≤ ((cj - 1 : ℕ) : ℤ) * D :=
    mul_le_mul_of_nonneg_right hle (le_of_lt hD)
  rw [add_mul] at hm
  linarith

/-- **3-Level `(P, bFlag, -α)` Priority-Tiebroken Explicit Walrasian Water-Filling Theorem**:
Refines `exists_explicit_walrasian_waterfill` by breaking equal-`(P, bFlag)` ties toward higher
primary-good scaled valuation `α i = w i f0 * σ i`, yielding strict priority both when `i` prefers
`b` over `a` while `j` weakly prefers `a` over `b`, and when `i, j` share the same `b`-vs-`a`
preference flag with `α j < α i`. -/
theorem exists_alpha_prio_walrasian_waterfill {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    (f0 a : Fin t) {b : Fin t}
    (hwf0_pos : ∀ i : ι, 0 < w i f0)
    (hwb_pos : ∀ i : ι, 0 < w i b)
    (y : ι → Fin t → ℕ) (P : ι → ℤ) (u : ℕ)
    (hsurp : ∀ i : ι, P i ≤ typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b))
    (hwal : ∀ i j : ι,
      typeVal (w i) (y j) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b) - P j ≤
      typeVal (w i) (y i) * (∏ l ∈ (Finset.univ : Finset ι).erase i, w l b) - P i) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    let α : ι → ℤ := fun i => w i f0 * σ i
    ∃ c : ι → ℕ,
      let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
      (∑ i : ι, c i = u) ∧
      (∀ k : Fin t, ∑ i : ι, x i k = (∑ i : ι, y i k) + if k = b then u else 0) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι,
        ((w i a < w i b ∧ w j a < w j b) ∨ (w i b ≤ w i a ∧ w j b ≤ w j a)) →
        α j < α i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : ι, ∀ k : Fin t,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ b → 1 ≤ y j k →
            w i b ≤ w i k ∨
            (typeVal (w i) (y j) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y i) * σ i - P i) ∨
            typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i))) →
        IsTypeCountEFX0 w x) := by
  intro D σ α
  have hprod_pos : ∀ s : Finset ι, 0 < ∏ l ∈ s, w l b := fun s =>
    Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one (fun l _ => hwb_pos l)
  have hD_pos : 0 < D := hprod_pos Finset.univ
  have hσ_pos : ∀ i : ι, 0 < σ i := fun i => hprod_pos _
  have hσD : ∀ i : ι, w i b * σ i = D := fun i =>
    Finset.mul_prod_erase (Finset.univ : Finset ι) (fun l => w l b) (Finset.mem_univ i)
  have hα_pos : ∀ i : ι, 0 < α i := fun i => mul_pos (hwf0_pos i) (hσ_pos i)
  let L : ℤ := 1 + ∑ l : ι, α l
  have hα_lt_L : ∀ i : ι, α i < L := by
    intro i
    have hle : α i ≤ ∑ l : ι, α l :=
      Finset.single_le_sum (f := α) (fun l _ => le_of_lt (hα_pos l)) (Finset.mem_univ i)
    dsimp [L]; linarith
  have hL_pos : 0 < L := by
    rcases ‹Nonempty ι› with ⟨i₀⟩
    linarith [hα_pos i₀, hα_lt_L i₀]
  let bFlag : ι → ℤ := fun i => if w i b ≤ w i a then 1 else 0
  have hbFlag_bds : ∀ i : ι, 0 ≤ bFlag i ∧ bFlag i ≤ 1 := by
    intro i; dsimp [bFlag]; split_ifs <;> omega
  let Pkey : ι → ℤ := fun i => (2 * P i + bFlag i) * L + (L - α i)
  let Dkey : ℤ := 2 * D * L
  have hDkey_pos : 0 < Dkey := mul_pos (by linarith) hL_pos
  rcases exists_discrete_waterfill Pkey hDkey_pos u with ⟨c, hc_sum, hc_wk⟩
  have hrem_bds : ∀ i : ι, 1 ≤ L - α i ∧ L - α i ≤ L - 1 := by
    intro i; have := hα_pos i; have := hα_lt_L i; omega
  have hc_water : ∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D := by
    intro i j hcj
    have hwk := hc_wk i j hcj
    dsimp [Pkey, Dkey] at hwk
    have hri := hrem_bds i; have hrj := hrem_bds j
    have hbi := hbFlag_bds i; have hbj := hbFlag_bds j
    let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + bFlag j
    let qi : ℤ := 2 * (P i + (c i : ℤ) * D) + bFlag i
    have hmulL : (qj - qi) * L ≤ L - 2 := by
      have hid : (qj - qi) * L =
          ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + bFlag i) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [qj, qi]; ring
      linarith
    have hq_le : qj ≤ qi := by
      by_contra hgt; push Not at hgt
      have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
      linarith
    dsimp [qj, qi] at hq_le
    omega
  have hc_prio : ∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D := by
    intro i j hi_lt hj_le hcj
    have hwk := hc_wk i j hcj
    have hfi : bFlag i = 0 := by dsimp [bFlag]; simp [not_le.mpr hi_lt]
    have hfj : bFlag j = 1 := by dsimp [bFlag]; simp [hj_le]
    dsimp [Pkey, Dkey] at hwk
    rw [hfi, hfj] at hwk
    have hri := hrem_bds i; have hrj := hrem_bds j
    let qj : ℤ := 2 * (P j + ((c j - 1 : ℕ) : ℤ) * D) + 1
    let qi : ℤ := 2 * (P i + (c i : ℤ) * D)
    have hmulL : (qj - qi) * L ≤ L - 2 := by
      have hid : (qj - qi) * L =
          ((2 * P j + 1) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + 0) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [qj, qi]; ring
      linarith
    have hq_le : qj ≤ qi := by
      by_contra hgt; push Not at hgt
      have h1 : 1 * L ≤ (qj - qi) * L := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hL_pos)
      linarith
    dsimp [qj, qi] at hq_le
    omega
  have hc_alpha : ∀ i j : ι,
      ((w i a < w i b ∧ w j a < w j b) ∨ (w i b ≤ w i a ∧ w j b ≤ w j a)) →
      α j < α i → 1 ≤ c j →
      P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D := by
    intro i j hsame hα_lt hcj
    have hwk := hc_wk i j hcj
    have hfeq : bFlag i = bFlag j := by
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · dsimp [bFlag]; simp [not_le.mpr hi, not_le.mpr hj]
      · dsimp [bFlag]; simp [hi, hj]
    dsimp [Pkey, Dkey] at hwk
    rw [hfeq] at hwk
    let δ : ℤ := (P j + ((c j - 1 : ℕ) : ℤ) * D) - (P i + (c i : ℤ) * D)
    have hmulL : 2 * δ * L ≤ -1 := by
      have hid : 2 * δ * L =
          ((2 * P j + bFlag j) * L + ((c j - 1 : ℕ) : ℤ) * (2 * D * L)) -
          ((2 * P i + bFlag j) * L + (c i : ℤ) * (2 * D * L)) := by
        dsimp [δ]; ring
      linarith
    have hδ_neg : δ ≤ -1 := by
      by_contra hnn; push Not at hnn
      have h0 : 0 ≤ 2 * δ * L :=
        mul_nonneg (mul_nonneg (by norm_num) (by omega)) (le_of_lt hL_pos)
      linarith
    dsimp [δ] at hδ_neg
    omega
  let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
  have hx_val : ∀ i l : ι, typeVal (w i) (x l) = typeVal (w i) (y l) + (c l : ℤ) * w i b := by
    intro i l
    change typeVal (w i) (fun k => y l k + if k = b then c l else 0) = _
    rw [typeVal_add]; congr 1; unfold typeVal; simp
  have hx_scaled : ∀ i l : ι,
      typeVal (w i) (x l) * σ i = typeVal (w i) (y l) * σ i + (c l : ℤ) * D := by
    intro i l; rw [hx_val i l, add_mul, mul_assoc, hσD i]
  have hnum_efx : ∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i) := by
    intro i j hcj
    have hw_step := hc_water i j hcj
    have hwal_ij := hwal i j
    change typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i at hwal_ij
    have hmul : (typeVal (w i) (x j) - w i b) * σ i ≤ typeVal (w i) (x i) * σ i := by
      rw [sub_mul, hx_scaled i j, hx_scaled i i, hσD i]
      have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
        have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
        rw [this, sub_mul, one_mul]
      linarith
    exact le_of_mul_le_mul_right hmul (hσ_pos i)
  refine ⟨c, hc_sum, ?_, hc_water, hc_prio, hc_alpha, hnum_efx, ?_⟩
  · intro k
    dsimp [x]
    rw [Finset.sum_add_distrib]
    by_cases hkb : k = b
    · subst hkb; simp [hc_sum]
    · simp [hkb]
  · intro hcond i j k hxk
    by_cases hcj0 : c j = 0
    · have hyjk : 1 ≤ y j k := by dsimp [x] at hxk; simp [hcj0] at hxk; exact hxk
      have h0 := (hcond i j k).1 hcj0 hyjk
      have hx_eq : x j = y j := by funext r; dsimp [x]; simp [hcj0]
      change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
      rwa [hx_eq]
    · have hcj_pos : 1 ≤ c j := by omega
      by_cases hkb : k = b
      · subst hkb; exact hnum_efx i j hcj_pos
      · have hyjk : 1 ≤ y j k := by dsimp [x] at hxk; simp [hkb] at hxk; exact hxk
        rcases (hcond i j k).2 hcj_pos hkb hyjk with hw_le | hprice_bd | hdirect
        · linarith [hnum_efx i j hcj_pos]
        · have hw_step := hc_water i j hcj_pos
          have hmul : (typeVal (w i) (x j) - w i k) * σ i ≤ typeVal (w i) (x i) * σ i := by
            rw [sub_mul, hx_scaled i j, hx_scaled i i]
            have hcast : ((c j - 1 : ℕ) : ℤ) * D = (c j : ℤ) * D - D := by
              have : ((c j - 1 : ℕ) : ℤ) = (c j : ℤ) - 1 := by omega
              rw [this, sub_mul, one_mul]
            linarith
          exact le_of_mul_le_mul_right hmul (hσ_pos i)
        · exact hdirect

/-- **3-Level `(P, bFlag, -α)` Seller-Optimal Water-Filling Theorem**:
Combines `exists_max_scaled_welfare_perm`, `exists_seller_optimal_walrasian_prices`,
`exists_nonzero_nodup_walk_le_walkCost`, and `exists_alpha_prio_walrasian_waterfill`. -/
theorem exists_seller_optimal_waterfill_alpha_prio
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {t : ℕ} {w : ι → Fin t → ℤ}
    (f0 a : Fin t) {b : Fin t}
    (hwf0_pos : ∀ i : ι, 0 < w i f0)
    (hwb_pos : ∀ i : ι, 0 < w i b)
    (y₀ : ι → Fin t → ℕ) (u : ℕ) :
    let D : ℤ := ∏ l : ι, w l b
    let σ : ι → ℤ := fun i => ∏ l ∈ (Finset.univ : Finset ι).erase i, w l b
    let α : ι → ℤ := fun i => w i f0 * σ i
    ∃ (π : Equiv.Perm ι) (P : ι → ℤ) (c : ι → ℕ),
      let y : ι → Fin t → ℕ := fun i => y₀ (π i)
      let x : ι → Fin t → ℕ := fun i k => y i k + if k = b then c i else 0
      (∑ i : ι, c i = u) ∧
      (∀ k : Fin t, ∑ i : ι, x i k = (∑ i : ι, y₀ i k) + if k = b then u else 0) ∧
      (∀ τ : Equiv.Perm ι,
        (∑ i : ι, typeVal (w i) (y (τ i)) * σ i) ≤ ∑ i : ι, typeVal (w i) (y i) * σ i) ∧
      (∀ i j : ι, typeVal (w i) (y j) * σ i - P j ≤ typeVal (w i) (y i) * σ i - P i) ∧
      (∀ i : ι, P i ≤ typeVal (w i) (y i) * σ i) ∧
      (∀ j : ι, ∃ j₀ : ι, typeVal (w j₀) (y j) * σ j₀ ≤ P j) ∧
      (∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
        (∀ u ∈ ys, ¬(∀ l : ι, typeVal (w l) (y u) * σ l = 0)) ∧
        sellerOptWalkCost (fun r l => typeVal (w r) (y l) * σ r) ys i ≤ P i) ∧
      (∀ i j : ι, 1 ≤ c j → P j + ((c j - 1 : ℕ) : ℤ) * D ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, w i a < w i b → w j b ≤ w j a → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι,
        ((w i a < w i b ∧ w j a < w j b) ∨ (w i b ≤ w i a ∧ w j b ≤ w j a)) →
        α j < α i → 1 ≤ c j →
        P j + ((c j - 1 : ℕ) : ℤ) * D + 1 ≤ P i + (c i : ℤ) * D) ∧
      (∀ i j : ι, 1 ≤ c j → typeVal (w i) (x j) - w i b ≤ typeVal (w i) (x i)) ∧
      ((∀ i j : ι, ∀ k : Fin t,
          (c j = 0 → 1 ≤ y j k → typeVal (w i) (y j) - w i k ≤ typeVal (w i) (x i)) ∧
          (1 ≤ c j → k ≠ b → 1 ≤ y j k →
            w i b ≤ w i k ∨
            (typeVal (w i) (y j) - w i k) * σ i + D ≤
              P j + (typeVal (w i) (y i) * σ i - P i) ∨
            typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i))) →
        IsTypeCountEFX0 w x) := by
  intro D σ α
  let v₀ : ι → ι → ℤ := fun i l => typeVal (w i) (y₀ l) * σ i
  rcases exists_max_scaled_welfare_perm v₀ with ⟨π, hπ_max⟩
  let y : ι → Fin t → ℕ := fun i => y₀ (π i)
  let v : ι → ι → ℤ := fun i j => typeVal (w i) (y j) * σ i
  have hv_max : ∀ τ : Equiv.Perm ι, (∑ i : ι, v i (τ i)) ≤ ∑ i : ι, v i i :=
    fun τ => hπ_max (τ.trans π)
  rcases exists_seller_optimal_walrasian_prices hv_max with ⟨P, hwal, hsurp, hres, hwalk⟩
  have hwalk_nz : ∀ i : ι, ∃ ys : List ι, ys.Nodup ∧ i ∉ ys ∧
      (∀ u ∈ ys, ¬(∀ l : ι, v l u = 0)) ∧ sellerOptWalkCost v ys i ≤ P i := by
    intro i
    rcases hwalk i with ⟨ys, hnd_ys, hi_not_ys, hys_le⟩
    rcases exists_nonzero_nodup_walk_le_walkCost hv_max ys i
      (List.nodup_cons.mpr ⟨hi_not_ys, hnd_ys⟩) with ⟨ys', _, hnd', hi_not', hnz', hle'⟩
    exact ⟨ys', hnd', hi_not', hnz', le_trans hle' hys_le⟩
  rcases exists_alpha_prio_walrasian_waterfill f0 a hwf0_pos hwb_pos y P u hsurp hwal with
    ⟨c, hc_sum, hx_alloc_y, hc_water, hc_prio, hc_alpha, hnum_efx, hefx_mk⟩
  refine ⟨π, P, c, hc_sum, ?_, hv_max, hwal, hsurp, hres, hwalk_nz,
    hc_water, hc_prio, hc_alpha, hnum_efx, hefx_mk⟩
  intro k
  rw [hx_alloc_y k, Equiv.Perm.sum_comp π Finset.univ (fun l => y₀ l k) (by simp)]

end SellerOptimalWaterfill

end TruthMines.AdditiveEFX

