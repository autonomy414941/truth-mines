/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardy–Littlewood–Pólya Majorization Theory and Karamata's Inequality

This module develops finite-dimensional real majorization theory (`x ≺ y` and weak submajorization
`x ≺_w y`), proving the **Hardy–Littlewood–Pólya Theorem** (equivalence of majorization,
multiplication by a doubly stochastic matrix, and membership in the permutohedron
`convexHull ℝ (Set.range (fun σ => y ∘ σ))`) and **Karamata's Inequality** (characterization of
majorization by convex functions and of weak majorization by monotone convex functions).

This directly builds on Mathlib's `doublyStochastic` and `doublyStochastic_eq_convexHull_permMatrix`
(`Mathlib.Analysis.Convex.Birkhoff`) and fills the majorization–doubly-stochastic equivalence
noted there.

## Main Definitions

* `sortDesc x`: the decreasing (antitone) rearrangement of `x : ι → ℝ` on `Fin (Fintype.card ι)`.
* `IsWeaklyMajorizedBy x y`: weak (sub-)majorization `x ≺_w y`, meaning that for every
  `k ≤ Fintype.card ι`, the sum of the `k` largest entries of `x` is at most the sum of the `k`
  largest entries of `y`.
* `IsMajorizedBy x y`: majorization `x ≺ y`, meaning `IsWeaklyMajorizedBy x y` together with
  `∑ i, x i = ∑ i, y i`.
* `tTransform p q t`: the elementary T-transform (Robin Hood transfer)
  `t • 1 + (1 - t) • (Equiv.swap p q).permMatrix ℝ`.

## Main Theorems

* `isWeaklyMajorizedBy_iff_forall_subset_le`, `isWeaklyMajorizedBy_iff_subset_sums`:
  subset-sum characterizations of weak majorization.
* `isMajorizedBy_iff_exists_doublyStochastic` (**Hardy–Littlewood–Pólya Theorem**):
  `IsMajorizedBy x y ↔ ∃ M ∈ doublyStochastic ℝ ι, M *ᵥ y = x`.
* `isMajorizedBy_iff_mem_convexHull_perm` (**Permutohedron Characterization**):
  `IsMajorizedBy x y ↔ x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι => y ∘ σ)`.
* `exists_le_isMajorizedBy_of_isWeaklyMajorizedBy`: if `x ≺_w y`, there exists `z` with
  `∀ i, x i ≤ z i` and `z ≺ y`.
* `isMajorizedBy_iff_forall_convexOn` (**Karamata's Inequality / Hardy–Littlewood–Pólya**):
  `IsMajorizedBy x y ↔ ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, f (x i) ≤ ∑ i, f (y i)`.
* `isWeaklyMajorizedBy_iff_forall_monotone_convexOn`:
  `IsWeaklyMajorizedBy x y ↔ ∀ f : ℝ → ℝ, Monotone f → ConvexOn ℝ Set.univ f → ∑ i, f (x i) ≤ ∑ i, f (y i)`.

## References

* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, Chapters 1–4 (Definitions 1.A.1–1.A.2, Lemma 2.B.1,
  Theorem 2.B.2, Propositions 4.B.1–4.B.2, Proposition 5.A.9).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Chapter II
  (Theorem II.1.10, Theorem II.3.3).
-/

set_option autoImplicit false

open Finset Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.Majorization

section SortDesc

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A chosen equivalence `Fin (Fintype.card ι) ≃ ι` listing the entries of `x : ι → ℝ`
in nonincreasing (antitone) order. -/
noncomputable def sortDescEquiv (x : ι → ℝ) : Fin (Fintype.card ι) ≃ ι :=
  let e := (Fintype.equivFin ι).symm
  Fin.revPerm.trans ((Tuple.sort (x ∘ e)).trans e)

/-- The decreasing (nonincreasing / antitone) rearrangement of `x : ι → ℝ`,
indexed by `Fin (Fintype.card ι)`. -/
noncomputable def sortDesc (x : ι → ℝ) : Fin (Fintype.card ι) → ℝ :=
  x ∘ sortDescEquiv x

/-- `sortDesc x` is antitone (nonincreasing): `i ≤ j → sortDesc x j ≤ sortDesc x i`. -/
theorem sortDesc_antitone (x : ι → ℝ) : Antitone (sortDesc x) := by
  intro i j hij
  let e := (Fintype.equivFin ι).symm
  change (x ∘ e ∘ Tuple.sort (x ∘ e)) j.rev ≤ (x ∘ e ∘ Tuple.sort (x ∘ e)) i.rev
  exact Tuple.monotone_sort (x ∘ e) (Fin.rev_le_rev.mpr hij)

/-- Any equivalence putting `x` in antitone order realizes `sortDesc x`. -/
theorem sortDesc_eq_of_antitone {x : ι → ℝ} {e : Fin (Fintype.card ι) ≃ ι}
    (h : Antitone (x ∘ e)) :
    sortDesc x = x ∘ e := by
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := (sortDescEquiv x).trans e.symm
  have h1 : x ∘ sortDescEquiv x = (x ∘ e) ∘ σ := by
    ext i
    simp [σ]
  have h2 : Antitone ((x ∘ e) ∘ σ) := h1 ▸ sortDesc_antitone x
  have h3 : Antitone ((x ∘ e) ∘ (1 : Equiv.Perm (Fin (Fintype.card ι)))) := h
  simpa [sortDesc, h1] using Tuple.unique_antitone h2 h3

/-- For an antitone vector on `Fin n`, `sortDesc x` agrees with `x` (up to `Fin.cast`). -/
theorem sortDesc_eq_self_of_antitone {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x)
    (i : Fin (Fintype.card (Fin n))) :
    sortDesc x i = x (i.cast (Fintype.card_fin n)) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have he : Antitone (x ∘ e) := fun a b hab => hx (by simpa [e] using hab)
  have h := sortDesc_eq_of_antitone he
  simpa [e] using congrFun h i

/-- For a monotone vector on `Fin n`, `sortDesc x` reverses `x` (up to `Fin.cast`). -/
theorem sortDesc_eq_rev_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    (i : Fin (Fintype.card (Fin n))) :
    sortDesc x i = x (i.cast (Fintype.card_fin n)).rev := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    (finCongr (Fintype.card_fin n)).trans Fin.revPerm
  have he : Antitone (x ∘ e) := fun a b hab =>
    hx (Fin.rev_le_rev.mpr (by simpa using hab))
  have h := sortDesc_eq_of_antitone he
  simpa [e] using congrFun h i

/-- Reindexing along an equivalence preserves `sortDesc` up to `Fin.cast`. -/
theorem sortDesc_comp_equiv (x : ι → ℝ) (e : κ ≃ ι) (i : Fin (Fintype.card κ)) :
    sortDesc (x ∘ e) i = sortDesc x (i.cast (Fintype.card_congr e)) := by
  let e' : Fin (Fintype.card κ) ≃ κ :=
    (finCongr (Fintype.card_congr e)).trans ((sortDescEquiv x).trans e.symm)
  have hanti : Antitone ((x ∘ e) ∘ e') := by
    intro a b hab
    have h := sortDesc_antitone x
      (show a.cast (Fintype.card_congr e) ≤ b.cast (Fintype.card_congr e) from hab)
    simpa [sortDesc, e'] using h
  have heq := sortDesc_eq_of_antitone hanti
  simpa [sortDesc, e'] using congrFun heq i

/-- `sortDesc` is invariant under permutations of the index type. -/
theorem sortDesc_comp_perm (x : ι → ℝ) (σ : Equiv.Perm ι) :
    sortDesc (x ∘ σ) = sortDesc x := by
  ext i
  simpa using sortDesc_comp_equiv x σ i

/-- `sortDesc` is idempotent (up to `Fin.cast`). -/
theorem sortDesc_sortDesc (x : ι → ℝ) (i : Fin (Fintype.card (Fin (Fintype.card ι)))) :
    sortDesc (sortDesc x) i = sortDesc x (i.cast (Fintype.card_fin _)) :=
  sortDesc_eq_self_of_antitone (sortDesc_antitone x) i

/-- The sum of `sortDesc x` equals the sum of `x`. -/
theorem sum_sortDesc (x : ι → ℝ) : ∑ i, sortDesc x i = ∑ i, x i :=
  Equiv.sum_comp (sortDescEquiv x) x

/-- For any function `f : ℝ → ℝ`, summing `f` over `sortDesc x` equals summing `f` over `x`. -/
theorem sum_comp_sortDesc (f : ℝ → ℝ) (x : ι → ℝ) :
    ∑ i, f (sortDesc x i) = ∑ i, f (x i) :=
  Equiv.sum_comp (sortDescEquiv x) (fun i => f (x i))

/-- Two vectors have the same decreasing rearrangement iff they differ by a permutation. -/
theorem sortDesc_eq_iff_exists_perm {x y : ι → ℝ} :
    sortDesc x = sortDesc y ↔ ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  constructor
  · intro h
    refine ⟨(sortDescEquiv x).symm.trans (sortDescEquiv y), ?_⟩
    ext i
    have hi := congrFun h ((sortDescEquiv x).symm i)
    simpa [sortDesc] using hi
  · rintro ⟨σ, rfl⟩
    exact sortDesc_comp_perm y σ

/-- Negating a vector reverses and negates its decreasing rearrangement. -/
theorem sortDesc_neg (x : ι → ℝ) (i : Fin (Fintype.card ι)) :
    sortDesc (-x) i = -sortDesc x i.rev := by
  let e : Fin (Fintype.card ι) ≃ ι := Fin.revPerm.trans (sortDescEquiv x)
  have hanti : Antitone ((-x) ∘ e) := by
    intro a b hab
    have h := sortDesc_antitone x (Fin.rev_le_rev.mpr hab)
    simpa [sortDesc, e] using neg_le_neg h
  have heq := sortDesc_eq_of_antitone hanti
  simpa [sortDesc, e] using congrFun heq i

/-- Nonnegative scaling commutes with `sortDesc`. -/
theorem sortDesc_smul_nonneg (x : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin (Fintype.card ι)) :
    sortDesc (c • x) i = c * sortDesc x i := by
  have hanti : Antitone ((c • x) ∘ sortDescEquiv x) := by
    intro a b hab
    simpa [sortDesc] using mul_le_mul_of_nonneg_left (sortDesc_antitone x hab) hc
  have heq := sortDesc_eq_of_antitone hanti
  simpa [sortDesc] using congrFun heq i

/-- Adding a constant commutes with `sortDesc`. -/
theorem sortDesc_add_const (x : ι → ℝ) (c : ℝ) (i : Fin (Fintype.card ι)) :
    sortDesc (fun j => x j + c) i = sortDesc x i + c := by
  have hanti : Antitone ((fun j => x j + c) ∘ sortDescEquiv x) := by
    intro a b hab
    simpa [sortDesc] using add_le_add_right (sortDesc_antitone x hab) c
  have heq := sortDesc_eq_of_antitone hanti
  simpa [sortDesc] using congrFun heq i

private lemma strictMono_fin_val_le {k n : ℕ} {g : Fin k → Fin n} (hg : StrictMono g) :
    ∀ j : Fin k, j.val ≤ (g j).val := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
    have h1 : m ≤ (g ⟨m, Nat.lt_of_succ_lt hm⟩).val := ih (Nat.lt_of_succ_lt hm)
    have h2 : (g ⟨m, Nat.lt_of_succ_lt hm⟩).val < (g ⟨m + 1, hm⟩).val := hg hlt
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

/-- Every subset sum of `x` of cardinality `k` is bounded above by the sum of the `k` largest
entries of `x`. -/
theorem sum_subset_le_sum_sortDesc_prefix (x : ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, x i ≤
      ∑ j : Fin s.card, sortDesc x ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ := by
  let e := sortDescEquiv x
  let t : Finset (Fin (Fintype.card ι)) := s.map e.symm.toEmbedding
  have ht_card : t.card = s.card := Finset.card_map _
  have hsum_t : ∑ i ∈ s, x i = ∑ j ∈ t, sortDesc x j := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sortDesc, e]
  rw [hsum_t]
  let f : Fin s.card ≃o t := t.orderIsoOfFin ht_card
  have hval_le : ∀ j : Fin s.card, j.val ≤ (f j).val.val :=
    strictMono_fin_val_le (g := fun j => (f j).val) (fun a b hab => f.strictMono hab)
  have hsum_f : ∑ j ∈ t, sortDesc x j = ∑ j : Fin s.card, sortDesc x (f j).val := by
    symm
    refine Finset.sum_bij (fun j _ => (f j).val) (fun j _ => (f j).property) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      exact f.injective (Subtype.ext hab)
    · intro b hb
      exact ⟨f.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩
  rw [hsum_f]
  refine Finset.sum_le_sum fun j _ => ?_
  exact sortDesc_antitone x (show (⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ :
    Fin (Fintype.card ι)) ≤ (f j).val from hval_le j)

/-- For every `k ≤ |ι|`, there exists a subset `s : Finset ι` of size `k` achieving the top-`k`
sum of `sortDesc x`. -/
theorem exists_finset_card_sum_eq_sum_sortDesc_prefix (x : ι → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k ∧
      ∑ i ∈ s, x i = ∑ j : Fin k, sortDesc x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  let g : Fin k ↪ ι :=
    ⟨fun j => sortDescEquiv x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by
      intro a b hab
      have h1 := (sortDescEquiv x).injective hab
      exact Fin.ext (Fin.mk.inj h1)⟩
  refine ⟨Finset.univ.map g, by simp, ?_⟩
  rw [Finset.sum_map]
  rfl

/-- Pointwise dominance `x ≤ y` implies `sortDesc x ≤ sortDesc y`. -/
theorem sortDesc_mono {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (k : Fin (Fintype.card ι)) :
    sortDesc x k ≤ sortDesc y k := by
  by_contra hlt
  push Not at hlt
  let s : Finset ι := Finset.univ.filter fun i => sortDesc y k < x i
  have hs_le : ∀ i ∈ s, sortDesc y k < y i := fun i hi =>
    lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (hxy i)
  have hcard_x : k.val + 1 ≤ s.card := by
    let g : Fin (k.val + 1) ↪ ι :=
      ⟨fun j => sortDescEquiv x ⟨j.val, by have := j.isLt; have := k.isLt; omega⟩, by
        intro a b hab
        exact Fin.ext (Fin.mk.inj ((sortDescEquiv x).injective hab))⟩
    have hsub : Finset.univ.map g ⊆ s := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj : (⟨j.val, by have := j.isLt; have := k.isLt; omega⟩ : Fin (Fintype.card ι)) ≤ k :=
        Nat.le_of_lt_succ j.isLt
      exact lt_of_lt_of_le hlt (sortDesc_antitone x hj)
    simpa using Finset.card_le_card hsub
  have hcard_y : s.card ≤ k.val := by
    let t : Finset (Fin (Fintype.card ι)) := s.map (sortDescEquiv y).symm.toEmbedding
    have ht_sub : t ⊆ Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k.val) := by
      intro j hj
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have hle := sortDesc_antitone y (show k ≤ (sortDescEquiv y).symm i from hge)
      have hy : sortDesc y ((sortDescEquiv y).symm i) = y i := by simp [sortDesc]
      rw [hy] at hle
      exact not_lt_of_ge hle (hs_le i hi)
    have hlt_card :
        (Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k.val)).card = k.val := by
      let f : Fin k.val ↪ Fin (Fintype.card ι) :=
        ⟨fun r => ⟨r.val, lt_trans r.isLt k.isLt⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
      have heq : Finset.univ.filter (fun j : Fin (Fintype.card ι) => j.val < k.val) =
          Finset.univ.map f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨r, rfl⟩; exact r.isLt
      rw [heq, Finset.card_map, Finset.card_fin]
    have htc : s.card = t.card := (Finset.card_map _).symm
    rw [htc, ← hlt_card]
    exact Finset.card_le_card ht_sub
  omega

end SortDesc

section MajorizationDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weak (sub-)majorization `x ≺_w y` (Marshall–Olkin–Arnold Def. 1.A.2):
for every `k ≤ Fintype.card ι`, the sum of the `k` largest entries of `x` is at most the sum
of the `k` largest entries of `y`. -/
def IsWeaklyMajorizedBy (x y : ι → ℝ) : Prop :=
  ∀ k : ℕ, (hk : k ≤ Fintype.card ι) →
    ∑ i : Fin k, sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤
      ∑ i : Fin k, sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Majorization `x ≺ y` (Hardy–Littlewood–Pólya; Marshall–Olkin–Arnold Def. 1.A.1):
`x` is weakly majorized by `y` and has the same total sum `∑ i, x i = ∑ i, y i`. -/
def IsMajorizedBy (x y : ι → ℝ) : Prop :=
  IsWeaklyMajorizedBy x y ∧ ∑ i, x i = ∑ i, y i

theorem IsMajorizedBy.weak {x y : ι → ℝ} (h : IsMajorizedBy x y) :
    IsWeaklyMajorizedBy x y := h.1

theorem IsMajorizedBy.sum_eq {x y : ι → ℝ} (h : IsMajorizedBy x y) :
    ∑ i, x i = ∑ i, y i := h.2

theorem IsWeaklyMajorizedBy.refl (x : ι → ℝ) : IsWeaklyMajorizedBy x x :=
  fun _ _ => le_rfl

theorem IsWeaklyMajorizedBy.trans {x y z : ι → ℝ}
    (hxy : IsWeaklyMajorizedBy x y) (hyz : IsWeaklyMajorizedBy y z) :
    IsWeaklyMajorizedBy x z :=
  fun k hk => (hxy k hk).trans (hyz k hk)

theorem IsMajorizedBy.refl (x : ι → ℝ) : IsMajorizedBy x x :=
  ⟨IsWeaklyMajorizedBy.refl x, rfl⟩

theorem IsMajorizedBy.trans {x y z : ι → ℝ}
    (hxy : IsMajorizedBy x y) (hyz : IsMajorizedBy y z) :
    IsMajorizedBy x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

theorem IsWeaklyMajorizedBy.sum_le {x y : ι → ℝ} (h : IsWeaklyMajorizedBy x y) :
    ∑ i, x i ≤ ∑ i, y i := by
  rw [← sum_sortDesc x, ← sum_sortDesc y]
  exact h (Fintype.card ι) le_rfl

theorem IsWeaklyMajorizedBy.of_le {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) :
    IsWeaklyMajorizedBy x y :=
  fun _ _ => Finset.sum_le_sum fun _ _ => sortDesc_mono hxy _

private lemma sum_prefix_congr {n k₁ k₂ : ℕ} (f : Fin n → ℝ) (h : k₁ = k₂)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) :
    ∑ j : Fin k₁, f ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩ =
      ∑ j : Fin k₂, f ⟨j.val, lt_of_lt_of_le j.isLt hk₂⟩ :=
  Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl

/-- Subset-sum characterization of weak majorization (prefix form):
`x ≺_w y` iff every subset sum of `x` is bounded above by the top-`|s|` sum of `sortDesc y`. -/
theorem isWeaklyMajorizedBy_iff_forall_subset_le {x y : ι → ℝ} :
    IsWeaklyMajorizedBy x y ↔
      ∀ s : Finset ι,
        ∑ i ∈ s, x i ≤
          ∑ j : Fin s.card, sortDesc y ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ := by
  constructor
  · intro h s
    exact (sum_subset_le_sum_sortDesc_prefix x s).trans (h s.card (Finset.card_le_univ s))
  · intro h k hk
    obtain ⟨s, hscard, hssum⟩ := exists_finset_card_sum_eq_sum_sortDesc_prefix x hk
    rw [← hssum]
    exact (h s).trans_eq (sum_prefix_congr (sortDesc y) hscard (Finset.card_le_univ s) hk)

/-- Pure subset-sum characterization of weak majorization (without mentioning `sortDesc`):
`x ≺_w y` iff for every `s : Finset ι` there exists `t : Finset ι` of the same cardinality with
`∑ i ∈ s, x i ≤ ∑ j ∈ t, y j`. -/
theorem isWeaklyMajorizedBy_iff_subset_sums {x y : ι → ℝ} :
    IsWeaklyMajorizedBy x y ↔
      ∀ s : Finset ι, ∃ t : Finset ι, t.card = s.card ∧ ∑ i ∈ s, x i ≤ ∑ j ∈ t, y j := by
  rw [isWeaklyMajorizedBy_iff_forall_subset_le]
  constructor
  · intro h s
    obtain ⟨t, htcard, htsum⟩ :=
      exists_finset_card_sum_eq_sum_sortDesc_prefix y (Finset.card_le_univ s)
    exact ⟨t, htcard, (h s).trans htsum.symm.le⟩
  · intro h s
    obtain ⟨t, htcard, hle⟩ := h s
    exact hle.trans ((sum_subset_le_sum_sortDesc_prefix y t).trans_eq
      (sum_prefix_congr (sortDesc y) htcard (Finset.card_le_univ t) (Finset.card_le_univ s)))

theorem isMajorizedBy_iff_forall_subset_le {x y : ι → ℝ} :
    IsMajorizedBy x y ↔
      (∀ s : Finset ι,
        ∑ i ∈ s, x i ≤
          ∑ j : Fin s.card, sortDesc y ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [IsMajorizedBy, isWeaklyMajorizedBy_iff_forall_subset_le]

theorem isMajorizedBy_iff_subset_sums {x y : ι → ℝ} :
    IsMajorizedBy x y ↔
      (∀ s : Finset ι, ∃ t : Finset ι, t.card = s.card ∧ ∑ i ∈ s, x i ≤ ∑ j ∈ t, y j) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [IsMajorizedBy, isWeaklyMajorizedBy_iff_subset_sums]

theorem isWeaklyMajorizedBy_comp_perm_left_iff {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    IsWeaklyMajorizedBy (x ∘ σ) y ↔ IsWeaklyMajorizedBy x y := by
  simp only [IsWeaklyMajorizedBy, sortDesc_comp_perm]

theorem isWeaklyMajorizedBy_comp_perm_right_iff {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    IsWeaklyMajorizedBy x (y ∘ σ) ↔ IsWeaklyMajorizedBy x y := by
  simp only [IsWeaklyMajorizedBy, sortDesc_comp_perm]

theorem isMajorizedBy_comp_perm_left_iff {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    IsMajorizedBy (x ∘ σ) y ↔ IsMajorizedBy x y := by
  simp only [IsMajorizedBy, isWeaklyMajorizedBy_comp_perm_left_iff, Function.comp_apply,
    Equiv.sum_comp σ x]

theorem isMajorizedBy_comp_perm_right_iff {x y : ι → ℝ} (σ : Equiv.Perm ι) :
    IsMajorizedBy x (y ∘ σ) ↔ IsMajorizedBy x y := by
  simp only [IsMajorizedBy, isWeaklyMajorizedBy_comp_perm_right_iff, Function.comp_apply,
    Equiv.sum_comp σ y]

theorem isWeaklyMajorizedBy_comp_equiv_iff {x y : ι → ℝ} (e : κ ≃ ι) :
    IsWeaklyMajorizedBy (x ∘ e) (y ∘ e) ↔ IsWeaklyMajorizedBy x y := by
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  constructor
  · intro h k hk
    have hk' : k ≤ Fintype.card κ := hcard ▸ hk
    have h1 := h k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    · simpa using sortDesc_comp_equiv x e ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
    · simpa using sortDesc_comp_equiv y e ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
  · intro h k hk
    have hk' : k ≤ Fintype.card ι := hcard ▸ hk
    have h1 := h k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_).symm)
    · simpa using sortDesc_comp_equiv x e ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    · simpa using sortDesc_comp_equiv y e ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

theorem isMajorizedBy_comp_equiv_iff {x y : ι → ℝ} (e : κ ≃ ι) :
    IsMajorizedBy (x ∘ e) (y ∘ e) ↔ IsMajorizedBy x y := by
  simp only [IsMajorizedBy, isWeaklyMajorizedBy_comp_equiv_iff, Function.comp_apply,
    Equiv.sum_comp e x, Equiv.sum_comp e y]

theorem isWeaklyMajorizedBy_sortDesc_iff {x y : ι → ℝ} :
    IsWeaklyMajorizedBy (sortDesc x) (sortDesc y) ↔ IsWeaklyMajorizedBy x y := by
  constructor
  · intro h k hk
    have hk' : k ≤ Fintype.card (Fin (Fintype.card ι)) := by simpa using hk
    have h1 := h k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    · simpa using sortDesc_sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
    · simpa using sortDesc_sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
  · intro h k hk
    have hk' : k ≤ Fintype.card ι := by simpa using hk
    have h1 := h k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_).symm)
    · simpa using sortDesc_sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    · simpa using sortDesc_sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

theorem isMajorizedBy_sortDesc_iff {x y : ι → ℝ} :
    IsMajorizedBy (sortDesc x) (sortDesc y) ↔ IsMajorizedBy x y := by
  simp only [IsMajorizedBy, isWeaklyMajorizedBy_sortDesc_iff, sum_sortDesc]

/-- For antitone vectors on `Fin n`, `IsMajorizedBy x y` is directly equivalent to prefix-sum
dominance plus equal total sums. -/
theorem isMajorizedBy_of_antitone_iff {n : ℕ} {x y : Fin n → ℝ}
    (hx : Antitone x) (hy : Antitone y) :
    IsMajorizedBy x y ↔
      (∀ k : ℕ, (hk : k ≤ n) →
        ∑ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤
          ∑ i : Fin k, y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∧
        ∑ i, x i = ∑ i, y i := by
  constructor
  · rintro ⟨hw, hsum⟩
    refine ⟨fun k hk => ?_, hsum⟩
    have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
    have h1 := hw k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    · simpa using sortDesc_eq_self_of_antitone hx ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
    · simpa using sortDesc_eq_self_of_antitone hy ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩
  · rintro ⟨hw, hsum⟩
    refine ⟨fun k hk => ?_, hsum⟩
    have hk' : k ≤ n := by simpa using hk
    have h1 := hw k hk'
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le
      (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_).symm)
    · simpa using sortDesc_eq_self_of_antitone hx ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    · simpa using sortDesc_eq_self_of_antitone hy ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Antisymmetry of weak majorization up to permutation: `x ≺_w y` and `y ≺_w x` imply
`sortDesc x = sortDesc y`. -/
theorem IsWeaklyMajorizedBy.antisymm_sortDesc {x y : ι → ℝ}
    (hxy : IsWeaklyMajorizedBy x y) (hyx : IsWeaklyMajorizedBy y x) :
    sortDesc x = sortDesc y := by
  have hprefix : ∀ k : ℕ, (hk : k ≤ Fintype.card ι) →
      ∑ i : Fin k, sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
        ∑ i : Fin k, sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ :=
    fun k hk => le_antisymm (hxy k hk) (hyx k hk)
  ext j
  have h1 := hprefix j.val (le_of_lt j.isLt)
  have h2 := hprefix (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h2
  have hx_eq :
      (∑ i : Fin j.val,
          sortDesc x ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt (Nat.succ_le_of_lt j.isLt)⟩) =
        ∑ i : Fin j.val, sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt j.isLt)⟩ := rfl
  have hy_eq :
      (∑ i : Fin j.val,
          sortDesc y ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt (Nat.succ_le_of_lt j.isLt)⟩) =
        ∑ i : Fin j.val, sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt j.isLt)⟩ := rfl
  rw [hx_eq, hy_eq, h1] at h2
  simpa using add_left_cancel h2

/-- Antisymmetry of majorization up to permutation: `x ≺ y` and `y ≺ x` imply
`sortDesc x = sortDesc y`. -/
theorem IsMajorizedBy.antisymm_sortDesc {x y : ι → ℝ}
    (hxy : IsMajorizedBy x y) (hyx : IsMajorizedBy y x) :
    sortDesc x = sortDesc y :=
  hxy.1.antisymm_sortDesc hyx.1

theorem IsMajorizedBy.antisymm_exists_perm {x y : ι → ℝ}
    (hxy : IsMajorizedBy x y) (hyx : IsMajorizedBy y x) :
    ∃ σ : Equiv.Perm ι, x = y ∘ σ :=
  sortDesc_eq_iff_exists_perm.mp (hxy.antisymm_sortDesc hyx)

/-- Majorization is preserved under negation: `x ≺ y → -x ≺ -y`. -/
theorem IsMajorizedBy.neg {x y : ι → ℝ} (h : IsMajorizedBy x y) :
    IsMajorizedBy (-x) (-y) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hcomp : ∀ z : ι → ℝ,
        (∑ i : Fin k, sortDesc (-z) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
          (∑ j : Fin (Fintype.card ι - k),
            sortDesc z ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩) - ∑ i, z i := by
      intro z
      have hsplit : ∑ i : Fin (Fintype.card ι), sortDesc z i =
          (∑ j : Fin (Fintype.card ι - k),
            sortDesc z ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩) +
          ∑ i : Fin k, sortDesc z ⟨Fintype.card ι - 1 - i.val, by have := i.isLt; omega⟩ := by
        let f : Fin (Fintype.card ι - k) ⊕ Fin k ≃ Fin (Fintype.card ι) :=
          (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
            ((finSumFinEquiv).trans (finCongr (Nat.sub_add_cancel hk)))
        rw [← Equiv.sum_comp f (sortDesc z), Fintype.sum_sum_type]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun j _ => by congr 1)
          (Finset.sum_congr rfl fun i _ => by
            congr 1; apply Fin.ext
            change Fintype.card ι - k + (k - (i.val + 1)) = Fintype.card ι - 1 - i.val
            have := i.isLt
            omega)
      have hneg_sum :
          (∑ i : Fin k, sortDesc (-z) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
            -(∑ i : Fin k, sortDesc z ⟨Fintype.card ι - 1 - i.val, by have := i.isLt; omega⟩) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sortDesc_neg]
        congr 2; ext; simp [Fin.val_rev]; omega
      rw [hneg_sum, ← sum_sortDesc z, hsplit]
      ring
    rw [hcomp x, hcomp y, h.2]
    linarith [h.1 (Fintype.card ι - k) (Nat.sub_le _ _)]
  · simp [h.2]

theorem IsWeaklyMajorizedBy.smul_nonneg {x y : ι → ℝ} (h : IsWeaklyMajorizedBy x y)
    {c : ℝ} (hc : 0 ≤ c) :
    IsWeaklyMajorizedBy (c • x) (c • y) := by
  intro k hk
  simp_rw [sortDesc_smul_nonneg _ hc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h k hk) hc

theorem IsMajorizedBy.smul {x y : ι → ℝ} (h : IsMajorizedBy x y) (c : ℝ) :
    IsMajorizedBy (c • x) (c • y) := by
  rcases le_total 0 c with hc | hc
  · refine ⟨h.1.smul_nonneg hc, ?_⟩
    simp [Pi.smul_apply, ← Finset.mul_sum, h.2]
  · have hneg : IsMajorizedBy ((-c) • (-x)) ((-c) • (-y)) := by
      refine ⟨h.neg.1.smul_nonneg (neg_nonneg.mpr hc), ?_⟩
      simp [Pi.smul_apply, ← Finset.mul_sum, h.2]
    have hcx : (-c) • (-x) = c • x := by ext i; simp
    have hcy : (-c) • (-y) = c • y := by ext i; simp
    rwa [hcx, hcy] at hneg

theorem IsWeaklyMajorizedBy.add_const {x y : ι → ℝ} (h : IsWeaklyMajorizedBy x y) (c : ℝ) :
    IsWeaklyMajorizedBy (fun i => x i + c) (fun i => y i + c) := by
  intro k hk
  simp_rw [sortDesc_add_const, Finset.sum_add_distrib]
  linarith [h k hk]

theorem IsMajorizedBy.add_const {x y : ι → ℝ} (h : IsMajorizedBy x y) (c : ℝ) :
    IsMajorizedBy (fun i => x i + c) (fun i => y i + c) := by
  refine ⟨h.1.add_const c, ?_⟩
  simp [Finset.sum_add_distrib, h.2]

end MajorizationDefs

section HardyLittlewoodPolya

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An elementary **T-transform** (Robin Hood transfer) on indices `p, q : ι` with parameter
`t ∈ [0, 1]`: `t • 1 + (1 - t) • (Equiv.swap p q).permMatrix ℝ`
(Marshall–Olkin–Arnold, §2.B.1). -/
def tTransform (p q : ι) (t : ℝ) : Matrix ι ι ℝ :=
  t • (1 : Matrix ι ι ℝ) + (1 - t) • (Equiv.swap p q).permMatrix ℝ

/-- Every T-transform with `0 ≤ t ≤ 1` is doubly stochastic. -/
theorem tTransform_mem_doublyStochastic {p q : ι} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tTransform p q t ∈ doublyStochastic ℝ ι :=
  convex_doublyStochastic (doublyStochastic ℝ ι).one_mem permMatrix_mem_doublyStochastic
    ht0 (sub_nonneg.mpr ht1) (by ring)

/-- Action of a T-transform on a vector `y : ι → ℝ`. -/
theorem tTransform_mulVec_apply (p q : ι) (t : ℝ) (y : ι → ℝ) (i : ι) :
    (tTransform p q t *ᵥ y) i = t * y i + (1 - t) * y (Equiv.swap p q i) := by
  simp only [tTransform, add_mulVec, Matrix.smul_mulVec, one_mulVec, Matrix.permMatrix_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]

/-- Forward direction of Hardy–Littlewood–Pólya: if `M` is doubly stochastic and `x = M *ᵥ y`,
then `x ≺ y`. -/
theorem isMajorizedBy_mulVec_of_mem_doublyStochastic {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) (y : ι → ℝ) :
    IsMajorizedBy (M *ᵥ y) y := by
  obtain ⟨w, hw0, hwsum, hM_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  rw [isMajorizedBy_iff_forall_subset_le]
  constructor
  · intro s
    have hmul : ∀ i, (M *ᵥ y) i = ∑ σ : Equiv.Perm ι, w σ * y (σ i) := by
      intro i
      rw [← hM_eq]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.permMatrix_mulVec,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    simp_rw [hmul]
    rw [Finset.sum_comm]
    calc
      ∑ σ : Equiv.Perm ι, ∑ i ∈ s, w σ * y (σ i)
          = ∑ σ : Equiv.Perm ι, w σ * ∑ i ∈ s, y (σ i) := by
              refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
      _ ≤ ∑ σ : Equiv.Perm ι,
            w σ * ∑ j : Fin s.card,
              sortDesc y ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ := by
              refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hw0 σ)
              have himg : ∑ i ∈ s, y (σ i) = ∑ j ∈ s.image σ, y j :=
                (Finset.sum_image (fun a _ b _ h => σ.injective h)).symm
              have hcard : (s.image σ).card = s.card :=
                Finset.card_image_of_injective s σ.injective
              rw [himg]
              exact (sum_subset_le_sum_sortDesc_prefix y (s.image σ)).trans_eq
                (sum_prefix_congr (sortDesc y) hcard (Finset.card_le_univ _) (Finset.card_le_univ s))
      _ = (∑ σ : Equiv.Perm ι, w σ) *
            ∑ j : Fin s.card,
              sortDesc y ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ := by
              rw [Finset.sum_mul]
      _ = ∑ j : Fin s.card,
            sortDesc y ⟨j.val, lt_of_lt_of_le j.isLt (Finset.card_le_univ s)⟩ := by
              rw [hwsum, one_mul]
  · calc
      ∑ i, (M *ᵥ y) i = ∑ i, ∑ j, M i j * y j := by simp [mulVec, dotProduct]
      _ = ∑ j, (∑ i, M i j) * y j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j, y j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sum_col_of_mem_doublyStochastic hM j, one_mul]

/-- Antitone finite-step T-transform construction on `Fin n`: if `x, y : Fin n → ℝ` are antitone
and `x ≺ y`, then `x = M *ᵥ y` for some doubly stochastic matrix `M` (built as a finite product of
at most `n` T-transforms). -/
private theorem exists_doublyStochastic_of_antitone {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n → ℝ),
      Antitone x → Antitone y → IsMajorizedBy x y →
      (Finset.univ.filter fun i => x i ≠ y i).card ≤ d →
      ∃ M ∈ doublyStochastic ℝ (Fin n), M *ᵥ y = x := by
  intro d
  induction d with
  | zero =>
    intro x y _ _ _ hcard
    have hxy : y = x := by
      ext i
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j => x j ≠ y j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
      have hpos : 0 < (Finset.univ.filter fun j => x j ≠ y j).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    exact ⟨1, (doublyStochastic ℝ (Fin n)).one_mem, by simp [hxy]⟩
  | succ d ih =>
    intro x y hx hy hmaj hcard
    by_cases hEq : x = y
    · exact ⟨1, (doublyStochastic ℝ (Fin n)).one_mem, by simp [hEq]⟩
    have hmaj' := (isMajorizedBy_of_antitone_iff hx hy).mp hmaj
    -- There exists an index where y k < x k (since x ≠ y and ∑ x = ∑ y).
    have hex_gt : ∃ k : Fin n, y k < x k := by
      by_contra hall
      push Not at hall
      have hne_exists : ∃ i : Fin n, x i < y i := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hEq
        exact ⟨i, lt_of_le_of_ne (hall i) hi⟩
      obtain ⟨i₀, hi₀⟩ := hne_exists
      have hlt : ∑ i, x i < ∑ i, y i :=
        Finset.sum_lt_sum (fun i _ => hall i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      linarith [hmaj'.2]
    -- Choose the smallest index k with y k < x k.
    let S_gt : Finset (Fin n) := Finset.univ.filter fun i => y i < x i
    have hS_gt_ne : S_gt.Nonempty := by
      obtain ⟨k, hk⟩ := hex_gt
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k : Fin n := S_gt.min' hS_gt_ne
    have hk_lt : y k < x k := (Finset.mem_filter.mp (Finset.min'_mem S_gt hS_gt_ne)).2
    have hk_min : ∀ r : Fin n, r < k → x r ≤ y r := by
      intro r hr
      by_contra hgt
      push Not at hgt
      have hmem : r ∈ S_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgt⟩
      exact not_lt_of_ge (Finset.min'_le S_gt r hmem) hr
    -- Since ∑_{r ≤ k} x r ≤ ∑_{r ≤ k} y r and y k < x k, there exists j < k with x j < y j.
    have hex_lt : ∃ j : Fin n, j < k ∧ x j < y j := by
      by_contra hall
      push Not at hall
      have hpre_eq : ∀ r : Fin k.val,
          x ⟨r.val, lt_trans r.isLt k.isLt⟩ = y ⟨r.val, lt_trans r.isLt k.isLt⟩ := by
        intro r
        have hrk : (⟨r.val, lt_trans r.isLt k.isLt⟩ : Fin n) < k := r.isLt
        exact le_antisymm (hk_min _ hrk) (hall _ hrk)
      have hsum_succ := hmaj'.1 (k.val + 1) (Nat.succ_le_of_lt k.isLt)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_succ
      have hsum_pre :
          (∑ r : Fin k.val, x ⟨r.castSucc.val, lt_of_lt_of_le r.castSucc.isLt (Nat.succ_le_of_lt k.isLt)⟩) =
            ∑ r : Fin k.val, y ⟨r.castSucc.val, lt_of_lt_of_le r.castSucc.isLt (Nat.succ_le_of_lt k.isLt)⟩ :=
        Finset.sum_congr rfl fun r _ => hpre_eq r
      have hlast_x : x ⟨(Fin.last k.val).val, lt_of_lt_of_le (Fin.last k.val).isLt (Nat.succ_le_of_lt k.isLt)⟩ = x k :=
        congrArg x (Fin.ext rfl)
      have hlast_y : y ⟨(Fin.last k.val).val, lt_of_lt_of_le (Fin.last k.val).isLt (Nat.succ_le_of_lt k.isLt)⟩ = y k :=
        congrArg y (Fin.ext rfl)
      linarith
    -- Choose the largest index j < k with x j < y j.
    let S_lt : Finset (Fin n) := Finset.univ.filter fun i => i < k ∧ x i < y i
    have hS_lt_ne : S_lt.Nonempty := by
      obtain ⟨j, hj1, hj2⟩ := hex_lt
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩⟩
    let j : Fin n := S_lt.max' hS_lt_ne
    have hj_mem := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_lt_ne)).2
    have hjk : j < k := hj_mem.1
    have hj_lt : x j < y j := hj_mem.2
    have hbetween : ∀ r : Fin n, j < r → r < k → x r = y r := by
      intro r hjr hrk
      refine le_antisymm (hk_min r hrk) ?_
      by_contra hlt
      push Not at hlt
      have hmem : r ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrk, hlt⟩
      exact not_lt_of_ge (Finset.le_max' S_lt r hmem) hjr
    -- Order chain: y k < x k ≤ x j < y j.
    have hxk_le_xj : x k ≤ x j := hx (le_of_lt hjk)
    have hyk_lt_yj : y k < y j := by linarith
    let δ : ℝ := min (y j - x j) (x k - y k)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hk_lt)
    have hδ_le_j : δ ≤ y j - x j := min_le_left _ _
    have hδ_le_k : δ ≤ x k - y k := min_le_right _ _
    have hδ_le_diff : δ ≤ y j - y k := by linarith
    let t : ℝ := 1 - δ / (y j - y k)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      have hdiv : δ / (y j - y k) ≤ 1 := (div_le_one (sub_pos.mpr hyk_lt_yj)).mpr hδ_le_diff
      linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]
      have hdiv : 0 ≤ δ / (y j - y k) := div_nonneg (le_of_lt hδ_pos) (le_of_lt (sub_pos.mpr hyk_lt_yj))
      linarith
    let T : Matrix (Fin n) (Fin n) ℝ := tTransform j k t
    have hT_ds : T ∈ doublyStochastic ℝ (Fin n) := tTransform_mem_doublyStochastic ht0 ht1
    let y' : Fin n → ℝ := T *ᵥ y
    have hy'_j : y' j = y j - δ := by
      have hmul : (1 - t) * (y j - y k) = δ := by
        dsimp [t]
        have hne : y j - y k ≠ 0 := ne_of_gt (sub_pos.mpr hyk_lt_yj)
        field_simp [hne]
        ring
      have h := tTransform_mulVec_apply j k t y j
      simp only [Equiv.swap_apply_left] at h
      change y' j = _ at h
      linarith
    have hy'_k : y' k = y k + δ := by
      have hmul : (1 - t) * (y j - y k) = δ := by
        dsimp [t]
        have hne : y j - y k ≠ 0 := ne_of_gt (sub_pos.mpr hyk_lt_yj)
        field_simp [hne]
        ring
      have h := tTransform_mulVec_apply j k t y k
      simp only [Equiv.swap_apply_right] at h
      change y' k = _ at h
      linarith
    have hy'_other : ∀ r : Fin n, r ≠ j → r ≠ k → y' r = y r := by
      intro r hrj hrk
      have h := tTransform_mulVec_apply j k t y r
      rw [Equiv.swap_apply_of_ne_of_ne hrj hrk] at h
      change y' r = _ at h
      linarith
    have hy'_j_ge : x j ≤ y' j := by linarith
    have hy'_k_le : y' k ≤ x k := by linarith
    -- Check that y' is still antitone.
    have hy'_anti : Antitone y' := by
      intro a b hab
      by_cases haj : a = j
      · subst haj
        by_cases hbj : b = j
        · subst hbj; exact le_rfl
        · by_cases hbk : b = k
          · subst hbk; linarith
          · rw [hy'_other b hbj hbk]
            have hjb : j < b := lt_of_le_of_ne hab (Ne.symm hbj)
            rcases lt_or_gt_of_ne hbk with hbk_lt | hkb_lt
            · rw [← hbetween b hjb hbk_lt]
              exact (hx (le_of_lt hjb)).trans hy'_j_ge
            · have hyb : y b ≤ y k := hy (le_of_lt hkb_lt)
              linarith
      · by_cases hak : a = k
        · subst hak
          by_cases hbk : b = k
          · subst hbk; exact le_rfl
          · have hkb : k < b := lt_of_le_of_ne hab (Ne.symm hbk)
            have hbj : b ≠ j := ne_of_gt (lt_trans hjk hkb)
            rw [hy'_other b hbj hbk]
            have hyb : y b ≤ y k := hy (le_of_lt hkb)
            linarith
        · rw [hy'_other a haj hak]
          by_cases hbj : b = j
          · subst hbj
            have hay : y j ≤ y a := hy hab
            linarith
          · by_cases hbk : b = k
            · subst hbk
              have hak_lt : a < k := lt_of_le_of_ne hab hak
              rcases lt_or_gt_of_ne haj with haj_lt | hja_lt
              · have hay : y j ≤ y a := hy (le_of_lt haj_lt)
                linarith
              · rw [← hbetween a hja_lt hak_lt]
                exact hy'_k_le.trans (hx (le_of_lt hak_lt))
            · rw [hy'_other b hbj hbk]
              exact hy hab
    -- Check that x ≺ y'.
    have hmaj_y' : IsMajorizedBy x y' := by
      rw [isMajorizedBy_of_antitone_iff hx hy'_anti]
      refine ⟨fun m hm => ?_, ?_⟩
      · by_cases hmj : m ≤ j.val
        · refine (hmaj'.1 m hm).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
          have hrj : (⟨r.val, lt_of_lt_of_le r.isLt hm⟩ : Fin n) ≠ j := by
            intro h
            have hval : r.val = j.val := Fin.mk.inj h
            have := r.isLt
            omega
          have hrk : (⟨r.val, lt_of_lt_of_le r.isLt hm⟩ : Fin n) ≠ k := by
            intro h
            have hval : r.val = k.val := Fin.mk.inj h
            have hjk_val : j.val < k.val := hjk
            have := r.isLt
            omega
          exact (hy'_other _ hrj hrk).symm
        · by_cases hmk : m ≤ k.val
          · -- For j < m ≤ k, every r < m has x r ≤ y' r.
            refine Finset.sum_le_sum fun r _ => ?_
            let idx : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
            have hidx_lt_k : idx < k := Nat.lt_of_lt_of_le r.isLt hmk
            change x idx ≤ y' idx
            by_cases hidx_j : idx = j
            · rw [hidx_j]; exact hy'_j_ge
            · rw [hy'_other idx hidx_j (ne_of_lt hidx_lt_k)]
              exact hk_min idx hidx_lt_k
          · -- For k < m, both j and k are < m, so the prefix sum of y' equals that of y.
            refine (hmaj'.1 m hm).trans_eq ?_
            have hdiff :
                (∑ r : Fin m, (y' ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ -
                    y ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) = 0 := by
              let jf : Fin m := ⟨j.val, by have : j.val < k.val := hjk; omega⟩
              let kf : Fin m := ⟨k.val, by omega⟩
              have hjfkf : jf ≠ kf := by
                intro h
                exact ne_of_lt hjk (Fin.ext (Fin.mk.inj h))
              rw [Finset.sum_eq_add jf kf hjfkf
                (fun r _ hr => by
                  have h1 : (⟨r.val, lt_of_lt_of_le r.isLt hm⟩ : Fin n) ≠ j :=
                    fun h => hr.1 (Fin.ext (Fin.mk.inj h))
                  have h2 : (⟨r.val, lt_of_lt_of_le r.isLt hm⟩ : Fin n) ≠ k :=
                    fun h => hr.2 (Fin.ext (Fin.mk.inj h))
                  rw [hy'_other _ h1 h2, sub_self])
                (fun h => absurd (Finset.mem_univ _) h)
                (fun h => absurd (Finset.mem_univ _) h)]
              have hj_eq : (⟨jf.val, lt_of_lt_of_le jf.isLt hm⟩ : Fin n) = j := Fin.ext rfl
              have hk_eq : (⟨kf.val, lt_of_lt_of_le kf.isLt hm⟩ : Fin n) = k := Fin.ext rfl
              rw [hj_eq, hk_eq, hy'_j, hy'_k]
              ring
            rw [Finset.sum_sub_distrib] at hdiff
            linarith
      · have hsum_y' : ∑ r, y' r = ∑ r, y r :=
          (isMajorizedBy_mulVec_of_mem_doublyStochastic hT_ds y).2
        rw [hmaj'.2, hsum_y']
    -- Check that Hamming distance strictly decreases.
    have hcard_lt : (Finset.univ.filter fun r => x r ≠ y' r).card <
        (Finset.univ.filter fun r => x r ≠ y r).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ r, ?_⟩
        by_cases hrj : r = j
        · subst hrj; exact ne_of_lt hj_lt
        · by_cases hrk : r = k
          · subst hrk; exact ne_of_gt hk_lt
          · rw [← hy'_other r hrj hrk]; exact hr.2
      · intro heq
        rcases min_cases (y j - x j) (x k - y k) with ⟨hδ, _⟩ | ⟨hδ, _⟩
        · have hj_eq : x j = y' j := by dsimp [δ] at hy'_j; linarith
          have hj_in : j ∈ Finset.univ.filter (fun r => x r ≠ y r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, ne_of_lt hj_lt⟩
          rw [← heq, Finset.mem_filter] at hj_in
          exact hj_in.2 hj_eq
        · have hk_eq : x k = y' k := by dsimp [δ] at hy'_k; linarith
          have hk_in : k ∈ Finset.univ.filter (fun r => x r ≠ y r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, ne_of_gt hk_lt⟩
          rw [← heq, Finset.mem_filter] at hk_in
          exact hk_in.2 hk_eq
    obtain ⟨M', hM'_ds, hM'_eq⟩ := ih x y' hx hy'_anti hmaj_y' (by omega)
    refine ⟨M' * T, (doublyStochastic ℝ (Fin n)).mul_mem hM'_ds hT_ds, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    exact hM'_eq

/-- Converse direction of Hardy–Littlewood–Pólya: if `x ≺ y`, there exists a doubly stochastic
matrix `M` such that `M *ᵥ y = x`. -/
theorem exists_doublyStochastic_mulVec_of_isMajorizedBy {x y : ι → ℝ} (h : IsMajorizedBy x y) :
    ∃ M ∈ doublyStochastic ℝ ι, M *ᵥ y = x := by
  have hmaj_sd : IsMajorizedBy (sortDesc x) (sortDesc y) :=
    isMajorizedBy_sortDesc_iff.mpr h
  obtain ⟨M₀, hM₀_ds, hM₀_eq⟩ :=
    exists_doublyStochastic_of_antitone (Fintype.card ι) (sortDesc x) (sortDesc y)
      (sortDesc_antitone x) (sortDesc_antitone y) hmaj_sd
      (by simpa using Finset.card_le_univ (Finset.univ.filter fun i => sortDesc x i ≠ sortDesc y i))
  let ex := sortDescEquiv x
  let ey := sortDescEquiv y
  let M : Matrix ι ι ℝ := Matrix.of fun i j => M₀ (ex.symm i) (ey.symm j)
  refine ⟨M, ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => nonneg_of_mem_doublyStochastic hM₀_ds, fun i => ?_, fun j => ?_⟩
    · simpa [M] using (Equiv.sum_comp ey.symm (fun k => M₀ (ex.symm i) k)).trans
        (sum_row_of_mem_doublyStochastic hM₀_ds (ex.symm i))
    · simpa [M] using (Equiv.sum_comp ex.symm (fun k => M₀ k (ey.symm j))).trans
        (sum_col_of_mem_doublyStochastic hM₀_ds (ey.symm j))
  · ext i
    have hi := congrFun hM₀_eq (ex.symm i)
    have hmul : (M *ᵥ y) i = (M₀ *ᵥ sortDesc y) (ex.symm i) := by
      simp only [mulVec, dotProduct, M, Matrix.of_apply, sortDesc, Function.comp_apply]
      rw [← Equiv.sum_comp ey (fun j => M₀ (ex.symm i) (ey.symm j) * y j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [ey]
    rw [hmul, hi]
    simp [sortDesc, ex]

/-- **Hardy–Littlewood–Pólya Theorem** (Marshall–Olkin–Arnold Theorem 2.B.2; Bhatia Theorem II.1.10;
closes the TODO in `Mathlib/Analysis/Convex/Birkhoff.lean`):
`x` is majorized by `y` if and only if there exists a doubly stochastic matrix `M` with
`M *ᵥ y = x`. -/
theorem isMajorizedBy_iff_exists_doublyStochastic {x y : ι → ℝ} :
    IsMajorizedBy x y ↔ ∃ M ∈ doublyStochastic ℝ ι, M *ᵥ y = x :=
  ⟨exists_doublyStochastic_mulVec_of_isMajorizedBy,
    fun ⟨_, hM, hx⟩ => hx ▸ isMajorizedBy_mulVec_of_mem_doublyStochastic hM y⟩

/-- **Permutohedron Characterization of Majorization** (Rado 1952; Marshall–Olkin–Arnold
Theorem 2.B.2 & §4.C): `x` is majorized by `y` if and only if `x` lies in the convex hull of
the permutation orbit `{y ∘ σ | σ : Equiv.Perm ι}`. -/
theorem isMajorizedBy_iff_mem_convexHull_perm {x y : ι → ℝ} :
    IsMajorizedBy x y ↔ x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι => y ∘ σ) := by
  rw [isMajorizedBy_iff_exists_doublyStochastic]
  let L : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun M => M *ᵥ y
      map_add' := fun M N => Matrix.add_mulVec M N y
      map_smul' := fun c M => by
        change (c • M) *ᵥ y = c • (M *ᵥ y)
        exact Matrix.smul_mulVec c M y }
  have himg : L '' {σ.permMatrix ℝ | σ : Equiv.Perm ι} =
      Set.range (fun σ : Equiv.Perm ι => y ∘ σ) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (Matrix.permMatrix_mulVec σ).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.permMatrix ℝ, ⟨σ, rfl⟩, Matrix.permMatrix_mulVec σ⟩
  rw [← himg, ← LinearMap.image_convexHull L, ← doublyStochastic_eq_convexHull_permMatrix]
  rfl

end HardyLittlewoodPolya

section Karamata

variable {ι : Type*} [Fintype ι]

/-- Weak-to-strong majorization lift on antitone vectors on `Fin n`:
if `x, y : Fin n → ℝ` are antitone and `x ≺_w y`, there exists `z : Fin n → ℝ` with
`x ≤ z` pointwise and `z ≺ y`. -/
private theorem exists_le_isMajorizedBy_of_antitone {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n → ℝ),
      Antitone x → Antitone y → IsWeaklyMajorizedBy x y →
      (n + 1) - (Finset.univ.filter fun m : Fin (n + 1) =>
        (∑ i : Fin m.val, y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) -
          (∑ i : Fin m.val, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) = 0).card ≤ d →
      ∃ z : Fin n → ℝ, (∀ i, x i ≤ z i) ∧ IsMajorizedBy z y := by
  intro d
  induction d with
  | zero =>
    intro x y _ _ hw hcard
    let slack : Fin (n + 1) → ℝ := fun m =>
      (∑ i : Fin m.val, y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) -
        ∑ i : Fin m.val, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩
    let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun m => slack m = 0
    have hZ_card_eq : Z.card = n + 1 := by
      have hle : Z.card ≤ n + 1 := by simpa using Finset.card_le_univ Z
      have hcard' : n + 1 - Z.card ≤ 0 := hcard
      omega
    have hZ_eq : Z = Finset.univ := Finset.eq_univ_of_card Z (by simpa using hZ_card_eq)
    have hlast : Fin.last n ∈ Z := hZ_eq ▸ Finset.mem_univ _
    have hzero : slack (Fin.last n) = 0 := (Finset.mem_filter.mp hlast).2
    refine ⟨x, fun _ => le_rfl, hw, ?_⟩
    dsimp [slack] at hzero
    linarith
  | succ d ih =>
    intro x y hx hy hw hcard
    have hpre : ∀ m : ℕ, (hm : m ≤ n) →
        ∑ i : Fin m, x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ≤
          ∑ i : Fin m, y ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by
      intro m hm
      have hm' : m ≤ Fintype.card (Fin n) := by simpa using hm
      have h1 := hw m hm'
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans_le
        (h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
      · simpa using sortDesc_eq_self_of_antitone hx ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩
      · simpa using sortDesc_eq_self_of_antitone hy ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩
    let slack : Fin (n + 1) → ℝ := fun m =>
      (∑ i : Fin m.val, y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) -
        ∑ i : Fin m.val, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩
    have hslack_nonneg : ∀ m : Fin (n + 1), 0 ≤ slack m := fun m =>
      sub_nonneg.mpr (hpre m.val (Nat.le_of_lt_succ m.isLt))
    by_cases hdone : slack (Fin.last n) = 0
    · refine ⟨x, fun _ => le_rfl, hw, ?_⟩
      dsimp [slack] at hdone
      linarith
    let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun m => slack m = 0
    have hZ_ne : Z.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
      show (∑ i : Fin 0, y ⟨i.val, _⟩) - (∑ i : Fin 0, x ⟨i.val, _⟩) = 0
      simp⟩⟩
    let jfin : Fin (n + 1) := Z.max' hZ_ne
    have hj_zero : slack jfin = 0 := (Finset.mem_filter.mp (Finset.max'_mem Z hZ_ne)).2
    have hj_lt_n : jfin.val < n := by
      have hne : jfin ≠ Fin.last n := fun h => hdone (h ▸ hj_zero)
      have hle : jfin.val ≤ n := Nat.le_of_lt_succ jfin.isLt
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    have hpos_after : ∀ m : Fin (n + 1), jfin < m → 0 < slack m := by
      intro m hm
      refine lt_of_le_of_ne (hslack_nonneg m) ?_
      intro h0
      have hmem : m ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0.symm⟩
      exact not_lt_of_ge (Finset.le_max' Z m hmem) hm
    let T : Finset (Fin (n + 1)) := Finset.univ.filter fun m => jfin < m
    have hT_ne : T.Nonempty :=
      ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt_n⟩⟩
    obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image T slack hT_ne
    let ε : ℝ := slack m₀
    have hε_pos : 0 < ε := hpos_after m₀ (Finset.mem_filter.mp hm₀_mem).2
    let j : Fin n := ⟨jfin.val, hj_lt_n⟩
    have hj_val : j.val = jfin.val := rfl
    have hj_succ_mem : (⟨jfin.val + 1, Nat.succ_lt_succ hj_lt_n⟩ : Fin (n + 1)) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self jfin.val⟩
    have hslack_step : ∀ r : Fin n,
        slack ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ =
          slack ⟨r.val, lt_trans r.isLt (Nat.lt_succ_self n)⟩ + (y r - x r) := by
      intro r
      dsimp [slack]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hx_pre :
          (∑ i : Fin r.val,
            x ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt (Nat.succ_le_of_lt r.isLt)⟩) =
          ∑ i : Fin r.val, x ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt r.isLt)⟩ := rfl
      have hy_pre :
          (∑ i : Fin r.val,
            y ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt (Nat.succ_le_of_lt r.isLt)⟩) =
          ∑ i : Fin r.val, y ⟨i.val, lt_of_lt_of_le i.isLt (le_of_lt r.isLt)⟩ := rfl
      have hx_last :
          x ⟨(Fin.last r.val).val, lt_of_lt_of_le (Fin.last r.val).isLt (Nat.succ_le_of_lt r.isLt)⟩ = x r :=
        congrArg x (Fin.ext rfl)
      have hy_last :
          y ⟨(Fin.last r.val).val, lt_of_lt_of_le (Fin.last r.val).isLt (Nat.succ_le_of_lt r.isLt)⟩ = y r :=
        congrArg y (Fin.ext rfl)
      rw [hx_pre, hy_pre, hx_last, hy_last]
      ring
    have hε_le_step : ε ≤ y j - x j := by
      have h1 := hm₀_min ⟨jfin.val + 1, Nat.succ_lt_succ hj_lt_n⟩ hj_succ_mem
      have h2 := hslack_step j
      have hj_eq : (⟨j.val, lt_trans j.isLt (Nat.lt_succ_self n)⟩ : Fin (n + 1)) = jfin :=
        Fin.ext rfl
      rw [hj_eq, hj_zero, zero_add] at h2
      linarith
    let x' : Fin n → ℝ := Function.update x j (x j + ε)
    have hx_le_x' : ∀ r, x r ≤ x' r := by
      intro r
      by_cases hr : r = j
      · subst hr; simp [x', le_of_lt hε_pos]
      · simp [x', hr]
    have hx'_anti : Antitone x' := by
      intro a b hab
      by_cases haj : a = j
      · subst haj
        by_cases hbj : b = j
        · subst hbj; exact le_rfl
        · simp only [x', Function.update_self, Function.update_of_ne hbj]
          have := hx hab
          linarith
      · by_cases hbj : b = j
        · subst hbj
          simp only [x', Function.update_self, Function.update_of_ne haj]
          have haj_lt : a.val < j.val := lt_of_le_of_ne hab (fun h => haj (Fin.ext h))
          have hj_pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) haj_lt
          let jm1 : Fin n := ⟨j.val - 1, by omega⟩
          have hjm1_val : jm1.val = j.val - 1 := rfl
          have ha_le_jm1 : a ≤ jm1 := Nat.le_sub_one_of_lt haj_lt
          have hstep_prev := hslack_step jm1
          have hjm1_succ : (⟨jm1.val + 1, Nat.succ_lt_succ jm1.isLt⟩ : Fin (n + 1)) = jfin := by
            apply Fin.ext
            show jm1.val + 1 = jfin.val
            omega
          rw [hjm1_succ, hj_zero] at hstep_prev
          have hprev_nonneg := hslack_nonneg ⟨jm1.val, lt_trans jm1.isLt (Nat.lt_succ_self n)⟩
          have hy_le_x_prev : y jm1 ≤ x jm1 := by linarith
          have hy_j_le : y j ≤ y jm1 := hy (show jm1.val ≤ j.val by omega)
          have hxa_ge : x jm1 ≤ x a := hx ha_le_jm1
          linarith
        · simp only [x', Function.update_of_ne haj, Function.update_of_ne hbj]
          exact hx hab
    -- Compute new slacks for x'.
    let slack' : Fin (n + 1) → ℝ := fun m =>
      (∑ i : Fin m.val, y ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) -
        ∑ i : Fin m.val, x' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩
    have hslack'_eq : ∀ m : Fin (n + 1),
        slack' m = if m ≤ jfin then slack m else slack m - ε := by
      intro m
      split_ifs with hm
      · dsimp [slack', slack]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩ : Fin n) ≠ j := by
          intro h
          have hival : i.val = j.val := Fin.mk.inj h
          have hmle : m.val ≤ jfin.val := hm
          have hilt : i.val < m.val := i.isLt
          omega
        simp [x', hne]
      · have hj_lt_m : j.val < m.val := by
          have : ¬ m.val ≤ jfin.val := hm
          omega
        dsimp [slack', slack]
        have hsum_diff :
            (∑ i : Fin m.val, x' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) -
              (∑ i : Fin m.val, x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩) = ε := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (⟨j.val, hj_lt_m⟩ : Fin m.val)]
          · have heq : (⟨j.val, lt_of_lt_of_le hj_lt_m (Nat.le_of_lt_succ m.isLt)⟩ : Fin n) = j :=
              Fin.ext rfl
            rw [heq]; simp [x']
          · intro i _ hi
            have hne : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ m.isLt)⟩ : Fin n) ≠ j :=
              fun h => hi (Fin.ext (Fin.mk.inj h))
            simp [x', hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
    have hw' : IsWeaklyMajorizedBy x' y := by
      intro m hm
      have hm' : m ≤ n := by simpa using hm
      have hnonneg : 0 ≤ slack' ⟨m, Nat.lt_succ_of_le hm'⟩ := by
        rw [hslack'_eq]
        split_ifs with hle
        · exact hslack_nonneg _
        · have hmem : (⟨m, Nat.lt_succ_of_le hm'⟩ : Fin (n + 1)) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hle⟩
          exact sub_nonneg.mpr (hm₀_min _ hmem)
      dsimp [slack'] at hnonneg
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le
        ((sub_nonneg.mp hnonneg).trans_eq (Finset.sum_congr rfl fun i _ => ?_).symm)
      · simpa using sortDesc_eq_self_of_antitone hx'_anti ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
      · simpa using sortDesc_eq_self_of_antitone hy ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    let Z' : Finset (Fin (n + 1)) := Finset.univ.filter fun m => slack' m = 0
    have hZ_lt : Z.card < Z'.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro m hm
        have hmle : m ≤ jfin := Finset.le_max' Z m hm
        have hm0 : slack m = 0 := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
        simp [hslack'_eq, hmle, hm0]
      · intro heq
        have hm₀_gt : ¬ m₀ ≤ jfin := not_le_of_gt (Finset.mem_filter.mp hm₀_mem).2
        have hm₀_in_Z' : m₀ ∈ Z' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, ?_⟩
          simp [hslack'_eq, hm₀_gt, ε]
        rw [← heq] at hm₀_in_Z'
        exact hm₀_gt (Finset.le_max' Z m₀ hm₀_in_Z')
    have hZ'_le : Z'.card ≤ n + 1 := by simpa using Finset.card_le_univ Z'
    have hcard_Z : n + 1 - Z.card ≤ d + 1 := hcard
    have hcard_Z' : n + 1 - Z'.card ≤ d := by omega
    obtain ⟨z, hxz, hz_maj⟩ := ih x' y hx'_anti hy hw' hcard_Z'
    exact ⟨z, fun r => (hx_le_x' r).trans (hxz r), hz_maj⟩

/-- **Weak-to-Strong Majorization Lift** (Marshall–Olkin–Arnold Proposition 5.A.9):
if `x ≺_w y`, there exists `z : ι → ℝ` with `x ≤ z` pointwise and `z ≺ y`. -/
theorem exists_le_isMajorizedBy_of_isWeaklyMajorizedBy {x y : ι → ℝ}
    (h : IsWeaklyMajorizedBy x y) :
    ∃ z : ι → ℝ, (∀ i, x i ≤ z i) ∧ IsMajorizedBy z y := by
  have hw_sd : IsWeaklyMajorizedBy (sortDesc x) (sortDesc y) :=
    isWeaklyMajorizedBy_sortDesc_iff.mpr h
  obtain ⟨z₀, hle, hmaj⟩ := exists_le_isMajorizedBy_of_antitone (Fintype.card ι + 1)
    (sortDesc x) (sortDesc y) (sortDesc_antitone x) (sortDesc_antitone y) hw_sd (Nat.sub_le _ _)
  let ex := sortDescEquiv x
  let z : ι → ℝ := z₀ ∘ ex.symm
  refine ⟨z, fun i => ?_, ?_⟩
  · have := hle (ex.symm i)
    simpa [z, sortDesc, ex] using this
  · have hmaj' : IsMajorizedBy (z ∘ ex) (sortDesc y) := by
      have : z ∘ ex = z₀ := by ext j; simp [z]
      rwa [this]
    have hy_eq : sortDesc y = y ∘ sortDescEquiv y := rfl
    rw [← isMajorizedBy_comp_equiv_iff ex]
    rw [hy_eq] at hmaj'
    have hperm : y ∘ sortDescEquiv y = (y ∘ ex) ∘ ((sortDescEquiv y).trans ex.symm) := by
      ext j; simp
    rw [hperm, isMajorizedBy_comp_perm_right_iff] at hmaj'
    exact hmaj'

/-- **Karamata's Inequality** (forward direction): if `x ≺ y` and `f : ℝ → ℝ` is convex on `ℝ`,
then `∑ i, f (x i) ≤ ∑ i, f (y i)`. -/
theorem sum_convex_le_of_isMajorizedBy {x y : ι → ℝ} (h : IsMajorizedBy x y)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (x i) ≤ ∑ i, f (y i) := by
  classical
  obtain ⟨M, hM, rfl⟩ := exists_doublyStochastic_mulVec_of_isMajorizedBy h
  calc
    ∑ i, f ((M *ᵥ y) i)
        = ∑ i, f (∑ j, M i j • y j) := by simp [mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, M i j • f (y j) := by
          refine Finset.sum_le_sum fun i _ =>
            hf.map_sum_le (fun j _ => nonneg_of_mem_doublyStochastic hM)
              (sum_row_of_mem_doublyStochastic hM i) (fun _ _ => Set.mem_univ _)
    _ = ∑ j, (∑ i, M i j) * f (y j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = ∑ j, f (y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sum_col_of_mem_doublyStochastic hM j, one_mul]

/-- **Weak Karamata Inequality** (forward direction): if `x ≺_w y` and `f : ℝ → ℝ` is monotone
and convex on `ℝ`, then `∑ i, f (x i) ≤ ∑ i, f (y i)`. -/
theorem sum_monotone_convex_le_of_isWeaklyMajorizedBy {x y : ι → ℝ}
    (h : IsWeaklyMajorizedBy x y) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f) :
    ∑ i, f (x i) ≤ ∑ i, f (y i) := by
  obtain ⟨z, hxz, hz_maj⟩ := exists_le_isMajorizedBy_of_isWeaklyMajorizedBy h
  exact (Finset.sum_le_sum fun i _ => hf_mono (hxz i)).trans
    (sum_convex_le_of_isMajorizedBy hz_maj hf_conv)

/-- Every hinge function `u ↦ max (u - t) 0` is monotone and convex on `ℝ`. -/
private lemma monotone_convexOn_max_sub_zero (t : ℝ) :
    Monotone (fun u : ℝ => max (u - t) 0) ∧ ConvexOn ℝ Set.univ (fun u : ℝ => max (u - t) 0) := by
  refine ⟨fun a b hab => max_le_max_right 0 (sub_le_sub_right hab t), convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hlin : a * x + b * y - t = a * (x - t) + b * (y - t) := by
    calc a * x + b * y - t = a * x + b * y - (a + b) * t := by rw [hab, one_mul]
      _ = a * (x - t) + b * (y - t) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- **Hinge-Function Characterization of Weak Majorization** (Hardy–Littlewood–Pólya;
Marshall–Olkin–Arnold Proposition 4.B.2):
`x ≺_w y` iff `∑ i, max (x i - t) 0 ≤ ∑ i, max (y i - t) 0` for all `t : ℝ`. -/
theorem isWeaklyMajorizedBy_iff_forall_max_sub_zero {x y : ι → ℝ} :
    IsWeaklyMajorizedBy x y ↔ ∀ t : ℝ, ∑ i, max (x i - t) 0 ≤ ∑ i, max (y i - t) 0 := by
  constructor
  · intro h t
    have ⟨hm, hc⟩ := monotone_convexOn_max_sub_zero t
    exact sum_monotone_convex_le_of_isWeaklyMajorizedBy h hm hc
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    let t : ℝ := sortDesc y ⟨k - 1, by omega⟩
    have ht := h t
    rw [← sum_comp_sortDesc (fun u => max (u - t) 0) x,
      ← sum_comp_sortDesc (fun u => max (u - t) 0) y] at ht
    let f : Fin k ↪ Fin (Fintype.card ι) :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
        fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
    have hx_lb :
        (∑ i : Fin k, (sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - t)) ≤
          ∑ j : Fin (Fintype.card ι), max (sortDesc x j - t) 0 := by
      calc
        ∑ i : Fin k, (sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - t)
            ≤ ∑ i : Fin k, max (sortDesc x (f i) - t) 0 :=
              Finset.sum_le_sum fun i _ => le_max_left _ _
        _ = ∑ j ∈ Finset.univ.map f, max (sortDesc x j - t) 0 :=
              (Finset.sum_map Finset.univ f (fun j => max (sortDesc x j - t) 0)).symm
        _ ≤ ∑ j : Fin (Fintype.card ι), max (sortDesc x j - t) 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
    have hy_eq :
        (∑ j : Fin (Fintype.card ι), max (sortDesc y j - t) 0) =
          ∑ i : Fin k, (sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - t) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hge : t ≤ sortDesc y (f i) :=
          sortDesc_antitone y (show (f i).val ≤ k - 1 by change i.val ≤ k - 1; have := i.isLt; omega)
        exact max_eq_left (sub_nonneg.mpr hge)
      · intro j _ hj
        have hge : k - 1 ≤ j.val := by
          by_contra hlt
          push Not at hlt
          apply hj
          exact Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hle : sortDesc y j ≤ t := sortDesc_antitone y hge
        exact max_eq_right (sub_nonpos.mpr hle)
    have hcomb : (∑ i : Fin k, (sortDesc x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - t)) ≤
        ∑ i : Fin k, (sortDesc y ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ - t) :=
      hx_lb.trans (ht.trans_eq hy_eq)
    simp only [Finset.sum_sub_distrib] at hcomb
    linarith

/-- **Karamata / Hardy–Littlewood–Pólya Characterization of Weak Majorization**
(Marshall–Olkin–Arnold Proposition 4.B.2; Bhatia Theorem II.3.3):
`x ≺_w y` if and only if `∑ i, f (x i) ≤ ∑ i, f (y i)` for every monotone convex function
`f : ℝ → ℝ`. -/
theorem isWeaklyMajorizedBy_iff_forall_monotone_convexOn {x y : ι → ℝ} :
    IsWeaklyMajorizedBy x y ↔
      ∀ f : ℝ → ℝ, Monotone f → ConvexOn ℝ Set.univ f → ∑ i, f (x i) ≤ ∑ i, f (y i) := by
  constructor
  · intro h f hm hc
    exact sum_monotone_convex_le_of_isWeaklyMajorizedBy h hm hc
  · intro h
    rw [isWeaklyMajorizedBy_iff_forall_max_sub_zero]
    intro t
    have ⟨hm, hc⟩ := monotone_convexOn_max_sub_zero t
    exact h _ hm hc

/-- **Karamata / Hardy–Littlewood–Pólya Characterization of Majorization**
(Karamata 1932; Hardy–Littlewood–Pólya 1929; Marshall–Olkin–Arnold Proposition 4.B.1):
`x ≺ y` if and only if `∑ i, f (x i) ≤ ∑ i, f (y i)` for every convex function `f : ℝ → ℝ`. -/
theorem isMajorizedBy_iff_forall_convexOn {x y : ι → ℝ} :
    IsMajorizedBy x y ↔
      ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, f (x i) ≤ ∑ i, f (y i) := by
  constructor
  · intro h f hf
    exact sum_convex_le_of_isMajorizedBy h hf
  · intro h
    refine ⟨isWeaklyMajorizedBy_iff_forall_monotone_convexOn.mpr (fun f _ hc => h f hc), ?_⟩
    have hid : ConvexOn ℝ Set.univ (fun u : ℝ => u) := convexOn_id convex_univ
    have hneg : ConvexOn ℝ Set.univ (fun u : ℝ => -u) := by
      refine ⟨convex_univ, fun a _ b _ s t _ _ _ => ?_⟩
      simp only [smul_eq_mul]
      linarith
    have h1 := h _ hid
    have h2 := h _ hneg
    simp only [Finset.sum_neg_distrib] at h2
    linarith

end Karamata

end TruthMines.Core.LinearAlgebra.Majorization
