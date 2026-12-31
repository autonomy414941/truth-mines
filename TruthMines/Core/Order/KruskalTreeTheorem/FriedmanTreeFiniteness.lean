/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Order.KruskalTreeTheorem.KruskalTheorem

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Lattice

/-!
# Friedman's Finite Miniaturization of Kruskal's Theorem and Finiteness of `TREE(k)`

This module establishes Harvey Friedman's finite miniaturization of Kruskal's Tree Theorem and the
unconditional well-definedness (finiteness) and exact small values of the `TREE(k)` function:

- `finite_ltree_size_le`: for any finite label type `α` and bound `m : ℕ`, the set of trees of
  size at most `m` is finite.
- `konig_prefix_tree`: König's Infinity Lemma for finitely-branching dependent prefix trees.
- `wqo_finite_miniaturization`: general compactness/miniaturization principle for any
  `WellQuasiOrdered` relation whose size-bounded slices are finite.
- `friedman_tree_miniaturization` and `friedman_unordered_tree_miniaturization`: for every `k : ℕ`
  and size bound `b : ℕ → ℕ`, there exists `N : ℕ` such that every sequence of `N` `Fin k`-labeled
  trees with `(T i).size ≤ b i` contains `i < j` with `TreeEmbed Eq (T i) (T j)` (respectively
  `UnorderedTreeEmbed Eq (T i) (T j)`).
- `friedmanTreeBound k` (classic unordered `TREE(k)`) and `friedmanOrderedTreeBound k` (ordered
  counterpart), defined unconditionally for the canonical bound `(T i).size ≤ i + 1`, with exact
  maximality characterizations (`exists_bad_treeSeq_of_le`, `not_exists_bad_treeSeq_of_gt`,
  `friedmanTreeBound_eq_iff`) and concrete exact values:
  `TREE(0) = 0`, `TREE(1) = 1`, `TREE(2) = 3` (proved for both unordered and ordered variants).

## References

- H. Friedman, *On the necessary use of abstract set theory*, Adv. Math. 41 (1981), 209–280;
  and *Finite functions and the necessary use of large cardinals*, Ann. of Math. 148 (1998),
  803–893.
- S. G. Simpson, *Nonprovability of certain combinatorial properties of finite trees*, in
  *Harvey Friedman's Research on the Foundations of Mathematics* (North-Holland, 1985), 87–117.
- J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some
  results in proof theory*, Ann. Pure Appl. Logic 53 (1991), 199–260.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.KruskalTreeTheorem

universe u

/-- For any finite label type `α` and size bound `m : ℕ`, there are only finitely many finite
rooted ordered `α`-labeled trees of size at most `m`. -/
theorem finite_ltree_size_le {α : Type u} [Finite α] (m : ℕ) :
    Set.Finite { t : LTree α | t.size ≤ m } := by
  induction m with
  | zero =>
    have hempty : { t : LTree α | t.size ≤ 0 } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Nat.not_le]
      exact t.size_pos
    rw [hempty]
    exact Set.finite_empty
  | succ m ih =>
    have : Finite { t : LTree α // t.size ≤ m } := ih.to_subtype
    let encode : { t : LTree α // t.size ≤ m + 1 } →
        α × (Σ d : Fin (m + 1), Fin d.1 → { t : LTree α // t.size ≤ m }) := fun ⟨t, ht⟩ =>
      let hsum : (t.children.map LTree.size).sum ≤ m := by
        cases t with
        | node a cs =>
          rw [LTree.size_node] at ht
          simp only [LTree.children_node]
          omega
      let hlen : t.children.length < m + 1 :=
        Nat.lt_succ_of_le (le_trans (LTree.length_le_sum_size t.children) hsum)
      (t.label, ⟨⟨t.children.length, hlen⟩, fun i =>
        ⟨t.children[i], le_trans (LTree.size_le_sum_of_mem (List.getElem_mem i.2)) hsum⟩⟩)
    have hinj : Function.Injective encode := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
      apply Subtype.ext
      dsimp only
      cases t₁ with
      | node a₁ c₁ =>
        cases t₂ with
        | node a₂ c₂ =>
          have hlab : a₁ = a₂ := congrArg Prod.fst heq
          have hsig := Sigma.mk.inj_iff.mp (congrArg Prod.snd heq)
          have hlen_eq : c₁.length = c₂.length := congrArg Fin.val hsig.1
          have hcs : c₁ = c₂ := by
            refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
            have hfun : ∀ (d₁ d₂ : Fin (m + 1)) (hd : d₁ = d₂)
                (f₁ : Fin d₁.1 → { t : LTree α // t.size ≤ m })
                (f₂ : Fin d₂.1 → { t : LTree α // t.size ≤ m }),
                HEq f₁ f₂ → ∀ (k : ℕ) (h₁ : k < d₁.1) (h₂ : k < d₂.1),
                  (f₁ ⟨k, h₁⟩).1 = (f₂ ⟨k, h₂⟩).1 := by
              rintro d₁ _ rfl f₁ f₂ hf k h₁ h₂
              cases eq_of_heq hf
              rfl
            exact hfun _ _ hsig.1 _ _ hsig.2 i hi₁ hi₂
          rw [hlab, hcs]
    have : Finite { t : LTree α // t.size ≤ m + 1 } := Finite.of_injective encode hinj
    exact Set.finite_coe_iff.mp ‹Finite { t : LTree α // t.size ≤ m + 1 }›

/-- **König's Infinity Lemma** for finitely-branching dependent prefix trees: if each level `B n`
is finite and `P` is a downward-closed predicate on finite prefixes `(i : Fin n) → B i` that is
inhabited at every length `n`, then there exists an infinite branch `f : (n : ℕ) → B n` whose
every finite prefix satisfies `P`. -/
theorem konig_prefix_tree {B : ℕ → Type u} [∀ n, Finite (B n)]
    (P : ∀ n, ((i : Fin n) → B i.1) → Prop)
    (hdown : ∀ n (s : (i : Fin (n + 1)) → B i.1), P (n + 1) s → P n (fun i => s i.castSucc))
    (hinf : ∀ n, ∃ s : (i : Fin n) → B i.1, P n s) :
    ∃ f : (n : ℕ) → B n, ∀ n, P n (fun i => f i.1) := by
  classical
  let extPref (n : ℕ) (s : (i : Fin n) → B i.1) (x : B n) (i : Fin (n + 1)) : B i.1 :=
    if h : i.1 < n then s ⟨i.1, h⟩ else cast (congrArg B (by omega)) x
  have hdown_le : ∀ {n m : ℕ} (hnm : n ≤ m) (t : (i : Fin m) → B i.1),
      P m t → P n (fun i => t ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction k with
    | zero => intro t ht; simpa using ht
    | succ k ih =>
      intro t ht
      exact ih (Nat.le_add_right n k) (fun i => t i.castSucc) (hdown (n + k) t ht)
  let Extendable (n : ℕ) (s : (i : Fin n) → B i.1) : Prop :=
    ∀ m (hnm : n ≤ m), ∃ t : (i : Fin m) → B i.1,
      P m t ∧ ∀ i : Fin n, t ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ = s i
  have hex0 : Extendable 0 (fun i => Fin.elim0 i) := by
    intro m _
    obtain ⟨t, ht⟩ := hinf m
    exact ⟨t, ht, fun i => Fin.elim0 i⟩
  have hstep : ∀ n (s : (i : Fin n) → B i.1), Extendable n s →
      ∃ x : B n, Extendable (n + 1) (extPref n s x) := by
    intro n s hs
    by_contra hnone
    push Not at hnone
    have hfail : ∀ x : B n, ∃ m : ℕ, ∃ hnm : n + 1 ≤ m,
        ∀ t : (i : Fin m) → B i.1, P m t →
          ¬ ∀ i : Fin (n + 1), t ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ = extPref n s x i := by
      intro x
      have hx := hnone x
      dsimp only [Extendable] at hx
      push Not at hx
      obtain ⟨m, hnm, hm⟩ := hx
      exact ⟨m, hnm, fun t ht hall => let ⟨i, hi⟩ := hm t ht; hi (hall i)⟩
    let badM : B n → ℕ := fun x => Classical.choose (hfail x)
    have hbadM_ge : ∀ x : B n, n + 1 ≤ badM x := fun x =>
      Classical.choose (Classical.choose_spec (hfail x))
    have hbadM_spec : ∀ x : B n, ∀ t : (i : Fin (badM x)) → B i.1, P (badM x) t →
        ¬ ∀ i : Fin (n + 1), t ⟨i.1, lt_of_lt_of_le i.2 (hbadM_ge x)⟩ = extPref n s x i :=
      fun x => Classical.choose_spec (Classical.choose_spec (hfail x))
    have : Fintype (B n) := Fintype.ofFinite (B n)
    let M : ℕ := max (n + 1) (Finset.univ.sup badM)
    have hM_ge_n : n ≤ M := le_trans (Nat.le_succ n) (le_max_left _ _)
    obtain ⟨t, htP, hts⟩ := hs M hM_ge_n
    let x₀ : B n := t ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)⟩
    have hbad_le_M : badM x₀ ≤ M :=
      le_trans (Finset.le_sup (f := badM) (Finset.mem_univ x₀)) (le_max_right _ _)
    let t' : (i : Fin (badM x₀)) → B i.1 := fun i => t ⟨i.1, lt_of_lt_of_le i.2 hbad_le_M⟩
    have ht'P : P (badM x₀) t' := hdown_le hbad_le_M t htP
    refine hbadM_spec x₀ t' ht'P fun i => ?_
    dsimp only [t', extPref]
    by_cases hlt : i.1 < n
    · simp only [hlt, ↓reduceDIte]
      exact hts ⟨i.1, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      have hi : i.1 = n := by omega
      cases i with
      | mk val hval =>
        dsimp only at hi
        subst hi
        rfl
  let seq : (n : ℕ) → { s : (i : Fin n) → B i.1 // Extendable n s } :=
    Nat.rec ⟨fun i => Fin.elim0 i, hex0⟩ fun n sn =>
      let h := hstep n sn.1 sn.2
      ⟨extPref n sn.1 (Classical.choose h), Classical.choose_spec h⟩
  have hcompat_le : ∀ {n m : ℕ} (hnm : n ≤ m) (i : Fin n),
      (seq m).1 ⟨i.1, lt_of_lt_of_le i.2 hnm⟩ = (seq n).1 i := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      change extPref (n + k) (seq (n + k)).1 _ ⟨i.1, _⟩ = (seq n).1 i
      have hi : i.1 < n + k := by omega
      simp only [extPref, hi, ↓reduceDIte]
      exact ih (Nat.le_add_right n k) i
  let f : (n : ℕ) → B n := fun n => (seq (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨f, fun n => ?_⟩
  have hseq_eq : (fun i : Fin n => f i.1) = (seq n).1 := by
    funext i
    exact (hcompat_le (Nat.succ_le_of_lt i.2) ⟨i.1, Nat.lt_succ_self i.1⟩).symm
  rw [hseq_eq]
  obtain ⟨t, htP, hteq⟩ := (seq n).2 n (le_refl n)
  have ht_eq : t = (seq n).1 := funext hteq
  rwa [← ht_eq]

/-- General finite miniaturization principle: if `R` is well-quasi-ordered on `α` and every
`sz`-bounded slice `{x | sz x ≤ m}` is finite, then for every bounding sequence `b : ℕ → ℕ` there
exists `N : ℕ` such that every `N`-term sequence obeying `sz (s i) ≤ b i` contains `i < j` with
`R (s i) (s j)`. -/
theorem wqo_finite_miniaturization {α : Type u} {R : α → α → Prop}
    (hR : WellQuasiOrdered R) (sz : α → ℕ)
    (hfin : ∀ m, Set.Finite { x : α | sz x ≤ m }) (b : ℕ → ℕ) :
    ∃ N : ℕ, ∀ s : Fin N → α, (∀ i, sz (s i) ≤ b i.1) →
      ∃ i j : Fin N, i < j ∧ R (s i) (s j) := by
  by_contra h
  push Not at h
  let B : ℕ → Type u := fun i => { x : α // sz x ≤ b i }
  have : ∀ n, Finite (B n) := fun n => (hfin (b n)).to_subtype
  let P : ∀ n, ((i : Fin n) → B i.1) → Prop := fun n s =>
    ∀ i j : Fin n, i < j → ¬ R (s i).1 (s j).1
  have hdown : ∀ n (s : (i : Fin (n + 1)) → B i.1), P (n + 1) s → P n (fun i => s i.castSucc) :=
    fun n s hs i j hij => hs i.castSucc j.castSucc hij
  have hinf : ∀ n, ∃ s : (i : Fin n) → B i.1, P n s := by
    intro n
    obtain ⟨s, hsb, hsbad⟩ := h n
    exact ⟨fun i => ⟨s i, hsb i⟩, hsbad⟩
  obtain ⟨f, hf⟩ := konig_prefix_tree P hdown hinf
  obtain ⟨i, j, hij, hRij⟩ := hR (fun n => (f n).1)
  exact hf (j + 1) ⟨i, lt_trans hij (Nat.lt_succ_self j)⟩ ⟨j, Nat.lt_succ_self j⟩ hij hRij

/-- **Friedman's Finite Miniaturization of Kruskal's Tree Theorem** (ordered trees): for every `k`
and every size bound `b : ℕ → ℕ`, there exists `N` such that every sequence of `N` `Fin k`-labeled
trees with `(T i).size ≤ b i` contains `i < j` with `TreeEmbed Eq (T i) (T j)`. -/
theorem friedman_tree_miniaturization (k : ℕ) (b : ℕ → ℕ) :
    ∃ N : ℕ, ∀ T : Fin N → LTree (Fin k), (∀ i, (T i).size ≤ b i.1) →
      ∃ i j : Fin N, i < j ∧ TreeEmbed Eq (T i) (T j) :=
  wqo_finite_miniaturization (wellQuasiOrdered_treeEmbed_eq_of_finite (Fin k))
    LTree.size (finite_ltree_size_le (α := Fin k)) b

/-- **Friedman's Finite Miniaturization of Kruskal's Tree Theorem** (unordered trees): for every `k`
and every size bound `b : ℕ → ℕ`, there exists `N` such that every sequence of `N` `Fin k`-labeled
trees with `(T i).size ≤ b i` contains `i < j` with `UnorderedTreeEmbed Eq (T i) (T j)`. -/
theorem friedman_unordered_tree_miniaturization (k : ℕ) (b : ℕ → ℕ) :
    ∃ N : ℕ, ∀ T : Fin N → LTree (Fin k), (∀ i, (T i).size ≤ b i.1) →
      ∃ i j : Fin N, i < j ∧ UnorderedTreeEmbed Eq (T i) (T j) :=
  wqo_finite_miniaturization (wellQuasiOrdered_unorderedTreeEmbed_eq_of_finite (Fin k))
    LTree.size (finite_ltree_size_le (α := Fin k)) b

/-- A finite sequence `T : Fin n → LTree (Fin k)` is a Friedman bad tree sequence (with respect to
embedding relation `R`) if `(T i).size ≤ i + 1` for all `i < n` (corresponding to `|T_m| ≤ m` in
1-indexed notation) and no earlier tree embeds into a later tree. -/
def IsFriedmanBadSeq {k : ℕ} (R : LTree (Fin k) → LTree (Fin k) → Prop)
    (n : ℕ) (T : Fin n → LTree (Fin k)) : Prop :=
  (∀ i : Fin n, (T i).size ≤ i.1 + 1) ∧
  (∀ i j : Fin n, i < j → ¬ R (T i) (T j))

theorem isFriedmanBadSeq_zero {k : ℕ} (R : LTree (Fin k) → LTree (Fin k) → Prop) :
    IsFriedmanBadSeq R 0 Fin.elim0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem IsFriedmanBadSeq.restrict {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    {m n : ℕ} (hmn : m ≤ n) {T : Fin n → LTree (Fin k)} (hT : IsFriedmanBadSeq R n T) :
    IsFriedmanBadSeq R m (fun i => T (Fin.castLE hmn i)) :=
  ⟨fun i => hT.1 (Fin.castLE hmn i), fun i j hij => hT.2 (Fin.castLE hmn i) (Fin.castLE hmn j) hij⟩

theorem IsFriedmanBadSeq.mono_rel {k : ℕ} {R S : LTree (Fin k) → LTree (Fin k) → Prop}
    (hRS : ∀ t₁ t₂, R t₁ t₂ → S t₁ t₂) {n : ℕ} {T : Fin n → LTree (Fin k)}
    (hT : IsFriedmanBadSeq S n T) : IsFriedmanBadSeq R n T :=
  ⟨hT.1, fun i j hij hR => hT.2 i j hij (hRS _ _ hR)⟩

/-- For any WQO relation `R` on `LTree (Fin k)`, there exists a length `N` admitting no Friedman
bad sequence. -/
theorem exists_no_friedmanBadSeq_of_wqo {k : ℕ}
    {R : LTree (Fin k) → LTree (Fin k) → Prop} (hR : WellQuasiOrdered R) :
    ∃ N : ℕ, ¬ ∃ T : Fin N → LTree (Fin k), IsFriedmanBadSeq R N T := by
  obtain ⟨N, hN⟩ := wqo_finite_miniaturization hR LTree.size
    (finite_ltree_size_le (α := Fin k)) (fun i => i + 1)
  refine ⟨N, ?_⟩
  rintro ⟨T, hsz, hbad⟩
  obtain ⟨i, j, hij, hRij⟩ := hN T hsz
  exact hbad i j hij hRij

/-- Given any WQO tree embedding relation `R` on `LTree (Fin k)`, the exact maximum length of a
Friedman bad sequence (`(T i).size ≤ i + 1`). -/
noncomputable def friedmanBoundOfWQO {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    (hR : WellQuasiOrdered R) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) - 1

private theorem friedmanBoundOfWQO_find_pos {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    (hR : WellQuasiOrdered R) :
    0 < @Nat.find _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) := by
  by_contra h0
  have hzero : @Nat.find _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) = 0 := by
    omega
  have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR)
  rw [hzero] at hspec
  exact hspec ⟨Fin.elim0, isFriedmanBadSeq_zero R⟩

theorem exists_friedmanBadSeq_of_le_bound {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    (hR : WellQuasiOrdered R) {n : ℕ} (hn : n ≤ friedmanBoundOfWQO hR) :
    ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq R n T := by
  have hpos := friedmanBoundOfWQO_find_pos hR
  have hlt : friedmanBoundOfWQO hR <
      @Nat.find _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) := by
    dsimp only [friedmanBoundOfWQO]
    omega
  have hex : ∃ T : Fin (friedmanBoundOfWQO hR) → LTree (Fin k),
      IsFriedmanBadSeq R (friedmanBoundOfWQO hR) T := by
    by_contra hno
    exact @Nat.find_min _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) _ hlt hno
  obtain ⟨T, hT⟩ := hex
  exact ⟨fun i => T (Fin.castLE hn i), hT.restrict hn⟩

theorem not_exists_friedmanBadSeq_of_gt_bound {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    (hR : WellQuasiOrdered R) {n : ℕ} (hn : friedmanBoundOfWQO hR < n) :
    ¬ ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq R n T := by
  have hle : @Nat.find _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR) ≤ n := by
    dsimp only [friedmanBoundOfWQO] at hn
    omega
  rintro ⟨T, hT⟩
  exact @Nat.find_spec _ (Classical.decPred _) (exists_no_friedmanBadSeq_of_wqo hR)
    ⟨fun i => T (Fin.castLE hle i), hT.restrict hle⟩

theorem friedmanBoundOfWQO_eq_iff {k : ℕ} {R : LTree (Fin k) → LTree (Fin k) → Prop}
    (hR : WellQuasiOrdered R) {m : ℕ} :
    friedmanBoundOfWQO hR = m ↔
      (∃ T : Fin m → LTree (Fin k), IsFriedmanBadSeq R m T) ∧
      (¬ ∃ T : Fin (m + 1) → LTree (Fin k), IsFriedmanBadSeq R (m + 1) T) := by
  constructor
  · rintro rfl
    exact ⟨exists_friedmanBadSeq_of_le_bound hR (le_refl _),
      not_exists_friedmanBadSeq_of_gt_bound hR (Nat.lt_succ_self _)⟩
  · rintro ⟨hex, hno⟩
    have hle1 : m ≤ friedmanBoundOfWQO hR := by
      by_contra hlt
      exact not_exists_friedmanBadSeq_of_gt_bound hR (by omega) hex
    have hle2 : friedmanBoundOfWQO hR ≤ m := by
      by_contra hlt
      exact hno (exists_friedmanBadSeq_of_le_bound hR (by omega))
    omega

/-- **Friedman's `TREE(k)` function** (classic unordered rooted labeled trees): the exact maximum
length `N` of a sequence `T₀, …, T_{N-1}` of `Fin k`-labeled finite rooted trees with
`(T i).size ≤ i + 1` such that `¬ UnorderedTreeEmbed Eq (T i) (T j)` for all `i < j`. -/
noncomputable def friedmanTreeBound (k : ℕ) : ℕ :=
  friedmanBoundOfWQO (wellQuasiOrdered_unorderedTreeEmbed_eq_of_finite (Fin k))

/-- Ordered-tree variant of Friedman's `TREE(k)` function (using `TreeEmbed Eq`). -/
noncomputable def friedmanOrderedTreeBound (k : ℕ) : ℕ :=
  friedmanBoundOfWQO (wellQuasiOrdered_treeEmbed_eq_of_finite (Fin k))

theorem exists_bad_treeSeq_of_le (k n : ℕ) (hn : n ≤ friedmanTreeBound k) :
    ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq (UnorderedTreeEmbed Eq) n T :=
  exists_friedmanBadSeq_of_le_bound _ hn

theorem not_exists_bad_treeSeq_of_gt (k n : ℕ) (hn : friedmanTreeBound k < n) :
    ¬ ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq (UnorderedTreeEmbed Eq) n T :=
  not_exists_friedmanBadSeq_of_gt_bound _ hn

theorem friedmanTreeBound_eq_iff (k m : ℕ) :
    friedmanTreeBound k = m ↔
      (∃ T : Fin m → LTree (Fin k), IsFriedmanBadSeq (UnorderedTreeEmbed Eq) m T) ∧
      (¬ ∃ T : Fin (m + 1) → LTree (Fin k), IsFriedmanBadSeq (UnorderedTreeEmbed Eq) (m + 1) T) :=
  friedmanBoundOfWQO_eq_iff _

theorem exists_bad_orderedTreeSeq_of_le (k n : ℕ) (hn : n ≤ friedmanOrderedTreeBound k) :
    ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq (TreeEmbed Eq) n T :=
  exists_friedmanBadSeq_of_le_bound _ hn

theorem not_exists_bad_orderedTreeSeq_of_gt (k n : ℕ) (hn : friedmanOrderedTreeBound k < n) :
    ¬ ∃ T : Fin n → LTree (Fin k), IsFriedmanBadSeq (TreeEmbed Eq) n T :=
  not_exists_friedmanBadSeq_of_gt_bound _ hn

theorem friedmanOrderedTreeBound_eq_iff (k m : ℕ) :
    friedmanOrderedTreeBound k = m ↔
      (∃ T : Fin m → LTree (Fin k), IsFriedmanBadSeq (TreeEmbed Eq) m T) ∧
      (¬ ∃ T : Fin (m + 1) → LTree (Fin k), IsFriedmanBadSeq (TreeEmbed Eq) (m + 1) T) :=
  friedmanBoundOfWQO_eq_iff _

/-- Since every ordered embedding is an unordered embedding, `TREE(k) ≤ TREE_ordered(k)`. -/
theorem friedmanTreeBound_le_ordered (k : ℕ) :
    friedmanTreeBound k ≤ friedmanOrderedTreeBound k := by
  by_contra hlt
  obtain ⟨T, hT⟩ := exists_bad_treeSeq_of_le k (friedmanTreeBound k) (le_refl _)
  exact not_exists_bad_orderedTreeSeq_of_gt k (friedmanTreeBound k) (by omega)
    ⟨T, hT.mono_rel (fun _ _ h => h.toUnordered)⟩

/-! ### Exact Base Values: `TREE(0) = 0`, `TREE(1) = 1`, `TREE(2) = 3` -/

theorem friedmanOrderedTreeBound_zero : friedmanOrderedTreeBound 0 = 0 := by
  rw [friedmanOrderedTreeBound_eq_iff]
  refine ⟨⟨Fin.elim0, isFriedmanBadSeq_zero _⟩, ?_⟩
  rintro ⟨T, _⟩
  exact Fin.elim0 (T 0).label

theorem friedmanTreeBound_zero : friedmanTreeBound 0 = 0 := by
  have h1 := friedmanTreeBound_le_ordered 0
  rw [friedmanOrderedTreeBound_zero] at h1
  omega

private theorem one_le_friedmanTreeBound_one : 1 ≤ friedmanTreeBound 1 := by
  by_contra h
  have hlt : friedmanTreeBound 1 < 1 := by omega
  refine not_exists_bad_treeSeq_of_gt 1 1 hlt ⟨fun _ => .node 0 [], ?_, ?_⟩
  · intro i; simp
  · intro i j hij
    have : i = j := Subsingleton.elim i j
    exact absurd this (ne_of_lt hij)

private theorem friedmanOrderedTreeBound_one_le : friedmanOrderedTreeBound 1 ≤ 1 := by
  by_contra h
  obtain ⟨T, hsz, hbad⟩ := exists_bad_orderedTreeSeq_of_le 1 2 (by omega)
  have h0_sz : (T 0).size = 1 := le_antisymm (hsz 0) (T 0).one_le_size
  have h0_cs : (T 0).children = [] := LTree.size_eq_one_iff.mp h0_sz
  have h0_eq : T 0 = .node 0 [] := by
    rw [← (T 0).eta, h0_cs, Subsingleton.elim (T 0).label (0 : Fin 1)]
  have hembed : TreeEmbed Eq (T 0) (T 1) := by
    rw [h0_eq, ← (T 1).eta, Subsingleton.elim (T 1).label (0 : Fin 1)]
    exact TreeEmbed.node rfl .nil
  exact hbad 0 1 (by decide) hembed

/-- Exact value `TREE(1) = 1` (unordered trees). -/
theorem friedmanTreeBound_one : friedmanTreeBound 1 = 1 := by
  have h1 := one_le_friedmanTreeBound_one
  have h2 := friedmanTreeBound_le_ordered 1
  have h3 := friedmanOrderedTreeBound_one_le
  omega

/-- Exact value `TREE_ordered(1) = 1` (ordered trees). -/
theorem friedmanOrderedTreeBound_one : friedmanOrderedTreeBound 1 = 1 := by
  have h1 := one_le_friedmanTreeBound_one
  have h2 := friedmanTreeBound_le_ordered 1
  have h3 := friedmanOrderedTreeBound_one_le
  omega

private theorem hasLabel_of_all_eq {α : Type u} {a : α} {t : LTree α}
    (ht : ∀ b, LTree.HasLabel b t → b = a) : t.label = a :=
  ht t.label (by cases t; exact LTree.hasLabel_node_iff.mpr (.inl rfl))

private theorem treeEmbed_edge_of_all_eq {α : Type u} {b : α} {t : LTree α}
    (hlab : ∀ x, LTree.HasLabel x t → x = b) (hsz : 2 ≤ t.size) :
    TreeEmbed Eq (.node b [.node b []]) t := by
  cases t with
  | node r cs =>
    have hr : r = b := hlab r (LTree.hasLabel_node_iff.mpr (.inl rfl))
    cases cs with
    | nil => simp at hsz
    | cons c rest =>
      have hc_lab : c.label = b :=
        hlab c.label (LTree.hasLabel_node_iff.mpr (.inr ⟨c, List.mem_cons_self, by
          cases c; exact LTree.hasLabel_node_iff.mpr (.inl rfl)⟩))
      have hc_emb : TreeEmbed Eq (.node b []) c := by
        rw [← c.eta, hc_lab]
        exact TreeEmbed.node rfl .nil
      rw [hr]
      exact TreeEmbed.node rfl (.cons hc_emb .nil)

private theorem eq_leaf_or_edge_of_all_eq_size_le_two {α : Type u} {b : α} {t : LTree α}
    (hlab : ∀ x, LTree.HasLabel x t → x = b) (hsz : t.size ≤ 2) :
    t = .node b [] ∨ t = .node b [.node b []] := by
  cases t with
  | node r cs =>
    have hr : r = b := hlab r (LTree.hasLabel_node_iff.mpr (.inl rfl))
    cases cs with
    | nil => exact .inl (by rw [hr])
    | cons c rest =>
      cases rest with
      | nil =>
        rw [LTree.size_node] at hsz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsz
        have hc_sz : c.size = 1 := le_antisymm (by omega) c.one_le_size
        have hc_cs : c.children = [] := LTree.size_eq_one_iff.mp hc_sz
        have hc_lab : c.label = b :=
          hlab c.label (LTree.hasLabel_node_iff.mpr (.inr ⟨c, List.mem_cons_self, by
            cases c; exact LTree.hasLabel_node_iff.mpr (.inl rfl)⟩))
        have hc_eq : c = .node b [] := by rw [← c.eta, hc_lab, hc_cs]
        exact .inr (by rw [hr, hc_eq])
      | cons c₂ rest₂ =>
        exfalso
        rw [LTree.size_node] at hsz
        have h1 := c.one_le_size
        have h2 := c₂.one_le_size
        simp at hsz
        omega

private theorem three_le_friedmanTreeBound_two : 3 ≤ friedmanTreeBound 2 := by
  by_contra h
  have hlt : friedmanTreeBound 2 < 3 := by omega
  let T : Fin 3 → LTree (Fin 2) := fun i =>
    match i.1 with
    | 0 => LTree.node 0 []
    | 1 => LTree.node 1 [LTree.node 1 []]
    | _ => LTree.node 1 []
  refine not_exists_bad_treeSeq_of_gt 2 3 hlt ⟨T, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    match i with
    | 0 => simp [T]
    | 1 => simp [T]
    | 2 => simp [T]
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hEmb
    change i < j at hij
    match i, j with
    | 0, 1 =>
      have h0 : LTree.HasLabel (0 : Fin 2) (T ⟨1, hj⟩) :=
        hasLabel_iff_unorderedTreeEmbed_leaf.mpr hEmb
      simp [T, LTree.hasLabel_node_iff] at h0
    | 0, 2 =>
      have h0 : LTree.HasLabel (0 : Fin 2) (T ⟨2, hj⟩) :=
        hasLabel_iff_unorderedTreeEmbed_leaf.mpr hEmb
      simp [T, LTree.hasLabel_node_iff] at h0
    | 1, 2 =>
      have hsz := UnorderedTreeEmbed.size_le hEmb
      simp [T] at hsz
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega

private theorem friedmanOrderedTreeBound_two_le : friedmanOrderedTreeBound 2 ≤ 3 := by
  by_contra h
  obtain ⟨T, hsz, hbad⟩ := exists_bad_orderedTreeSeq_of_le 2 4 (by omega)
  have h0_sz : (T 0).size = 1 := le_antisymm (hsz 0) (T 0).one_le_size
  have h0_cs : (T 0).children = [] := LTree.size_eq_one_iff.mp h0_sz
  let a : Fin 2 := (T 0).label
  have h0_eq : T 0 = .node a [] := by rw [← (T 0).eta, h0_cs]
  let b : Fin 2 := 1 - a
  have hall_b : ∀ j : Fin 4, (0 : Fin 4) < j → ∀ x : Fin 2, LTree.HasLabel x (T j) → x = b := by
    intro j hj x hx
    have hne : x ≠ a := by
      rintro rfl
      have hembed : TreeEmbed Eq (T 0) (T j) := by
        rw [h0_eq]
        exact hasLabel_iff_treeEmbed_leaf.mp hx
      exact hbad 0 j hj hembed
    dsimp only [b]
    rcases a with ⟨av, ha⟩
    rcases x with ⟨xv, hx'⟩
    match av, xv with
    | 0, 0 => exact absurd rfl hne
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => exact absurd rfl hne
  have h1_cases := eq_leaf_or_edge_of_all_eq_size_le_two (hall_b 1 (by decide)) (hsz 1)
  rcases h1_cases with h1_leaf | h1_edge
  · have h2_lab : (T 2).label = b := hasLabel_of_all_eq (hall_b 2 (by decide))
    have hembed : TreeEmbed Eq (T 1) (T 2) := by
      rw [h1_leaf, ← (T 2).eta, h2_lab]
      exact TreeEmbed.node rfl .nil
    exact hbad 1 2 (by decide) hembed
  · by_cases h2_ge : 2 ≤ (T 2).size
    · have hembed : TreeEmbed Eq (T 1) (T 2) := by
        rw [h1_edge]
        exact treeEmbed_edge_of_all_eq (hall_b 2 (by decide)) h2_ge
      exact hbad 1 2 (by decide) hembed
    · have h2_sz : (T 2).size = 1 := le_antisymm (by omega) (T 2).one_le_size
      have h2_cs : (T 2).children = [] := LTree.size_eq_one_iff.mp h2_sz
      have h2_lab : (T 2).label = b := hasLabel_of_all_eq (hall_b 2 (by decide))
      have h2_eq : T 2 = .node b [] := by rw [← (T 2).eta, h2_lab, h2_cs]
      have h3_lab : (T 3).label = b := hasLabel_of_all_eq (hall_b 3 (by decide))
      have hembed : TreeEmbed Eq (T 2) (T 3) := by
        rw [h2_eq, ← (T 3).eta, h3_lab]
        exact TreeEmbed.node rfl .nil
      exact hbad 2 3 (by decide) hembed

/-- Exact value `TREE(2) = 3` (unordered trees). -/
theorem friedmanTreeBound_two : friedmanTreeBound 2 = 3 := by
  have h1 := three_le_friedmanTreeBound_two
  have h2 := friedmanTreeBound_le_ordered 2
  have h3 := friedmanOrderedTreeBound_two_le
  omega

/-- Exact value `TREE_ordered(2) = 3` (ordered trees). -/
theorem friedmanOrderedTreeBound_two : friedmanOrderedTreeBound 2 = 3 := by
  have h1 := three_le_friedmanTreeBound_two
  have h2 := friedmanTreeBound_le_ordered 2
  have h3 := friedmanOrderedTreeBound_two_le
  omega

end TruthMines.Core.Order.KruskalTreeTheorem
