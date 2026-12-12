import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.WellFoundedSet

/-!
# Comparison-Based Sorting Decision Trees, Information Bound, and Ford–Johnson Count

This module defines the comparison decision-tree model for sorting `n` distinct elements,
the worst-case optimal comparison count `minSortingComparisons n` ($S(n)$, OEIS A036604),
the information-theoretic factorial lower bound `infoLowerBound n` ($\lceil \log_2(n!) \rceil$),
and the Ford–Johnson merge-insertion formula `fordJohnsonComparisons n`
($F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$, OEIS A001768).
-/

namespace TruthMines.MinimumComparisonSorting

/-- A binary comparison decision tree over `n` input positions `Fin n`.
At `branch leftIdx rightIdx ltTree gtTree`, the algorithm compares `v leftIdx < v rightIdx`;
at `leaf perm`, it outputs the sorted index permutation `perm`. -/
inductive CompTree (n : ℕ) where
  | leaf (perm : List (Fin n)) : CompTree n
  | branch (leftIdx rightIdx : Fin n) (ltTree gtTree : CompTree n) : CompTree n
  deriving DecidableEq, Repr

/-- Worst-case number of comparisons (height) of a comparison decision tree. -/
def CompTree.depth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .branch _ _ ltTree gtTree => 1 + max ltTree.depth gtTree.depth

/-- Number of leaves of a comparison decision tree. -/
def CompTree.numLeaves {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 1
  | .branch _ _ ltTree gtTree => ltTree.numLeaves + gtTree.numLeaves

/-- List of all leaf output lists in left-to-right order. -/
def CompTree.leafOutputs {n : ℕ} : CompTree n → List (List (Fin n))
  | .leaf perm => [perm]
  | .branch _ _ ltTree gtTree => ltTree.leafOutputs ++ gtTree.leafOutputs

/-- Evaluate a comparison decision tree on an input valuation `v : Fin n → ℤ`. -/
def CompTree.eval {n : ℕ} : CompTree n → (Fin n → ℤ) → List (Fin n)
  | .leaf perm, _ => perm
  | .branch leftIdx rightIdx ltTree gtTree, v =>
      if v leftIdx < v rightIdx then ltTree.eval v else gtTree.eval v

lemma CompTree.length_leafOutputs {n : ℕ} (t : CompTree n) :
    t.leafOutputs.length = t.numLeaves := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ltTree gtTree ihL ihR =>
      simp [CompTree.leafOutputs, CompTree.numLeaves, ihL, ihR]

lemma CompTree.eval_mem_leafOutputs {n : ℕ} (t : CompTree n) (v : Fin n → ℤ) :
    t.eval v ∈ t.leafOutputs := by
  induction t with
  | leaf _ => simp [CompTree.eval, CompTree.leafOutputs]
  | branch leftIdx rightIdx ltTree gtTree ihL ihR =>
      simp only [CompTree.eval, CompTree.leafOutputs, List.mem_append]
      split_ifs
      · exact Or.inl ihL
      · exact Or.inr ihR

lemma CompTree.numLeaves_le_two_pow_depth {n : ℕ} (t : CompTree n) :
    t.numLeaves ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [CompTree.numLeaves, CompTree.depth]
  | branch _ _ ltTree gtTree ihL ihR =>
      simp only [CompTree.numLeaves, CompTree.depth]
      have hL : 2 ^ ltTree.depth ≤ 2 ^ max ltTree.depth gtTree.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hR : 2 ^ gtTree.depth ≤ 2 ^ max ltTree.depth gtTree.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      calc
        ltTree.numLeaves + gtTree.numLeaves
            ≤ 2 ^ max ltTree.depth gtTree.depth + 2 ^ max ltTree.depth gtTree.depth := by omega
        _ = 2 ^ (1 + max ltTree.depth gtTree.depth) := by
            rw [Nat.add_comm 1, Nat.pow_succ]
            omega

/-- Output list `out` sorts valuation `v` when `out` is a permutation of `List.finRange n`
whose values under `v` are strictly increasing. -/
def IsSortedFor (n : ℕ) (v : Fin n → ℤ) (out : List (Fin n)) : Prop :=
  out.Perm (List.finRange n) ∧ out.Pairwise (fun a b => v a < v b)

/-- A comparison decision tree sorts `n` elements if it produces a strictly sorted
permutation of `0, ..., n - 1` on every injective valuation `v : Fin n → ℤ`. -/
def CompTree.Sorts {n : ℕ} (t : CompTree n) : Prop :=
  ∀ v : Fin n → ℤ, Function.Injective v → IsSortedFor n v (t.eval v)

/-- `n` distinct elements can be sorted in at most `c` worst-case comparisons. -/
def SortableIn (n c : ℕ) : Prop :=
  ∃ t : CompTree n, t.Sorts ∧ t.depth ≤ c

lemma SortableIn.mono {n c d : ℕ} (h : SortableIn n c) (hcd : c ≤ d) : SortableIn n d := by
  rcases h with ⟨t, hs, hd⟩
  exact ⟨t, hs, le_trans hd hcd⟩

/-- Minimum worst-case number of comparisons $S(n)$ required to sort `n` distinct elements. -/
noncomputable def minSortingComparisons (n : ℕ) : ℕ :=
  sInf {c : ℕ | SortableIn n c}

lemma minSortingComparisons_le_of_sortableIn {n c : ℕ} (h : SortableIn n c) :
    minSortingComparisons n ≤ c :=
  Nat.sInf_le h

lemma sortableIn_minSortingComparisons {n : ℕ} (hne : ∃ c, SortableIn n c) :
    SortableIn n (minSortingComparisons n) :=
  Nat.sInf_mem hne

lemma le_minSortingComparisons_of_forall {n b : ℕ} (hne : ∃ c, SortableIn n c)
    (h : ∀ t : CompTree n, t.Sorts → b ≤ t.depth) :
    b ≤ minSortingComparisons n := by
  rcases sortableIn_minSortingComparisons hne with ⟨t, hs, hd⟩
  exact le_trans (h t hs) hd

/-- Canonical injective valuation attached to a permutation `σ : Equiv.Perm (Fin n)`:
input element `i` receives rank `(σ.symm i : ℕ)`. -/
def valOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun i => ((σ.symm i : Fin n) : ℕ)

lemma valOfPerm_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (valOfPerm σ) := by
  intro i j hij
  have hNat : ((σ.symm i : Fin n) : ℕ) = ((σ.symm j : Fin n) : ℕ) := Int.ofNat.inj hij
  exact σ.symm.injective (Fin.ext hNat)

lemma eval_valOfPerm_injective {n : ℕ} {t : CompTree n} (hs : t.Sorts) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => t.eval (valOfPerm σ)) := by
  intro σLeft σRight hEq
  dsimp only at hEq
  have hSortLeft := hs (valOfPerm σLeft) (valOfPerm_injective σLeft)
  have hSortRight := hs (valOfPerm σRight) (valOfPerm_injective σRight)
  rw [hEq] at hSortLeft
  set out := t.eval (valOfPerm σRight)
  let rankLeft : Fin n → ℕ := fun i => (σLeft.symm i : ℕ)
  let rankRight : Fin n → ℕ := fun i => (σRight.symm i : ℕ)
  have hPairLeft : (out.map rankLeft).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hSortLeft.2.imp (by intro a b hab; exact Int.ofNat_lt.mp hab)
  have hPairRight : (out.map rankRight).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hSortRight.2.imp (by intro a b hab; exact Int.ofNat_lt.mp hab)
  have hPermBase : ∀ σ : Equiv.Perm (Fin n),
      (out.map (fun i => (σ.symm i : ℕ))).Perm (List.range n) := by
    intro σ
    have hPermFin : (out.map σ.symm).Perm (List.finRange n) := by
      have hStep : (out.map σ.symm).Perm ((List.finRange n).map σ.symm) :=
        hSortRight.1.map σ.symm
      refine hStep.trans ?_
      refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).mpr ?_
      · exact (List.nodup_finRange n).map σ.symm.injective
      · intro x
        simp only [List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨σ x, σ.symm_apply_apply x⟩⟩
    simpa [List.map_map, Function.comp_def] using hPermFin.map Fin.val
  have hPermBoth : (out.map rankLeft).Perm (out.map rankRight) :=
    (hPermBase σLeft).trans (hPermBase σRight).symm
  have hMapEq : out.map rankLeft = out.map rankRight :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hxy hyx => le_antisymm hxy hyx)
      (hPairLeft.imp le_of_lt) (hPairRight.imp le_of_lt) hPermBoth
  have hSymmEq : ∀ x : Fin n, σLeft.symm x = σRight.symm x := by
    intro x
    have hxMem : x ∈ out := hSortRight.1.mem_iff.mpr (List.mem_finRange x)
    have hValEq : rankLeft x = rankRight x := List.map_eq_map_iff.mp hMapEq x hxMem
    exact Fin.ext hValEq
  exact Equiv.ext fun x => by
    have hApply : σLeft (σLeft.symm (σRight x)) = σLeft (σRight.symm (σRight x)) :=
      congrArg σLeft (hSymmEq (σRight x))
    simpa using hApply.symm

/-- Any sorting decision tree on `n` elements has at least `n!` leaves. -/
theorem factorial_le_numLeaves_of_sorts {n : ℕ} {t : CompTree n} (hs : t.Sorts) :
    Nat.factorial n ≤ t.numLeaves := by
  classical
  let f : Equiv.Perm (Fin n) → List (Fin n) := fun σ => t.eval (valOfPerm σ)
  have hInj : Function.Injective f := eval_valOfPerm_injective hs
  have hSub : Finset.univ.image f ⊆ t.leafOutputs.toFinset := by
    intro out hOut
    rcases Finset.mem_image.mp hOut with ⟨σ, _, rfl⟩
    exact List.mem_toFinset.mpr (t.eval_mem_leafOutputs (valOfPerm σ))
  calc
    Nat.factorial n = Fintype.card (Equiv.Perm (Fin n)) := by
        rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := rfl
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hInj).symm
    _ ≤ t.leafOutputs.toFinset.card := Finset.card_le_card hSub
    _ ≤ t.leafOutputs.length := List.toFinset_card_le t.leafOutputs
    _ = t.numLeaves := t.length_leafOutputs

/-- Information-theoretic lower bound $C(n) = \lceil \log_2(n!) \rceil$. -/
def infoLowerBound (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.factorial n)

/-- Every sorting decision tree on `n` elements has depth at least $\lceil \log_2(n!) \rceil$. -/
theorem infoLowerBound_le_depth_of_sorts {n : ℕ} {t : CompTree n} (hs : t.Sorts) :
    infoLowerBound n ≤ t.depth := by
  rw [infoLowerBound, Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  exact le_trans (factorial_le_numLeaves_of_sorts hs) t.numLeaves_le_two_pow_depth

/-- The single-step Ford–Johnson increment $\lceil \log_2(3k/4) \rceil$, expressed in integer
arithmetic as `Nat.clog 2 ((3 * k + 3) / 4)` for $k \ge 1$. -/
def fordJohnsonStep (k : ℕ) : ℕ :=
  Nat.clog 2 ((3 * k + 3) / 4)

/-- The Ford–Johnson merge-insertion comparison count
$F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$ (OEIS A001768). -/
def fordJohnsonComparisons (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, fordJohnsonStep k

lemma fordJohnsonComparisons_zero : fordJohnsonComparisons 0 = 0 := by
  rfl

lemma fordJohnsonComparisons_one : fordJohnsonComparisons 1 = 0 := by
  decide

lemma fordJohnsonComparisons_succ (n : ℕ) :
    fordJohnsonComparisons (n + 1) = fordJohnsonComparisons n + fordJohnsonStep (n + 1) := by
  simp only [fordJohnsonComparisons]
  have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hEq, Finset.sum_insert]
  · omega
  · simp

lemma fordJohnsonStep_characterization {k t : ℕ} (_hk : 1 ≤ k) :
    fordJohnsonStep k ≤ t ↔ 3 * k ≤ 4 * 2 ^ t := by
  rw [fordJohnsonStep, Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hPos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

end TruthMines.MinimumComparisonSorting
