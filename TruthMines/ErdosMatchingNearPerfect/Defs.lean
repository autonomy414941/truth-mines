import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Hypergraph matchings, extremal matching-free edge counts, and core clique attainment.
-/

set_option autoImplicit false

namespace TruthMines.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Hypergraph Matchings, Extremal Function, and Clique Attainment -/

/-- A hypergraph `F` on `Fin n` is `k`-uniform if every edge has cardinality `k`. -/
def IsUniform (k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, E.card = k

/-- A family of sets `M` is a matching if its members are pairwise disjoint. -/
def IsMatching {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- A hypergraph `F` is `t`-matching-free if it contains no `t` pairwise disjoint edges. -/
def IsMatchingFree (t : ℕ) {α : Type*} (F : Finset (Finset α)) : Prop :=
  ¬ ∃ M ⊆ F, IsMatching M ∧ M.card = t

/-- `erdosMatchingNum k n s` (`m_k(n, s)`) is the maximum number of edges in a `k`-uniform
hypergraph on `n` vertices containing no `s + 1` pairwise disjoint edges. -/
noncomputable def erdosMatchingNum (k n s : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = c}

lemma isMatching_subset {α : Type*} {M₁ M₂ : Finset (Finset α)}
    (hsub : M₁ ⊆ M₂) (hM : IsMatching M₂) : IsMatching M₁ :=
  hM.subset (Finset.coe_subset.mpr hsub)

def admissibleSizes (k n s : ℕ) : Set ℕ :=
  {c : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = c}

lemma admissibleSizes_nonempty (k n s : ℕ) : (admissibleSizes k n s).Nonempty := by
  refine ⟨0, ∅, ?_, ?_, Finset.card_empty⟩
  · intro E hE; simp at hE
  · rintro ⟨M, hM, _, hcard⟩
    rw [Finset.subset_empty.mp hM, Finset.card_empty] at hcard
    omega

lemma admissibleSizes_bddAbove (k n s : ℕ) : BddAbove (admissibleSizes k n s) := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro c ⟨F, _, _, rfl⟩
  exact Finset.card_le_univ F

lemma exists_extremal_hypergraph (k n s : ℕ) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = erdosMatchingNum k n s :=
  Nat.sSup_mem (admissibleSizes_nonempty k n s) (admissibleSizes_bddAbove k n s)

lemma card_le_erdosMatchingNum {k n s : ℕ} {F : Finset (Finset (Fin n))}
    (hU : IsUniform k F) (hM : IsMatchingFree (s + 1) F) :
    F.card ≤ erdosMatchingNum k n s :=
  le_csSup (admissibleSizes_bddAbove k n s) ⟨F, hU, hM, rfl⟩

lemma coreVerts_card (n m : ℕ) (hmn : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun v => v.1 < m)).card = m := by
  have hEq :
      (Finset.univ : Finset (Fin n)).filter (fun v => v.1 < m) =
        (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.1, hv⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      exact idx.2
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
    Finset.card_univ, Fintype.card_fin]

/-- The core clique construction on the first `k * (s + 1) - 1` vertices is `k`-uniform,
has no `s + 1` pairwise disjoint edges, and attains `(k * (s + 1) - 1).choose k` edges. -/
theorem erdos_matching_clique_attained (k s n : ℕ) (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = (k * (s + 1) - 1).choose k := by
  let m : ℕ := k * (s + 1) - 1
  have hm_pos : 1 ≤ k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  have hmn : m ≤ n := by omega
  let C : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < m)
  have hC_card : C.card = m := coreVerts_card n m hmn
  refine ⟨C.powersetCard k, ?_, ?_, ?_⟩
  · intro E hE
    exact (Finset.mem_powersetCard.mp hE).2
  · rintro ⟨M, hMC, hDisj, hMcard⟩
    have hSub : M.biUnion id ⊆ C := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨E, hEM, hvE⟩
      exact (Finset.mem_powersetCard.mp (hMC hEM)).1 hvE
    have hCardLe : (M.biUnion id).card ≤ m :=
      (Finset.card_le_card hSub).trans_eq hC_card
    have hCardEq : (M.biUnion id).card = (s + 1) * k := by
      rw [Finset.card_biUnion hDisj]
      calc
        ∑ E ∈ M, E.card = ∑ _E ∈ M, k := by
          refine Finset.sum_congr rfl fun E hEM => ?_
          exact (Finset.mem_powersetCard.mp (hMC hEM)).2
        _ = M.card * k := by simp
        _ = (s + 1) * k := by rw [hMcard]
    have hMul : (s + 1) * k = m + 1 := by
      have : (s + 1) * k = k * (s + 1) := Nat.mul_comm _ _
      omega
    omega
  · rw [Finset.card_powersetCard, hC_card]

end TruthMines.ErdosMatchingNearPerfect
