module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Submodular `k`-Tight Partition Closure and Edge-Exchange Sparsity Engine

Songling Shan (*Chvátal's Toughness Conjecture for Dense Almost Regular Graphs*,
`arXiv:2611.12519`, Nov 9, 2026, Claim 1) establishedChvátal's toughness conjecture on dense
almost-regular graphs by maintaining a `k`-sparse cross-part edge set `F` across a `q`-part vertex
partition `U₁, …, U_q` (`partOf : V → Q`), where every nonempty `I ⊆ Q` induces at most `k (|I| - 1)`
edges of `F`.

This module machine-checks the complete combinatorial core of Shan's `k`-tight partition engine:
1. **Exact Cross-Part Supermodularity**: Working with twice the undirected edge count
   `partDirEdges partOf F I = |{(u, v) : partOf u ∈ I ∧ partOf v ∈ I ∧ F.Adj u v}|` (which equals
   `2 |E_F(U_I)|`), we prove the exact identity
   `partDirEdges partOf F I + partDirEdges partOf F J + 2 · crossPartEdges partOf F (I \ J) (J \ I) =
    partDirEdges partOf F (I ∪ J) + partDirEdges partOf F (I ∩ J)`.
2. **Intersecting Closure & Cross-Edge Vanishing of `k`-Tight Sets (`Claim 1(i)`)**:
   Whenever `F` is `k`-sparse (`partDirEdges partOf F I ≤ 2 k (|I| - 1)` for all nonempty `I ⊆ Q`)
   and two `k`-tight sets `I, J ⊆ Q` intersect (`(I ∩ J).Nonempty`), both `I ∩ J` and `I ∪ J` are
   `k`-tight, and *no* edge of `F` crosses between `U_{I \ J}` and `U_{J \ I}`.
3. **Canonical Maximal `k`-Tight Partition of `Q` (`Claim 1(ii)`)**:
   If `F` has no intra-part edges (`IsMultipartiteEdgeSet partOf F`), every singleton `{i}` is
   `k`-tight; every `i : Q` is contained in a maximal `k`-tight set; and distinct maximal `k`-tight
   sets are pairwise disjoint, partitioning `Q` canonically.
4. **Minimal `k`-Tight Hulls & Edge-Exchange `k`-Sparsity Preservation (`Claim 1(iii)`)**:
   Replacing an existing edge `u_rem v_rem ∈ E(F)` by a new cross-part edge `u_add v_add ∉ E(F)`
   preserves both `IsMultipartiteEdgeSet` and `IsKSparse` whenever every `k`-tight set containing
   `{partOf u_add, partOf v_add}` also contains `{partOf u_rem, partOf v_rem}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ChvatalToughnessRelaxations

section TightPartitionSubmodularEngine

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- An edge system `F : SimpleGraph V` is multipartite with respect to `partOf : V → Q` if every
edge of `F` connects vertices in distinct parts (`partOf u ≠ partOf v`). -/
def IsMultipartiteEdgeSet (partOf : V → Q) (F : SimpleGraph V) : Prop :=
  ∀ u v : V, F.Adj u v → partOf u ≠ partOf v

/-- Number of ordered adjacent pairs `(u, v)` of `F` with both endpoints in `U_I`
(`partOf u ∈ I ∧ partOf v ∈ I`), equal to twice the undirected edge count `2 |E_F(U_I)|`. -/
def partDirEdges (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (I : Finset Q) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter
    (fun p => partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2)).card

/-- Number of ordered adjacent pairs `(u, v)` of `F` with `partOf u ∈ A` and `partOf v ∈ B`. -/
def crossPartDirEdges (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (A B : Finset Q) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter
    (fun p => partOf p.1 ∈ A ∧ partOf p.2 ∈ B ∧ F.Adj p.1 p.2)).card

omit [DecidableEq V] [Fintype Q] in
theorem crossPartDirEdges_comm (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (A B : Finset Q) :
    crossPartDirEdges partOf F A B = crossPartDirEdges partOf F B A := by
  dsimp [crossPartDirEdges]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, hadj.symm⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨u, v⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hu, hv, hadj⟩
    exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, hadj.symm⟩, rfl⟩

omit [DecidableEq V] [Fintype Q] in
/-- Singleton parts `{i}` induce zero edges whenever `F` is multipartite (`partOf u ≠ partOf v`). -/
@[simp] theorem partDirEdges_singleton {partOf : V → Q} {F : SimpleGraph V} [DecidableRel F.Adj]
    (hmulti : IsMultipartiteEdgeSet partOf F) (i : Q) :
    partDirEdges partOf F {i} = 0 := by
  dsimp [partDirEdges]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ _
  simp only [Finset.mem_singleton]
  rintro ⟨hu, hv, hadj⟩
  exact hmulti u v hadj (hu.trans hv.symm)

omit [DecidableEq V] [Fintype Q] in
/-- **Exact Supermodular Partition-Edge Identity (`Shan arXiv:2611.12519` Claim 1)**:
`e_dir(I) + e_dir(J) + 2 · cross_dir(I \ J, J \ I) = e_dir(I ∪ J) + e_dir(I ∩ J)`. -/
theorem partDirEdges_supermodular_identity (partOf : V → Q) (F : SimpleGraph V)
    [DecidableRel F.Adj] (I J : Finset Q) :
    partDirEdges partOf F I + partDirEdges partOf F J +
        2 * crossPartDirEdges partOf F (I \ J) (J \ I) =
      partDirEdges partOf F (I ∪ J) + partDirEdges partOf F (I ∩ J) := by
  have hpoint : ∀ p : V × V,
      (if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2 then 1 else 0) +
        (if partOf p.1 ∈ J ∧ partOf p.2 ∈ J ∧ F.Adj p.1 p.2 then 1 else 0) +
        (if partOf p.1 ∈ I \ J ∧ partOf p.2 ∈ J \ I ∧ F.Adj p.1 p.2 then 1 else 0) +
        (if partOf p.1 ∈ J \ I ∧ partOf p.2 ∈ I \ J ∧ F.Adj p.1 p.2 then 1 else 0) =
      (if partOf p.1 ∈ I ∪ J ∧ partOf p.2 ∈ I ∪ J ∧ F.Adj p.1 p.2 then 1 else 0) +
        (if partOf p.1 ∈ I ∩ J ∧ partOf p.2 ∈ I ∩ J ∧ F.Adj p.1 p.2 then 1 else 0) := by
    intro ⟨u, v⟩
    by_cases hadj : F.Adj u v
    · by_cases huI : partOf u ∈ I <;> by_cases huJ : partOf u ∈ J <;>
        by_cases hvI : partOf v ∈ I <;> by_cases hvJ : partOf v ∈ J <;>
        simp [hadj, huI, huJ, hvI, hvJ]
    · simp [hadj]
  have hsum :
      (∑ p : V × V,
        ((if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2 then 1 else 0) +
          (if partOf p.1 ∈ J ∧ partOf p.2 ∈ J ∧ F.Adj p.1 p.2 then 1 else 0) +
          (if partOf p.1 ∈ I \ J ∧ partOf p.2 ∈ J \ I ∧ F.Adj p.1 p.2 then 1 else 0) +
          (if partOf p.1 ∈ J \ I ∧ partOf p.2 ∈ I \ J ∧ F.Adj p.1 p.2 then 1 else 0))) =
      (∑ p : V × V,
        ((if partOf p.1 ∈ I ∪ J ∧ partOf p.2 ∈ I ∪ J ∧ F.Adj p.1 p.2 then 1 else 0) +
          (if partOf p.1 ∈ I ∩ J ∧ partOf p.2 ∈ I ∩ J ∧ F.Adj p.1 p.2 then 1 else 0))) :=
    Finset.sum_congr rfl fun p _ => hpoint p
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  have hcomm := crossPartDirEdges_comm partOf F (I \ J) (J \ I)
  dsimp [partDirEdges, crossPartDirEdges] at hcomm ⊢
  omega

omit [DecidableEq V] [Fintype Q] in
/-- Supermodularity inequality `e_dir(I) + e_dir(J) ≤ e_dir(I ∪ J) + e_dir(I ∩ J)`. -/
theorem partDirEdges_supermodular (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (I J : Finset Q) :
    partDirEdges partOf F I + partDirEdges partOf F J ≤
      partDirEdges partOf F (I ∪ J) + partDirEdges partOf F (I ∩ J) := by
  have hid := partDirEdges_supermodular_identity partOf F I J
  omega

/-- A cross-part edge set `F` is `k`-sparse (`IsKSparse k partOf F`) if every nonempty part subset
`I ⊆ Q` induces at most `k (|I| - 1)` undirected edges (`partDirEdges partOf F I ≤ 2 k (|I| - 1)`). -/
def IsKSparse (k : ℕ) (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj] : Prop :=
  ∀ I : Finset Q, I.Nonempty → partDirEdges partOf F I ≤ 2 * k * (I.card - 1)

/-- A nonempty part subset `I ⊆ Q` is `k`-tight (`IsKTight k partOf F I`) if it attains the
`k`-sparsity bound with equality (`partDirEdges partOf F I = 2 k (|I| - 1)`). -/
def IsKTight (k : ℕ) (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (I : Finset Q) : Prop :=
  I.Nonempty ∧ partDirEdges partOf F I = 2 * k * (I.card - 1)

omit [DecidableEq V] [Fintype Q] in
/-- Every singleton `{i}` is `k`-tight whenever `F` is multipartite. -/
theorem isKTight_singleton (k : ℕ) {partOf : V → Q} {F : SimpleGraph V} [DecidableRel F.Adj]
    (hmulti : IsMultipartiteEdgeSet partOf F) (i : Q) :
    IsKTight k partOf F {i} :=
  ⟨Finset.singleton_nonempty i, by simp [partDirEdges_singleton hmulti]⟩

omit [DecidableEq V] [Fintype Q] in
/-- **Intersecting Closure & Cross-Edge Vanishing of `k`-Tight Sets (`Shan arXiv:2611.12519` Claim 1(i))**:
if `F` is `k`-sparse and `I, J ⊆ Q` are intersecting `k`-tight sets (`(I ∩ J).Nonempty`), then
`I ∩ J` is `k`-tight, `I ∪ J` is `k`-tight, and `crossPartDirEdges partOf F (I \ J) (J \ I) = 0`. -/
theorem isKTight_inter_and_union {k : ℕ} {partOf : V → Q} {F : SimpleGraph V}
    [DecidableRel F.Adj] (hsparse : IsKSparse k partOf F)
    {I J : Finset Q} (hI : IsKTight k partOf F I) (hJ : IsKTight k partOf F J)
    (hinter : (I ∩ J).Nonempty) :
    IsKTight k partOf F (I ∩ J) ∧
      IsKTight k partOf F (I ∪ J) ∧
      crossPartDirEdges partOf F (I \ J) (J \ I) = 0 := by
  have hunion : (I ∪ J).Nonempty := hI.1.mono Finset.subset_union_left
  have hle_inter : partDirEdges partOf F (I ∩ J) ≤ 2 * k * ((I ∩ J).card - 1) :=
    hsparse (I ∩ J) hinter
  have hle_union : partDirEdges partOf F (I ∪ J) ≤ 2 * k * ((I ∪ J).card - 1) :=
    hsparse (I ∪ J) hunion
  have hid := partDirEdges_supermodular_identity partOf F I J
  have hcards := Finset.card_union_add_card_inter I J
  have hcI : 1 ≤ I.card := Finset.card_pos.mpr hI.1
  have hcJ : 1 ≤ J.card := Finset.card_pos.mpr hJ.1
  have hcInt : 1 ≤ (I ∩ J).card := Finset.card_pos.mpr hinter
  have hcUni : 1 ≤ (I ∪ J).card := Finset.card_pos.mpr hunion
  have hcap_balance :
      2 * k * ((I ∪ J).card - 1) + 2 * k * ((I ∩ J).card - 1) =
        2 * k * (I.card - 1) + 2 * k * (J.card - 1) := by
    have hsum_sub : ((I ∪ J).card - 1) + ((I ∩ J).card - 1) = (I.card - 1) + (J.card - 1) := by
      omega
    calc
      2 * k * ((I ∪ J).card - 1) + 2 * k * ((I ∩ J).card - 1)
        = 2 * k * (((I ∪ J).card - 1) + ((I ∩ J).card - 1)) := (Nat.mul_add _ _ _).symm
      _ = 2 * k * ((I.card - 1) + (J.card - 1)) := by rw [hsum_sub]
      _ = 2 * k * (I.card - 1) + 2 * k * (J.card - 1) := Nat.mul_add _ _ _
  have heqI := hI.2
  have heqJ := hJ.2
  refine ⟨⟨hinter, by omega⟩, ⟨hunion, by omega⟩, by omega⟩

/-- A `k`-tight set `M ⊆ Q` is inclusion-maximal among `k`-tight sets. -/
def IsMaximalKTight (k : ℕ) (partOf : V → Q) (F : SimpleGraph V) [DecidableRel F.Adj]
    (M : Finset Q) : Prop :=
  IsKTight k partOf F M ∧ ∀ T : Finset Q, IsKTight k partOf F T → M ⊆ T → T = M

omit [DecidableEq V] [Fintype Q] in
/-- Distinct maximal `k`-tight sets of a `k`-sparse edge set are pairwise disjoint. -/
theorem disjoint_of_isMaximalKTight {k : ℕ} {partOf : V → Q} {F : SimpleGraph V}
    [DecidableRel F.Adj] (hsparse : IsKSparse k partOf F)
    {M₁ M₂ : Finset Q} (hM₁ : IsMaximalKTight k partOf F M₁)
    (hM₂ : IsMaximalKTight k partOf F M₂) (hne : M₁ ≠ M₂) :
    Disjoint M₁ M₂ := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_emp
  have hinter : (M₁ ∩ M₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
  have hunion_tight := (isKTight_inter_and_union hsparse hM₁.1 hM₂.1 hinter).2.1
  have h1 : M₁ ∪ M₂ = M₁ := hM₁.2 (M₁ ∪ M₂) hunion_tight Finset.subset_union_left
  have h2 : M₁ ∪ M₂ = M₂ := hM₂.2 (M₁ ∪ M₂) hunion_tight Finset.subset_union_right
  exact hne (h1.symm.trans h2)

omit [DecidableEq V] in
/-- Auxiliary bounded enlargement lemma: any `k`-tight set `S` can be enlarged within at most
`Fintype.card Q - S.card` steps to a maximal `k`-tight superset. -/
private theorem exists_maximalKTight_superset_aux {k : ℕ} {partOf : V → Q}
    {F : SimpleGraph V} [DecidableRel F.Adj] :
    ∀ (budget : ℕ) (S : Finset Q),
      IsKTight k partOf F S → Fintype.card Q - S.card ≤ budget →
      ∃ M : Finset Q, S ⊆ M ∧ IsMaximalKTight k partOf F M := by
  intro budget
  induction budget with
  | zero =>
    intro S hS hbud
    refine ⟨S, Finset.Subset.rfl, hS, fun T _ hST => ?_⟩
    have hcard_le : T.card ≤ Fintype.card Q := Finset.card_le_univ T
    have hcard_ge : S.card ≤ T.card := Finset.card_le_card hST
    exact (Finset.eq_of_subset_of_card_le hST (by omega)).symm
  | succ b ih =>
    intro S hS hbud
    by_cases hmax : ∀ T : Finset Q, IsKTight k partOf F T → S ⊆ T → T = S
    · exact ⟨S, Finset.Subset.rfl, hS, hmax⟩
    · have hex : ∃ T : Finset Q, IsKTight k partOf F T ∧ S ⊆ T ∧ T ≠ S := by
        by_contra hno
        exact hmax fun T hT hST => by by_contra hne; exact hno ⟨T, hT, hST, hne⟩
      rcases hex with ⟨T, hT, hST, hne⟩
      have hssub : S ⊂ T := ssubset_iff_subset_ne.mpr ⟨hST, hne.symm⟩
      have hlt : S.card < T.card := Finset.card_lt_card hssub
      have hT_le : T.card ≤ Fintype.card Q := Finset.card_le_univ T
      obtain ⟨M, hTM, hM⟩ := ih T hT (by omega)
      exact ⟨M, Finset.Subset.trans hST hTM, hM⟩

omit [DecidableEq V] in
/-- **Existence and Uniqueness of the Maximal `k`-Tight Block Containing Each Part (`Claim 1(ii)`)**:
when `F` is multipartite and `k`-sparse, every `i : Q` belongs to a *unique* maximal `k`-tight set,
so the maximal `k`-tight sets partition `Q`. -/
theorem existsUnique_maximalKTight_containing {k : ℕ} {partOf : V → Q} {F : SimpleGraph V}
    [DecidableRel F.Adj] (hmulti : IsMultipartiteEdgeSet partOf F)
    (hsparse : IsKSparse k partOf F) (i : Q) :
    ∃! M : Finset Q, i ∈ M ∧ IsMaximalKTight k partOf F M := by
  obtain ⟨M, hiM_sub, hM⟩ := exists_maximalKTight_superset_aux
    (Fintype.card Q) {i} (isKTight_singleton k hmulti i) (Nat.sub_le _ _)
  have hiM : i ∈ M := hiM_sub (Finset.mem_singleton_self i)
  refine ⟨M, ⟨hiM, hM⟩, fun M' ⟨hiM', hM'⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_of_isMaximalKTight hsparse hM' hM hne) hiM' hiM

/-- Simple graph obtained from `F` by deleting `{u_rem, v_rem}` and inserting `{u_add, v_add}`. -/
def edgeExchangeGraph (F : SimpleGraph V) [DecidableRel F.Adj]
    (u_rem v_rem u_add v_add : V) (hne_add : u_add ≠ v_add) : SimpleGraph V where
  Adj x y :=
    ((F.Adj x y ∧ ¬ ((x = u_rem ∧ y = v_rem) ∨ (x = v_rem ∧ y = u_rem))) ∨
      ((x = u_add ∧ y = v_add) ∨ (x = v_add ∧ y = u_add)))
  symm := ⟨fun x y h => by
    rcases h with ⟨hadj, hnot⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; exact ⟨hadj.symm, by tauto⟩
    · right; right; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩⟩
  loopless := by
    refine ⟨fun x h => ?_⟩
    rcases h with ⟨hadj, _⟩ | (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
    · exact F.loopless.irrefl x hadj
    · exact hne_add h2
    · exact hne_add h2.symm

instance instDecidableRelEdgeExchangeGraph (F : SimpleGraph V) [DecidableRel F.Adj]
    (u_rem v_rem u_add v_add : V) (hne_add : u_add ≠ v_add) :
    DecidableRel (edgeExchangeGraph F u_rem v_rem u_add v_add hne_add).Adj :=
  fun x y => inferInstanceAs (Decidable
    ((F.Adj x y ∧ ¬ ((x = u_rem ∧ y = v_rem) ∨ (x = v_rem ∧ y = u_rem))) ∨
      ((x = u_add ∧ y = v_add) ∨ (x = v_add ∧ y = u_add))))

omit [Fintype Q] in
/-- **Edge-Exchange `k`-Sparsity Preservation Theorem (`Shan arXiv:2611.12519` Claim 1(iii))**:
if `F` is multipartite and `k`-sparse (`1 ≤ k`), `u_rem v_rem` is an existing `F`-edge, `u_add v_add`
is a new cross-part non-edge (`partOf u_add ≠ partOf v_add`, `¬ F.Adj u_add v_add`), and every
`k`-tight set `I` containing `{partOf u_add, partOf v_add}` also contains `{partOf u_rem, partOf v_rem}`,
then `F' = edgeExchangeGraph F u_rem v_rem u_add v_add` remains multipartite and `k`-sparse. -/
theorem isKSparse_edgeExchangeGraph {k : ℕ} {partOf : V → Q}
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hmulti : IsMultipartiteEdgeSet partOf F) (hsparse : IsKSparse k partOf F)
    {u_rem v_rem u_add v_add : V}
    (hadj_rem : F.Adj u_rem v_rem)
    (hpart_add : partOf u_add ≠ partOf v_add)
    (hnot_add : ¬ F.Adj u_add v_add)
    (hhull : ∀ I : Finset Q, IsKTight k partOf F I →
      partOf u_add ∈ I → partOf v_add ∈ I → partOf u_rem ∈ I ∧ partOf v_rem ∈ I) :
    let hne_add : u_add ≠ v_add := fun h => hpart_add (congr_arg partOf h)
    IsMultipartiteEdgeSet partOf (edgeExchangeGraph F u_rem v_rem u_add v_add hne_add) ∧
      IsKSparse k partOf (edgeExchangeGraph F u_rem v_rem u_add v_add hne_add) := by
  intro hne_add
  set F' := edgeExchangeGraph F u_rem v_rem u_add v_add hne_add
  have hne_rem : u_rem ≠ v_rem := F.ne_of_adj hadj_rem
  have hmulti' : IsMultipartiteEdgeSet partOf F' := by
    intro x y hadj'
    rcases hadj' with ⟨hadj, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hmulti x y hadj
    · exact hpart_add
    · exact hpart_add.symm
  refine ⟨hmulti', ?_⟩
  intro I hI_ne
  have hbase : partDirEdges partOf F I ≤ 2 * k * (I.card - 1) := hsparse I hI_ne
  have hbalance : ∀ p : V × V,
      (if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F'.Adj p.1 p.2 then 1 else 0) +
        (if (p = (u_rem, v_rem) ∨ p = (v_rem, u_rem)) ∧
            partOf u_rem ∈ I ∧ partOf v_rem ∈ I then 1 else 0) =
      (if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2 then 1 else 0) +
        (if (p = (u_add, v_add) ∨ p = (v_add, u_add)) ∧
            partOf u_add ∈ I ∧ partOf v_add ∈ I then 1 else 0) := by
    intro ⟨x, y⟩
    have hite : ∀ (P1 P2 Q1 Q2 : Prop) [Decidable P1] [Decidable P2] [Decidable Q1] [Decidable Q2],
        ¬ (P1 ∧ P2) → ¬ (Q1 ∧ Q2) → ((P1 ∨ P2) ↔ (Q1 ∨ Q2)) →
        (if P1 then 1 else 0) + (if P2 then 1 else 0) =
          (if Q1 then 1 else 0) + (if Q2 then 1 else 0) := by
      intro P1 P2 Q1 Q2 _ _ _ _ hP hQ heqv
      by_cases b1 : P1 <;> by_cases b2 : P2 <;> by_cases b3 : Q1 <;> by_cases b4 : Q2 <;>
        simp [b1, b2, b3, b4] at hP hQ heqv ⊢
    apply hite
    · rintro ⟨⟨_, _, hF'⟩, hrem, _, _⟩
      dsimp [F', edgeExchangeGraph] at hF'
      simp only [Prod.mk.injEq] at hrem
      rcases hF' with ⟨_, hnot⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnot hrem
      · rcases hrem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnot_add (h1 ▸ h2 ▸ hadj_rem)
        · exact hnot_add ((h1 ▸ h2 ▸ hadj_rem).symm)
      · rcases hrem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnot_add ((h1 ▸ h2 ▸ hadj_rem).symm)
        · exact hnot_add (h1 ▸ h2 ▸ hadj_rem)
    · rintro ⟨⟨_, _, hF⟩, hadd, _, _⟩
      simp only [Prod.mk.injEq] at hadd
      rcases hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_add hF
      · exact hnot_add hF.symm
    · dsimp [F', edgeExchangeGraph]
      simp only [Prod.mk.injEq]
      constructor
      · rintro (⟨hxI, hyI, ⟨hF, _⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hur, hvr⟩)
        · left; exact ⟨hxI, hyI, hF⟩
        · right; exact ⟨Or.inl ⟨rfl, rfl⟩, hxI, hyI⟩
        · right; exact ⟨Or.inr ⟨rfl, rfl⟩, hyI, hxI⟩
        · left; exact ⟨hur, hvr, hadj_rem⟩
        · left; exact ⟨hvr, hur, hadj_rem.symm⟩
      · rintro (⟨hxI, hyI, hF⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hua, hva⟩)
        · by_cases hrem : (x = u_rem ∧ y = v_rem) ∨ (x = v_rem ∧ y = u_rem)
          · right
            rcases hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨rfl, rfl⟩, hxI, hyI⟩
            · exact ⟨Or.inr ⟨rfl, rfl⟩, hyI, hxI⟩
          · left; exact ⟨hxI, hyI, Or.inl ⟨hF, hrem⟩⟩
        · left; exact ⟨hua, hva, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · left; exact ⟨hva, hua, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hsum :
      (∑ p : V × V,
        ((if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F'.Adj p.1 p.2 then 1 else 0) +
          (if (p = (u_rem, v_rem) ∨ p = (v_rem, u_rem)) ∧
              partOf u_rem ∈ I ∧ partOf v_rem ∈ I then 1 else 0))) =
      (∑ p : V × V,
        ((if partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2 then 1 else 0) +
          (if (p = (u_add, v_add) ∨ p = (v_add, u_add)) ∧
              partOf u_add ∈ I ∧ partOf v_add ∈ I then 1 else 0))) :=
    Finset.sum_congr rfl fun p _ => hbalance p
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  have hpair_card : ∀ (a b : V), a ≠ b →
      ((Finset.univ : Finset (V × V)).filter
        (fun p => p = (a, b) ∨ p = (b, a))).card = 2 := by
    intro a b hab
    have hset : ((Finset.univ : Finset (V × V)).filter
        (fun p => p = (a, b) ∨ p = (b, a))) = {(a, b), (b, a)} := by
      ext p; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.card_pair (fun h => hab (Prod.mk.inj h).1)]
  by_cases hadd_in : partOf u_add ∈ I ∧ partOf v_add ∈ I
  · rcases hadd_in with ⟨hua, hva⟩
    have hadd_cnt : ((Finset.univ : Finset (V × V)).filter
        (fun p => (p = (u_add, v_add) ∨ p = (v_add, u_add)) ∧
          partOf u_add ∈ I ∧ partOf v_add ∈ I)).card = 2 := by
      simp only [hua, hva, and_true]
      exact hpair_card u_add v_add hne_add
    by_cases htight : partDirEdges partOf F I = 2 * k * (I.card - 1)
    · obtain ⟨hur, hvr⟩ := hhull I ⟨hI_ne, htight⟩ hua hva
      have hrem_cnt : ((Finset.univ : Finset (V × V)).filter
          (fun p => (p = (u_rem, v_rem) ∨ p = (v_rem, u_rem)) ∧
            partOf u_rem ∈ I ∧ partOf v_rem ∈ I)).card = 2 := by
        simp only [hur, hvr, and_true]
        exact hpair_card u_rem v_rem hne_rem
      dsimp [partDirEdges, F'] at hsum htight ⊢
      omega
    · have hcard2 : 2 ≤ I.card := by
        have hsub : ({partOf u_add, partOf v_add} : Finset Q) ⊆ I := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hpart_add] at hle
      have heven_F : Even (partDirEdges partOf F I) := by
        dsimp [partDirEdges]
        let S_dir := (Finset.univ : Finset (V × V)).filter
          (fun p => partOf p.1 ∈ I ∧ partOf p.2 ∈ I ∧ F.Adj p.1 p.2)
        -- Notice `partDirEdges F I < 2 k (|I| - 1)`: even simpler, prove `Even` via upper/lower
        -- triangle split using `Fin.equiv` (`Fintype.equivFin V`)!
        let eV := Fintype.equivFin V
        let up := S_dir.filter (fun p => eV p.1 < eV p.2)
        let lo := S_dir.filter (fun p => eV p.2 < eV p.1)
        have hdisj : Disjoint up lo := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact lt_asymm h1 h2
        have hunion : up ∪ lo = S_dir := by
          ext ⟨x, y⟩
          simp only [up, lo, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            have hne_xy : eV x ≠ eV y := fun heq =>
              F.ne_of_adj (Finset.mem_filter.mp h).2.2.2 (eV.injective heq)
            rcases lt_or_gt_of_ne hne_xy with hlt | hgt
            · left; exact ⟨h, hlt⟩
            · right; exact ⟨h, hgt⟩
        have hbij : up.card = lo.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨x, y⟩ hp
            rcases Finset.mem_filter.mp hp with ⟨hS, hlt⟩
            rcases (Finset.mem_filter.mp hS).2 with ⟨hx, hy, hadj⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx, hadj.symm⟩, hlt⟩
          · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
          · intro ⟨x, y⟩ hp
            rcases Finset.mem_filter.mp hp with ⟨hS, hlt⟩
            rcases (Finset.mem_filter.mp hS).2 with ⟨hx, hy, hadj⟩
            exact ⟨(y, x), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx, hadj.symm⟩, hlt⟩, rfl⟩
        refine ⟨up.card, ?_⟩
        dsimp [S_dir] at hunion
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
      rcases heven_F with ⟨m, hm⟩
      have h2k : 2 * k * (I.card - 1) = 2 * (k * (I.card - 1)) := Nat.mul_assoc 2 k (I.card - 1)
      rw [h2k] at hbase htight ⊢
      dsimp [partDirEdges, F'] at hsum hbase htight hm ⊢
      omega
  · have hadd_cnt : ((Finset.univ : Finset (V × V)).filter
        (fun p => (p = (u_add, v_add) ∨ p = (v_add, u_add)) ∧
          partOf u_add ∈ I ∧ partOf v_add ∈ I)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      exact hadd_in h.2
    dsimp [partDirEdges, F'] at hsum hbase ⊢
    omega

end TightPartitionSubmodularEngine

end TruthMines.Results.ChvatalToughnessRelaxations
