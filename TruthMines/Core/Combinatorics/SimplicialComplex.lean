module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Augmented finite simplicial complexes and Boolean interval partitions

Combinatorial definitions and foundational lemmas for augmented finite
simplicial complexes (including the empty face, matching the unit monomial in a
Stanley–Reisner face ring), Frohmader constructibility, Duval–Goeckner–Klivans–Martin
interval partitionability, arbitrary-top Boolean interval partitions, and
product-finset row fibers.

Note: Mathlib's `PreAbstractSimplicialComplex` excludes the empty face
(`IsRelLowerSet faces Finset.Nonempty`) and does not formalize constructibility
or Boolean interval partitions.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics

open Finset

section Complex

variable {V : Type}

/-- An abstract simplicial complex, including the empty face. -/
def Complex (K : Set (Finset V)) : Prop :=
  ∅ ∈ K ∧ ∀ s ∈ K, ∀ t ⊆ s, t ∈ K

/-- A maximal face of `K`, with no rank condition in its definition. -/
def Facet (K : Set (Finset V)) (f : Finset V) : Prop :=
  f ∈ K ∧ ∀ g ∈ K, f ⊆ g → g = f

/-- Every face of a complex on a finite vertex set is contained in a facet. -/
theorem Facet.exists_superset [Fintype V] {K : Set (Finset V)} {a : Finset V} (ha : a ∈ K) :
    ∃ f, Facet K f ∧ a ⊆ f := by
  classical
  let L := univ.filter fun t : Finset V => t ∈ K ∧ a ⊆ t
  obtain ⟨f, hf, hm⟩ := exists_max_image L Finset.card
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha, Subset.rfl⟩⟩
  obtain ⟨hf, haf⟩ := (mem_filter.mp hf).2
  exact ⟨f, ⟨hf, fun g hg hfg => (eq_of_subset_of_card_le hfg
    (hm _ (mem_filter.mpr ⟨mem_univ _, hg, haf.trans hfg⟩))).symm⟩, haf⟩

/-- In a pure complex of facet cardinality `r`, every face has size at most `r`,
with equality only at facets. -/
theorem Facet.card_le_and_eq [Fintype V] {K : Set (Finset V)} {r : ℕ}
    (hr : ∀ f, Facet K f → f.card = r) {s : Finset V} (hs : s ∈ K) :
    s.card ≤ r ∧ (s.card = r → Facet K s) := by
  obtain ⟨f, hf, hsf⟩ := Facet.exists_superset hs
  rw [← hr f hf]
  exact ⟨card_le_card hsf, fun he => (eq_of_subset_of_card_le hsf he.ge).symm ▸ hf⟩

/-- Frohmader constructible complexes: glue two constructible complexes of equal
rank along a constructible intersection of rank one less. -/
inductive Constructible : ℕ → Set (Finset V) → Prop where
  | simplex (s : Finset V) : Constructible s.card {t | t ⊆ s}
  | glue {n : ℕ} {K L : Set (Finset V)} :
      Constructible (n + 1) K → Constructible (n + 1) L →
      Constructible n (K ∩ L) → Constructible (n + 1) (K ∪ L)

/-- Every constructible family of finite sets is an augmented simplicial complex. -/
theorem Constructible.isComplex {r : ℕ} {B : Set (Finset V)} (h : Constructible r B) :
    Complex B := by
  induction h with
  | simplex => exact ⟨empty_subset _, fun _ hs _ ht => ht.trans hs⟩
  | glue _ _ _ h₁ h₂ _ =>
    refine ⟨.inl h₁.1, ?_⟩
    rintro u (hu | hu) t ht
    · exact .inl (h₁.2 _ hu _ ht)
    exact .inr (h₂.2 _ hu _ ht)

/-- Partitionability by Boolean intervals whose upper endpoints are facets. -/
def Partitionable (K : Set (Finset V)) : Prop :=
  ∃ b : Finset V → Finset V, (∀ f, Facet K f → b f ⊆ f) ∧
    ∀ s ∈ K, ∃! f, Facet K f ∧ b f ⊆ s ∧ s ⊆ f

/-- The ridge incidence conditions on a rank `d + 1` complex (pseudomanifold
with nonempty boundary). -/
def BoundaryIncidence (d : ℕ) (K : Set (Finset V)) : Prop :=
  (∀ r ∈ K, r.card = d → ∀ f g h, Facet K f → Facet K g → Facet K h →
    r ⊆ f → r ⊆ g → r ⊆ h → f = g ∨ f = h ∨ g = h) ∧
  ∃ r ∈ K, r.card = d ∧ ∃! f, Facet K f ∧ r ⊆ f

/-- An interval partition of a subset family `D` allowing arbitrary upper
endpoints inside `D`. -/
def Partitions (D : Set (Finset V)) (P : Set (Finset V × Finset V)) : Prop :=
  (∀ p ∈ P, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ⊆ p.2) ∧
  ∀ t ∈ D, ∃! p, p ∈ P ∧ p.1 ⊆ t ∧ t ⊆ p.2

/-- Every family of finite subsets is partitioned by its singleton intervals
`[s, s]`. -/
theorem Partitions.of_singletons (D : Set (Finset V)) :
    Partitions D {p | p.1 ∈ D ∧ p.1 = p.2} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, he⟩
    change s = t at he
    subst t
    exact ⟨hs, hs, Subset.rfl⟩
  intro s hs
  refine ⟨(s, s), ⟨⟨hs, rfl⟩, Subset.rfl, Subset.rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨_, he⟩, hl, hr⟩
  change x = y at he
  subst y
  rw [show x = s from Subset.antisymm hl hr]

end Complex

section ProdRows

variable {I V : Type} [Fintype V] [DecidableEq I] [DecidableEq V]

/-- The `i`-th row slice of a finite subset of `I × V`. -/
def prodRow (t : Finset (I × V)) (i : I) : Finset V :=
  univ.filter fun v => (i, v) ∈ t

@[simp] theorem mem_prodRow {t : Finset (I × V)} {i : I} {v : V} :
    v ∈ prodRow t i ↔ (i, v) ∈ t := by
  simp [prodRow]

/-- Fiberwise cardinality decomposition of a subset of `I × V` into its rows. -/
theorem sum_card_prodRow [Fintype I] (t : Finset (I × V)) :
    ∑ i, (prodRow t i).card = t.card := by
  have he (i : I) : (prodRow t i).card = (t.filter fun z => z.1 = i).card := by
    apply card_bij fun v _ => (i, v)
    · exact fun _ hv => mem_filter.mpr ⟨mem_prodRow.mp hv, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    rintro ⟨j, v⟩ hx
    obtain ⟨hx, hji⟩ := mem_filter.mp hx
    change j = i at hji
    subst j
    exact ⟨v, mem_prodRow.mpr hx, rfl⟩
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

end ProdRows

end TruthMines.Core.Combinatorics
