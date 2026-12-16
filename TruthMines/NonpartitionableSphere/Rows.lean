module

public import TruthMines.StanleyIdeal.Powers
public import TruthMines.StanleyDeficit.Counting

/-!
# Faces of a join in row coordinates

Pack the rows of a join into one face. Inclusion, maximality and
cardinality can all be read row by row.
-/

@[expose] public section

namespace TruthMines.NonpartitionableSphere

open Finset

open NonpartitionableBall StanleyIdeal Function

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {s t : Finset (I × V)} {r : ℕ}

def pack (w : I → Finset V) : Finset (I × V) := univ.filter fun z => z.2 ∈ w z.1

@[simp] theorem row_pack (w : I → Finset V) (i : I) : row (pack w) i = w i := by
  ext
  simp [pack]

omit [Fintype I] in
theorem rows_sub : s ⊆ t ↔ ∀ i, row s i ⊆ row t i := by
  constructor
  · exact fun h i _ hv => mem_row.mpr (h (mem_row.mp hv))
  rintro h ⟨i, v⟩ hv
  exact mem_row.mp (h i (mem_row.mpr hv))

omit [Fintype I] in
theorem rows_ext (h : ∀ i, row s i = row t i) : s = t :=
  Subset.antisymm (rows_sub.mpr (fun i => (h i).subset))
    (rows_sub.mpr fun i => (h i).symm.subset)

theorem rows_card (s : Finset (I × V)) : s.card = ∑ i, (row s i).card := by
  have he (i : I) : (row s i).card = (s.filter fun z => z.1 = i).card := by
    apply card_bij fun v _ => (i, v)
    · exact fun _ hv => mem_filter.mpr ⟨mem_row.mp hv, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    rintro ⟨j, v⟩ hx
    obtain ⟨hx, hji⟩ := mem_filter.mp hx
    change j = i at hji
    subst j
    exact ⟨v, mem_row.mpr hx, rfl⟩
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem facet_rows : Facet (power I K) s ↔ ∀ i, Facet K (row s i) := by
  constructor
  · intro h i
    refine ⟨h.1 i, fun u hu hs => ?_⟩
    let w := update (row s) i u
    have hm : pack w ∈ power I K := by
      intro j
      rw [row_pack]
      by_cases hj : j = i
      · simpa [w, hj] using hu
      simpa [w, hj] using h.1 j
    have he : pack w = s := by
      apply h.2 _ hm
      apply rows_sub.mpr
      intro j
      by_cases hj : j = i
      · simpa [w, hj] using hs
      simp [w, hj]
    simpa [w] using congrArg (fun t => row t i) he
  intro h
  exact ⟨fun i => (h i).1, fun t ht hst =>
    rows_ext fun i => (h i).2 _ (ht i) (rows_sub.mp hst i)⟩

theorem pure_power (hr : ∀ f, Facet K f → f.card = r) (s : Finset (I × V))
    (h : Facet (power I K) s) : s.card = Fintype.card I * r := by
  rw [rows_card]
  simp [fun i => hr _ (facet_rows.mp h i)]

omit [DecidableEq V] in
theorem enlarge {a : Finset V} (ha : a ∈ K) : ∃ f, Facet K f ∧ a ⊆ f := by
  classical
  let L := univ.filter fun t : Finset V => t ∈ K ∧ a ⊆ t
  obtain ⟨f, hf, hm⟩ := exists_max_image L Finset.card
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha, Subset.rfl⟩⟩
  obtain ⟨hf, haf⟩ := (mem_filter.mp hf).2
  exact ⟨f, ⟨hf, fun g hg hfg => (eq_of_subset_of_card_le hfg
    (hm _ (mem_filter.mpr ⟨mem_univ _, hg, haf.trans hfg⟩))).symm⟩, haf⟩

end TruthMines.NonpartitionableSphere
