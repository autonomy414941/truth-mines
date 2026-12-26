module

public import TruthMines.Results.NonpartitionableSphere.Rows

/-!
# Ridge degrees in joins of balls

Any ridge arises by deleting one vertex in one factor. All other
rows are facets, so only that row matters for the degree bound.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableSphere

open Finset

open Core.Combinatorics StanleyIdeal

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {s t : Finset (I × V)} {d n : ℕ}

private theorem one_short (hr : ∀ f, Facet K f → f.card = d + 1)
    (hn : Fintype.card I * (d + 1) = n + 1)
    (hs : s ∈ power I K) (hc : s.card = n) :
    ∃ i, (row s i).card = d ∧ ∀ j, j ≠ i → Facet K (row s j) := by
  obtain ⟨f, hf, hsf⟩ := enlarge hs
  have he := (pure_power hr f hf).trans hn
  obtain ⟨⟨i, v⟩, hv, hnv⟩ := exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsf, fun e => by rw [e, he] at hc; omega⟩)
  have heq : s = f.erase (i, v) := by
    have := card_erase_add_one hv
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨hsf, hnv⟩) (by omega)
  subst s
  refine ⟨i, ?_, ?_⟩
  · have ee : row (f.erase (i, v)) i = (row f i).erase v := by
      ext w
      simp
    rw [ee]
    have := card_erase_add_one (mem_row.mpr hv)
    have := hr _ (facet_rows.mp hf i)
    omega
  intro j hj
  have ee : row (f.erase (i, v)) j = row f j := by
    ext w
    simp [hj]
  rw [ee]
  exact facet_rows.mp hf j

omit [Fintype I] in
theorem rigid {i : I} (h : ∀ j, j ≠ i → Facet K (row s j))
    (ht : t ∈ power I K) (hst : s ⊆ t) (j : I) (hj : j ≠ i) : row t j = row s j :=
  (h j hj).2 _ (ht j) (rows_sub.mp hst j)

theorem at_most_two (hr : ∀ f, Facet K f → f.card = d + 1)
    (hb : BoundaryIncidence d K) (hn : Fintype.card I * (d + 1) = n + 1)
    (hs : s ∈ power I K) (hc : s.card = n) (f g h : Finset (I × V))
    (hf : Facet (power I K) f) (hg : Facet (power I K) g) (hh : Facet (power I K) h)
    (hsf : s ⊆ f) (hsg : s ⊆ g) (hsh : s ⊆ h) : f = g ∨ f = h ∨ g = h := by
  obtain ⟨i, hi, he⟩ := one_short hr hn hs hc
  have hu {a b} (ha : Facet (power I K) a) (hb' : Facet (power I K) b)
      (hsa : s ⊆ a) (hsb : s ⊆ b) (heq : row a i = row b i) : a = b := by
    apply rows_ext
    intro j
    by_cases hj : j = i
    · rwa [hj]
    rw [rigid he ha.1 hsa _ hj, rigid he hb'.1 hsb _ hj]
  rcases hb.1 _ (hs i) hi _ _ _ (facet_rows.mp hf i) (facet_rows.mp hg i)
    (facet_rows.mp hh i) (rows_sub.mp hsf i) (rows_sub.mp hsg i) (rows_sub.mp hsh i)
    with e | e | e
  · exact .inl (hu hf hg hsf hsg e)
  · exact .inr (.inl (hu hf hh hsf hsh e))
  exact .inr (.inr (hu hg hh hsg hsh e))

end TruthMines.Results.NonpartitionableSphere
