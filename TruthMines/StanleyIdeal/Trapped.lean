module

public import TruthMines.StanleyIdeal.Counting

/-!
# Finding a whole filter whose intervals stay inside

The added generators never lie together in a face. If every principal
filter in the complex had an interval reaching a nonface, the upper
endpoints would identify their intervals and hence the words.
-/

@[expose] public section

namespace TruthMines.StanleyIdeal

open Finset

open NonpartitionableBall
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {K : Set (Finset V)} [Fintype (Missing K)]

noncomputable def generators (K : Set (Finset V)) [Fintype (Missing K)] :=
  univ.image (piece (K := K))

theorem piece_generator (w : Word K) : piece w ∈ generators K :=
  mem_image_of_mem _ (mem_univ w)

theorem ambient_complex (hk : Complex K) : Complex (ambient K) := by
  constructor
  · have he : full (Prod.fst : Ground K → V) ∅ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact notMem_empty _ (mem_full.mp hv (v, none) rfl)
    change full Prod.fst (∅ : Finset (Ground K)) ∈ K
    rw [he]
    exact hk.1
  intro t ht u hu
  apply hk.2 _ ht
  intro v hv
  exact mem_full.mpr (fun z hz => hu (mem_full.mp hv z hz))

theorem one_word (hk : Complex K) {w z : Word K} {u : Finset (Ground K)}
    (hu : u ∈ ambient K) (hw : piece w ⊆ u) (hz : piece z ⊆ u) : w = z := by
  by_contra hn
  exact incompatible hk hn ((ambient_complex hk).2 _ hu _ (union_subset hw hz))

variable {P : Set (Finset (Ground K) × Finset (Ground K))}

theorem trapped (hk : Complex K) (hp : Partitions (ideal (ambient K) (generators K)) P) :
    ∃ w : Word K, ∀ p ∈ P, p.1 ∈ ambient K → piece w ⊆ p.1 → p.2 ∈ ambient K := by
  by_contra! h
  choose q hq hmem hsub hout using h
  let s : Word K → Missing K := fun w => ⟨full Prod.fst (q w).2, hout w⟩
  have he (w) : liftSet (label w) (s w).val = (q w).2 :=
    lift_full ((hsub w).trans (hp.1 _ (hq w)).2.2)
  apply too_few s
  intro w z e
  have htop : (q w).2 = (q z).2 := (he w).symm.trans (e.trans (he z))
  have hw := hp.1 _ (hq w)
  have hz := hp.1 _ (hq z)
  have hq' : q w = q z := (hp.2 _ hw.2.1).unique
    ⟨hq w, hw.2.2, Subset.rfl⟩ ⟨hq z, htop.symm ▸ hz.2.2, htop.subset⟩
  exact one_word hk (hmem w) (hsub w) (hq'.symm ▸ hsub z)

theorem below_piece (hk : Complex K) (hp : Partitions (ideal (ambient K) (generators K)) P)
    {w : Word K} {s : Finset V} (hs : s ∈ K)
    {p : Finset (Ground K) × Finset (Ground K)} (h : p ∈ P)
    (hl : p.1 ⊆ liftSet (label w) s) : p.1 ∈ ambient K ∧ piece w ⊆ p.1 := by
  have hm : liftSet (label w) s ∈ ambient K := by
    change full Prod.fst _ ∈ K
    rwa [full_lift]
  have hb := (ambient_complex hk).2 _ hm _ hl
  obtain ⟨g, hg, hg'⟩ := Or.resolve_left (hp.1 _ h).1 (not_not.mpr hb)
  obtain ⟨z, _, rfl⟩ := mem_image.mp hg
  have he : w = z := one_word hk hm (cut_subset (label w) s) (hg'.trans hl)
  exact ⟨hb, he.symm ▸ hg'⟩

end TruthMines.StanleyIdeal
