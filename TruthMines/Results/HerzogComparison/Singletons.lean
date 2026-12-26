module

public import TruthMines.Results.HerzogComparison.Frame
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# An upper bound from intervals covering singletons

The interval of a singleton can use the pair with another singleton
only if the other interval does not use it. Counting both orientations
of all the pairs used gives the needed upper bound.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open Finset Core.Combinatorics

variable {V : Type} [DecidableEq V] {X : Finset V}

omit [DecidableEq V] in
private theorem few_pairs (f : X → Finset V) (hs : ∀ i, f i ⊆ X)
    (hd : ∀ i j : X, j.val ∈ f i → i.val ∉ f j) (r : ℕ) (hr : X.card < 2 * r)
    (hne : 0 < X.card) : ∃ i, (f i).card < r := by
  by_contra! h
  have he (i : X) : Nonempty (Fin r ↪ ↥(f i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h i)
  let e (i : X) := Classical.choice (he i)
  let t (i : X) (j : Fin r) : X := ⟨(e i j).val, hs _ (e i j).property⟩
  have ti (i : X) : Function.Injective (t i) := by
    intro j k h
    exact (e i).injective (Subtype.ext (congrArg (fun x : X => x.val) h))
  have bad (i j : X) (u v : Fin r) (ha : i = t j v) (hb : t i u = j) : False := by
    have hu : (t i u).val ∈ f i := (e i u).property
    have hv : (t j v).val ∈ f j := (e j v).property
    exact hd i j (hb ▸ hu) (ha.symm ▸ hv)
  let code : X × Bool × Fin r → X × X
    | (i, false, j) => (i, t i j)
    | (i, true, j) => (t i j, i)
  have hc : Function.Injective code := by
    rintro ⟨i, _ | _, u⟩ ⟨j, _ | _, v⟩ he
    · obtain ⟨rfl, h'⟩ := Prod.mk.inj he
      rw [ti _ h']
    · obtain ⟨a,b⟩ := Prod.mk.inj he
      exact (bad i j u v a b).elim
    · obtain ⟨a,b⟩ := Prod.mk.inj he
      exact (bad i j u v b a).elim
    obtain ⟨h',rfl⟩ := Prod.mk.inj he
    rw [ti _ h']
  have hc' := Fintype.card_le_of_injective code hc
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin] at hc'
  exact (Nat.not_lt_of_ge hc') (Nat.mul_lt_mul_of_pos_left hr hne)

theorem singleton_bound {P : Set (Finset V × Finset V)} (hp : Partitions (positive X) P)
    {k : ℕ} (hx : X.card = 2 * k + 5) : ∃ p ∈ P, p.2.card ≤ k + 3 := by
  have mem (i : X) : {i.val} ∈ positive X :=
    ⟨singleton_subset_iff.mpr i.property, singleton_nonempty _⟩
  choose q hq huniq using fun i => hp.2 _ (mem i)
  let f (i : X) := (q i).2.erase i.val
  have hs (i : X) : f i ⊆ X := (erase_subset ..).trans (hp.1 _ (hq i).1).2.1.1
  have hd (i j : X) (hu : j.val ∈ f i) (hv : i.val ∈ f j) : False := by
    have hi := hq i
    have hj := hq j
    have hpair : {i.val, j.val} ∈ positive X :=
      ⟨insert_subset_iff.mpr ⟨i.property, singleton_subset_iff.mpr j.property⟩, insert_nonempty ..⟩
    have e : q i = q j := (hp.2 _ hpair).unique
      ⟨hi.1, hi.2.1.trans (singleton_subset_iff.mpr (mem_insert_self ..)),
        insert_subset_iff.mpr ⟨singleton_subset_iff.mp hi.2.2,
          singleton_subset_iff.mpr (mem_erase.mp hu).2⟩⟩
      ⟨hj.1, hj.2.1.trans (subset_insert ..),
        insert_subset_iff.mpr ⟨(mem_erase.mp hv).2,hj.2.2⟩⟩
    obtain ⟨x, h⟩ := (hp.1 _ hi.1).1.2
    exact (mem_erase.mp hu).1 ((mem_singleton.mp (hj.2.1 (e ▸ h))).symm.trans
      (mem_singleton.mp (hi.2.1 h)))
  obtain ⟨i, hi⟩ := few_pairs f hs hd (k+3) (by omega) (by omega)
  unfold f at hi
  rw [card_erase_of_mem (singleton_subset_iff.mp (hq i).2.2)] at hi
  exact ⟨q i, (hq i).1, by omega⟩

end TruthMines.Results.HerzogComparison
