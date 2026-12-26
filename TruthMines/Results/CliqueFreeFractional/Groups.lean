module

public import TruthMines.Results.CliqueFreeFractional.Pivot

/-!
# Grouping vertices by the first of their tags
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

variable {ι : Type*} {F : V → Finset ι} {D : ℝ}

/-- Sample uniformly from the remaining tags, take all vertices carrying
that tag as one group, then recurse on the rest. No restriction is needed
on how many groups a vertex could have belonged to. -/
theorem by_tags (pos : 0 < D) (hp : 0 ≤ p)
    (live : ∀ x ∈ S, (F x).Nonempty)
    (size : ∀ x ∈ S, ∀ y ∈ S, (#(F x ∪ F y) : ℝ) ≤ D)
    (group : ∀ (i : ι) (U : Finset V), U ⊆ S → (∀ x ∈ U, i ∈ F x) →
      Achieves G U (fun _ => p)) :
    ∃ L : Law (Inside S), Tagged G S F D p L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sn : S.Nonempty
    · let R := S.biUnion F
      have sub (x : V) (hx : x ∈ S) : F x ⊆ R :=
        fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
      have rn : R.Nonempty := by
        obtain ⟨x,hx⟩ := sn
        exact (live x hx).mono (sub x hx)
      have step (i : ι) (hi : i ∈ R) :
          ∃ M : Law (Inside S), Thin G S p M ∧
            ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → M.E (allIn {x,y}) ≤ conditional F D p x y i := by
        let U := S.filter fun x => i ∈ F x
        have u : U ⊆ S := filter_subset _ _
        have un : U.Nonempty := by
          obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi
          exact ⟨x, mem_filter.mpr ⟨hx,he⟩⟩
        obtain ⟨L,eq⟩ := (group i U u (fun _ h => (mem_filter.mp h).2)).trim hp
        obtain ⟨M,tag⟩ := ih _ (sdiff_ssubset u un)
          (fun x hx => live x (sdiff_subset hx))
          (fun x hx y hy => size x (sdiff_subset hx) y (sdiff_subset hy))
          (fun j T hT => group j T (hT.trans sdiff_subset))
        have thin := Law.join_thin u hp eq tag.toThin
        refine ⟨_,thin,fun _ hx _ hy e => conditional_edge u ?_ thin tag hx hy e⟩
        exact fun _ h => mem_filter.trans (and_iff_right h)
      choose K thin edge using step
      refine ⟨Law.pool rn K, ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        exact Law.pool_eq (fun i hi => (thin i hi).single x hx)
      · intro A hA cl
        refine Law.pool_le (fun _ => p^#A) (fun i hi => (thin i hi).clique A hA cl) ?_
        rw [sum_const,nsmul_eq_mul,mul_comm]
      intro x hx y hy e
      exact Law.pool_le (conditional F D p x y)
        (fun i hi => edge i hi x hx y hy e)
        (conditional_sum (union_subset (sub x hx) (sub y hy)) (size x hx y hy) pos)
    rw [not_nonempty_iff_eq_empty.mp sn]
    refine ⟨Law.point ∅ (show Inside (∅ : Finset V) ∅ from Subset.rfl), ⟨by simp, ?_⟩,
      by simp⟩
    intro A hA _
    have az := subset_empty.mp hA
    simp [az,Law.point,allIn]

theorem singleton_law (small : #S ≤ 1) (hn : 0 ≤ p) (hp : p ≤ 1) :
    Achieves G S (fun _ => p) := by
  have indep : Independent G S S :=
    ⟨Subset.rfl, G.isIndepSet_iff.mpr fun _ hi _ hj ne => (ne
      (card_le_one.mp small _ hi _ hj)).elim⟩
  let L := Law.point S indep
  let M := Law.point ∅ (Independent.empty G S)
  refine ⟨L.mix M p hn hp, fun y hy => ?_⟩
  simp [Law.mix,L,M,Law.point,hit,hy]

/-- Using singleton groups needs no coloring assumption. -/
theorem simple_sample (G : SimpleGraph V) (S : Finset V) (hn : 0 ≤ p) (hp : p ≤ 1) :
    ∃ L : Law (Inside S), Thin G S p L := by
  obtain ⟨L,tag⟩ := by_tags (G := G) (S := S) (F := fun x => {x})
    (D := 2) (by norm_num) hn (by simp) (by
      intro x _ y _
      exact_mod_cast (card_union_le ({x} : Finset V) {y}).trans (by simp)) (by
      intro i U _ h
      apply singleton_law _ hn hp
      exact card_le_one.mpr fun a ha b hb =>
        (mem_singleton.mp (h a ha)).symm.trans (mem_singleton.mp (h b hb)))
  exact ⟨L,tag.toThin⟩

end TruthMines.Results.CliqueFreeFractional
