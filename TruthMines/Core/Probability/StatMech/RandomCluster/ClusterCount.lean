module

public import Mathlib.Data.Set.Card
public import TruthMines.Core.Probability.StatMech.Percolation.Basic

/-!
# The number of open clusters which meet a finite set

For a finite set `Λ` of vertices, `clusterCount G Λ ω` is the number of open clusters of `ω` which
meet `Λ`. Opening one more edge between points of `Λ` lowers it by one if the edge joins two
different clusters, and does not change it otherwise (`clusterCount_eq_insert_add`). An edge which
joins two clusters of a configuration also joins two clusters of every smaller one. This gives the
three facts on which the random-cluster measures depend, for a finite set `D` of edges with
endpoints in `Λ`:

* `clusterCount_union_le` and `clusterCount_le_union_add`: opening `D` lowers the number by at least
  `0` and at most `|D|`;
* `clusterCount_add_union_le`: opening `D` lowers the number of clusters of a larger configuration
  by less (supermodularity);
* `clusterCount_add_union_eq`: the decrease does not depend on `Λ`.

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Section 3.2 and Theorem 3.8.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {V : Type*} {G : SimpleGraph V} {ω ω' : Set (Sym2 V)} {Λ Λ' : Set V} {x y z : V}

/-! ## Clusters after opening an edge -/

/-- Opening an edge inside a cluster changes no cluster. -/
theorem cluster_insert_of_mem (h : y ∈ cluster G ω x) (z : V) :
    cluster G (insert s(x, y) ω) z = cluster G ω z := by
  refine (cluster_subset (self_mem_cluster ω z) fun a _ ha b hab ho ↦ ?_).antisymm
    (cluster_mono (Set.subset_insert _ _) z)
  rcases ho with ho | ho
  · rcases Sym2.eq_iff.1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_cluster_trans ha h
    · exact mem_cluster_trans ha (mem_cluster_comm.1 h)
  · exact mem_cluster_of_adj ha hab ho

/-- Opening an edge between two clusters joins them. -/
theorem cluster_insert_of_mem_union (hxy : G.Adj x y) (hz : z ∈ cluster G ω x ∪ cluster G ω y) :
    cluster G (insert s(x, y) ω) z = cluster G ω x ∪ cluster G ω y := by
  have hmono := cluster_mono (G := G) (Set.subset_insert s(x, y) ω)
  have hy : y ∈ cluster G (insert s(x, y) ω) x :=
    mem_cluster_of_adj (self_mem_cluster _ x) hxy (Set.mem_insert _ _)
  have hsub : cluster G ω x ∪ cluster G ω y ⊆ cluster G (insert s(x, y) ω) x :=
    Set.union_subset (hmono x) fun a ha ↦ mem_cluster_trans hy (hmono y ha)
  rw [cluster_eq_of_mem (hsub hz)]
  exact cluster_insert_subset.antisymm hsub

/-- Opening an edge does not change the other clusters. -/
theorem cluster_insert_of_notMem_union (hz : z ∉ cluster G ω x ∪ cluster G ω y) :
    cluster G (insert s(x, y) ω) z = cluster G ω z := by
  refine cluster_congr fun a ha b _ ↦ ⟨fun h ↦ .inr h, fun h ↦ h.resolve_left fun h ↦ hz ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl (mem_cluster_comm.1 ha)
  · exact .inr (mem_cluster_comm.1 ha)

variable (G) in
/-- The edge `e` of `G` joins two different open clusters of `ω`. -/
def JoinsClusters (ω : Set (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ G.Adj x y ∧ y ∉ cluster G ω x

theorem JoinsClusters.anti {e : Sym2 V} (h : JoinsClusters G ω' e) (hω : ω ⊆ ω') :
    JoinsClusters G ω e :=
  let ⟨x, y, he, hxy, hy⟩ := h
  ⟨x, y, he, hxy, fun h ↦ hy (cluster_mono hω x h)⟩

/-! ## The number of clusters -/

variable (G) in
/-- The number of open clusters which meet the finite set `Λ`. -/
noncomputable def clusterCount (Λ : Set V) (ω : Set (Sym2 V)) : ℕ := (cluster G ω '' Λ).ncard

open Classical in
/-- Opening an edge with endpoints in `Λ` lowers the number of clusters by one exactly if the edge
joins two clusters. -/
theorem clusterCount_eq_insert_add (hΛ : Λ.Finite) {e : Sym2 V} (he : ∀ x ∈ e, x ∈ Λ)
    (ω : Set (Sym2 V)) : clusterCount G Λ ω =
      clusterCount G Λ (insert e ω) + if JoinsClusters G ω e then 1 else 0 := by
  induction e with | _ x y
  have hx : x ∈ Λ := he x (by simp)
  have hy : y ∈ Λ := he y (by simp)
  by_cases hj : JoinsClusters G ω s(x, y)
  · have ⟨hxy, hyx⟩ : G.Adj x y ∧ y ∉ cluster G ω x := by
      obtain ⟨a, b, hab, h, hb⟩ := hj
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h, hb⟩
      · exact ⟨h.symm, fun h ↦ hb (mem_cluster_comm.1 h)⟩
    let R := (cluster G ω '' Λ) \ {cluster G ω x, cluster G ω y}
    have hR : R.Finite := (hΛ.image _).sdiff
    have hne : cluster G ω x ≠ cluster G ω y := fun h ↦ hyx (h ▸ self_mem_cluster ω y)
    have h₁ : cluster G ω '' Λ = insert (cluster G ω x) (insert (cluster G ω y) R) := by
      ext C
      simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or]
      constructor
      · tauto
      · rintro (rfl | rfl | h)
        exacts [⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, h.1]
    have h₂ : cluster G (insert s(x, y) ω) '' Λ =
        insert (cluster G ω x ∪ cluster G ω y) R := by
      ext C
      simp only [R, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or,
        Set.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases hzu : z ∈ cluster G ω x ∪ cluster G ω y
        · exact .inl (cluster_insert_of_mem_union hxy hzu)
        · rw [cluster_insert_of_notMem_union hzu]
          exact .inr ⟨⟨z, hz, rfl⟩, fun h ↦ hzu (.inl (h ▸ self_mem_cluster ω z)),
            fun h ↦ hzu (.inr (h ▸ self_mem_cluster ω z))⟩
      · rintro (rfl | ⟨⟨z, hz, rfl⟩, h₁, h₂⟩)
        · exact ⟨x, hx, cluster_insert_of_mem_union hxy (.inl (self_mem_cluster ω x))⟩
        · refine ⟨z, hz, cluster_insert_of_notMem_union ?_⟩
          rintro (h | h)
          exacts [h₁ (cluster_eq_of_mem h), h₂ (cluster_eq_of_mem h)]
    have h₃ : cluster G ω x ∪ cluster G ω y ∉ R := by
      rintro ⟨⟨z, -, hz⟩, h⟩
      have : x ∈ cluster G ω z := hz ▸ .inl (self_mem_cluster ω x)
      exact h (.inl (hz ▸ (cluster_eq_of_mem this).symm))
    rw [ite_eq_left hj, clusterCount, clusterCount, h₁, h₂, Set.ncard_insert_of_notMem h₃ hR,
      Set.ncard_insert_of_notMem (by simp [R, hne]) (hR.insert _),
      Set.ncard_insert_of_notMem (by simp [R]) hR]
  · rw [ite_eq_right hj, add_zero, clusterCount, clusterCount]
    congr 1
    refine Set.image_congr fun z _ ↦ ?_
    by_cases hxy : G.Adj x y
    · refine (cluster_insert_of_mem ?_ z).symm
      by_contra h
      exact hj ⟨x, y, rfl, hxy, h⟩
    · refine cluster_congr fun a _ b hab ↦ ⟨fun h ↦ h.resolve_left fun h ↦ hxy ?_, fun h ↦ .inr h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hab, hab.symm]

/-! ## Opening a finite set of edges -/

section Union

variable {D : Finset (Sym2 V)}

private theorem union_insert_eq [DecidableEq (Sym2 V)] (ω : Set (Sym2 V)) (e : Sym2 V) :
    ω ∪ (insert e D : Finset (Sym2 V)) = insert e (ω ∪ D) := by
  rw [Finset.coe_insert, Set.union_insert]

theorem clusterCount_union_le (hΛ : Λ.Finite) (hD : ∀ e ∈ D, ∀ x ∈ e, x ∈ Λ) (ω : Set (Sym2 V)) :
    clusterCount G Λ (ω ∪ D) ≤ clusterCount G Λ ω := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    have h := clusterCount_eq_insert_add (G := G) hΛ (hD e (Finset.mem_insert_self e D)) (ω ∪ D)
    have := ih fun e he ↦ hD e (Finset.mem_insert_of_mem he)
    rw [union_insert_eq]
    omega

theorem clusterCount_le_union_add (hΛ : Λ.Finite) (hD : ∀ e ∈ D, ∀ x ∈ e, x ∈ Λ)
    (ω : Set (Sym2 V)) : clusterCount G Λ ω ≤ clusterCount G Λ (ω ∪ D) + D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    have h := clusterCount_eq_insert_add (G := G) hΛ (hD e (Finset.mem_insert_self e D)) (ω ∪ D)
    have := ih fun e he ↦ hD e (Finset.mem_insert_of_mem he)
    rw [union_insert_eq, Finset.card_insert_of_notMem he]
    split_ifs at h <;> omega

/-- **Supermodularity of the number of clusters.** Opening `D` lowers the number of clusters of a
larger configuration by less. -/
theorem clusterCount_add_union_le (hΛ : Λ.Finite) (hD : ∀ e ∈ D, ∀ x ∈ e, x ∈ Λ) (hω : ω ⊆ ω') :
    clusterCount G Λ ω' + clusterCount G Λ (ω ∪ D) ≤
      clusterCount G Λ (ω' ∪ D) + clusterCount G Λ ω := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D _ ih =>
    have he := hD e (Finset.mem_insert_self e D)
    have h₁ := clusterCount_eq_insert_add (G := G) hΛ he (ω ∪ D)
    have h₂ := clusterCount_eq_insert_add (G := G) hΛ he (ω' ∪ D)
    have h₃ := ih fun e he ↦ hD e (Finset.mem_insert_of_mem he)
    have h₄ (h : JoinsClusters G (ω' ∪ D) e) : JoinsClusters G (ω ∪ D) e :=
      h.anti (Set.union_subset_union_left _ hω)
    rw [union_insert_eq, union_insert_eq]
    split_ifs at h₁ h₂ <;> first | omega | exact absurd (h₄ ‹_›) ‹_›

/-- The effect of opening `D` on the number of clusters does not depend on the finite set `Λ` which
contains the endpoints of `D`. -/
theorem clusterCount_add_union_eq (hΛ : Λ.Finite) (hΛ' : Λ'.Finite)
    (hD : ∀ e ∈ D, ∀ x ∈ e, x ∈ Λ) (hD' : ∀ e ∈ D, ∀ x ∈ e, x ∈ Λ') (ω : Set (Sym2 V)) :
    clusterCount G Λ ω + clusterCount G Λ' (ω ∪ D) =
      clusterCount G Λ' ω + clusterCount G Λ (ω ∪ D) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [add_comm]
  | insert e D _ ih =>
    have h₁ := clusterCount_eq_insert_add (G := G) hΛ (hD e (Finset.mem_insert_self e D)) (ω ∪ D)
    have h₂ := clusterCount_eq_insert_add (G := G) hΛ' (hD' e (Finset.mem_insert_self e D)) (ω ∪ D)
    have h₃ := ih (fun e he ↦ hD e (Finset.mem_insert_of_mem he))
      fun e he ↦ hD' e (Finset.mem_insert_of_mem he)
    rw [union_insert_eq]
    omega

end Union

end TruthMines.Core.Probability.StatMech
