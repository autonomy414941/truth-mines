module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Baire.Lemmas

public section

open Set

namespace TruthMines.PlaneBaire

variable {X : Type*} [TopologicalSpace X]

/-- The interiors of a finite closed cover have dense union. -/
theorem dense_iUnion_interior_closed_cover {ι : Type*} [Fintype ι]
    {F : ι → Set X} (hclosed : ∀ i, IsClosed (F i))
    (hcover : ⋃ i, F i = univ) : Dense (⋃ i, interior (F i)) := by
  classical
  rw [dense_iff_inter_open]
  intro W hW hw
  by_contra hmiss
  have avoid : ∀ s : Finset ι,
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ ∀ i ∈ s, Disjoint V (F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W, hW, hw, Subset.rfl, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨V, hV, hne, hvw, havoid⟩ := ih
      have hdiff : (V \ F i).Nonempty := by
        by_contra hz
        have hsub : V ⊆ F i := by
          intro x hx
          by_contra! hnx
          exact hz ⟨x, hx, hnx⟩
        obtain ⟨x, hx⟩ := hne
        exact hmiss ⟨x, hvw hx, mem_iUnion.2 ⟨i, interior_maximal hsub hV hx⟩⟩
      refine ⟨V \ F i, hV.sdiff (hclosed i), hdiff, (sdiff_subset.trans hvw), ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact disjoint_sdiff_left
      · exact (havoid j hj).mono_left sdiff_subset
  obtain ⟨V, -, ⟨x, hx⟩, -, hV⟩ := avoid Finset.univ
  have hxu : x ∈ ⋃ i, F i := by rw [hcover]; exact mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxu
  exact (Set.disjoint_left.1 (hV i (Finset.mem_univ i))) hx hi

/-- Open candidate regions retain a dense union after finite colour priority. -/
theorem dense_disjoint_open_refinement {ι : Type*} [Fintype ι] [LinearOrder ι]
    {U : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (hdense : Dense (⋃ i, U i)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧ (∀ i, O i ⊆ U i) ∧
      (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧ Dense (⋃ i, O i) := by
  classical
  let O (i : ι) := U i \ ⋃ j : {j : ι // j < i}, closure (U j)
  have hopenO (i : ι) : IsOpen (O i) :=
    (hopen i).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hsub (i : ι) : O i ⊆ U i := sdiff_subset
  have auxiliary {i j : ι} (hij : i < j) : Disjoint (O i) (O j) := by
    apply Set.disjoint_left.2
    intro x hxi hxj
    exact hxj.2 (mem_iUnion.2 ⟨⟨i, hij⟩, subset_closure (hsub i hxi)⟩)
  refine ⟨O, hopenO, hsub, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hr
    · exact auxiliary hl
    · exact (auxiliary hr).symm
  · have hs : ∀ i, U i ⊆ closure (⋃ j, O j) := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        intro x hx
        by_cases he : x ∈ ⋃ j : {j : ι // j < i}, closure (U j)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 he
          have hh := closure_mono (ih j j.property) hj
          rwa [closure_closure] at hh
        · exact subset_closure (mem_iUnion.2 ⟨i, hx, he⟩)
    rw [dense_iff_closure_eq] at hdense ⊢
    exact univ_subset_iff.1 (hdense ▸ closure_minimal (iUnion_subset hs) isClosed_closure)

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [SeparatelyContinuousAdd E]

/-- Palette candidates obtained from a closed cover and forbidden displacements. -/
def safeCenters (K : Set E) (F : Set E) : Set E :=
  {x | ∀ u ∈ K, x + u ∉ interior F}

theorem isClosed_safeCenters (K : Set E) (F : Set E) : IsClosed (safeCenters K F) := by
  have h : safeCenters K F = ⋂ u : K, (fun x : E => x + (u : E)) ⁻¹' (interior F)ᶜ := by
    ext x
    simp [safeCenters]
  rw [h]
  exact isClosed_iInter fun _ => isOpen_interior.isClosed_compl.preimage (continuous_add_const _)

/-- Topological assembly of a dense proper open model from the support safety cover. -/
theorem dense_open_model_of_support_cover {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : Set E) (F : ι → Set E) (hclosed : ∀ i, IsClosed (F i))
    (hcover : ⋃ i, F i ∩ safeCenters K (F i) = univ) :
    ∃ O : ι → Set E, (∀ i, IsOpen (O i)) ∧
      (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧ Dense (⋃ i, O i) ∧
      (∀ i, ∀ x ∈ O i, ∀ u ∈ K, x + u ∉ O i) := by
  let U (i : ι) := interior (F i ∩ safeCenters K (F i))
  have hdense : Dense (⋃ i, U i) :=
    dense_iUnion_interior_closed_cover (fun i => (hclosed i).inter (isClosed_safeCenters _ _))
      hcover
  obtain ⟨O, hO, hsub, hdis, hden⟩ :=
    dense_disjoint_open_refinement (fun _ => isOpen_interior) hdense
  refine ⟨O, hO, hdis, hden, ?_⟩
  intro i x hx u hu hxu
  have hxs : x ∈ safeCenters K (F i) := (interior_subset (hsub i hx)).2
  exact hxs u hu (interior_mono inter_subset_left (hsub i hxu))

end TruthMines.PlaneBaire
