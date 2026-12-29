module
public import WCCResearch.DisjointBase

/-!
# An open envelope modulo meagre sets in any metrizable space

Local smallness implies global smallness by grouping exceptional sets
on disjoint levels. The ambient space need not be Lindelöf.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X : Type*} [MetricSpace X]

private theorem dense_open_on_pieces (q : ℚ) (U : X → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, Dense (U i)) :
    ∀ᶠ x in residual X, ∀ i, x ∈ piece q i → x ∈ U i := by
  let S := {x : X | ∀ i, x ∈ piece q i → x ∈ U i}
  apply mem_of_superset _ (interior_subset (s := S))
  apply residual_of_dense_open isOpen_interior
  apply dense_iff_inter_open.mpr
  intro V hV hv
  by_cases h : ∃ i, (V ∩ piece q i).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx,hxi⟩ := (hd i).inter_open_nonempty _ (hV.inter (piece_open q i)) hi
    refine ⟨x,hx.1,interior_maximal ?_ ((piece_open q i).inter (ho i)) ⟨hx.2,hxi⟩⟩
    intro y hy j hj
    rw [piece_unique hj hy.1]
    exact hy.2
  · obtain ⟨x,hx⟩ := hv
    refine ⟨x,hx,interior_maximal ?_ hV hx⟩
    intro y hy i hi
    exact (h ⟨i,y,hy,hi⟩).elim

theorem merge_on_pieces (q : ℚ) {s : X → Set X} (hs : ∀ i, s i ∈ residual X) :
    ∀ᶠ x in residual X, ∀ i, x ∈ piece q i → x ∈ s i := by
  choose U ho hd hc hsub using fun i => mem_residual_iff.mp (hs i)
  let I := fun i => ↥(U i)
  have hI (i) : Countable (I i) := hc i
  choose code inj using fun i => @Countable.exists_injective_nat (I i) (hI i)
  let W (n : ℕ) (i : X) := {x : X | ∀ j : I i, code i j = n → x ∈ j.val}
  have hW (n : ℕ) (i : X) : IsOpen (W n i) ∧ Dense (W n i) := by
    by_cases e : ∃ j : I i, code i j = n
    · obtain ⟨j,rfl⟩ := e
      have he : W (code i j) i = j.val := by
        ext x
        exact ⟨fun hx => hx j rfl,fun hx j' hj => (inj i hj).symm ▸ hx⟩
      rw [he]
      exact ⟨ho i _ j.property,hd i _ j.property⟩
    · have he : W n i = univ :=
        eq_univ_of_forall fun _ j hj => (e ⟨j,hj⟩).elim
      rw [he]
      exact ⟨isOpen_univ,dense_univ⟩
  have h : ∀ᶠ x in residual X, ∀ n : ℕ, ∀ i, x ∈ piece q i → x ∈ W n i :=
    eventually_countable_forall.mpr fun n =>
      dense_open_on_pieces q (W n) (fun i => (hW n i).1) (fun i => (hW n i).2)
  filter_upwards [h] with x hx
  intro i hi
  apply hsub i
  apply mem_sInter.mpr
  intro V hV
  let j : I i := ⟨V,hV⟩
  exact hx (code i j) i hi j rfl

def largeAt (S : Set X) : Set X :=
  {x | ∀ V : Set X, IsOpen V → x ∈ V → ¬IsMeagre (V ∩ S)}

theorem largeAt_closed (S : Set X) : IsClosed (largeAt S) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬∀ V : Set X, IsOpen V → x ∈ V → ¬IsMeagre (V ∩ S) at hx
  push Not at hx
  obtain ⟨V,hV,hx,hm⟩ := hx
  exact ⟨V,fun y hy h => h V hV hy hm,hV,hx⟩

theorem residual_largeAt (S : Set X) : ∀ᶠ x in residual X, x ∈ S → x ∈ largeAt S := by
  classical
  let F (q : ℚ) (i : X) := {x : X | IsMeagre (piece q i ∩ S) → x ∉ piece q i ∩ S}
  have hf (q : ℚ) (i : X) : F q i ∈ residual X := by
    by_cases h : IsMeagre (piece q i ∩ S)
    · exact mem_of_superset h (fun x hx _ => hx)
    · exact univ_mem' (fun _ hx => (h hx).elim)
  have h : ∀ᶠ x in residual X, ∀ q : ℚ, ∀ i, x ∈ piece q i → x ∈ F q i :=
    eventually_countable_forall.mpr fun q => merge_on_pieces q (hf q)
  filter_upwards [h] with x hx
  intro hS V hV hxV hM
  obtain ⟨q,i,hi,hsub⟩ := piece_basis hV hxV
  exact hx q i hi (hM.mono (inter_subset_inter hsub (Subset.refl S))) ⟨hi,hS⟩

theorem largeAt_le {S U : Set X} (hu : IsOpen U)
    (h : ∀ᶠ x in residual X, x ∈ S → x ∈ U) :
    ∀ᶠ x in residual X, x ∈ largeAt S → x ∈ U := by
  filter_upwards [closure_residualEq hu.isLocallyClosed] with x hx
  intro hs
  have hxc : x ∈ closure U := by
    by_contra hxc
    apply hs _ isClosed_closure.isOpen_compl hxc
    filter_upwards [h] with y hy
    exact fun hys => hys.1 (subset_closure (hy hys.2))
  exact hx ▸ hxc

theorem largeAt_baire (S : Set X) : BaireMeasurableSet (largeAt S) :=
  (largeAt_closed S).isOpen_compl.baireMeasurableSet.of_compl

theorem largeAt_le_baire {S U : Set X} (hu : BaireMeasurableSet U)
    (h : ∀ᶠ x in residual X, x ∈ S → x ∈ U) :
    ∀ᶠ x in residual X, x ∈ largeAt S → x ∈ U := by
  obtain ⟨V,hV,he⟩ := hu.residualEq_isOpen
  have hv : ∀ᶠ x in residual X, x ∈ S → x ∈ V := by
    filter_upwards [h,he] with x hx h'
    exact fun hs => h' ▸ hx hs
  filter_upwards [largeAt_le hV hv,he] with x hx h'
  exact fun hs => h' ▸ hx hs

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
