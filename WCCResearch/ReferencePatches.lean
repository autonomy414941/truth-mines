module
public import WCCResearch.PolishWitness

/-!
# Open data patches for coherently refining the reference

A countable family of open patches and countably many density tests suffice.
The trial at every finite length can be checked on any fixed dense pool of
centers. The limiting reference remains common to all lengths.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {M Y : Type*} [TopologicalSpace M] [MetricSpace Y]
    {D : Set M} {b : ℕ → Set Y} {U : ℕ → Set (M × Y)}

def meetsAll (U : ℕ → Set (M × Y)) : Set M := {x | ∃ y, ∀ n, (x,y) ∈ U n}

def OpenPatches (D : Set M) (b : ℕ → Set Y) (U : ℕ → Set (M × Y)) : Prop :=
  ∃ O : ℕ → Set M, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
    ∀ n i, O i ⊆ closure (D ∩ moves O (U n) b n i)

theorem moves_open {O : ℕ → Set M} (ho : ∀ i, IsOpen (O i)) (n i : ℕ) :
    IsOpen (moves O (U n) b n i) :=
  isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_interior.inter (ho j)

theorem meetsAll_baire [MetrizableSpace M] [CompleteSpace Y]
    [SecondCountableTopology Y] (hu : ∀ n, IsOpen (U n)) :
    BaireMeasurableSet (meetsAll U) := by
  have h : IsGδ (⋂ n, U n) := isGδ_iff_eq_iInter_nat.mpr ⟨U,hu,rfl⟩
  have e : meetsAll U = {x : M | ∃ y : Y, (x,y) ∈ ⋂ n, U n} := by
    ext x
    simp [meetsAll]
  rw [e]
  exact projection_gdelta h

theorem meetsAll_where [CompleteSpace Y] {O : ℕ → Set M}
    (ho : ∀ i, IsOpen (O i))
    (hr : ∀ n i, O i ⊆ closure (D ∩ moves O (U n) b n i)) :
    ∀ᶠ x in residual M, x ∈ ⋃ i, O i → x ∈ meetsAll U := by
  have next (n i : ℕ) : ∀ᶠ x in residual M, x ∈ O i → x ∈ moves O (U n) b n i := by
    let G := (closure (O i))ᶜ ∪ moves O (U n) b n i
    have hg : Dense G := by
      intro x
      by_cases hx : x ∈ closure (O i)
      · have sub : O i ⊆ closure G :=
          (hr n i).trans (closure_mono (inter_subset_right.trans subset_union_right))
        exact closure_minimal sub isClosed_closure hx
      · exact subset_closure (Or.inl hx)
    filter_upwards [residual_of_dense_open (isClosed_closure.isOpen_compl.union
      (moves_open ho n i)) hg] with x hx
    exact fun hi => hx.resolve_left (fun h' => h' (subset_closure hi))
  have hall : ∀ᶠ x in residual M, ∀ n i, x ∈ O i → x ∈ moves O (U n) b n i :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr (next n)
  filter_upwards [hall] with x hx
  exact fun h => make_witness hx h

theorem meetsAll_of_patches [CompleteSpace Y]
    (h : OpenPatches D b U) : meetsAll U ∈ residual M := by
  obtain ⟨O,ho,hd,hr⟩ := h
  filter_upwards [meetsAll_where ho hr, residual_of_dense_open (isOpen_iUnion ho) hd] with x hx hx'
  exact hx hx'

theorem residual_interior {S : Set M} (hs : IsClosed S) :
    ∀ᶠ x in residual M, x ∈ S → x ∈ interior S := by
  have hd : Dense (Sᶜ ∪ interior S) := by
    apply dense_iff_inter_open.mpr
    intro V hv hn
    by_cases h : V ⊆ S
    · obtain ⟨x,hx⟩ := hn
      exact ⟨x,hx,Or.inr (interior_maximal h hv hx)⟩
    · obtain ⟨x,hx,hx'⟩ := not_subset.mp h
      exact ⟨x,hx,Or.inl hx'⟩
  filter_upwards [residual_of_dense_open (hs.isOpen_compl.union isOpen_interior) hd]
    with x hx
  exact fun h => hx.resolve_left (fun h' => h' h)

theorem subset_closure_of_residual [BaireSpace M] {V W : Set M}
    (hv : IsOpen V) (h : ∀ᶠ x in residual M, x ∈ V → x ∈ W) :
    V ⊆ closure W := by
  intro x hx
  apply mem_closure_iff.mpr
  intro T ht hxt
  obtain ⟨z,⟨hzt,hzv⟩,hz⟩ :=
    (dense_of_mem_residual h).inter_open_nonempty _ (ht.inter hv) ⟨x,hxt,hx⟩
  exact ⟨z,hzt,hz hzv⟩

theorem patches_of_meetsAll [BaireSpace M] [MetrizableSpace M]
    (hD : Dense D) (hb : IsTopologicalBasis (range b)) (hu : ∀ n, IsOpen (U n))
    (h : meetsAll U ∈ residual M) : OpenPatches D b U := by
  let _ := metrizableSpaceMetric M
  let A := ⋂ n, U n
  let Z := fun i => largeAt (proj A (b i))
  let O := fun i => interior (Z i)
  have ho (i) : IsOpen (O i) := isOpen_interior
  have hO : ∀ᶠ x in residual M, ∀ i, x ∈ Z i → x ∈ O i :=
    eventually_countable_forall.mpr fun i => residual_interior (largeAt_closed _)
  refine ⟨O,ho,?_,?_⟩
  · have hz : ∀ᶠ x in residual M, ∀ i, x ∈ proj A (b i) → x ∈ Z i :=
      eventually_countable_forall.mpr fun i => residual_largeAt _
    apply dense_of_mem_residual
    filter_upwards [h,hz,hO] with x hx hxz hxo
    obtain ⟨y,hy⟩ := hx
    obtain ⟨_,⟨i,rfl⟩,hyi,_⟩ := hb.exists_subset_of_mem_open (mem_univ y) isOpen_univ
    exact mem_iUnion.mpr ⟨i,hxo i (hxz i ⟨y,hyi,mem_iInter.mpr hy⟩)⟩
  · intro n i
    have he : ∀ᶠ x in residual M, x ∈ O i → x ∈ moves O (U n) b n i := by
      have hn : A ⊆ U n := iInter_subset _ n
      filter_upwards [hO,eventually_refine hb (hu n) hn n i] with x hxo hxr
      intro hxi
      obtain ⟨j,hj,hx,hz⟩ := mem_iUnion₂.mp (hxr (interior_subset hxi))
      exact mem_iUnion₂.mpr ⟨j,hj,hx,hxo j hz⟩
    apply (subset_closure_of_residual (ho i) he).trans
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply mem_closure_iff.mpr
    intro V hv hvx
    obtain ⟨z,⟨hzv,hzm⟩,hzd⟩ :=
      hD.inter_open_nonempty _ (hv.inter (moves_open ho n i)) ⟨x,hvx,hx⟩
    exact ⟨z,hzv,hzd,hzm⟩

theorem patches_iff [BaireSpace M] [MetrizableSpace M] [CompleteSpace Y]
    (hD : Dense D) (hb : IsTopologicalBasis (range b)) (hu : ∀ n, IsOpen (U n)) :
    OpenPatches D b U ↔ meetsAll U ∈ residual M :=
  ⟨meetsAll_of_patches, patches_of_meetsAll hD hb hu⟩

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
