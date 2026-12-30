module
public import WCCResearch.TerminalContinuity

/-!
# Countable reversible graph changes and relative open tests

For each resolution one can use a separate graph change which is
arbitrarily small at the datum. The changes act on data, and are
required to give open partial homeomorphisms.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open TopologicalSpace

variable {X I : Type*} [TopologicalSpace X] {G : Set X}

/-- One local reversible operation preserves a residual requirement. -/
theorem changed_residual (e : OpenPartialHomeomorph X X) (hg : G ∈ residual X) :
    ∀ᶠ x in residual X, x ∈ e.source → e x ∈ G := by
  let S := e.source.domRestrict e ⁻¹' G
  have hs : S ∈ residual e.source :=
    tendsto_residual_of_isOpenMap e.isOpenEmbedding_restrict.continuous
      e.isOpenEmbedding_restrict.isOpenMap hg
  have ht : IsMeagre Sᶜ := by
    unfold IsMeagre
    rwa [compl_compl]
  have h' : (Subtype.val '' Sᶜ)ᶜ ∈ residual X := ht.image_val
  filter_upwards [h'] with x hx he
  by_contra h
  exact hx ⟨⟨x,he⟩,h,rfl⟩

/-- Any prescribed countable repertoire can be used simultaneously. -/
theorem all_changes [Countable I] (e : I → OpenPartialHomeomorph X X)
    (hg : G ∈ residual X) :
    ∀ᶠ x in residual X, x ∈ G ∧ ∀ i, x ∈ (e i).source → e i x ∈ G :=
  inter_mem hg (eventually_countable_forall.mpr fun i => changed_residual (e i) hg)

/-- The good centers need not be the whole space. Relative openness
of the successful tests there suffices. -/
theorem residual_by_changes [Countable I] [BaireSpace X]
    (e : I → OpenPartialHomeomorph X X) (A : ℕ → Set X) (hg : G ∈ residual X)
    (ho : ∀ n, ∀ x ∈ G, x ∈ A n →
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ G ⊆ A n)
    (hc : ∀ n, ∀ x ∈ G, ∀ U, IsOpen U → x ∈ U →
      ∃ i, x ∈ (e i).source ∧ e i x ∈ U ∩ A n) :
    ∀ᶠ x in residual X, x ∈ G ∧ ∀ n, x ∈ A n := by
  have ht : ∀ n, interior (Gᶜ ∪ A n) ∈ residual X := by
    intro n
    apply residual_of_dense_open isOpen_interior
    apply dense_iff_inter_open.mpr
    intro U hu hn
    obtain ⟨x,hx,hg',hall⟩ := (dense_of_mem_residual (all_changes e hg)).inter_open_nonempty
      U hu hn
    obtain ⟨i,hi,hiu,hia⟩ := hc n x hg' U hu hx
    obtain ⟨V,hv,hiv,hsub⟩ := ho n _ (hall i hi) hia
    refine ⟨e i x,hiu,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset (hv.mem_nhds hiv)
    intro z hz
    exact or_iff_not_imp_left.mpr fun h => hsub ⟨hz,not_not.mp h⟩
  have h : ∀ᶠ x in residual X, ∀ n, x ∈ interior (Gᶜ ∪ A n) :=
    eventually_countable_forall.mpr ht
  filter_upwards [hg,h] with x hx ha
  refine ⟨hx,fun n => ?_⟩
  exact (interior_subset (ha n)).resolve_left (fun hn => hn hx)


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
