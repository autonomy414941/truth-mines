module
public import WCCResearch.DataBaire

/-!
# A category alternative for countable families of finite open tests

No separability is assumed. The sets of successful trials can be any open sets.
The obstruction can be made uniform on a subpatch for every requested finite list.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

namespace OpenTests

variable {X : Type} [TopologicalSpace X] (F : ℕ → ℕ → Set X)

/-- For a fixed reference, the largest open set where every finite trial is dense. -/
def zone (i : ℕ) : Set X := interior (⋂ n : ℕ, closure (F i n))

def covered : Set X := ⋃ i : ℕ, zone F i

def success : Set X := {x | ∃ i : ℕ, ∀ n : ℕ, x ∈ F i n}

theorem zone_open (i : ℕ) : IsOpen (zone F i) := isOpen_interior

theorem covered_open : IsOpen (covered F) := isOpen_iUnion (zone_open F)

theorem zone_max {U : Set X} (hu : IsOpen U) (i : ℕ) :
    U ⊆ zone F i ↔ ∀ n, U ⊆ closure (F i n) := by
  rw [zone, hu.subset_interior_iff]
  exact ⟨fun h n _ hx => mem_iInter.mp (h hx) n,subset_iInter⟩

theorem zone_closure (i n : ℕ) : closure (zone F i) ⊆ closure (F i n) :=
  closure_minimal ((zone_max F (zone_open F i) i).mp Subset.rfl n) isClosed_closure

theorem dense_extension (i n : ℕ) : Dense ((closure (zone F i))ᶜ ∪ F i n) := by
  intro x
  by_cases h : x ∈ closure (zone F i)
  · exact closure_mono subset_union_right (zone_closure F i n h)
  · exact subset_closure (Or.inl h)

theorem residual_success (ho : ∀ i n, IsOpen (F i n)) (hd : Dense (covered F)) :
    success F ∈ residual X := by
  have h : ∀ᶠ x in residual X, ∀ i n, x ∈ (closure (zone F i))ᶜ ∪ F i n := by
    apply eventually_countable_forall.mpr
    intro i
    apply eventually_countable_forall.mpr
    intro n
    exact residual_of_dense_open (isClosed_closure.isOpen_compl.union (ho i n))
      (dense_extension F i n)
  have hg : covered F ∈ residual X := residual_of_dense_open (covered_open F) hd
  refine mem_of_superset (inter_mem hg h) ?_
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ⟨i,fun n => (hx' i n).resolve_left (fun hn => hn (subset_closure hi))⟩

theorem outside_dense (i : ℕ) :
    Dense (zone F i ∪ (⋂ n : ℕ, closure (F i n))ᶜ) := by
  rw [dense_iff_inter_open]
  intro U hu hne
  by_cases h : U ⊆ ⋂ n : ℕ, closure (F i n)
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,Or.inl (interior_maximal h hu hx)⟩
  · obtain ⟨x,hx,hy⟩ := not_subset.mp h
    exact ⟨x,hx,Or.inr hy⟩

theorem dense_covered [BaireSpace X] (hr : success F ∈ residual X) :
    Dense (covered F) := by
  have h : ∀ᶠ x in residual X, ∀ i, x ∈ zone F i ∪ (⋂ n : ℕ, closure (F i n))ᶜ := by
    apply eventually_countable_forall.mpr
    intro i
    exact residual_of_dense_open ((zone_open F i).union
      (isClosed_iInter fun _ => isClosed_closure).isOpen_compl) (outside_dense F i)
  apply dense_of_mem_residual
  refine mem_of_superset (inter_mem hr h) ?_
  rintro x ⟨⟨i,hx⟩,hy⟩
  exact mem_iUnion.mpr ⟨i,(hy i).resolve_right
    (fun hn => hn (mem_iInter.mpr fun n => subset_closure (hx n)))⟩

theorem success_iff [BaireSpace X] (ho : ∀ i n, IsOpen (F i n)) :
    success F ∈ residual X ↔ Dense (covered F) :=
  ⟨dense_covered F, residual_success F ho⟩

/-- On the open complement of the closure of the covered region, any specified
reference admits a uniform finite obstruction after shrinking any challenge. -/
theorem missing_one {U : Set X} (hu : IsOpen U) (hne : U.Nonempty)
    (hd : U ⊆ (closure (covered F))ᶜ) (i : ℕ) :
    ∃ (V : Set X) (n : ℕ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ (closure (F i n))ᶜ := by
  have hn : ¬ ∀ n, U ⊆ closure (F i n) := by
    intro h
    obtain ⟨x,hx⟩ := hne
    exact hd hx (subset_closure (mem_iUnion.mpr ⟨i,(zone_max F hu i).mpr h hx⟩))
  obtain ⟨n,hn⟩ := not_forall.mp hn
  obtain ⟨x,hx,hf⟩ := not_subset.mp hn
  exact ⟨U ∩ (closure (F i n))ᶜ,n,hu.inter isClosed_closure.isOpen_compl,
    ⟨x,hx,hf⟩,inter_subset_left,inter_subset_right⟩

def obstructed (O : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ O → ∀ s : Finset ℕ,
    ∃ (V : Set X) (n : ℕ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ i ∈ s, ∀ k ≥ n, V ⊆ (closure (F i k))ᶜ

theorem many_missing (ha : ∀ i, Antitone (F i)) :
    obstructed F (closure (covered F))ᶜ := by
  intro U hu hne hd s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨U,0,hu,hne,Subset.rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨W,n,hw,hwe,hwu,hmiss⟩ := ih
    obtain ⟨V,m,hv,hve,hvw,hm⟩ := missing_one F hw hwe (hwu.trans hd) i
    refine ⟨V,max n m,hv,hve,hvw.trans hwu,?_⟩
    intro j hj k hk
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm.trans (compl_subset_compl.mpr
        (closure_mono (ha _ ((le_max_right _ _).trans hk))))
    · exact hvw.trans (hmiss j hj k ((le_max_left _ _).trans hk))

theorem obstruction (ho : ∀ i n, IsOpen (F i n)) (ha : ∀ i, Antitone (F i))
    (hn : success F ∉ residual X) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ obstructed F O := by
  have hnd : ¬ Dense (covered F) := fun h => hn (residual_success F ho h)
  refine ⟨(closure (covered F))ᶜ,isClosed_closure.isOpen_compl,?_,many_missing F ha⟩
  by_contra hem
  exact hnd (fun x => by_contra fun hx => hem ⟨x,hx⟩)

end OpenTests


end Weighted
end TruthMines.Results.WeakCosmicCensorship
