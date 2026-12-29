module
public import WCCResearch.DisjointBase

/-!
# Dense open tests on fibers of an open map

At each fixed pair of disjoint levels, group all tests relevant to one
open piece of the target by a countable list obtained in a single fiber.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X → Y}

abbrev Fiber (p : X → Y) (y : Y) := {x : X // p x = y}

def candidates (p : X → Y) (q : ℚ) (V : Set Y) : Set X :=
  {i | V.Nonempty ∧ V ⊆ p '' piece q i}

omit [MetricSpace Y] in
theorem candidates_countable (hf : ∀ y, SeparableSpace (Fiber p y))
    (q : ℚ) (V : Set Y) : Countable (candidates p q V) := by
  classical
  by_cases hv : V.Nonempty
  · obtain ⟨y,hy⟩ := hv
    let _ := hf y
    let U : candidates p q V → Set (Fiber p y) := fun i =>
      Subtype.val ⁻¹' piece q i.val
    apply Pairwise.countable_of_isOpen_disjoint (s := U)
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      exact hij (Subtype.ext (piece_unique (x := x.val) hxi hxj))
    · intro i
      exact (piece_open q i.val).preimage continuous_subtype_val
    · intro i
      obtain ⟨x,hxi,hx⟩ := i.property.2 hy
      exact ⟨⟨x,hx⟩,hxi⟩
  · have h : candidates p q V = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => hv hx.1
    rw [h]
    infer_instance

theorem image_hit {U : Set X} {V : Set Y} {D : Set X}
    (hc : Continuous p) (hu : IsOpen U) (hd : Dense D) (hv : IsOpen V)
    (h : (V ∩ p '' U).Nonempty) : (V ∩ p '' (U ∩ D)).Nonempty := by
  obtain ⟨_,hy,x,hx,rfl⟩ := h
  obtain ⟨z,⟨hz,hz'⟩,hzD⟩ := hd.inter_open_nonempty _
    ((hv.preimage hc).inter hu) ⟨x,hy,hx⟩
  exact ⟨p z,hz,z,⟨hz',hzD⟩,rfl⟩

theorem simultaneous_hits (hc : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ y, SeparableSpace (Fiber p y)) {D : Set X} (hD : IsOpen D)
    (hd : Dense D) (q r : ℚ) :
    ∀ᶠ y in residual Y, ∀ j : Y, y ∈ piece r j →
      ∀ i : candidates p q (piece r j), y ∈ p '' (piece q i.val ∩ D) := by
  classical
  let I := fun j : Y => candidates p q (piece r j)
  have hI (j : Y) : Countable (I j) := candidates_countable hf q _
  choose code inj using fun j : Y => @Countable.exists_injective_nat (I j) (hI j)
  let W := fun k : ℕ => {y : Y | ∀ j : Y, y ∈ piece r j →
    ∀ i : I j, code j i = k → y ∈ p '' (piece q i.val ∩ D)}
  have hW (k : ℕ) : W k ∈ residual Y := by
    apply mem_of_superset _ (interior_subset (s := W k))
    apply residual_of_dense_open isOpen_interior
    apply dense_iff_inter_open.mpr
    intro U hU hu
    by_cases h : ∃ j : Y, (U ∩ piece r j).Nonempty
    · obtain ⟨j,hj⟩ := h
      have hv := hU.inter (piece_open r j)
      by_cases hh : ∃ i : I j, code j i = k
      · obtain ⟨i,hi⟩ := hh
        have hpre : ((U ∩ piece r j) ∩ p '' piece q i.val).Nonempty := by
          obtain ⟨y,hy⟩ := hj
          exact ⟨y,hy,i.property.2 hy.2⟩
        obtain ⟨y,hy⟩ := image_hit hc (piece_open _ _) hd hv hpre
        have hU' := hv.inter (ho _ ((piece_open q i.val).inter hD))
        refine ⟨y,hy.1.1,interior_maximal ?_ hU' hy⟩
        intro z hz j' hz'
        obtain rfl := piece_unique hz' hz.1.2
        intro i' hi'
        have eq := inj _ (hi'.trans hi.symm)
        rw [eq]
        exact hz.2
      · obtain ⟨y,hy⟩ := hj
        refine ⟨y,hy.1,interior_maximal ?_ hv hy⟩
        intro z hz j' hz'
        obtain rfl := piece_unique hz' hz.2
        exact fun i hi => (hh ⟨i,hi⟩).elim
    · obtain ⟨y,hy⟩ := hu
      refine ⟨y,hy,interior_maximal ?_ hU hy⟩
      intro z hz j hz'
      exact (h ⟨j,z,hz,hz'⟩).elim
  have hh : ∀ᶠ y in residual Y, ∀ k : ℕ, y ∈ W k :=
    eventually_countable_forall.mpr hW
  filter_upwards [hh] with y hy
  exact fun j hj i => hy (code j i) j hj i rfl

theorem dense_on_fibers (hc : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ y, SeparableSpace (Fiber p y)) {D : Set X} (hD : IsOpen D)
    (hd : Dense D) :
    ∀ᶠ y in residual Y, Dense ((Subtype.val : Fiber p y → X) ⁻¹' D) := by
  have h : ∀ᶠ y in residual Y, ∀ q r : ℚ, ∀ j : Y, y ∈ piece r j →
      ∀ i : candidates p q (piece r j), y ∈ p '' (piece q i.val ∩ D) :=
    eventually_countable_forall.mpr fun q =>
      eventually_countable_forall.mpr (simultaneous_hits hc ho hf hD hd q)
  filter_upwards [h] with y hy
  apply dense_iff_inter_open.mpr
  intro U hu hne
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨x,hx⟩ := hne
  obtain ⟨q,i,hxi,his⟩ := piece_basis (x := x.val) hv hx
  obtain ⟨r,j,hyj,hjs⟩ := piece_basis (x := y) (ho _ (piece_open q i)) ⟨x,hxi,x.property⟩
  obtain ⟨z,⟨hzi,hzD⟩,hz⟩ := hy q r j hyj ⟨i,⟨y,hyj⟩,hjs⟩
  exact ⟨⟨z,hz⟩,his hzi,hzD⟩

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
