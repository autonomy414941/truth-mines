module

public import TruthMines.PlaneBaire.SupportCover
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete

public section

open Set Filter

namespace TruthMines.PlaneBaire

variable {E : Type*} [TopologicalSpace E] [AddGroup E] [SeparatelyContinuousAdd E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem dense_finite_inter {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (B : β → Set α) (ho : ∀ i, IsOpen (B i)) (hd : ∀ i, Dense (B i)) :
    Dense (⋂ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [show (⋂ j ∈ insert i s, B j) = B i ∩ ⋂ j ∈ s, B j by
      ext x
      simp [Finset.mem_insert]]
    exact (hd i).inter_of_isOpen_left ih (ho i)

private inductive Constraint (K : Set E) (O : ι → Set E)
  | point (i : ι) (x : E) (h : x ∈ O i)
  | edge (x u : E) (h : u ∈ K)

private def accepts {K : Set E} {O : ι → Set E}
    (C : Constraint K O) (c : E → ι) : Prop :=
  match C with
  | .point i x _ => c x = i
  | .edge x u _ => c x ≠ c (x + u)

/-- The dense proper open model extends, retaining every prescribed open colour. -/
theorem extend_dense_open_model {K : Set E} {O : ι → Set E}
    (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hD : Dense (⋃ i, O i))
    (hp : ∀ i, ∀ x ∈ O i, ∀ u ∈ K, x + u ∉ O i) :
    ∃ c : E → ι, (∀ x u, u ∈ K → c x ≠ c (x + u)) ∧
      (∀ i, ∀ x ∈ O i, c x = i) ∧ (∀ i, BaireMeasurableSet (c ⁻¹' {i})) := by
  classical
  let D := ⋃ i, O i
  have hDo : IsOpen D := isOpen_iUnion ho
  let neigh (x : E) := (fun t : E => t + x) ⁻¹' D
  have hno (x : E) : IsOpen (neigh x) := hDo.preimage (continuous_add_const x)
  have hnd (x : E) : Dense (neigh x) :=
    hD.preimage (Homeomorph.addRight x).isOpenMap
  let stay (C : Constraint K O) : Set E :=
    match C with
    | .point i x _ => (fun t : E => t + x) ⁻¹' O i
    | .edge _ _ _ => univ
  let cover (C : Constraint K O) : Set E :=
    match C with
    | .point _ x _ => neigh x
    | .edge x u _ => neigh x ∩ neigh (x + u)
  have hso : ∀ C, IsOpen (stay C) := by
    intro C
    cases C with
    | point i x hx => exact (ho i).preimage (continuous_add_const x)
    | edge => exact isOpen_univ
  have hsz : ∀ C, 0 ∈ stay C := by
    intro C
    cases C with
    | point i x hx => simpa [stay] using hx
    | edge => exact mem_univ _
  have hco : ∀ C, IsOpen (cover C) := by
    intro C
    cases C with
    | point i x hx => exact hno x
    | edge x u hu => exact (hno x).inter (hno (x + u))
  have hcd : ∀ C, Dense (cover C) := by
    intro C
    cases C with
    | point i x hx => exact hnd x
    | edge x u hu => exact (hnd x).inter_of_isOpen_left (hnd (x + u)) (hno x)
  have small : ∀ s : Finset (Constraint K O), ∃ c : E → ι, ∀ C ∈ s, accepts C c := by
    intro s
    obtain ⟨t, htS, htC⟩ :=
      (dense_finite_inter s cover hco hcd).inter_open_nonempty _
        (isOpen_biInter_finset (fun C _ => hso C)) ⟨0, mem_iInter₂.2 (fun C _ => hsz C)⟩
    let c (x : E) : ι := if h : ∃ i, t + x ∈ O i then Classical.choose h
      else Classical.choice (inferInstance : Nonempty ι)
    have hc (x : E) (hx : t + x ∈ D) : t + x ∈ O (c x) := by
      have h : ∃ i, t + x ∈ O i := mem_iUnion.1 hx
      simpa [c, dite_eq_left h] using Classical.choose_spec h
    refine ⟨c, ?_⟩
    intro C hC
    have hcc := mem_iInter₂.1 htC C hC
    cases C with
    | point i x hx =>
      change c x = i
      by_contra hne
      exact Set.disjoint_left.1 (hd _ _ hne) (hc x hcc) (mem_iInter₂.1 htS _ hC)
    | edge x u hu =>
      change c x ≠ c (x + u)
      intro he
      have hb := hc (x+u) hcc.2
      rw [← he, ← add_assoc] at hb
      exact hp _ _ (hc x hcc.1) _ hu hb
  let L (C : Constraint K O) : Set (E → ι) := {c | accepts C c}
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let : CompactSpace ι := Finite.compactSpace
  have hL : ∀ C, IsClosed (L C) := by
    intro C
    cases C with
    | point i x hx =>
      change IsClosed ((fun c : E → ι => c x) ⁻¹' ({i} : Set ι))
      exact (isClosed_discrete ({i} : Set ι)).preimage
        (continuous_apply (A := fun _ : E => ι) x)
    | edge x u hu =>
      change IsClosed ((fun c : E → ι => (c x, c (x + u))) ⁻¹' {p : ι × ι | p.1 ≠ p.2})
      exact (isClosed_discrete _).preimage
        ((continuous_apply (A := fun _ : E => ι) x).prodMk
          (continuous_apply (A := fun _ : E => ι) (x + u)))
  have hh : (⋂ C, L C).Nonempty := by
    by_contra h
    have hdis : Disjoint (univ : Set (E → ι)) (⋂ C, L C) := by
      rw [not_nonempty_iff_eq_empty] at h
      rw [h]
      simp
    obtain ⟨s, hs⟩ :=
      (isCompact_iff_finite_subfamily_closed.1 (isCompact_univ : IsCompact (univ : Set (E → ι))))
        L hL hdis
    obtain ⟨c, hc⟩ := small s
    exact Set.disjoint_right.1 hs (mem_iInter₂.2 hc) (mem_univ c)
  obtain ⟨c, hc⟩ := hh
  have he (x u : E) (hu : u ∈ K) : c x ≠ c (x+u) :=
    mem_iInter.1 hc (.edge x u hu)
  have hf (i : ι) (x : E) (hx : x ∈ O i) : c x = i :=
    mem_iInter.1 hc (.point i x hx)
  refine ⟨c, he, hf, fun i => ?_⟩
  refine (BaireMeasurableSet.iff_residualEq_isOpen).2 ⟨O i, ho i, ?_⟩
  have hDN : IsNowhereDense Dᶜ := by
    change interior (closure Dᶜ) = ∅
    rw [hDo.isClosed_compl.closure_eq]
    exact hD.interior_compl
  have hDr : D ∈ residual E := by simpa [IsMeagre] using hDN.isMeagre
  filter_upwards [hDr] with x hx
  change (c x = i) = (x ∈ O i)
  apply propext
  constructor
  · intro hxi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hij : j = i := (hf j x hj).symm.trans hxi
    simpa [hij] using hj
  · exact hf i x

/-- The closed support cover is sufficient for a total Baire proper colouring. -/
theorem baire_colouring_of_support_cover [LinearOrder ι]
    (K : Set E) (F : ι → Set E) (hclosed : ∀ i, IsClosed (F i))
    (hcover : ⋃ i, F i ∩ safeCenters K (F i) = univ) :
    ∃ c : E → ι, (∀ x u, u ∈ K → c x ≠ c (x + u)) ∧
      (∀ i, BaireMeasurableSet (c ⁻¹' {i})) := by
  obtain ⟨O, ho, hd, hD, hp⟩ := dense_open_model_of_support_cover K F hclosed hcover
  obtain ⟨c, hc, _, hb⟩ := extend_dense_open_model ho hd hD hp
  exact ⟨c, hc, hb⟩

end TruthMines.PlaneBaire
