module
public import WCCResearch.OpenFibers

/-!
# Category on completely metrizable data with separable fibers

Neither the total space nor its base is assumed second countable.
The reverse implication uses the Baire property of the set being tested.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {p : X → Y}

theorem residual_on_fibers (hc : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ y, SeparableSpace (Fiber p y)) {S : Set X}
    (hS : S ∈ residual X) :
    ∀ᶠ y in residual Y, (Subtype.val : Fiber p y → X) ⁻¹' S ∈ residual (Fiber p y) := by
  let _ := metrizableSpaceMetric X
  let _ := metrizableSpaceMetric Y
  obtain ⟨T,hTo,hTd,hTc,hsub⟩ := mem_residual_iff.mp hS
  have h : ∀ᶠ y in residual Y, ∀ U ∈ T,
      Dense ((Subtype.val : Fiber p y → X) ⁻¹' U) :=
    (eventually_countable_ball hTc).mpr fun U hU =>
      dense_on_fibers hc ho hf (hTo U hU) (hTd U hU)
  filter_upwards [h] with y hy
  let f := (Subtype.val : Fiber p y → X)
  apply mem_residual_iff.mpr
  refine ⟨Set.preimage f '' T, ?_, ?_, hTc.image _, ?_⟩
  · rintro _ ⟨U,hU,rfl⟩
    exact (hTo U hU).preimage continuous_subtype_val
  · rintro _ ⟨U,hU,rfl⟩
    exact hy U hU
  · intro z hz
    apply hsub
    exact mem_sInter.mpr fun U hU =>
      (mem_sInter.mp hz) _ (mem_image_of_mem (Set.preimage f) hU)

omit [MetrizableSpace X] [MetrizableSpace Y] in
theorem dense_of_residual_fibers [BaireSpace Y] (ho : IsOpenMap p)
    (hb : ∀ y, BaireSpace (Fiber p y)) {S : Set X}
    (h : ∀ᶠ y in residual Y,
        (Subtype.val : Fiber p y → X) ⁻¹' S ∈ residual (Fiber p y)) :
    Dense S := by
  apply dense_iff_inter_open.mpr
  intro U hU hu
  obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ :=
    (dense_of_mem_residual h).inter_open_nonempty (p '' U) (ho U hU) (hu.image p)
  let _ := hb y
  obtain ⟨z,hz,hzS⟩ := (dense_of_mem_residual hy).inter_open_nonempty _
    (hU.preimage (continuous_subtype_val (p := fun z => p z = y))) ⟨⟨x,hxy⟩,hx⟩
  exact ⟨z.val,hz,hzS⟩

theorem residual_iff_fibers [BaireSpace Y] (hc : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ y, SeparableSpace (Fiber p y)) (hb : ∀ y, BaireSpace (Fiber p y))
    {S : Set X} (hs : BaireMeasurableSet S) :
    S ∈ residual X ↔
     ∀ᶠ y in residual Y, (Subtype.val : Fiber p y → X) ⁻¹' S ∈ residual (Fiber p y) := by
  refine ⟨residual_on_fibers hc ho hf, fun h => ?_⟩
  obtain ⟨U,hU,heq⟩ := hs.residualEq_isOpen
  have he : {x : X | x ∈ S ↔ x ∈ U} ∈ residual X := by
    filter_upwards [heq] with x hx
    exact Iff.of_eq hx
  have hd : Dense U := by
    apply dense_of_residual_fibers ho hb
    filter_upwards [h, residual_on_fibers hc ho hf he] with y hy hy'
    apply mem_of_superset (inter_mem hy hy')
    exact fun z hz => hz.2.mp hz.1
  apply mem_of_superset (inter_mem (residual_of_dense_open hU hd) he)
  exact fun x hx => hx.2.mpr hx.1

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
