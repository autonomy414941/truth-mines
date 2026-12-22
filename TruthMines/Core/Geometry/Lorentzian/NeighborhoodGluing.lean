module

public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousOn
/-!
# Gluing compatible isometry germs along an entire locally closed marking

A locally finite shrinking patches the map germs and their inverses. Agreement
is required on the markings, not on arbitrary remote overlap components.
The construction applies to noncompact markings.
-/
@[expose] public section
open Set Filter
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
noncomputable section
set_option autoImplicit false
section
variable {X Y ι : Type*} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X] [Nonempty Y]

/-- A compatible collection of *ambient* germs along a closed subset admits
one representative in a neighborhood of the entire subset. No compactness or
a globally uniform collar size is needed: first shrink to a locally finite
cover, then discard all ambiguous overlaps away from the closed marking. -/
theorem glue_near_closed {A : Set X} (hA : IsClosed A) (U : ι → Set X)
    (openU : ∀ i, IsOpen (U i)) (cover : A ⊆ ⋃ i, U i) (F : ι → X → Y)
    (coherent : ∀ x ∈ A, ∀ i, x ∈ U i → ∀ j, x ∈ U j → F i =ᶠ[𝓝 x] F j) :
    ∃ (N : Set X) (f : X → Y), IsOpen N ∧ A ⊆ N ∧
      (∀ x ∈ N, ∃ i, x ∈ U i ∧ f =ᶠ[𝓝 x] F i) ∧
      ∀ x ∈ A, ∀ i, x ∈ U i → f =ᶠ[𝓝 x] F i := by
  classical
  obtain ⟨T, oT, cT, loc, tU⟩ := precise_refinement_set hA U openU cover
  obtain ⟨V, cV, oV, vT⟩ := exists_subset_iUnion_closure_subset hA oT
    (fun x _ => loc.point_finite x) cT
  let I := fun x : X => {i : ι | x ∈ closure (V i)}
  let B : Set X := {x | ∀ i ∈ I x, ∀ j ∈ I x, F i =ᶠ[𝓝 x] F j}
  have locV : LocallyFinite (fun i => closure (V i)) := loc.subset vT
  have oB : IsOpen B := by
    apply isOpen_iff_mem_nhds.2
    intro x xb
    have fin : (I x).Finite := locV.point_finite x
    have eqn : ∀ᶠ y in 𝓝 x, ∀ i ∈ I x, ∀ j ∈ I x, F i =ᶠ[𝓝 y] F j :=
      (eventually_all_finite fin).2 fun i ix =>
        (eventually_all_finite fin).2 fun j jx => (xb i ix j jx).eventually_nhds
    have state : ∀ᶠ y in 𝓝 x, I y ⊆ I x := locV.eventually_subset (fun _ => isClosed_closure) x
    filter_upwards [eqn, state] with y e incl
    exact fun i hi j hj => e i (incl hi) j (incl hj)
  have aB : A ⊆ B := fun x xa i xi j xj =>
    coherent x xa i (tU i (vT i xi)) j (tU j (vT j xj))
  let N := B ∩ ⋃ i, V i
  let f : X → Y := fun x =>
    if h : ∃ i, x ∈ V i then F (Classical.choose h) x else Classical.choice inferInstance
  have gl {i : ι} {x : X} (xb : x ∈ B) (xi : x ∈ V i) : f =ᶠ[𝓝 x] F i := by
    filter_upwards [oB.mem_nhds xb, (oV i).mem_nhds xi] with y hy yi
    have ex : ∃ j, y ∈ V j := ⟨i, yi⟩
    change (if h : ∃ j, y ∈ V j then F (Classical.choose h) y else Classical.choice inferInstance) = F i y
    rw [dite_eq_left ex]
    exact (show F (Classical.choose ex) =ᶠ[𝓝 y] F i from
      hy _ (subset_closure (Classical.choose_spec ex)) i (subset_closure yi)).self_of_nhds
  refine ⟨N, f, oB.inter (isOpen_iUnion oV), fun x xa => ⟨aB xa, cV xa⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
    exact ⟨i, tU i (vT i (subset_closure hi)), gl hx.1 hi⟩
  · intro x xa i xi
    obtain ⟨j, xj⟩ := mem_iUnion.1 (cV xa)
    exact (gl (aB xa) xj).trans (coherent x xa j (tU j (vT j (subset_closure xj))) i xi)

end

/-- A locally compact marking with its genuine subspace topology is locally
closed in a Hausdorff spacetime. This needs no Cauchy hypothesis. -/
theorem locallyClosed_range_of_locallyCompact {S X : Type*}
    [TopologicalSpace S] [WeaklyLocallyCompactSpace S] [TopologicalSpace X] [T2Space X]
    {a : S → X} (emb : Topology.IsInducing a) : IsLocallyClosed (range a) := by
  apply isLocallyClosed_iff_isLocallyClosedAt.2
  rintro _ ⟨s, rfl⟩
  obtain ⟨K, ck, nk⟩ := exists_compact_mem_nhds s
  have ev : ∀ᶠ y in 𝓝 (a s), y ∈ range a → y ∈ a '' K :=
    eventually_nhdsWithin_iff.1 (emb.image_mem_nhdsWithin nk)
  apply isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.2
  refine ⟨a '' K, (ck.image emb.continuous).isClosed, ?_⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [ev] with y hy
  exact ⟨hy, fun h => image_subset_range _ _ h⟩

/-- Ambient germs over a locally closed marking still glue: work in the open
set in which the marking is closed, then use its open inclusion. -/
theorem glue_near_locally_closed {X Y ι : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [LocallyCompactSpace X] [Nonempty Y]
    {A : Set X} (hA : IsLocallyClosed A) (U : ι → Set X)
    (openU : ∀ i, IsOpen (U i)) (cover : A ⊆ ⋃ i, U i) (F : ι → X → Y)
    (coherent : ∀ x ∈ A, ∀ i, x ∈ U i → ∀ j, x ∈ U j → F i =ᶠ[𝓝 x] F j) :
    ∃ (N : Set X) (f : X → Y), IsOpen N ∧ A ⊆ N ∧
      (∀ x ∈ N, ∃ i, x ∈ U i ∧ f =ᶠ[𝓝 x] F i) ∧
      ∀ x ∈ A, ∀ i, x ∈ U i → f =ᶠ[𝓝 x] F i := by
  classical
  obtain ⟨O,C,oo,cc,ao⟩ := hA
  let : LocallyCompactSpace O := oo.locallyCompactSpace
  let v : O → X := Subtype.val
  let A' := v ⁻¹' A
  have sub : A ⊆ O := fun x hx => (ao ▸ hx : x ∈ O ∩ C).1
  have eq : A' = v ⁻¹' C := by
    ext x
    change (x : X) ∈ A ↔ (x : X) ∈ C
    rw [ao]
    exact ⟨And.right, fun h => ⟨x.2,h⟩⟩
  have cv : Continuous v := continuous_subtype_val
  have ca : IsClosed A' := eq ▸ cc.preimage cv
  have cov : A' ⊆ ⋃ i, v ⁻¹' U i := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (cover hz)
    exact mem_iUnion.2 ⟨i,hi⟩
  obtain ⟨D,g,od,ad,gLoc,gAll⟩ := glue_near_closed ca (fun i => v ⁻¹' U i)
    (fun i => (openU i).preimage cv) cov (fun i => F i ∘ v)
    (fun z hz i hi j hj => (cv.continuousAt (x := z)).tendsto (coherent (v z) hz i hi j hj))
  let f : X → Y := fun x => if h : x ∈ O then g ⟨x,h⟩ else Classical.choice inferInstance
  have transfer (z : O) (i : ι) (h : g =ᶠ[𝓝 z] F i ∘ v) : f =ᶠ[𝓝 (v z)] F i := by
    rw [← oo.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    change ∀ᶠ x : O in 𝓝 z, f (v x) = F i (v x)
    filter_upwards [h] with x hx
    simpa [f,v,x.2] using hx
  refine ⟨v '' D,f,oo.isOpenMap_subtype_val _ od,?_,?_,?_⟩
  · intro x hx
    exact ⟨⟨x,sub hx⟩,ad hx,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,hi,eqi⟩ := gLoc z hz
    exact ⟨i,hi,transfer z i eqi⟩
  · intro x hx i hi
    exact transfer ⟨x,sub hx⟩ i (gAll ⟨x,sub hx⟩ hx i hi)

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two maps inverse as germs along the two whole markings become genuine
mutually inverse maps between open neighborhoods of the entire markings.
No uniform size or global injectivity on the originally chosen domains is required. -/
theorem inverse_germs_near_sets {A U : Set X} {B V : Set Y} (f : X → Y) (g : Y → X)
    (oU : IsOpen U) (oV : IsOpen V) (cf : ContinuousOn f U) (cg : ContinuousOn g V)
    (ab : ∀ x ∈ A, x ∈ U ∧ f x ∈ B ∧ g ∘ f =ᶠ[𝓝 x] id)
    (ba : ∀ y ∈ B, y ∈ V ∧ g y ∈ A ∧ f ∘ g =ᶠ[𝓝 y] id) :
    ∃ e : OpenPartialHomeomorph X Y, A ⊆ e.source ∧ B ⊆ e.target ∧ e.source ⊆ U ∧
      e.target ⊆ V ∧ (e : X → Y) = f ∧ (e.symm : Y → X) = g := by
  let P : Set X := U ∩ {x | g ∘ f =ᶠ[𝓝 x] id}
  let Q : Set Y := V ∩ {y | f ∘ g =ᶠ[𝓝 y] id}
  have op : IsOpen P := oU.inter isOpen_setOfPred_eventually_nhds
  have oq : IsOpen Q := oV.inter isOpen_setOfPred_eventually_nhds
  have src : IsOpen (P ∩ f ⁻¹' Q) := (cf.mono (fun _ h => h.1)).isOpen_inter_preimage op oq
  have tgt : IsOpen (Q ∩ g ⁻¹' P) := (cg.mono (fun _ h => h.1)).isOpen_inter_preimage oq op
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := P ∩ f ⁻¹' Q
      target := Q ∩ g ⁻¹' P
      map_source' := by
        intro x hx
        refine ⟨hx.2, ?_⟩
        change g (f x) ∈ P
        have eq : g (f x) = x := hx.1.2.self_of_nhds
        exact eq.symm ▸ hx.1
      map_target' := by
        intro y hy
        refine ⟨hy.2, ?_⟩
        change f (g y) ∈ Q
        have eq : f (g y) = y := hy.1.2.self_of_nhds
        exact eq.symm ▸ hy.1
      left_inv' := fun _ hx => hx.1.2.self_of_nhds
      right_inv' := fun _ hy => hy.1.2.self_of_nhds
      continuousOn_toFun := cf.mono (fun _ hx => hx.1.1)
      continuousOn_invFun := cg.mono (fun _ hy => hy.1.1)
      open_source := src
      open_target := tgt }
  refine ⟨e, ?_, ?_, (fun _ h => h.1.1), (fun _ h => h.1.1), rfl, rfl⟩
  · intro x hx
    obtain ⟨xu, fb, gf⟩ := ab x hx
    obtain ⟨fv, _, fg⟩ := ba (f x) fb
    exact ⟨⟨xu, gf⟩, ⟨fv, fg⟩⟩
  · intro y hy
    obtain ⟨yv, ga, fg⟩ := ba y hy
    obtain ⟨gu, _, gf⟩ := ab (g y) ga
    exact ⟨⟨yv, fg⟩, ⟨gu, gf⟩⟩

end

section
variable {X Y S ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem inverse_agrees_of_agrees {e k : OpenPartialHomeomorph X Y} {x : X}
    (xe : x ∈ e.source) (xk : x ∈ k.source) (same : (e : X → Y) =ᶠ[𝓝 x] (k : X → Y)) :
    (e.symm : Y → X) =ᶠ[𝓝 (e x)] (k.symm : Y → X) := by
  have fex := e.map_source xe
  have tend : Tendsto (e.symm : Y → X) (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv xe] using (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds fex)).tendsto
  filter_upwards [e.open_target.mem_nhds fex, tend (k.open_source.mem_nhds xk), tend same] with y yt ys eq
  calc
    e.symm y = k.symm (k (e.symm y)) := (k.left_inv ys).symm
    _ = k.symm y := congrArg k.symm (eq.symm.trans (e.right_inv yt))

/-- Patch compatible chart isomorphisms on an entire locally closed embedded marking,
including their inverse germs. Compatibility is required only at the marking,
not on extraneous components of the open chart overlaps. -/
theorem glue_partial_homeomorphs_along_markings
    [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] [Nonempty X]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [T2Space Y] [Nonempty Y]
    (a : S → X) (b : S → Y) (ca : IsLocallyClosed (range a)) (cb : IsLocallyClosed (range b))
    (e : ι → OpenPartialHomeomorph X Y) (u : ι → Set X) (v : ι → Set Y)
    (ou : ∀ i, IsOpen (u i)) (ov : ∀ i, IsOpen (v i))
    (us : ∀ i, u i ⊆ (e i).source) (vt : ∀ i, v i ⊆ (e i).target)
    (cover : ∀ s, ∃ i, a s ∈ u i) (sameSlice : ∀ i s, a s ∈ u i ↔ b s ∈ v i)
    (mark : ∀ i s, a s ∈ u i → e i (a s) = b s)
    (agree : ∀ s i, a s ∈ u i → ∀ j, a s ∈ u j →
      (e i : X → Y) =ᶠ[𝓝 (a s)] (e j : X → Y)) :
    ∃ E : OpenPartialHomeomorph X Y, range a ⊆ E.source ∧ range b ⊆ E.target ∧
      (∀ x ∈ E.source, ∃ i, x ∈ u i ∧ (E : X → Y) =ᶠ[𝓝 x] (e i : X → Y)) ∧
      (∀ y ∈ E.target, ∃ i, y ∈ v i ∧ (E.symm : Y → X) =ᶠ[𝓝 y] ((e i).symm : Y → X)) ∧
      (∀ s i, a s ∈ u i → (E : X → Y) =ᶠ[𝓝 (a s)] (e i : X → Y)) ∧
      (∀ s i, b s ∈ v i → (E.symm : Y → X) =ᶠ[𝓝 (b s)] ((e i).symm : Y → X)) := by
  classical
  have covX : range a ⊆ ⋃ i, u i := by
    rintro _ ⟨s, rfl⟩
    exact mem_iUnion.2 (cover s)
  have covY : range b ⊆ ⋃ i, v i := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨i, si⟩ := cover s
    exact mem_iUnion.2 ⟨i, (sameSlice i s).1 si⟩
  have ax : ∀ x ∈ range a, ∀ i, x ∈ u i → ∀ j, x ∈ u j →
      (e i : X → Y) =ᶠ[𝓝 x] (e j : X → Y) := by
    rintro _ ⟨s, rfl⟩
    exact agree s
  have by' : ∀ y ∈ range b, ∀ i, y ∈ v i → ∀ j, y ∈ v j →
      ((e i).symm : Y → X) =ᶠ[𝓝 y] ((e j).symm : Y → X) := by
    rintro _ ⟨s, rfl⟩ i hi j hj
    have ai := (sameSlice i s).2 hi
    have aj := (sameSlice j s).2 hj
    rw [← mark i s ai]
    exact inverse_agrees_of_agrees (us i ai) (us j aj) (agree s i ai j aj)
  obtain ⟨U, f, oU, aU, locF, allF⟩ := glue_near_locally_closed ca u ou covX (fun i => (e i : X → Y)) ax
  obtain ⟨V, g, oV, bV, locG, allG⟩ :=
    glue_near_locally_closed cb v ov covY (fun i => ((e i).symm : Y → X)) by'
  have cf : ContinuousOn f U := by
    intro x hx
    obtain ⟨i, xi, eq⟩ := locF x hx
    exact ((e i).continuousOn.continuousAt ((e i).open_source.mem_nhds (us i xi))).congr_of_eventuallyEq eq |>.continuousWithinAt
  have cg : ContinuousOn g V := by
    intro y hy
    obtain ⟨i, yi, eq⟩ := locG y hy
    exact ((e i).continuousOn_symm.continuousAt ((e i).open_target.mem_nhds (vt i yi))).congr_of_eventuallyEq eq |>.continuousWithinAt
  have ab : ∀ x ∈ range a, x ∈ U ∧ f x ∈ range b ∧ g ∘ f =ᶠ[𝓝 x] id := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨i, ai⟩ := cover s
    have bi := (sameSlice i s).1 ai
    have hf := allF (a s) (mem_range_self s) i ai
    have hg := allG (b s) (mem_range_self s) i bi
    have fb : f (a s) = b s := hf.self_of_nhds.trans (mark i s ai)
    have tend := (cf.continuousAt (oU.mem_nhds (aU (mem_range_self s)))).tendsto
    rw [fb] at tend
    refine ⟨aU (mem_range_self s), fb.symm ▸ mem_range_self s, ?_⟩
    filter_upwards [hf, tend hg, (e i).open_source.mem_nhds (us i ai)] with x fx gx xs
    exact gx.trans (fx ▸ (e i).left_inv xs)
  have ba : ∀ y ∈ range b, y ∈ V ∧ g y ∈ range a ∧ f ∘ g =ᶠ[𝓝 y] id := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨i, ai⟩ := cover s
    have bi := (sameSlice i s).1 ai
    have hf := allF (a s) (mem_range_self s) i ai
    have hg := allG (b s) (mem_range_self s) i bi
    have ga : g (b s) = a s := hg.self_of_nhds.trans ((congrArg (e i).symm (mark i s ai)).symm.trans ((e i).left_inv (us i ai)))
    have tend := (cg.continuousAt (oV.mem_nhds (bV (mem_range_self s)))).tendsto
    rw [ga] at tend
    refine ⟨bV (mem_range_self s), ga.symm ▸ mem_range_self s, ?_⟩
    filter_upwards [hg, tend hf, (e i).open_target.mem_nhds (vt i bi)] with y gy fy yt
    exact fy.trans (gy ▸ (e i).right_inv yt)
  obtain ⟨E, ae, be, subU, subV, defF, defG⟩ := inverse_germs_near_sets f g oU oV cf cg ab ba
  refine ⟨E, ae, be, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [defF]; exact locF x (subU hx)
  · intro y hy
    rw [defG]; exact locG y (subV hy)
  · intro s i hi
    rw [defF]; exact allF (a s) (mem_range_self s) i hi
  · intro s i hi
    rw [defG]; exact allG (b s) (mem_range_self s) i hi

end
end
end TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
