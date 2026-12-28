module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatSheet

/-!
# Exact attainment of the factor two in connected vacuum spacetime
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π

/-- Open neighborhood of the finite incoming sheet, wholly before its
first self-identification at x=0. -/
def sheetOpen : Set (Torus × ℝ) := Prod.snd ⁻¹' Ioo (-(1/4):ℝ) (7/8)

theorem sheetOpen_isOpen : IsOpen sheetOpen := isOpen_Ioo.preimage continuous_snd

theorem sheetOpen_embedding : Topology.IsEmbedding (sheetOpen.domRestrict incoming) := by
  let C : Set (Torus × ℝ) := univ ×ˢ Icc (-(1/4):ℝ) (7/8)
  have hc : IsCompact C := isCompact_univ.prod isCompact_Icc
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hsub : sheetOpen ⊆ C := by
    intro p hp
    exact ⟨mem_univ _,le_of_lt hp.1,le_of_lt hp.2⟩
  have hC : Topology.IsEmbedding (C.domRestrict incoming) := by
    apply (incoming_smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
      (show Function.Injective (C.domRestrict incoming) from ?_) |>.isEmbedding
    intro p q hpq
    apply Subtype.ext
    apply incoming_injOn (show p.val.2<1 from lt_of_le_of_lt p.property.2.2 (by norm_num))
      (show q.val.2<1 from lt_of_le_of_lt q.property.2.2 (by norm_num))
      hpq
  exact hC.comp (Topology.IsEmbedding.inclusion hsub)

private theorem deck_sign_cases (g : Deck) : deckSign g=1 ∨ deckSign g= -1 := by
  have h := deckSign_sq g
  exact or_iff_not_imp_left.mpr fun hp => by
    have hprod : (deckSign g-1)*(deckSign g+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h|h
    · exact (hp (by linarith)).elim
    · linarith

theorem sheet_achronal :
    CauchySplitting.Achronal orientation (incoming '' sheetDomain (fun _ : Torus => (3/4:ℝ))) := by
  rintro _ ⟨⟨x,a⟩,ha,rfl⟩ _ ⟨⟨y,b⟩,hb,rfl⟩ hchron
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective y
  have hx : coverProj (incomingRaw u a)=incoming (x,a) := by
    rw [← show torusProj u=x from hu,incoming_proj]
  obtain ⟨z,hz,hstrict⟩ := lift_chronological_x hchron hx
  have hz' : coverProj z=coverProj (incomingRaw v b) := by
    rw [hz,← show torusProj v=y from hv,incoming_proj]
  obtain ⟨g,hg⟩ := π_eq_iff.1 hz'
  rw [← hg] at hstrict
  simp only [act_t,act_x,incomingRaw_t,incomingRaw_x] at hstrict
  change 0≤a ∧ a≤3/4 at ha
  change 0≤b ∧ b≤3/4 at hb
  rcases deck_sign_cases g with he|he
  · rw [he,one_mul,abs_lt] at hstrict
    linarith [hstrict.1]
  · rw [he,abs_lt] at hstrict
    nlinarith [hstrict.1,ha.2,hb.2]

theorem sheet_disjoint_source :
    Disjoint (range source) (incoming '' sheetDomain (fun _ : Torus => (3/4:ℝ))) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨⟨y,t⟩,ht,he⟩
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective y
  rw [← show torusProj u=x from hu,← show torusProj v=y from hv,source_proj,incoming_proj] at he
  have h := pi_time_eq he
  simp at h
  subst t
  obtain ⟨g,hg⟩ := π_eq_iff.1 he
  have h := congrArg (fun z : V₄ => z 1) hg
  simp [act_x,sourceRaw,incomingRaw] at h

theorem start_outside (x : Torus) : incoming (x,0) ∉ orientation.causalFuture (range source) := by
  rintro ⟨_,⟨y,rfl⟩,hcausal⟩
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective x
  have hp : coverProj (sourceRaw u)=source y := by
    rw [← show torusProj u=y from hu,source_proj]
  obtain ⟨z,hz,horder⟩ := (causal_iff_coverOrder hp).1 hcausal
  have hz' : coverProj z=coverProj (incomingRaw v 0) := by
    rw [hz,← show torusProj v=x from hv,incoming_proj]
  have hn := coverOrder_norm horder
  have htime := pi_time_eq hz'
  simp only [incomingRaw_t] at htime
  rw [htime,sourceRaw_t,sub_zero,mul_zero] at hn
  have he : z=sourceRaw u := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  rw [he] at hz'
  obtain ⟨g,hg⟩ := π_eq_iff.1 hz'
  have h := congrArg (fun w : V₄ => w 1) hg
  simp [act_x,sourceRaw,incomingRaw] at h
  have hh := deckSign_sq g
  rw [h] at hh
  norm_num at hh

theorem final_cut_visible (x : Torus) :
    cut (3/4) x ∈ orientation.causalFuture (range source) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change cut (3/4) (torusProj y) ∈ _
  let u := WithLp.toLp 2 ![2*y 0,y 1]
  refine ⟨source (torusProj u),mem_range_self _,?_⟩
  change orientation.Causal (coverProj (sourceRaw u)) (coverProj (incomingRaw y (3/4)))
  apply cover_order_causal
  have he : spatial (incomingRaw y (3/4)-sourceRaw u) =
      WithLp.toLp 2 ![(1/4:ℝ),0,0] := by
    ext i; fin_cases i <;> simp [spatial_eval,sourceRaw,incomingRaw,u] <;> ring
  unfold coverOrder
  rw [he,incomingRaw_t,sourceRaw_t,sub_zero,EuclideanSpace.norm_eq]
  rw [show (∑ i : Fin 3, ‖(WithLp.toLp 2 ![(1/4:ℝ),0,0]) i‖^2) = 1/16 by
    norm_num [Fin.sum_univ_three]]
  exact (Real.sqrt_le_iff (x:=1/16) (y:=3/4)).2 ⟨by norm_num,by norm_num⟩

/-- The finite embedded incoming null sheet, defined on an open slab. -/
def incomingSheet : AchronalIncomingNullSheet metric orientation connection (range trappedSource.ι) Torus where
  U_sheet := sheetOpen
  isOpen_U := sheetOpen_isOpen
  τ_end := fun _=>3/4
  smooth_τ := contMDiff_const
  nonneg_τ := by intro; norm_num
  domain_sub := by
    intro p hp
    change 0≤p.2 ∧ p.2≤3/4 at hp
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  Φ := incoming
  smooth_Φ := incoming_smooth.contMDiffOn
  isEmbedding_Φ := sheetOpen_embedding
  spacelike_cuts := fun p _=>cut_spacelike p.2 p.1
  null_geodesic := fun y=>⟨(generator_geodesic y).1.mono (subset_univ _),
    fun c hc t _ => (generator_geodesic y).2 c hc t (mem_univ _)⟩
  future_null_vel := fun p _=>generator_future_null p.1 p.2
  orthogonal_cuts := fun p _=>generator_orthogonal p.1 p.2
  achronal := sheet_achronal
  disjoint_surface := sheet_disjoint_source
  start_outside := start_outside
  nonpos_initial_expansion := by
    intro y u₁ u₂
    dsimp only
    intro _ _ _
    change metric.form (incoming (y,0)) _ (Jacobi.alongRate connection (fun τ=>incoming (y,τ))
      (fun τ=>mfderiv I₂ I₄ (cut τ) y u₁) 0) +
      metric.form (incoming (y,0)) _ (Jacobi.alongRate connection (fun τ=>incoming (y,τ))
      (fun τ=>mfderiv I₂ I₄ (cut τ) y u₂) 0) ≤ 0
    rw [cut_parallel,cut_parallel]
    simp

theorem exact_shadow :
    inducedAreaMeasure metric incomingSheet.endCut
      {y : Torus | incomingSheet.endCut y ∈ orientation.causalFuture (range trappedSource.ι)} =
        2 * inducedAreaMeasure metric trappedSource.ι univ := by
  change inducedAreaMeasure metric (cut (3/4)) {y : Torus | cut (3/4) y ∈
    orientation.causalFuture (range source)} = _
  rw [show {y : Torus | cut (3/4) y ∈ orientation.causalFuture (range source)} = univ from
    eq_univ_iff_forall.mpr final_cut_visible,area_double,Measure.smul_apply]
  rfl

instance : ConnectedSpace Torus :=
  Function.Surjective.connectedSpace (show Function.Surjective torusProj from QuotientAddGroup.mk_surjective)
    torusProj_smooth.continuous

/-- The exact connected-sheet attainment clause of the frozen main claim. -/
theorem sharpness_witness :
  (∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M)
      (_ : SecondCountableTopology M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : ChartedSpace V₄ M) (_ : IsManifold I₄ ∞ M)
      (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
      (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
      (_ : g.toPseudoRiemannianMetric.Compatible D) (_ : D.torsion = 0)
      (_ : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
      (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : Nonempty S) (_ : SecondCountableTopology S)
      (_ : SigmaCompactSpace S) (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : ChartedSpace V₂ S) (_ : IsManifold I₂ ∞ S)
      (W : WeaklyFutureTrappedSurface g T D S)
      (B₀ : Type) (_ : TopologicalSpace B₀) (_ : T2Space B₀) (_ : CompactSpace B₀)
      (_ : ConnectedSpace B₀) (_ : SecondCountableTopology B₀) (_ : SigmaCompactSpace B₀)
      (_ : MeasurableSpace B₀) (_ : BorelSpace B₀) (_ : ChartedSpace V₂ B₀) (_ : IsManifold I₂ ∞ B₀)
      (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀),
      IsGloballyHyperbolic T ∧
      g.IsVacuum ∧
      0 < inducedAreaMeasure g W.ι Set.univ ∧
      inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
      inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} =
        2 * inducedAreaMeasure g W.ι Set.univ) := by
  refine ⟨Spacetime,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,metric,orientation,connection,connection_compatible,connection_torsion,
    connection_smooth,Torus,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,trappedSource,
    Torus,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,incomingSheet,globallyHyperbolic,isVacuum,?_,?_,exact_shadow⟩
  · exact inducedAreaMeasure_univ_pos metric source source_smooth source_spacelike
  · exact inducedAreaMeasure_univ_lt_top metric source source_smooth source_spacelike

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
