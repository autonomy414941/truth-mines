module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonGeometry
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Module
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # Intrinsic transport along the embedded null horizon

The covariant derivative along a genuine embedded submanifold depends only
on its restriction. A local immersion chart supplies tangent test fields.
The generator's recurrent line and the pointwise definition of surface
gravity then give smooth local coefficient functions, rather than imposing
an extension of the horizon identity to the ambient open set.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle IsManifold
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open SpacelikeMarking CurvatureOperator
variable {X E H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace X H] [IsManifold 𝓘(ℝ,X) ∞ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₕ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField Iₘ M
local notation "Conn" => CovariantDerivative Iₘ E (TangentSpace Iₘ : M → Type _)

/-- The genuine connection restricts tangentially along any smooth map.
Only equality of the ambient vector fields along the map near the point
is needed; no ambient equality of extensions is assumed. -/
theorem covariant_action_eq_along (D : Conn) (f : H → M) (hf : ContMDiff Iₕ Iₘ ∞ f)
    (q : H) (Y Z : Fld) (hY : MDiffAt (T% Y) (f q)) (hZ : MDiffAt (T% Z) (f q))
    (heq : ∀ᶠ s in 𝓝 q, Y (f s) = Z (f s)) (v : TangentSpace Iₕ q) :
    D Y (f q) (mfderiv Iₕ Iₘ f q v) = D Z (f q) (mfderiv Iₕ Iₘ f q v) := by
  let c := chartAt E (f q)
  have hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := chart_mem_maximalAtlas _
  have hp : f q ∈ c.source := mem_chart_source E _
  let b := Module.finBasis ℝ E
  have e : (AtlasConnection.coordinateVelocity c Y ∘ f) =ᶠ[𝓝 q]
      (AtlasConnection.coordinateVelocity c Z ∘ f) := by
    filter_upwards [heq] with s hs
    exact congrArg (fun w => mfderiv Iₘ Iₘ (c : M → E) (f s) w) hs
  have hdy := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Y hY
  have hdz := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Z hZ
  have chY := mvfderiv_comp_apply q hdy (hf.contMDiffAt.mdifferentiableAt (by simp)) v
  have chZ := mvfderiv_comp_apply q hdz (hf.contMDiffAt.mdifferentiableAt (by simp)) v
  have ev : mvfderiv Iₕ (AtlasConnection.coordinateVelocity c Y ∘ f) q v =
      mvfderiv Iₕ (AtlasConnection.coordinateVelocity c Z ∘ f) q v :=
    DFunLike.congr_fun (e.mfderiv_eq (I := Iₕ) (I' := Iₘ)) v
  have erate := chY.symm.trans (ev.trans chZ)
  apply (AtlasChart.deriv_invertible c hc hp).injective
  change mvfderiv Iₘ (c : M → E) (f q) (D Y (f q) (mfderiv Iₕ Iₘ f q v)) =
    mvfderiv Iₘ (c : M → E) (f q) (D Z (f q) (mfderiv Iₕ Iₘ f q v))
  rw [AtlasChart.projected_covariant_action_vec b c hc D hp Y hY,
    AtlasChart.projected_covariant_action_vec b c hc D hp Z hZ,erate]
  rw [show AtlasConnection.coordinateVelocity c Y (f q) = AtlasConnection.coordinateVelocity c Z (f q) from e.eq_of_nhds]

/-- In a genuine immersion chart any tangent vector admits an actual local
smooth ambient extension tangent to the immersed submanifold throughout
the source chart. -/
theorem exists_tangent_ambient_extension (f : H → M)
    (hf : Manifold.IsSmoothEmbedding Iₕ Iₘ ∞ f) (q : H) (v : TangentSpace Iₕ q) :
    ∃ Y : Fld, Y (f q) = mfderiv Iₕ Iₘ f q v ∧
      (∃ U : Set M, IsOpen U ∧ f q ∈ U ∧ CMDiff[U] ∞ (T% Y)) ∧
      (∀ᶠ s in 𝓝 q, Y (f s) ∈ LinearMap.range (mfderiv Iₕ Iₘ f s).toLinearMap) := by
  let e := hf.isImmersion.isImmersionAt q
  let c := e.domChart
  let d := e.codChart
  let L : X →L[ℝ] E := e.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X e.complement)
  let a := mfderiv Iₕ Iₕ (c : H → X) q v
  let Y := AtlasChart.field d (L a)
  have hc := e.domChart_mem_maximalAtlas
  have hd := e.codChart_mem_maximalAtlas
  have hq := e.mem_domChart_source
  have hfq := e.mem_codChart_source
  have hcEq (s : H) (hs : s ∈ c.source) : d (f s) = L (c s) := by
    have ss : (c.extend Iₕ) s ∈ (c.extend Iₕ).target :=
      (c.extend Iₕ).map_source (by simpa)
    have he := e.writtenInCharts ss
    change (d.extend Iₘ) (f ((c.extend Iₕ).symm ((c.extend Iₕ) s))) = _ at he
    rw [(c.extend Iₕ).left_inv (by simpa)] at he
    change d (f s) = L (c s) at he
    exact he
  have eqDeriv (s : H) (hs : s ∈ c.source) (t : TangentSpace Iₕ s) :
      mfderiv Iₘ Iₘ (d : M → E) (f s) (mfderiv Iₕ Iₘ f s t) = L (mfderiv Iₕ Iₕ (c : H → X) s t) := by
    have ev : (d ∘ f) =ᶠ[𝓝 s] (L ∘ c) := by
      filter_upwards [c.open_source.mem_nhds hs] with z hz
      exact hcEq z hz
    have h₁ := mvfderiv_comp_apply s
      ((contMDiffAt_of_mem_maximalAtlas hd (e.source_subset_preimage_source hs)).mdifferentiableAt (by simp))
      (hf.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) t
    have hL : MDifferentiableAt Iₕ Iₘ (L : X → E) (c s) :=
      (contMDiffAt_iff_contDiffAt.mpr (L.contDiff.contDiffAt : ContDiffAt ℝ ∞ (L : X → E) (c s))).mdifferentiableAt (by simp)
    have h₂ := mvfderiv_comp_apply s hL
      ((contMDiffAt_of_mem_maximalAtlas hc hs).mdifferentiableAt (by simp)) t
    have he : mvfderiv Iₕ (d ∘ f) s t = mvfderiv Iₕ (L ∘ c) s t :=
      DFunLike.congr_fun (ev.mfderiv_eq (I := Iₕ) (I' := Iₘ)) t
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at h₂
    exact h₁.symm.trans (he.trans h₂)
  refine ⟨Y, ?_, ⟨d.source,d.open_source,hfq, fun p hp =>
    (AtlasChart.field_smooth d hd (L a) hp).contMDiffWithinAt⟩, ?_⟩
  · apply (AtlasChart.deriv_invertible d hd hfq).injective
    rw [AtlasChart.push_field d hd (L a) hfq,eqDeriv q hq v]
  · filter_upwards [c.open_source.mem_nhds hq] with s hs
    have hfs := e.source_subset_preimage_source hs
    refine ⟨AtlasChart.field c a s,?_⟩
    apply (AtlasChart.deriv_invertible d hd hfs).injective
    change mfderiv Iₘ Iₘ (d : M → E) (f s) (mfderiv Iₕ Iₘ f s (AtlasChart.field c a s)) =
      mfderiv Iₘ Iₘ (d : M → E) (f s) (AtlasChart.field d (L a) (f s))
    rw [eqDeriv s hs,AtlasChart.push_field c hc a hs,AtlasChart.push_field d hd (L a) hfs]

namespace KillingHorizon
variable {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H)
variable (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
  (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
variable (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

/-- The genuine covariant derivative of tangent ambient field germs along
the horizon remains tangent. This is obtained from recurrence of the
normal generator and actual metric compatibility. -/
theorem tangent_covariant {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (Y : Fld) (hY : MDiffAt (T% Y) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
    (hT : ∀ᶠ s in 𝓝 q, Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) ∈ A.tangent s)
    (v : TangentSpace Iₕ q) :
    D Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) ∈ A.tangent q := by
  let t := mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v
  have ht' : t ∈ A.tangent q := ⟨v,rfl⟩
  have hK := ((KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)).mdifferentiableAt (by simp)
  have he : (G.toPseudoRiemannianMetric.pairField (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) Y ∘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A)) =ᶠ[𝓝 q] (fun _ => 0) := by
    filter_upwards [hT] with s hs
    exact (A.tangent_iff_normal s _).1 hs
  have ch := mvfderiv_comp_apply q (G.toPseudoRiemannianMetric.pairField_mdifferentiableAt (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) hK hY)
    ((KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v
  have ez : mvfderiv Iₕ (G.toPseudoRiemannianMetric.pairField (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) Y ∘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A)) q v = 0 := by
    have ee := DFunLike.congr_fun (he.mfderiv_eq (I := Iₕ) (I' := 𝓘(ℝ,ℝ))) v
    change _ = mvfderiv Iₕ (fun _ : H => (0:ℝ)) q v at ee
    rw [mvfderiv_const,zero_apply] at ee
    exact ee
  have ch0 := ez.symm.trans ch
  have hm := hc ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) Y hK hY t
  change mvfderiv Iₘ (G.toPseudoRiemannianMetric.pairField (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) Y) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) t =
    G.toPseudoRiemannianMetric.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) t) (Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) +
    G.toPseudoRiemannianMetric.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (D Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) t) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) at hm
  obtain ⟨a,ha,_⟩ := A.covariant_generator_tangent D hc ht q t ht'
  have hy := (A.tangent_iff_normal q _).1 hT.self_of_nhds
  rw [ha,map_smul,smul_apply,smul_eq_mul,hy,mul_zero,zero_add,G.toPseudoRiemannianMetric.symmetric] at hm
  exact (A.tangent_iff_normal q _).2 (ch0.trans hm).symm

/-- A smooth ambient field which belongs along the horizon to the
nonvanishing generator line has a smooth ambient local scalar coefficient.
Only the equality along the horizon is asserted: no extension of the
recurrence identity to a whole neighborhood is used. -/
private theorem exists_smooth_line_coefficient {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (q : H) (W : Fld)
    (hW : ContMDiffAt Iₘ (Iₘ).tangent ∞ (T% W) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
    (hline : ∀ᶠ s in 𝓝 q, ∃ a : ℝ, W ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) = a • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)) :
    ∃ φ : M → ℝ, ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ φ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ∧
      (∀ᶠ s in 𝓝 q, W ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) = φ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)) := by
  let p := (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  let c := chartAt E p
  have hc' : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let C := AtlasConnection.coordinateVelocity c (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  let B := AtlasConnection.coordinateVelocity c W
  have hC : ContMDiffAt Iₘ Iₘ ∞ C p := AtlasConnection.coordinateVelocity_smooth c hc' hp (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p)
  have hB : ContMDiffAt Iₘ Iₘ ∞ B p := AtlasConnection.coordinateVelocity_smooth c hc' hp W hW
  have hnon : C p ≠ 0 := by
    intro h
    apply (KillingHorizon.generator_ne_zero (X := X) (E := E) (M := M) (H := H) (G := G) A) q
    apply (AtlasChart.deriv_invertible c hc' hp).injective
    change (mfderiv Iₘ Iₘ (c : M → E) p) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) =
      (mfderiv Iₘ Iₘ (c : M → E) p) 0
    rw [map_zero]
    exact h
  let b := Module.finBasis ℝ E
  have hex : ∃ i, b.repr (C p) i ≠ 0 := by
    by_contra! he
    apply hnon
    apply b.repr.injective
    ext i
    rw [he,map_zero,Finsupp.zero_apply]
  obtain ⟨i,hi⟩ := hex
  let l := (b.coord i).toContinuousLinearMap
  have hgood : l (C p) ≠ 0 := hi
  let φ : M → ℝ := fun r => l (B r) / l (C r)
  have hnum : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ (l ∘ B) p :=
    (contMDiffAt_iff_contDiffAt.mpr l.contDiff.contDiffAt).comp p hB
  have hden : ContMDiffAt Iₘ 𝓘(ℝ,ℝ) ∞ (l ∘ C) p :=
    (contMDiffAt_iff_contDiffAt.mpr l.contDiff.contDiffAt).comp p hC
  have hn : ∀ᶠ s in 𝓝 q, l (C ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)) ≠ 0 :=
    (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff.continuous.continuousAt.eventually (hden.continuousAt.eventually_ne hgood)
  refine ⟨φ,hnum.div₀ hden hgood,?_⟩
  filter_upwards [hline,hn] with s h hne
  obtain ⟨a,ha⟩ := h
  have e := congrArg (fun w => l (mfderiv Iₘ Iₘ (c : M → E) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) w)) ha
  simp only [map_smul,smul_eq_mul] at e
  have e' : φ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) = a := (div_eq_iff hne).2 e
  rwa [e']

/-- Smoothness of the actual surface gravity follows from the local quotient
of two genuine coordinate components of the generator and its covariant
derivative. No choice of coefficient is assumed smooth. -/
theorem surfaceGravity_smooth {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
    (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) : ContMDiff Iₕ 𝓘(ℝ,ℝ) ∞ (A.surfaceGravity D hc ht) := by
  intro q
  let W := along D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  have hw : ContMDiffAt Iₘ (Iₘ).tangent ∞ (T% W) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) :=
    ((CurvatureHessian.along_contMDiffOn D hs isOpen_univ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn
      (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) trivial).contMDiffAt Filter.univ_mem
  obtain ⟨φ,hφ,he⟩ := A.exists_smooth_line_coefficient q W hw
    (Filter.Eventually.of_forall fun s => ⟨A.surfaceGravity D hc ht s,A.surfaceGravity_spec D hc ht s⟩)
  have hEq : (A.surfaceGravity D hc ht) =ᶠ[𝓝 q] φ ∘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) := by
    filter_upwards [he] with s hs'
    exact ((A.covariant_generator_tangent D hc ht s _ (A.generator_tangent s)).choose_spec.2 _ hs').symm
  exact (hφ.comp q (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff.contMDiffAt).congr_of_eventuallyEq hEq

/-- The curvature identity defining the tangential derivative of surface
gravity, derived from Killing transport and the generator line recurrence. -/
theorem curvature_generator_surfaceGravity {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
    (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₕ q) :
    curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) =
      mvfderiv Iₕ (A.surfaceGravity D hc ht) q v • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) := by
  let p := (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  let t := mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v
  let W := along D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  have ht' : t ∈ A.tangent q := ⟨v,rfl⟩
  have hw : ContMDiffAt Iₘ (Iₘ).tangent ∞ (T% W) p :=
    ((CurvatureHessian.along_contMDiffOn D hs isOpen_univ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn
      (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn) p trivial).contMDiffAt Filter.univ_mem
  obtain ⟨φ,hφ,he⟩ := A.exists_smooth_line_coefficient q W hw
    (Filter.Eventually.of_forall fun s => ⟨A.surfaceGravity D hc ht s,A.surfaceGravity_spec D hc ht s⟩)
  have hEq : (A.surfaceGravity D hc ht) =ᶠ[𝓝 q] φ ∘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) := by
    filter_upwards [he] with s hs'
    exact ((A.covariant_generator_tangent D hc ht s _ (A.generator_tangent s)).choose_spec.2 _ hs').symm
  have hφp : φ p = A.surfaceGravity D hc ht q := hEq.eq_of_nhds.symm
  have hk := ((KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p).mdifferentiableAt (by simp)
  have hmφ := hφ.mdifferentiableAt (by simp)
  have hφK : MDiffAt (T% (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A))) p := hmφ.smul_section hk
  have e := covariant_action_eq_along D (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff q W (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A))
    (hw.mdifferentiableAt (by simp)) hφK he v
  have ch := mvfderiv_comp_apply q hmφ ((KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v
  have hEqv : mvfderiv Iₕ (A.surfaceGravity D hc ht) q v =
      mvfderiv Iₕ (φ ∘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A)) q v :=
    DFunLike.congr_fun (hEq.mfderiv_eq (I := Iₕ) (I' := 𝓘(ℝ,ℝ))) v
  have ch0 := hEqv.trans ch
  obtain ⟨a,ha,_⟩ := A.covariant_generator_tangent D hc ht q t ht'
  obtain ⟨s,hs',hX⟩ := exists_contMDiffOn_extend (k := ∞) Iₘ E t
  let U := interior s
  have hU : IsOpen U := isOpen_interior
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr hs'
  have hXs : CMDiff[U] ∞ (T% (extend E t)) := hX.mono interior_subset
  have hkU : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) U := ⟨fun r hr => (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A).1 r trivial,fun r hr => (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A).2 r trivial⟩
  have hR := KillingTransport.killing_second_covariant_derivative G.toPseudoRiemannianMetric D hs hc ht (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (extend E t) (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
    hU hpU (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn hkU hXs (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn
  have hXpt : extend E t p = t := FiberBundle.extend_apply_self E t
  simp only [KillingTransport.secondCovariant] at hR
  rw [hXpt] at hR
  change curvatureTensor D hs ht p t ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) = _
  rw [← hR]
  change D W p t - D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p (D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p t) = _
  change D W p t = D (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)) p t at e
  change mvfderiv Iₕ (A.surfaceGravity D hc ht) q v = mvfderiv Iₘ φ p t at ch0
  rw [e,D.isCovariantDerivativeOnUniv.leibniz hk hmφ]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,smul_apply]
  change D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p t = a • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p at ha
  have hkappa := A.surfaceGravity_spec D hc ht q
  change D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) = A.surfaceGravity D hc ht q • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p at hkappa
  rw [← ch0,ha,map_smul,hkappa,hφp]
  module

/-- Killing transport of two horizon-tangent directions preserves the
normal generator line. -/
theorem curvature_with_generator_line {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
    (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (t u : TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
    (ht' : t ∈ A.tangent q) (hu : u ∈ A.tangent q) :
    curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) t ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) u ∈ ℝ ∙ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) := by
  let p := (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  have htMem := ht'
  obtain ⟨v,hv⟩ := ht'
  obtain ⟨w,hw⟩ := hu
  obtain ⟨Y,hY,⟨V,hV,hpV,hYs⟩,hT⟩ := exists_tangent_ambient_extension (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A) q w
  have hYp : Y p = u := hY.trans hw
  let W := along D Y (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)
  have hWs : CMDiff[V] ∞ (T% W) := CurvatureHessian.along_contMDiffOn D hs hV Y (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) hYs (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn
  have hW := (hWs p hpV).contMDiffAt (hV.mem_nhds hpV)
  have hYd := ((hYs p hpV).contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
  obtain ⟨φ,hφ,he⟩ := A.exists_smooth_line_coefficient q W hW (hT.mono fun s hs' =>
    (A.covariant_generator_tangent D hc ht s (Y ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)) hs').exists)
  have hK := ((KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p).mdifferentiableAt (by simp)
  have hφd := hφ.mdifferentiableAt (by simp)
  have hφK : MDiffAt (T% (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A))) p := hφd.smul_section hK
  have e := covariant_action_eq_along D (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) (KillingHorizon.embedded (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiff q W (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A))
    (hW.mdifferentiableAt (by simp)) hφK he v
  have e' : D W p t = D (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)) p t :=
    (congrArg (D W p) hv.symm).trans (e.trans (congrArg (D (φ • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A)) p) hv))
  rw [D.isCovariantDerivativeOnUniv.leibniz hK hφd] at e'
  have hline : D W p t ∈ ℝ ∙ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p := by
    obtain ⟨a,ha,_⟩ := A.covariant_generator_tangent D hc ht q t htMem
    rw [e']
    simp only [add_apply,ContinuousLinearMap.smulRight_apply,smul_apply]
    change D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p t = a • (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p at ha
    rw [ha]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hDt : D Y p t ∈ A.tangent q := by
    rw [← hv]
    exact A.tangent_covariant D hc ht q Y hYd hT v
  have hline' : D (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p (D Y p t) ∈ ℝ ∙ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p := by
    obtain ⟨a,ha,_⟩ := A.covariant_generator_tangent D hc ht q _ hDt
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨s,hs',hXs⟩ := exists_contMDiffOn_extend (k := ∞) Iₘ E t
  let U := V ∩ interior s
  have hU : IsOpen U := hV.inter isOpen_interior
  have hpU : p ∈ U := ⟨hpV,mem_interior_iff_mem_nhds.mpr hs'⟩
  have hX : CMDiff[U] ∞ (T% (extend E t)) := hXs.mono (inter_subset_right.trans interior_subset)
  have hkU : G.toPseudoRiemannianMetric.IsIntrinsicKillingOn (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) U := ⟨fun r hr => (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A).1 r trivial,fun r hr => (KillingHorizon.killing (X := X) (E := E) (M := M) (H := H) (G := G) A).2 r trivial⟩
  have hR := KillingTransport.killing_second_covariant_derivative G.toPseudoRiemannianMetric D hs hc ht (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) (extend E t) Y
    hU hpU (KillingHorizon.smooth_generator (X := X) (E := E) (M := M) (H := H) (G := G) A).contMDiffOn hkU hX (hYs.mono inter_subset_left)
  have hXpt : extend E t p = t := FiberBundle.extend_apply_self E t
  simp only [KillingTransport.secondCovariant] at hR
  rw [hXpt] at hR
  change curvatureTensor D hs ht p t ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) u ∈ ℝ ∙ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p
  rw [← hYp,← hR]
  exact Submodule.sub_mem _ hline hline'

/-- The intrinsic curvature maps the null generator line into itself for
any two genuinely tangent directions, by the actual algebraic Bianchi identity. -/
theorem curvature_tangent_generator_line {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
    (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U) (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (t u : TangentSpace Iₘ ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
    (ht' : t ∈ A.tangent q) (hu' : u ∈ A.tangent q) :
    curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) t u ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ∈ ℝ ∙ (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) := by
  let p := (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  have h₁ := A.curvature_with_generator_line D hs hc ht q t u ht' hu'
  have h₂ := A.curvature_with_generator_line D hs hc ht q u t hu' ht'
  have e := curvatureTensor_bianchi D hs ht p t u ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p)
  have sk : curvatureTensor D hs ht p ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) t u = -curvatureTensor D hs ht p t ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) u :=
    curvature_skew D (extend E ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p)) (extend E t) (extend E u) p
  rw [sk] at e
  have eq : curvatureTensor D hs ht p t u ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) =
      curvatureTensor D hs ht p t ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) u - curvatureTensor D hs ht p u ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p) t := by
    have e' := eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using e)
    exact eq_sub_of_add_eq e'
  rw [eq]
  exact Submodule.sub_mem _ h₁ h₂

end KillingHorizon
end TruthMines.Core.Geometry.Lorentzian
