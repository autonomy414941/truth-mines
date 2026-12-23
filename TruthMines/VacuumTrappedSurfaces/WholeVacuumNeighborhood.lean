module

public import TruthMines.VacuumTrappedSurfaces.GlobalNormalMetric
public import TruthMines.Core.Geometry.Lorentzian.MetricDescent

/-!
# A genuine vacuum spacetime neighborhood of every abstract initial point

The smooth Lorentzian metric on an open submanifold of the ordinary product
is built from the normal tensor germs. Ricci flatness is transported via
actual isometries on actual open sets; no coordinate-vacuum or global
space-time assumption on the candidate tensor is made.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.VacuumTrappedSurfaces.NormalDevelopment
open TruthMines.VacuumTrappedSurfaces.IsometryGerm
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "B₄" => Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}

structure WholeVacuumNeighborhood (h : PseudoRiemannianMetric I₃ S)
    (k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) where
  patch : ∀ p : S, LocalDevelopment h k p
  gauge : ∀ p, CoordinateGeodesicChart (patch p).metric (patch p).ambientChart ((patch p).spatial p)
  N : TopologicalSpace.Opens (ℝ × S)
  full : ∀ s : S, ((0:ℝ),s) ∈ N
  metric : LorentzianMetric I₄ N
  vacuum : metric.IsVacuum
  compare : ∀ s p : S, ((0:ℝ),s) ∈ (patch p).normalDomain (gauge p) →
    let q : N := ⟨((0:ℝ),s),full s⟩
    let e := ((patch p).normalMap (gauge p)).subtypeRestr (show Nonempty N from ⟨q⟩)
    ∃ (W : Set N) (op : IsOpen W), q ∈ (e.restrOpen W op).source ∧
      metric.IsLocalIsometry (patch p).metric (e.restrOpen W op)

theorem SmoothVacuumData.whole_vacuum_neighborhood [T2Space S] [SecondCountableTopology S] [Nonempty S]
    (data : SmoothVacuumData h k) : Nonempty (WholeVacuumNeighborhood h k) := by
  classical
  obtain ⟨P,A,N,g,full,real,all⟩ := data.glue_normal_tensors
  let ne : Nonempty N := ⟨⟨((0:ℝ),Classical.choice (inferInstance : Nonempty S)),full _⟩⟩
  let E (i : S) := ((P i).normalMap (A i)).subtypeRestr ne
  let inc := (Subtype.val : N → ℝ × S)
  let K := AtlasChart.pullbackBilinear (E := Vec4) (F := Vec4) (fun q : ℝ × S => g q) inc
  have fwd (i : S) : ContMDiffOn I₄ I₄ ∞ (E i : N → (P i).U) (E i).source :=
    AtlasChart.subtypeRestr_smooth ne _ fun _ hq => ((P i).normalMap_smooth (A i) hq).contMDiffWithinAt
  have inv (i : S) : ContMDiffOn I₄ I₄ ∞ ((E i).symm : (P i).U → N) (E i).target :=
    AtlasChart.subtypeRestr_inverse_smooth ne _ fun _ hq => ((P i).normalMap_inverse_smooth (A i) hq).contMDiffWithinAt
  have src (i : S) (q : N) (hd : q.val ∈ (P i).normalDomain (A i)) : q ∈ (E i).source := by
    simpa only [E,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hd.1
  have repr (i : S) (q : N) (hd : q.val ∈ (P i).normalDomain (A i))
      (eq : g =ᶠ[𝓝 q.val] (P i).normalCoefficients (A i)) :
      ∀ᶠ x in 𝓝 q, K x = AtlasChart.pullbackBilinear (P i).metric.form (E i : N → (P i).U) x := by
    have conv : Tendsto inc (𝓝 q) (𝓝 q.val) := continuous_subtype_val.continuousAt.tendsto
    filter_upwards [conv eq,conv (((P i).normalDomain (A i)).isOpen.mem_nhds hd)] with x hx xd
    have formEq : K x = AtlasChart.pullbackBilinear ((P i).normalForm (A i)) inc x := by
      exact congrArg (fun B : B₄ => B.bilinearComp (mfderiv I₄ I₄ inc x) (mfderiv I₄ I₄ inc x)) hx
    refine formEq.trans ?_
    exact AtlasChart.pullbackBilinear_comp (P i).metric.form
      (((P i).normalMap_smooth (A i) xd.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := I₄) (U := N) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨G,gf⟩ := AtlasChart.metric_of_germ_pullbacks (fun i : S => ↥(P i).U) (fun i => (P i).metric) K (by
    intro q
    obtain ⟨i,hd,eq⟩ := real q.val q.prop
    exact ⟨i,(E i : N → (P i).U),AtlasChart.localDiffeomorph_of_smooth_inverse (E i) (fwd i) (inv i)
      (src i q hd),repr i q hd eq⟩)
  have localIso (i : S) (q : N) (hd : q.val ∈ (P i).normalDomain (A i))
      (eq : g =ᶠ[𝓝 q.val] (P i).normalCoefficients (A i)) :
      ∃ (W : Set N) (op : IsOpen W), q ∈ ((E i).restrOpen W op).source ∧
        G.IsLocalIsometry (P i).metric ((E i).restrOpen W op) := by
    have dg : ∀ᶠ x in 𝓝 q, G.form x = AtlasChart.pullbackBilinear (P i).metric.form (E i : N → (P i).U) x := by
      filter_upwards [repr i q hd eq] with x hx
      exact (gf x).trans hx
    obtain ⟨W,op,qW,iso⟩ := AtlasChart.restrict_isometry_of_pullback_germ G (P i).metric (E i)
      (src i q hd) (fwd i) (inv i) dg
    exact ⟨W,op,qW,iso⟩
  refine ⟨⟨P,A,N,full,G,?_,?_⟩⟩
  · apply (isVacuum_iff_chartAt_ricci G).mpr
    intro q a b
    obtain ⟨i,hd,eq⟩ := real q.val q.prop
    obtain ⟨W,op,atq,iso⟩ := localIso i q hd eq
    exact chartAt_ricci_zero_of_vacuum_isometry G (P i).metric _ iso (P i).vacuum atq a b
  · intro s i hi
    exact localIso i ⟨((0:ℝ),s),full s⟩ hi (all s i hi)

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
