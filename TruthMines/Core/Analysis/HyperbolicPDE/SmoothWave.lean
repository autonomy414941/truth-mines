module

public import TruthMines.Core.Analysis.HyperbolicPDE.WaveEnergy
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Classical scalar wave jets

Joint C² regularity supplies the true spatial velocity differential and commutes it with
time differentiation. The proof works in actual manifold charts and uses the symmetry of
the second Fréchet derivative. On a boundaryless slice, a classical field on an open
time cylinder therefore supplies all kinematic hypotheses of the variational energy law.
-/

@[expose] public section
noncomputable section
open Bundle Filter Set
open scoped Topology ContDiff Manifold

namespace TruthMines.Core.Analysis.HyperbolicPDE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem mixed_time_space {U : ℝ × V → ℝ} (t : ℝ) (x : V) (h : ContDiffAt ℝ 2 U (t,x)) :
    HasDerivAt (fun r => fderiv ℝ (fun y => U (r,y)) x)
      (fderiv ℝ (fun y => deriv (fun r => U (r,y)) t) x) t := by
  let D := fderiv ℝ U
  let A := fderiv ℝ D (t,x)
  let e : ℝ × V := (1,0)
  let j := ContinuousLinearMap.inr ℝ ℝ V
  let restrict := (ContinuousLinearMap.compL ℝ V (ℝ × V) ℝ).flip j
  let ev := ContinuousLinearMap.apply ℝ ℝ e
  have hD : DifferentiableAt ℝ D (t,x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hn : ∀ᶠ p in 𝓝 (t,x), DifferentiableAt ℝ U p :=
    (h.eventually (by decide)).mono fun _ hp => hp.differentiableAt (by norm_num)
  have nt : Tendsto (fun r : ℝ => (r,x)) (𝓝 t) (𝓝 (t,x)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have nx : Tendsto (fun y : V => (t,y)) (𝓝 x) (𝓝 (t,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hs : (fun r => fderiv ℝ (fun y => U (r,y)) x) =ᶠ[𝓝 t]
      fun r => restrict (D (r,x)) := by
    filter_upwards [nt.eventually hn] with r hr
    exact (hr.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)).fderiv
  have ht : (fun y => deriv (fun r => U (r,y)) t) =ᶠ[𝓝 x]
      fun y => ev (D (t,y)) := by
    filter_upwards [nx.eventually hn] with y hy
    exact (hy.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t y)).hasDerivAt.deriv
  have hr : HasDerivAt (fun r => restrict (D (r,x))) (restrict (A e)) t :=
    (restrict.hasFDerivAt.comp t (hD.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x))).hasDerivAt
  have hx : fderiv ℝ (fun y => ev (D (t,y))) x = ev.comp (A.comp j) :=
    (ev.hasFDerivAt.comp x (hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))).fderiv
  have symm : restrict (A e) = ev.comp (A.comp j) := by
    ext w
    exact (h.isSymmSndFDerivAt (by norm_num)).eq e (j w)
  rw [ht.fderiv_eq, hx, ← symm]
  exact hr.congr_of_eventuallyEq hs

/-- Differentiating a jointly C² scalar field in time gives a C¹ spatial slice. -/
private theorem time_deriv_space_C1 {U : ℝ × V → ℝ} (t : ℝ) (x : V) (h : ContDiffAt ℝ 2 U (t,x)) :
    ContDiffAt ℝ 1 (fun y => deriv (fun r => U (r,y)) t) x := by
  let D := fderiv ℝ U
  let e : ℝ × V := (1,0)
  let ev := ContinuousLinearMap.apply ℝ ℝ e
  have hD : ContDiffAt ℝ 1 D (t,x) := h.fderiv_right (m := 1) (by norm_num)
  have hx : ContDiff ℝ 1 (fun y : V => (t,y)) := contDiff_const.prodMk contDiff_id
  have hf : ContDiffAt ℝ 1 (fun y => ev (D (t,y))) x :=
    ev.contDiff.contDiffAt.comp x (hD.comp x hx.contDiffAt)
  apply hf.congr_of_eventuallyEq
  have hn : ∀ᶠ p in 𝓝 (t,x), DifferentiableAt ℝ U p :=
    (h.eventually (by decide)).mono fun _ hp => hp.differentiableAt (by norm_num)
  filter_upwards [hx.continuous.continuousAt.tendsto.eventually hn] with y hy
  exact (hy.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t y)).hasDerivAt.deriv

attribute [local instance] tangentNormable tangentSeminorm tangentNorm tangentScalar cotNorm cotSpace

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

private theorem spatialD_in_chart (x : S) (hint : Set.range J ∈ 𝓝 ((extChartAt J x) x))
    {φ : S → ℝ}
    (hφ : MDifferentiableAt J 𝓘(ℝ, ℝ) φ x) :
    spatialD J φ x =
      (fderiv ℝ (fun z => φ ((extChartAt J x).symm z)) ((extChartAt J x) x)).comp
        (mfderiv J 𝓘(ℝ, E) (extChartAt J x) x) := by
  rw [mfderiv_extChartAt_self]
  unfold spatialD mfderiv
  rw [ite_eq_left hφ, fderivWithin_of_mem_nhds hint]
  rfl

/-- Jointly C² fields have commuting time and spatial differentials at any point of a
spatial manifold away from its model boundary. Velocity is specified by the ordinary time derivative. -/
theorem velocity_regular_of_jointC2 {u v : ℝ → S → ℝ} (t : ℝ) (x : S)
    (hint : Set.range J ∈ 𝓝 ((extChartAt J x) x))
    (hU : ContMDiffAt ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (t,x))
    (hvt : ∀ y, HasDerivAt (fun r => u r y) (v t y) t) :
    ContMDiffAt J 𝓘(ℝ, ℝ) 1 (v t) x ∧
    HasDerivAt (fun r => spatialD J (u r) x) (spatialD J (v t) x) t := by
  let p := (extChartAt J x) x
  let c : E → S := (extChartAt J x).symm
  let U : ℝ × E → ℝ := fun q => u q.1 (c q.2)
  have hc : ContMDiffAt 𝓘(ℝ, E) J 2 c p := by
    have hh := contMDiffWithinAt_extChartAt_symm_range (I := J) (n := 2) x
      ((extChartAt J x).map_source (mem_extChartAt_source x))
    exact hh.contMDiffAt hint
  have hcoord : ContDiffAt ℝ 2 U (t,p) := by
    have he : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E))) ((𝓘(ℝ, ℝ)).prod J) 2
          (Prod.map id c) (t,p) :=
      (contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (n := 2)).prodMap hc
    have hcp : c p = x := (extChartAt J x).left_inv (mem_extChartAt_source x)
    have hp : ContMDiffAt ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (t,c p) :=
      hcp.symm ▸ hU
    have hh := hp.comp (t,p) he
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hh
  have hn : ∀ᶠ r in 𝓝 t,
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (r,x) :=
    (show Tendsto (fun r : ℝ => (r,x)) (𝓝 t) (𝓝 (t,x)) from
      (continuous_id.prodMk continuous_const).continuousAt).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp hU)
  have hu : ∀ᶠ r in 𝓝 t, MDifferentiableAt J 𝓘(ℝ, ℝ) (u r) x := by
    filter_upwards [hn] with r hr
    have hf : ContMDiff J ((𝓘(ℝ, ℝ)).prod J) 2 (fun y : S => (r,y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hr.comp x hf.contMDiffAt).mdifferentiableAt (by norm_num)
  have he := mixed_time_space t p hcoord
  have hv : (fun z => deriv (fun r => U (r,z)) t) = fun z => v t (c z) :=
    funext fun z => (hvt (c z)).deriv
  rw [hv] at he
  have hvc : ContDiffAt ℝ 1 (fun z => v t (c z)) p := by
    rw [← hv]
    exact time_deriv_space_C1 t p hcoord
  have hvs : ContMDiffAt J 𝓘(ℝ, ℝ) 1 (v t) x := by
    have ht := hvc.contMDiffAt.comp x (contMDiffAt_extChartAt (I := J) (n := 1) (x := x))
    apply ht.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := J) x] with y hy
    exact congrArg (v t) ((extChartAt J x).left_inv hy).symm
  refine ⟨hvs, ?_⟩
  let j := mfderiv J 𝓘(ℝ, E) (extChartAt J x) x
  let pull := (ContinuousLinearMap.compL ℝ (TangentSpace J x) E ℝ).flip j
  have hb := pull.hasFDerivAt.comp_hasDerivAt t he
  have heq : (fun r => spatialD J (u r) x) =ᶠ[𝓝 t]
      (fun r => pull (fderiv ℝ (fun z => U (r,z)) p)) :=
    hu.mono fun _ hr => spatialD_in_chart x hint hr
  have heq' : spatialD J (v t) x = pull (fderiv ℝ (fun z => v t (c z)) p) :=
    spatialD_in_chart x hint (hvs.mdifferentiableAt (by simp))
  rw [heq']
  exact hb.congr_of_eventuallyEq heq

/-- Genuine time derivative of a scalar field, taken at fixed spatial coordinate. -/
def timeDerivative (u : ℝ → S → ℝ) (t : ℝ) (x : S) := deriv (fun r => u r x) t

/-- Joint C² on the open spacetime cylinder yields *all* kinematic jet assumptions of
the wave theorem on a boundaryless slice. Velocity and acceleration are actual derivatives,
not freely supplied fields. The remaining assumptions concern the coefficients and
continuity of scalar energy-density contractions, not a tested PDE or an integrated law. -/
theorem waveRegularity_of_jointC2 [J.Boundaryless] (G : WaveCoefficients J (M := S))
    {T : Set ℝ} (hT : IsOpen T) (u : ℝ → S → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (T ×ˢ univ))
    (hm : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun r => G.mass r x) t)
    (ha : ∀ t ∈ T, ∀ x, DifferentiableAt ℝ (fun r => G.form r x) t)
    (he : ContinuousOn (Function.uncurry (energyDensity G u (timeDerivative u))) (T ×ˢ univ))
    (hr : ContinuousOn (Function.uncurry
      (rawRate G u (timeDerivative u) (timeDerivative (timeDerivative u)))) (T ×ˢ univ)) :
    WaveRegularityOn G T u (timeDerivative u) (timeDerivative (timeDerivative u)) := by
  have hul (t : ℝ) (ht : t ∈ T) (x : S) :
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, ℝ) 2 (Function.uncurry u) (t,x) :=
    (hu (t,x) ⟨ht,mem_univ _⟩).contMDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)
  have htime (t : ℝ) (ht : t ∈ T) (x : S) : ContDiffAt ℝ 2 (fun r => u r x) t := by
    have hf : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod J) 2 (fun r : ℝ => (r,x)) :=
      contMDiff_id.prodMk contMDiff_const
    exact ((hul t ht x).comp t hf.contMDiffAt).contDiffAt
  have hv (t : ℝ) (ht : t ∈ T) (x : S) :
      HasDerivAt (fun r => u r x) (timeDerivative u t x) t :=
    ((htime t ht x).differentiableAt (by norm_num)).hasDerivAt
  have jet (t : ℝ) (ht : t ∈ T) (x : S) :=
    velocity_regular_of_jointC2 t x
      (by simp only [ModelWithCorners.Boundaryless.range_eq_univ, Filter.univ_mem] :
        Set.range J ∈ 𝓝 ((extChartAt J x) x))
      (hul t ht x) (hv t ht)
  refine { velocity := hv
           acceleration := ?_
           spatial_jet := fun t ht x => (jet t ht x).2
           displacement_space := ?_
           velocity_space := fun t ht x => (jet t ht x).1
           mass_time := hm
           form_time := ha
           energy_cont := he
           raw_cont := hr }
  · intro t ht x
    exact (((htime t ht x).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasDerivAt
  · intro t ht x
    have hf : ContMDiff J ((𝓘(ℝ, ℝ)).prod J) 2 (fun y : S => (t,y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact ((hul t ht x).comp x hf.contMDiffAt).of_le (by norm_num)

end TruthMines.Core.Analysis.HyperbolicPDE
