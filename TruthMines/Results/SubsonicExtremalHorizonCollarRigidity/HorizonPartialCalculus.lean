/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.GaussianNullBlock
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.RaychaudhuriTrace
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coordinate differentiations along the actual horizon

A smooth function zero on the radius-zero part of an open normal
chart has zero tangential derivatives there. The unrestricted
generator coordinate permits differentiation on the full real line.
The proofs use the actual affine coordinate lines and Fréchet
derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma D_smooth {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : I) : ContDiffOn ℝ ∞ (D i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

lemma D_congr_nhds {x : E} {f h : E → ℝ} (he : f =ᶠ[𝓝 x] h) (i : I) :
    D i f x = D i h x := by
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong
  rw [he.fderiv_eq]

lemma affineLine_hasDerivAt (x u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • u) u t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const u).const_add x

/-- Actual tangential derivative of a function vanishing on the
radius-zero slice of an open chart. -/
lemma D_tangent_zero {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∈ U, x 1 = 0 → f x = 0)
    {x : E} (hx : x ∈ U) (hr : x 1 = 0) {i : I} (hi : i ≠ 1) :
    D i f x = 0 := by
  let line := fun t : ℝ => x + t • e i
  have hline : line 0 = x := by simp [line]
  have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdx : DifferentiableAt ℝ f (line 0) := by rwa [hline]
  have hcomp := hdx.hasFDerivAt.comp_hasDerivAt 0 (affineLine_hasDerivAt x (e i) 0)
  have hcont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun t => f (line t)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    have hU' : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ U :=
      hcont.continuousAt.tendsto.eventually (show U ∈ 𝓝 (line 0) by rw [hline]; exact hU.mem_nhds hx)
    filter_upwards [hU'] with t ht
    apply h0 (line t) ht
    change x 1 + t * e i 1 = 0
    rw [hr]
    simp [e, Pi.single_apply, Ne.symm hi]
  have hzero : HasDerivAt (fun t => f (line t)) 0 0 :=
    (hasDerivAt_const 0 0).congr_of_eventuallyEq hev
  have hh := hcomp.unique hzero
  change fderiv ℝ f (line 0) (e i) = 0 at hh
  rwa [hline] at hh

lemma D_const_on_open {U : Set E} (hU : IsOpen U) {f : E → ℝ} {k : ℝ}
    (h : ∀ y ∈ U, f y = k) {x : E} (hx : x ∈ U) (i : I) :
    D i f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => k) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h y hy
  rw [D_congr_nhds he]
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong
  rw [(hasFDerivAt_const k x).fderiv, ContinuousLinearMap.zero_apply]

lemma D_commute {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (h : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (i j : I) :
    D i (D j f) x = D j (D i f) x :=
  TruthMines.Core.Geometry.Lorentzian.Coordinate.partial_comm e hU h hx i j

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- The generator line through a fixed spatial chart coordinate is
defined on all of ℝ. -/
def generatorLine (y : E4) (v : ℝ) : E := embed4 v y

lemma generatorLine_mem {y : E4} (hy : y ∈ c.coord.target) (v : ℝ) :
    c.generatorLine y v ∈ c.spacetimeDomain := hy

lemma generatorLine_hasDerivAt (y : E4) (v : ℝ) :
    HasDerivAt (c.generatorLine y) (e 0) v := by
  have he : c.generatorLine y = fun t : ℝ => embed4 0 y + t • e 0 := by
    funext t i
    refine Fin.cases ?_ (fun a => ?_) i <;> simp [generatorLine, embed4, e, Pi.single_apply]
  rw [he]
  exact affineLine_hasDerivAt _ _ _

lemma hasDerivAt_generatorLine {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f c.spacetimeDomain) {y : E4}
    (hy : y ∈ c.coord.target) (v : ℝ) :
    HasDerivAt (fun t => f (c.generatorLine y t)) (D 0 f (c.generatorLine y v)) v := by
  have hd := (hf.contDiffAt (c.spacetimeDomain_open.mem_nhds
    (c.generatorLine_mem hy v))).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt v (c.generatorLine_hasDerivAt y v)

lemma metric_generator_periodic {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω ≠ 0) {y : E4}
    (hy : y ∈ c.coord.target) (i j : I) :
    Function.Periodic (fun v => c.metric g (c.generatorLine y v) i j)
      (HorizonShell4.period Ω) := by
  intro v
  have h := c.spacetimeInverse_periodic hg hΩ (c.generatorLine_mem hy v)
  exact congrFun (congrFun h i) j

lemma metric_radial_deriv_zero {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (i j : I) :
    D i (fun y => c.metric g y 1 j) z = 0 ∧ D i (fun y => c.metric g y j 1) z = 0 := by
  constructor
  · exact D_const_on_open c.spacetimeDomain_open (fun y hy => c.metric_radial_row hg hy j) hz i
  · apply D_const_on_open c.spacetimeDomain_open (k := e j 0) _ hz i
    intro y hy
    rw [show c.metric g y j 1 = c.metric g y 1 j from
      congrFun (congrFun (c.metric_symmetric hg hy) 1) j]
    exact c.metric_radial_row hg hy j

lemma metric_horizon_time_tangent_deriv_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (hr : z 1 = 0) {i : I} (hi : i ≠ 1) :
    D i (fun y => c.metric g y 0 0) z = 0 ∧
      ∀ a : Fin 3, D i (fun y => c.metric g y 0 (angularIndex a)) z = 0 := by
  exact ⟨D_tangent_zero c.spacetimeDomain_open (c.metric_smooth hg 0 0)
    (fun _ hy h0 => c.metric_horizon_time_time hg hy h0) hz hr hi,
    fun a => D_tangent_zero c.spacetimeDomain_open (c.metric_smooth hg 0 (angularIndex a))
      (fun _ hy h0 => c.metric_horizon_time_angular hg hy h0 a) hz hr hi⟩

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
