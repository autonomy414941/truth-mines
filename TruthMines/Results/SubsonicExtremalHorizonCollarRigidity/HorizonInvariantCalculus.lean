/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonMixedRicci

/-!
# Generator invariance of actual horizon jets

On the real radius-zero part of a normal chart a zero generator
derivative implies invariance under every generator translation.
Invariance is preserved by tangential differentiation on the slice,
finite sums and products. These are the exact operations in the
angular horizon Ricci equation; no off-horizon stationarity is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

/-- Invariance only on the true radius-zero slice. -/
def HorizonTimeInvariant (f : E → ℝ) : Prop :=
  ∀ s : ℝ, ∀ z ∈ c.spacetimeDomain, z 1 = 0 →
    f (HorizonShell4.vTranslationFlow s z) = f z

theorem horizon_timeInvariant_of_D0_zero {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f c.spacetimeDomain)
    (h : ∀ z ∈ c.spacetimeDomain, z 1 = 0 → D 0 f z = 0) :
    c.HorizonTimeInvariant f := by
  intro s z hz hr
  let y := proj4 z
  have hy : y ∈ c.coord.target := hz
  let F := fun v : ℝ => f (generatorLine y v)
  have hd (v : ℝ) : HasDerivAt F 0 v := by
    have hh := c.hasDerivAt_generatorLine hf hy v
    rw [h _ (c.generatorLine_mem hy v) (show generatorLine y v 1 = 0 from hr)] at hh
    exact hh
  have hconst := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt)
    (fun v => (hd v).deriv) (z 0 + s) (z 0)
  change f (embed4 (z 0 + s) (proj4 z)) = f (embed4 (z 0) (proj4 z)) at hconst
  simpa only [HorizonShell4.vTranslationFlow, embed4_proj4] using hconst

lemma HorizonTimeInvariant.const (a : ℝ) :
    c.HorizonTimeInvariant (fun _ => a) := fun _ _ _ _ => rfl

lemma HorizonTimeInvariant.add {f g : E → ℝ} (hf : c.HorizonTimeInvariant f)
    (hg : c.HorizonTimeInvariant g) : c.HorizonTimeInvariant (fun z => f z + g z) := by
  intro s z hz hr
  exact congrArg₂ (fun a b : ℝ => a + b) (hf s z hz hr) (hg s z hz hr)

lemma HorizonTimeInvariant.sub {f g : E → ℝ} (hf : c.HorizonTimeInvariant f)
    (hg : c.HorizonTimeInvariant g) : c.HorizonTimeInvariant (fun z => f z - g z) := by
  intro s z hz hr
  exact congrArg₂ (fun a b : ℝ => a - b) (hf s z hz hr) (hg s z hz hr)

lemma HorizonTimeInvariant.mul {f g : E → ℝ} (hf : c.HorizonTimeInvariant f)
    (hg : c.HorizonTimeInvariant g) : c.HorizonTimeInvariant (fun z => f z * g z) := by
  intro s z hz hr
  exact congrArg₂ (fun a b : ℝ => a * b) (hf s z hz hr) (hg s z hz hr)

lemma HorizonTimeInvariant.sum {ι : Type*} (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, c.HorizonTimeInvariant (f i)) :
    c.HorizonTimeInvariant (fun z => ∑ i ∈ t, f i z) := by
  intro s z hz hr
  exact Finset.sum_congr rfl fun i hi => hf i hi s z hz hr

/-- Partial derivatives tangent to the horizon retain its generator
invariance. The equality is only used on radius-zero points, not on
a spacetime neighborhood. -/
theorem HorizonTimeInvariant.D_tangential {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f c.spacetimeDomain)
    (h : c.HorizonTimeInvariant f) {i : I} (hi : i ≠ 1) :
    c.HorizonTimeInvariant (D i f) := by
  intro s z hz hr
  let T := HorizonShell4.vTranslationFlow s
  have hmaps : MapsTo T c.spacetimeDomain c.spacetimeDomain := fun _ hy => hy
  have hs : ContDiff ℝ ∞ T := by
    dsimp [T]
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact contDiff_id.add contDiff_const
  have ht : ContDiffOn ℝ ∞ (fun y => f (T y) - f y) c.spacetimeDomain :=
    (hf.comp hs.contDiffOn hmaps).sub hf
  have hzero : ∀ y ∈ c.spacetimeDomain, y 1 = 0 → f (T y) - f y = 0 :=
    fun y hy hy0 => sub_eq_zero.mpr (h s y hy hy0)
  have hd := D_tangent_zero c.spacetimeDomain_open ht hzero hz hr hi
  have hfz : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hft : DifferentiableAt ℝ f (T z) :=
    (hf.contDiffAt (c.spacetimeDomain_open.mem_nhds (hmaps hz))).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T z := hs.contDiffAt.differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun y => f (T y)) z := hft.comp z hT
  change Coordinate.partialAlong e i (fun y => f (T y) - f y) z = 0 at hd
  rw [Coordinate.partialAlong_sub e hcomp hfz] at hd
  unfold Coordinate.partialAlong at hd
  have heq := fderiv_comp z hft hT
  change fderiv ℝ (fun y => f (T y)) z =
    (fderiv ℝ f (T z)).comp (fderiv ℝ T z) at heq
  rw [heq, show fderiv ℝ T z = ContinuousLinearMap.id ℝ E from
    HorizonShell4.vTranslationFlow_fderiv s z, ContinuousLinearMap.comp_id] at hd
  exact sub_eq_zero.mp hd

/-- The periodic zeroth angular metric is generator-invariant, on
the horizon only. -/
lemma horizon_angularMetric_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a b : Fin 3) :
    c.HorizonTimeInvariant (fun z => c.angularMetric g z a b) := by
  apply c.horizon_timeInvariant_of_D0_zero (c.metric_smooth hg (angularIndex a) (angularIndex b))
  intro z hz hr
  exact congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz hr) a) b

lemma horizon_angularInverse_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a b : Fin 3) :
    c.HorizonTimeInvariant (fun z => (c.angularMetric g z)⁻¹ a b) := by
  intro s z hz hr
  have he : c.angularMetric g (HorizonShell4.vTranslationFlow s z) = c.angularMetric g z := by
    ext i j
    exact c.horizon_angularMetric_invariant hg hΩ i j s z hz hr
  exact congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ => m⁻¹ a b) he

lemma horizon_twist_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a : Fin 3) :
    c.HorizonTimeInvariant (D 1 (fun z => c.metric g z 0 (angularIndex a))) :=
  c.horizon_timeInvariant_of_D0_zero
    (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 (angularIndex a)) 1)
    (fun _ hz hr => c.horizon_twist_generator_deriv_zero hg hΩ hz hr a)

/-- A periodic scalar with a constant derivative has zero derivative.
This real-line version uses the actual period, not a normalized angle. -/
theorem periodic_constant_derivative_zero {F : ℝ → ℝ} {P d : ℝ}
    (hP : 0 < P) (hper : Function.Periodic F P)
    (hD : ∀ t : ℝ, HasDerivAt F d t) : d = 0 := by
  have hc : ContinuousOn F (Icc 0 P) := fun t _ => (hD t).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (Ioo 0 P) := fun t _ => (hD t).differentiableAt.differentiableWithinAt
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope F hP hc hd
  have hper0 : F P = F 0 := by simpa using hper 0
  rw [(hD t).deriv, hper0, sub_self, zero_div] at ht
  exact ht

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
