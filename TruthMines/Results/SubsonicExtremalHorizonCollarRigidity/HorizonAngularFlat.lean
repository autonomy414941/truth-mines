/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularRicci

/-!
# The first radial angular jet of the periodic vacuum horizon

The angular Ricci source uses only horizon-invariant fields and
tangential derivatives. Thus the generator derivative of the first
radial angular metric jet is constant in each generator time.
Periodicity forces this derivative to vanish, without any assumption
of Killing invariance away from the horizon.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma angularConnection_horizonInvariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a i j : Fin 3) :
    c.HorizonTimeInvariant (fun z => c.angularConnection g z a i j) := by
  have hq (i j b : Fin 3) :
      c.HorizonTimeInvariant (angularD b (fun z => c.angularMetric g z i j)) :=
    HorizonTimeInvariant.D_tangential c (c.metric_smooth hg (angularIndex i) (angularIndex j))
      (c.horizon_angularMetric_invariant hg hΩ i j) (angularIndex_ne_radial b)
  unfold angularConnection Coordinate.christoffel
  exact HorizonTimeInvariant.mul c (HorizonTimeInvariant.const c (1 / 2 : ℝ))
    (HorizonTimeInvariant.sum c Finset.univ (fun b _ =>
      HorizonTimeInvariant.mul c (c.horizon_angularInverse_invariant hg hΩ a b)
        (HorizonTimeInvariant.sub c (HorizonTimeInvariant.add c (hq j b i) (hq i b j))
          (hq i j b))))

lemma angularRicci_horizonInvariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a b : Fin 3) :
    c.HorizonTimeInvariant (fun z => c.angularRicci g z a b) := by
  have hΓ (i j k d : Fin 3) :
      c.HorizonTimeInvariant (angularD d (fun z => c.angularConnection g z i j k)) :=
    HorizonTimeInvariant.D_tangential c (c.angularConnection_smooth hg i j k)
      (c.angularConnection_horizonInvariant hg hΩ i j k) (angularIndex_ne_radial d)
  have hi (i j k : Fin 3) := c.angularConnection_horizonInvariant hg hΩ i j k
  unfold angularRicci Coordinate.ricci Coordinate.riemann
  exact HorizonTimeInvariant.sum c Finset.univ (fun i _ =>
    HorizonTimeInvariant.add c
      (HorizonTimeInvariant.sub c (hΓ i b a i) (hΓ i i a b))
      (HorizonTimeInvariant.sum c Finset.univ (fun j _ =>
        HorizonTimeInvariant.sub c (HorizonTimeInvariant.mul c (hi i i j) (hi j b a))
          (HorizonTimeInvariant.mul c (hi i b j) (hi j i a)))))

lemma angularHorizonSource_horizonInvariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (a b : Fin 3) :
    c.HorizonTimeInvariant (fun z => c.angularHorizonSource g z a b) := by
  have ht (i : Fin 3) : c.HorizonTimeInvariant (c.horizonTwist g i) :=
    c.horizon_twist_invariant hg hΩ i
  have hd (i j : Fin 3) : c.HorizonTimeInvariant (angularD i (c.horizonTwist g j)) :=
    HorizonTimeInvariant.D_tangential c (c.horizonTwist_smooth hg j) (ht j)
      (angularIndex_ne_radial i)
  unfold angularHorizonSource
  exact HorizonTimeInvariant.sub c
    (HorizonTimeInvariant.sub c (HorizonTimeInvariant.add c (c.angularRicci_horizonInvariant hg hΩ a b)
      (HorizonTimeInvariant.mul c (HorizonTimeInvariant.const c (1 / 2 : ℝ))
        (HorizonTimeInvariant.add c (hd a b) (hd b a))))
      (HorizonTimeInvariant.sum c Finset.univ (fun d _ =>
        HorizonTimeInvariant.mul c (c.angularConnection_horizonInvariant hg hΩ d a b) (ht d))))
    (HorizonTimeInvariant.mul c
      (HorizonTimeInvariant.mul c (HorizonTimeInvariant.const c (1 / 2 : ℝ)) (ht a)) (ht b))

/-- The actual first radial angular metric jet is generator-independent
at every point of the radius-zero slice. -/
theorem horizon_angular_radial_generator_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    D 0 (D 1 (fun y => c.metric g y (angularIndex a) (angularIndex b))) z = 0 := by
  let y := proj4 z
  have hy : y ∈ c.coord.target := hz
  let A := angularIndex a
  let B := angularIndex b
  let f := D 1 (fun y => c.metric g y A B)
  let F := fun t : ℝ => f (c.generatorLine y t)
  let K := c.angularHorizonSource g (c.generatorLine y 0) b a
  let P := HorizonShell4.period Ω
  have hhor (t : ℝ) : c.generatorLine y t 1 = 0 := h0
  have hsource (t : ℝ) : c.angularHorizonSource g (c.generatorLine y t) b a = K := by
    have h := c.angularHorizonSource_horizonInvariant hg hΩ b a t
      (c.generatorLine y 0) (c.generatorLine_mem hy 0) (hhor 0)
    simpa only [generatorLine, HorizonShell4.vTranslationFlow, embed4_zero_coord, proj4_embed4,
      zero_add, K] using h
  have hD (t : ℝ) : HasDerivAt F K t := by
    have h := c.hasDerivAt_generatorLine
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg A B) 1) hy t
    rw [c.horizon_angular_Ricci_eq hg hΩ (c.generatorLine_mem hy t) (hhor t) b a, hsource] at h
    exact h
  have hper : Function.Periodic F P := by
    intro t
    change D 1 (fun y => c.metric g y A B) (HorizonShell4.vTranslationFlow P
      (c.generatorLine y t)) = D 1 (fun y => c.metric g y A B) (c.generatorLine y t)
    exact c.D_periodic_translation (c.metric_smooth hg A B)
      (fun t ht => congrFun (congrFun (c.spacetimeInverse_periodic hg hΩ ht) A) B)
      (c.generatorLine_mem hy t) 1
  have hK := periodic_constant_derivative_zero (HorizonShell4.period_pos hΩ) hper hD
  have hz' : c.generatorLine y (z 0) = z := embed4_proj4 z
  have h := c.horizon_angular_Ricci_eq hg hΩ (c.generatorLine_mem hy (z 0)) (hhor (z 0)) b a
  rw [hsource, hK, hz'] at h
  exact h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
