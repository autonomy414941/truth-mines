/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonRaychaudhuri
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement

/-!
# The same normal coordinates in the Euclidean norm

The frozen specification uses the finite product norm. The existing
five-dimensional jet and wave-transport machinery uses the Euclidean
norm. An actual continuous linear equivalence identifies their
coordinate directions and all connection and curvature components.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

local notation "V" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.Vec5
local notation "bE" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.basisVec5
local notation "pE" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.pderiv5
local notation "ΓE" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.christoffel5
local notation "RicE" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.ricci5

/-- The actual identity of coordinate tuples between the two norms. -/
def euclideanCoordinates5 : V ≃L[ℝ] E :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)

lemma euclideanCoordinates5_apply (x : V) (i : I) :
    euclideanCoordinates5 x i = x i := rfl

lemma euclideanCoordinates5_basis (i : I) :
    euclideanCoordinates5 (bE i) = e i := by
  apply euclideanCoordinates5.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  unfold euclideanCoordinates5 TruthMines.Results.FiveDimDegenerateHawkingRigidity.basisVec5 e
  rw [PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_single]

/-- The actual coordinate differential is unchanged by the norm
equivalence, including the sign and normalization of the null and
radial coordinate directions. -/
lemma pderiv5_comp_euclideanCoordinates5 {f : E → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f (euclideanCoordinates5 x)) (i : I) :
    pE i (f ∘ euclideanCoordinates5) x = D i f (euclideanCoordinates5 x) := by
  unfold TruthMines.Results.FiveDimDegenerateHawkingRigidity.pderiv5 D Coordinate.partialAlong
  have hF : HasFDerivAt (euclideanCoordinates5 : V → E) euclideanCoordinates5.toContinuousLinearMap x :=
    euclideanCoordinates5.toContinuousLinearMap.hasFDerivAt
  rw [fderiv_comp x hf hF.differentiableAt, ContinuousLinearMap.comp_apply, hF.fderiv]
  exact congrArg (fderiv ℝ f (euclideanCoordinates5 x)) (euclideanCoordinates5_basis i)

namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

def euclideanDomain : Set V := euclideanCoordinates5 ⁻¹' c.spacetimeDomain

def euclideanMetric (g : MetricField) : V → Matrix I I ℝ :=
  c.metric g ∘ euclideanCoordinates5

lemma euclideanDomain_open : IsOpen c.euclideanDomain :=
  c.spacetimeDomain_open.preimage euclideanCoordinates5.continuous

lemma euclideanMetric_smooth {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => c.euclideanMetric g x i j) c.euclideanDomain :=
  (c.metric_smooth hg i j).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ h => h)

lemma euclideanMetric_det_ne_zero {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain) :
    (c.euclideanMetric g x).det ≠ 0 := c.metric_det_ne_zero hg hx

lemma euclideanMetric_symmetric {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain) :
    (c.euclideanMetric g x).IsSymm := c.metric_symmetric hg hx

lemma euclideanMetric_partial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain)
    (i j k : I) :
    pE k (fun y => c.euclideanMetric g y i j) x =
      D k (fun y => c.metric g y i j) (euclideanCoordinates5 x) :=
  pderiv5_comp_euclideanCoordinates5
    (((c.metric_smooth hg i j).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hx)).differentiableAt (by simp)) k

lemma euclideanConnection_eq {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain) (a i j : I) :
    ΓE (c.euclideanMetric g) x a i j = c.Γc g (euclideanCoordinates5 x) a i j := by
  unfold TruthMines.Results.FiveDimDegenerateHawkingRigidity.christoffel5 Γc Coordinate.christoffel
  change (1 / 2 : ℝ) * (∑ k : I, (c.euclideanMetric g x)⁻¹ a k *
    (pE i (fun y => c.euclideanMetric g y j k) x +
      pE j (fun y => c.euclideanMetric g y i k) x -
      pE k (fun y => c.euclideanMetric g y i j) x)) = _
  simp_rw [c.euclideanMetric_partial hg hx]
  rfl

lemma euclideanConnection_partial {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain)
    (a i j k : I) :
    pE k (fun y => ΓE (c.euclideanMetric g) y a i j) x =
      D k (fun y => c.Γc g y a i j) (euclideanCoordinates5 x) := by
  have he : (fun y => ΓE (c.euclideanMetric g) y a i j) =ᶠ[𝓝 x]
      (fun y => c.Γc g y a i j) ∘ euclideanCoordinates5 := by
    filter_upwards [c.euclideanDomain_open.mem_nhds hx] with y hy
    exact c.euclideanConnection_eq hg hy a i j
  unfold TruthMines.Results.FiveDimDegenerateHawkingRigidity.pderiv5 Coordinate.partialAlong
  rw [show fderiv ℝ (fun y => ΓE (c.euclideanMetric g) y a i j) x =
    fderiv ℝ ((fun y => c.Γc g y a i j) ∘ euclideanCoordinates5) x from he.fderiv_eq]
  exact pderiv5_comp_euclideanCoordinates5
    (((c.connection_smooth hg a i j).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hx)).differentiableAt (by simp)) k

theorem euclideanMetric_vacuum {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain)
    (i j : I) : RicE (c.euclideanMetric g) x i j = 0 := by
  unfold TruthMines.Results.FiveDimDegenerateHawkingRigidity.ricci5
    TruthMines.Results.FiveDimDegenerateHawkingRigidity.riemann5 Coordinate.ricci Coordinate.riemann
  change (∑ a : I, ((pE a (fun y => ΓE (c.euclideanMetric g) y a j i) x -
    pE j (fun y => ΓE (c.euclideanMetric g) y a a i) x) +
    ∑ b : I, (ΓE (c.euclideanMetric g) x a a b * ΓE (c.euclideanMetric g) x b j i -
      ΓE (c.euclideanMetric g) x a j b * ΓE (c.euclideanMetric g) x b a i))) = 0
  simp_rw [c.euclideanConnection_partial hg hx, c.euclideanConnection_eq hg hx]
  exact c.metric_vacuum hg hx i j

lemma euclideanMetric_radial_row {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) {x : V} (hx : x ∈ c.euclideanDomain) (i : I) :
    c.euclideanMetric g x 1 i = e i 0 := c.metric_radial_row hg hx i

theorem euclideanMetric_periodic {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {x : V} (hx : x ∈ c.euclideanDomain) :
    c.euclideanMetric g (x + HorizonShell4.period Ω • bE 0) = c.euclideanMetric g x := by
  change c.metric g (euclideanCoordinates5 (x + HorizonShell4.period Ω • bE 0)) =
    c.metric g (euclideanCoordinates5 x)
  rw [map_add, map_smul, euclideanCoordinates5_basis]
  have he := congrFun (HorizonShell4.vTranslationFlow_eq_add (HorizonShell4.period Ω))
    (euclideanCoordinates5 x)
  change HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) (euclideanCoordinates5 x) =
    euclideanCoordinates5 x + HorizonShell4.period Ω • e 0 at he
  rw [← he]
  exact c.spacetimeInverse_periodic hg hΩ hx

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
