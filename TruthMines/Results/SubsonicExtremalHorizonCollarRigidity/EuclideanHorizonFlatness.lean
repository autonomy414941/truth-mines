/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularFlat
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanNormalChart
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

/-!
# Zeroth and first generator jets in the common flatness calculus

The base step is a consequence of the actual three preceding vacuum
Ricci reductions. The existing iterated-derivative flatness API
then supplies all tangential derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity (IsUFlatUpTo IsHorFlatUpTo
  pderiv5 iterPderiv5 contDiffOn_pderiv5_of_isOpen isHorFlatUpTo_of_replicate5)

variable {S : HorizonShell4} (c : NormalChart4 S)

theorem horizon_metric_first_timeJets {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) (hr : z 1 = 0) (i j : I) :
    D 0 (fun y => c.metric g y i j) z = 0 ∧
      D 1 (D 0 (fun y => c.metric g y i j)) z = 0 := by
  have hRadial (a b : I) (h : a = 1 ∨ b = 1) :
      D 0 (fun y => c.metric g y a b) z = 0 ∧ D 1 (D 0 (fun y => c.metric g y a b)) z = 0 := by
    have hz' (y : E) (hy : y ∈ c.spacetimeDomain) : D 0 (fun x => c.metric g x a b) y = 0 := by
      rcases h with rfl | rfl
      · exact (c.metric_radial_deriv_zero hg hy 0 b).1
      · exact (c.metric_radial_deriv_zero hg hy 0 a).2
    exact ⟨hz' z hz, D_const_on_open c.spacetimeDomain_open hz' hz 1⟩
  have h00 : D 0 (fun y => c.metric g y 0 0) z = 0 ∧
      D 1 (D 0 (fun y => c.metric g y 0 0)) z = 0 := by
    refine ⟨c.horizon_metric_lapse_derivatives hg hz hr 0, ?_⟩
    rw [D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 0) hz 1 0]
    exact D_tangent_zero c.spacetimeDomain_open
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 0) 1)
      (fun _ hy h => c.metric_horizon_radial_lapse_zero hg hy h) hz hr (by decide)
  have h0a (a : Fin 3) : D 0 (fun y => c.metric g y 0 (angularIndex a)) z = 0 ∧
      D 1 (D 0 (fun y => c.metric g y 0 (angularIndex a))) z = 0 := by
    refine ⟨(c.metric_horizon_time_tangent_deriv_zero hg hz hr (by decide : (0 : I) ≠ 1)).2 a, ?_⟩
    rw [D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 (angularIndex a)) hz 1 0]
    exact c.horizon_twist_generator_deriv_zero hg hΩ hz hr a
  have ha0 (a : Fin 3) : D 0 (fun y => c.metric g y (angularIndex a) 0) z = 0 ∧
      D 1 (D 0 (fun y => c.metric g y (angularIndex a) 0)) z = 0 := by
    refine ⟨(c.metric_deriv_symm hg hz 0 (angularIndex a) 0).trans (h0a a).1, ?_⟩
    have he : D 0 (fun y => c.metric g y (angularIndex a) 0) =ᶠ[𝓝 z]
        D 0 (fun y => c.metric g y 0 (angularIndex a)) := by
      filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
      exact c.metric_deriv_symm hg hy 0 (angularIndex a) 0
    exact (D_congr_nhds he 1).trans (h0a a).2
  have hab (a b : Fin 3) :
      D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b)) z = 0 ∧
      D 1 (D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b))) z = 0 := by
    refine ⟨congrFun (congrFun (c.angularTimeDerivative_horizon_zero hg hΩ hz hr) a) b, ?_⟩
    rw [D_commute c.spacetimeDomain_open (c.metric_smooth hg (angularIndex a) (angularIndex b)) hz 1 0]
    exact c.horizon_angular_radial_generator_zero hg hΩ hz hr a b
  fin_cases i <;> fin_cases j <;> first
    | exact hRadial _ _ (Or.inl rfl)
    | exact hRadial _ _ (Or.inr rfl)
    | exact h00
    | exact h0a 0 | exact h0a 1 | exact h0a 2
    | exact ha0 0 | exact ha0 1 | exact ha0 2
    | exact hab 0 0 | exact hab 0 1 | exact hab 0 2
    | exact hab 1 0 | exact hab 1 1 | exact hab 1 2
    | exact hab 2 0 | exact hab 2 1 | exact hab 2 2

theorem euclideanMetric_base_flat {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) (i j : I) :
    IsUFlatUpTo c.euclideanDomain 1 (fun x => c.euclideanMetric g x i j) := by
  have hs := c.euclideanMetric_smooth hg i j
  refine ⟨hs, isHorFlatUpTo_of_replicate5 c.euclideanDomain_open
    (contDiffOn_pderiv5_of_isOpen c.euclideanDomain_open hs 0) ?_⟩
  intro k hk x hx h0
  have hbase := c.horizon_metric_first_timeJets hg hΩ hx h0 i j
  interval_cases k
  · change pderiv5 0 (fun y => c.euclideanMetric g y i j) x = 0
    rw [c.euclideanMetric_partial hg hx]
    exact hbase.1
  · change pderiv5 1 (pderiv5 0 (fun y => c.euclideanMetric g y i j)) x = 0
    have he : pderiv5 0 (fun y => c.euclideanMetric g y i j) =ᶠ[𝓝 x]
        D 0 (fun y => c.metric g y i j) ∘ euclideanCoordinates5 := by
      filter_upwards [c.euclideanDomain_open.mem_nhds hx] with y hy
      exact c.euclideanMetric_partial hg hy i j 0
    rw [TruthMines.Results.FiveDimDegenerateHawkingRigidity.pderiv5_congr_nhds he 1]
    have hdf := pderiv5_comp_euclideanCoordinates5
      (((D_smooth c.spacetimeDomain_open (c.metric_smooth hg i j) 0).contDiffAt
        (c.spacetimeDomain_open.mem_nhds hx)).differentiableAt (by simp)) 1
    exact hdf.trans hbase.2

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
