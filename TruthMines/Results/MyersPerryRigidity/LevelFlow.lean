module
public import TruthMines.Results.MyersPerryRigidity.IsometryVariation
public import TruthMines.Results.MyersPerryRigidity.LevelCompleteness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complete tangent flows and the infinitesimal centralizer on the time cover. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

open Flow

variable {D : Tube} {X : VecField5} {x : Vec5}

namespace Infinitesimal

theorem stationary (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t)) :
    stationaryOn X D.region := by
  intro y hy s
  rw [← d.natural _ (ht s) y hy,HorizonTube.translate_rate]
  rfl

theorem conserved (d : Infinitesimal D X) : Conserved D.region X D.param :=
  ⟨fun _ hx => D.diff_param hx,d.tangent⟩

theorem complete (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t)) :
    Solves X D.region (run X D.region) :=
  d.conserved.complete ⟨D.open_region,d.smooth⟩ D.stable (d.stationary ht)
    (fun _ hx => D.compact_level (D.valid hx))

theorem direction_of_tangent (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t))
    (hv : ∀ t, Motion D (D.orbit t)) : direction D X := by
  let F := run X D.region
  have h : Solves X D.region F := d.complete ht
  have he (s) (y) (hy : y ∈ D.region) : D.param (F s y) = D.param y :=
    d.conserved.on_orbit h hy s
  have hc (s) (G) (hg : Motion D G) : commute D (F s) G := by
    intro y hy
    apply h.agree (f := fun t => G (F t y)) (hg.maps hy) _ (by rw [h.initial _ hy])
    intro t _
    have hm := h.maps t hy
    exact ⟨((hg.diff hm).hasFDerivAt.comp_hasDerivAt t (h.ode y hy t)).congr_deriv
      (d.natural _ hg _ hm),hg.maps hm⟩
  refine ⟨F,h,fun s => ⟨⟨⟨h.joint.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨mem_univ s,hy⟩),h.maps s,?_⟩,he s,?_,fun t => hc s _ (ht t),
      fun t => hc s _ (hv t)⟩,hc s⟩⟩
  · intro y hy
    exact h.isometry D.regular hy (fun t => d.killing _ (h.maps t hy)) s
  · intro y hy hp
    exact h.isometry D.regular_phys hy
      (fun t => d.exterior _ (h.maps t hy) (hp.trans_eq (he _ _ hy).symm)) s

end Infinitesimal

end Returns

end TruthMines.Results.MyersPerryRigidity
