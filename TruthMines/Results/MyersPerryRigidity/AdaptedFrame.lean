module
public import TruthMines.Results.MyersPerryRigidity.NullGauss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The product generator is recurrent with the prescribed transverse covector on the face. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open LC Surface
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N V Z X : VecField5} {x : Vec5}
    {T : Affine m G N}

structure Adapted (T : Affine m G N) (Z : VecField5) : Prop where
  seed : Seed m T.region Z
  carried : T.Transported Z
  vacuum : ∀ p ∈ horizon, ∀ i j, ricci5 m p i j = 0
  null : ∀ p ∈ horizon, quadForm5 (m p) (N p) = 0
  conormal : ∀ p ∈ horizon, ∀ u, fderiv ℝ radius p u = 0 →
    bilinForm5 (m p) (N p) u = omega m Z p u

theorem adapted {g : MetricField} (h : StationaryVacuum g G)
    (d : Seed (g ∘ coords) (region G) V)
    (P : Affine (g ∘ coords) G (transverse (g ∘ coords) V)) :
    P.Adapted (P.extend V) := by
  have M := Multiplier.patch h P.open_region (P.inside.trans inter_subset_left)
  have hX := P.transported d.field
  have ha := P.agrees d.field
  have hd {p} (hp : p ∈ horizon) := regular P.open_region (P.contains hp) hX.smooth
  have he {p} (hp : p ∈ horizon) {u : Vec5} (hu : fderiv ℝ radius p u = 0) :=
    LC.congr (g ∘ coords) hp (hd hp) (d.at_face hp) ha hu
  refine ⟨⟨M,P.contains,hX.smooth,P.extend_stationary d.field,?_,?_,hX.tangent,?_,?_⟩,hX,
    fun _ hp => h.toIK.ricci_zero _ (covers h hp).1,fun _ hp => d.transverse_null hp,?_⟩
  · intro p hp
    rw [ha hp]
    exact d.pos _ hp
  · intro p hp
    rw [ha hp]
    exact d.normal _ hp
  · intro p hp
    rw [ha hp,he hp (d.tangent _ hp),d.gravity _ hp]
  · intro p hp u v hu hv
    rw [he hp hu]
    exact d.geodesic _ hp _ _ hu hv
  · intro p hp u hu
    rw [d.null_slot hp u hu,omega_apply,omega_apply,ha hp,he hp hu]

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
