module
public import TruthMines.Results.MyersPerryRigidity.SignedGauge
public import TruthMines.Results.MyersPerryRigidity.Globalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All global and gauge constructions reduce to the normal jets on the signed tube. -/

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
open LC
/-- Remaining local assertion in the adapted frame. No auxiliary two-form
or Carleman hypothesis is needed for the induction. -/
def NormalJetsGoal : Prop :=
  ∀ (g : MetricField) (G : Set E), StationaryVacuum g G →
    ∀ (N Z : VecField5) (T : Tube.Affine (g ∘ coords) G N), T.Adapted Z →
      stationaryOn Z T.region →
      ∀ i j, AmbientFlat5 T.region horizon (fun y => lieDerivMetric5 Z (g ∘ coords) y i j)

theorem nullGauge_of_jets (jets : NormalJetsGoal) : NullGaugeGoal := by
  intro g G h hi
  let V := Surface.generator (g ∘ coords)
  let N := Surface.transverse (g ∘ coords) V
  have d := Surface.normalized h hi
  have ht : TimeInvariant (region G) (g ∘ coords) := TimeInvariant.metric h inter_subset_left
  obtain ⟨P⟩ := Tube.exists_spray h d.transverse_smooth (d.transverse_stationary ht)
  obtain ⟨T⟩ := P.affine (fun _ hp => d.outward hp)
  have ha := Tube.Affine.adapted h d T
  have hz := T.extend_stationary d.field
  obtain ⟨a,hp,ha',A,hg,hA,h₀⟩ := T.stationary_gauge ha (ht.restrict T.inside) hz
  have hf := jets g G h N (T.extend V) T ha hz
  let D : NormalFlow (g ∘ coords) (T.extend V) := Surface.Seed.product T d
  have hu : T.part a ⊆ T.region := fun _ hx => hx.1
  refine ⟨T.extend V,T.L,A,D.cut hp ha',hu.trans T.inside,hg,fun _ hx => hz _ (hu hx),
    fun _ hx => T.stationary _ (hu hx),hA,fun _ hx _ hs => T.travels _ hx _ (T.sub_interval ha' hs),
    fun _ hx => d.product_normal T hx,fun i j => ?_,h₀⟩
  exact ⟨(hf i j).1.mono hu,(hf i j).2⟩

theorem rigidity_of_normalJets (jets : NormalJetsGoal) : Claim.smoothRigidity :=
  rigidity_of_nullGauge (nullGauge_of_jets jets)


end TruthMines.Results.MyersPerryRigidity
