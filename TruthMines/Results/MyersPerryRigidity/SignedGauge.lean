module
public import TruthMines.Results.MyersPerryRigidity.FaceTransport
public import TruthMines.Results.MyersPerryRigidity.FirstMixedJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness on both sides of the face and the stationary auxiliary two-form. -/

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
open LC Surface Crossing
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N Z : VecField5} {x : Vec5}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A B : Vec5 → Y} {F : Vec5 × Y → Y} {a : ℝ}
  (T : Affine m G N)

theorem graph_solution (ha : 0 < a) (hi : a ≤ T.width)
    (hA : Data A (T.part a)) (hs : Crossing.solves T.L F A (T.part a))
    (hx : x ∈ horizon) :
    Flow.solution (Crossing.system T.L F) (T.region ×ˢ univ)
      (fun t => (T.chart (t,x),A (T.chart (t,x)))) (Ioo (-a) a) := by
  intro t ht
  have hy := (T.toSignedTube.cut ha hi).coordinates
    (show (t,x) ∈ Ioo (-a) a ×ˢ horizon from ⟨ht,hx⟩)
  change T.chart (t,x) ∈ T.part a at hy
  have hd := regular (T.open_part a) hy hA.smooth
  have hc := T.travels _ hx t (T.sub_interval hi ht)
  have he := hd.hasFDerivAt.comp_hasDerivAt t hc
  exact ⟨hc.prodMk (he.congr_deriv (hs _ hy)),hy.1,mem_univ _⟩

theorem same_solution (ha : 0 < a) (hi : a ≤ T.width) (hf : Coeff F T.region)
    (hA : Data A (T.part a)) (hB : Data B (T.part a))
    (hs : Crossing.solves T.L F A (T.part a)) (ht : Crossing.solves T.L F B (T.part a))
    (he : EqOn A B horizon) : EqOn A B (T.part a) := by
  intro y hy
  have hp := T.base hy.1
  have h₀ : (0:ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have h := (T.invariant hf).toSystem.unique h₀ (T.graph_solution ha hi hA hs hp)
    (T.graph_solution ha hi hB ht hp) (by rw [T.zero _ hp,he hp]) (abs_lt.mp hy.2)
  simpa only [T.recover_point hy.1] using congrArg Prod.snd h

theorem stationary_gauge (d : T.Adapted Z) (ht : TimeInvariant T.region m)
    (hz : stationaryOn Z T.region) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ ∃ A, Gauge m (T.part a) Z T.L A ∧
      TimeInvariant (T.part a) A ∧ ∀ p ∈ horizon, A p = 0 := by
  have hf := coeff_theta d.seed.patch ht (L := T.L) (Z := Z)
    ⟨T.smooth,T.stationary⟩ ⟨d.seed.smooth,hz⟩
  obtain ⟨b,hb,hi,B,hB,hs,he⟩ := T.zero_data hf
  have hflip : EqOn B (Crossing.flip B) horizon := by
    intro y hy
    funext i j
    simp [Crossing.flip,he y hy]
  have ho := T.open_part b
  have hskew := T.same_solution hb hi hf hB (data_flip hB) hs (solves_flip ho hB hs) hflip
  have hj : T.part b ⊆ T.region := fun _ hy => hy.1
  refine ⟨b,hb,hi,Crossing.form B,
    ⟨ho,d.seed.smooth.mono hj,T.smooth.mono hj,smooth_ij hB,?_,fun _ hy => T.geodesic _ hy.1,
      fun _ hy => d.transverse hy.1,covariant_theta ho hB hs⟩,?_,?_⟩
  · intro y hy i j
    exact eq_neg_iff_add_eq_zero.mp (congrFun (congrFun (hskew hy) i) j)
  · intro y hy t
    simp only [Crossing.form,hB.stable y hy t]
  · intro y hy
    rw [Crossing.form,he y hy]
    rfl

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
