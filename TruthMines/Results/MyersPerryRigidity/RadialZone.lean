module
public import TruthMines.Results.MyersPerryRigidity.RadialSection
public import TruthMines.Results.MyersPerryRigidity.TimeInvariance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform neighborhoods of a time-invariant radial level. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace Radial

def zone (R δ : ℝ) := band (R-δ) (R+δ)
def zeroTime (x : Vec5) := translate (-(x 0)) x

variable {R a b : ℝ} {x : Vec5} {U : Set Vec5}

theorem tr_add (s t : ℝ) (x : Vec5) :
    translate s (translate t x) = translate (s+t) x := by
  simp only [translate,add_smul,add_assoc]
  rw [add_comm (t • basisVec5 0)]

theorem tr_time (s : ℝ) (x : Vec5) : (translate s x) 0 = x 0 + s := by
  simp [translate,basisVec5]

theorem zero_tr (s : ℝ) (x : Vec5) : zeroTime (translate s x) = zeroTime x := by
  rw [zeroTime,tr_time,tr_add,neg_add,add_assoc,neg_add_cancel,add_zero]
  rfl

theorem time_zero (x : Vec5) : zeroTime x 0 = 0 := by
  simp [zeroTime,tr_time]

theorem undo (x : Vec5) : translate (x 0) (zeroTime x) = x := by
  rw [zeroTime,tr_add,add_neg_cancel]
  simp [translate]

theorem zero_radius (x : Vec5) : radius (zeroTime x) = radius x := radius_translate _ _

theorem smooth_zero : ContDiff ℝ ∞ zeroTime := by
  exact contDiff_id.add ((proj5CLM 0).contDiff.neg.smul contDiff_const)

theorem open_zone (R a : ℝ) : IsOpen (zone R a) := Sweep.open_band _ _

theorem mem : x ∈ zone R a ↔ |radius x - R| < a := by
  rw [abs_lt]
  change R-a < radius x ∧ radius x < R+a ↔ _
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem center (h : 0 < a) (hx : radius x = R) : x ∈ zone R a := by
  rw [mem,hx,sub_self,abs_zero]; exact h

theorem sub (hab : a ≤ b) : zone R a ⊆ zone R b :=
  fun _ hx => mem.mpr ((mem.mp hx).trans_le hab)

theorem lift {x : Vec5} (hx : x ∈ zone R a) : zeroTime x ∈ zone R a :=
  Sweep.translated hx _

theorem contains (ho : IsOpen U) (hk : Section.level R ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ zone R a, zeroTime x ∈ U := by
  obtain ⟨a,ha,hu⟩ := Section.thicken ho hk
  refine ⟨a,ha,fun x hx => hu _ (time_zero x) ?_⟩
  rw [zero_radius]
  exact (mem.mp hx).le

theorem expand (ho : IsOpen U) (hk : Section.level R ⊆ U)
    (ht : ∀ s, MapsTo (translate s) U U) :
    ∃ a : ℝ, 0 < a ∧ zone R a ⊆ U := by
  obtain ⟨a,ha,hu⟩ := contains ho hk
  exact ⟨a,ha,fun x hx => by simpa only [undo] using ht (x 0) (hu x hx)⟩

theorem shrink (h : a < R) : zone R a ⊆ Ref.domain :=
  fun _ hx => (sub_pos.mpr h).trans hx.1

theorem in_domain (h : 1 < R-a) {g : MetricField} {G : Set E}
    (hg : StationaryVacuum g G) : zone R a ⊆ coords ⁻¹' G :=
  fun _ hx => hg.covers _ (h.trans hx.1).le

end Radial

end TruthMines.Results.MyersPerryRigidity
