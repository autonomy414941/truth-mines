module
public import TruthMines.Results.MyersPerryRigidity.BandGluing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact sections of radial levels and their uniform neighborhoods. -/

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
namespace Section

variable {R t : ℝ} {V : Set Vec5}

def ball (R : ℝ) : Set Vec5 := {x | x 0 = 0 ∧ radius x ≤ R}
def level (R : ℝ) : Set Vec5 := {x | x 0 = 0 ∧ radius x = R}

theorem norm_eq {x : Vec5} (ht : x 0 = 0) : ‖x‖ = radius x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ,ht]
  simp [radius,r,coords,Real.norm_eq_abs]

theorem compact_ball (R : ℝ) : IsCompact (ball R) := by
  have hc : IsClosed (ball R) := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le cont_radius continuous_const)
  refine (isCompact_closedBall (0:Vec5) R).of_isClosed_subset hc fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right,norm_eq hx.1]
  exact hx.2

theorem compact_level (R : ℝ) : IsCompact (level R) := by
  have hc : IsClosed (level R) := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq cont_radius continuous_const)
  exact (compact_ball R).of_isClosed_subset hc (fun _ hx => ⟨hx.1,hx.2.le⟩)

theorem nonempty (h : 0 < R) : (level R).Nonempty := by
  have he : radius (basisVec5 1) = 1 := by
    rw [← norm_eq (x := basisVec5 1) (by simp [basisVec5])]
    simp [basisVec5]
  refine ⟨R • basisVec5 1,?_,by rw [radius_mul h,he,mul_one]⟩
  simp [basisVec5]

/-- One width around the full time-zero section. -/
theorem thicken (ho : IsOpen V) (hi : level R ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Vec5, x 0 = 0 → |radius x-R| ≤ δ → x ∈ V := by
  let K := ball (R+1) ∩ Vᶜ
  have hk : IsCompact K := (compact_ball _).inter_right ho.isClosed_compl
  have hlt (x : Vec5) (ht : x 0 = 0) (hh : |radius x-R| ≤ 1) (hx : x ∉ V) : x ∈ K :=
    ⟨⟨ht,by linarith [(abs_le.mp hh).2]⟩,hx⟩
  by_cases hn : K.Nonempty
  · obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hn
        (f := fun x => |radius x - R|) (cont_radius.sub continuous_const).abs.continuousOn
    have he : 0 < |radius y-R| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun hh => hy.2 (hi ⟨hy.1.1,hh⟩)))
    refine ⟨min 1 (|radius y-R|/2),by positivity,fun x ht hx => ?_⟩
    by_contra h
    have h' : |radius y-R| ≤ |radius x-R| :=
      hmin (hlt _ ht (hx.trans (min_le_left _ _)) h)
    exact (half_lt_self he).not_ge (h'.trans (hx.trans (min_le_right _ _)))
  · exact ⟨1,one_pos,fun x ht hx => Classical.byContradiction fun h => hn ⟨x,hlt x ht hx h⟩⟩

def window (R δ : ℝ) : Set Vec5 := {x | x 0 = 0 ∧ |radius x - R| ≤ δ}

theorem compact_window (R δ : ℝ) : IsCompact (window R δ) := by
  have hc : IsClosed (window R δ) := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le (cont_radius.sub continuous_const).abs continuous_const)
  exact (compact_ball (R+δ)).of_isClosed_subset hc fun x hx =>
    ⟨hx.1,by linarith [(abs_le.mp hx.2).2]⟩

theorem center {δ : ℝ} (h : 0 ≤ δ) : level R ⊆ window R δ := by
  intro x hx
  exact ⟨hx.1,by simpa only [hx.2,sub_self,abs_zero] using h⟩

end Section

end TruthMines.Results.MyersPerryRigidity
