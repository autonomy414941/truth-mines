module
public import TruthMines.Results.MyersPerryRigidity.FirstIntegrals
public import TruthMines.Results.MyersPerryRigidity.LongTrajectory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The invariant region bars entry from outside. No radial invariance of the flow is needed. -/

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
open Radial
namespace Flow

variable {m : Sym2Field5} {Z : VecField5} {x : Vec5} {r t : ℝ} {f : ℝ → Vec5}

theorem open_outside : IsOpen outside := isOpen_lt continuous_const cont_radius

theorem exterior_system (hz : StationaryKilling m outside Z) : System Z outside :=
  ⟨open_outside,hz.smooth⟩

theorem germ_orbit (P : PeriodicGerm m) (he : EqOn Z P.field (band 1 (1+P.width)))
    (hx : x ∈ P.region) : solution Z outside (fun t => P.flow t x) univ := by
  intro t _
  have hi := P.inside (P.invariant t hx)
  rw [he hi]
  exact ⟨P.generates x hx t,hi.1⟩

theorem outside_region (hz : StationaryKilling m outside Z) (P : PeriodicGerm m)
    (he : EqOn Z P.field (band 1 (1+P.width))) (hx : f 0 ∉ P.region)
    (hf : solution Z outside f (Ioo (-r) r)) (ht : t ∈ Ioo (-r) r) : f t ∉ P.region := by
  intro hi
  let y := fun s => P.flow (s-t) (f t)
  have hy : solution Z outside y (Ioo (-r) r) := by
    intro s _
    obtain ⟨hd,hm⟩ := germ_orbit P he hi (s-t) (mem_univ _)
    have h' := hd.scomp s ((hasDerivAt_id' s).sub_const t)
    rw [one_smul] at h'
    exact ⟨h',hm⟩
  have h₀ : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  have hq := (exterior_system hz).unique ht hf hy
    (by simp only [y,sub_self,P.flow_zero _ hi]) h₀
  exact hx (hq.symm ▸ show y 0 ∈ P.region from P.invariant _ hi)

theorem lower_radius (hz : StationaryKilling m outside Z) (P : PeriodicGerm m)
    (he : EqOn Z P.field (band 1 (1+P.width))) {η : ℝ} (hi : band 1 (1+η) ⊆ P.region)
    (hx : f 0 ∉ P.region) (hf : solution Z outside f (Ioo (-r) r)) (ht : t ∈ Ioo (-r) r) :
    1+η ≤ radius (f t) :=
  le_of_not_gt (fun h => outside_region hz P he hx hf ht (hi ⟨(hf _ ht).2,h⟩))

theorem bound_on_section (hz : StationaryKilling m outside Z) {η : ℝ} (hη : 0 < η)
    (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 1+η ≤ radius y → radius y ≤ D → ‖Z y‖ ≤ C := by
  let K := Section.ball D ∩ {y : Vec5 | 1+η ≤ radius y}
  have hk : IsCompact K :=
    (Section.compact_ball D).inter_right (isClosed_le continuous_const cont_radius)
  have hi : K ⊆ outside := fun _ h => (lt_add_of_pos_right _ hη).trans_le h.2
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hz.smooth.continuousOn.mono hi)
  refine ⟨|C|,abs_nonneg _,fun y h₁ h₂ => ?_⟩
  have hy : y ∈ outside := (lt_add_of_pos_right _ hη).trans_le h₁
  have hx : zeroTime y ∈ K := ⟨⟨time_zero _,(zero_radius _).trans_le h₂⟩,
    h₁.trans_eq (zero_radius _).symm⟩
  have hh := hC _ hx
  rw [zeroTime,hz.stationary _ hy] at hh
  exact hh.trans (le_abs_self _)

end Flow

end TruthMines.Results.MyersPerryRigidity
