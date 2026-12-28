module

public import TruthMines.Results.ErnstFiberRigidity.LiftOrders
public import TruthMines.Results.StationaryPrehorizonClosure.Limit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Flatness of the vector system and the angular lift error -/

open Asymptotics

variable {E : Type} [NormedAddCommGroup E] {F : Plane → E} {n : ℕ}

lemma order_iff : Order n F ↔ F =O[𝓝 0] (fun w => ‖w‖ ^ n) := by
  constructor
  · rintro ⟨C,_,hs⟩
    refine isBigO_iff.mpr ⟨C, ?_⟩
    simpa using hs
  · intro h
    obtain ⟨C,hc,hs⟩ := h.exists_pos
    refine ⟨C,hc.le,?_⟩
    simpa using hs.bound

variable {g : Sym2Field4} {U R : Set Vec4} {p : Vec4} {Z : Height}
  {ψ : Scalar} {t a k : ℝ} {D : Disk} {x : Base}

theorem flat_state (hz : Flat (X g ∘ diskMap Z p))
    (hp : ∀ i, Flat (P g k i ∘ diskMap Z p))
    (hw : ∀ i, Flat (W g i ∘ diskMap Z p)) :
    Flat (slice (onDisk g Z).u (k,p)) := by
  intro n
  apply order_iff.mpr
  apply vec_bound
  · intro i
    cases i using Fin.cases with
    | zero => exact order_iff.mp (hz n)
    | succ j => exact order_iff.mp (hp j n)
  · intro i
    cases i using Fin.cases with
    | zero =>
      change (fun _ : Plane => (0:ℝ)) =O[𝓝 0] _
      exact isBigO_zero _ _
    | succ j => exact order_iff.mp (hw j n)

theorem flat_defect {K : ℝ}
    (hs : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.SmoothAt y)
    (ht : ∀ᶠ y in 𝓝 (x,(0:Plane)), D.Tests K y)
    (hu : Flat (slice D.u x)) : Flat (slice D.z x) := by
  have hd : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (slice D.z x) w :=
    (near_slice hs).mono fun _ hw => slice_smooth hw.z
  intro n
  induction n with
  | zero => exact order_zero hd.self_of_nhds.continuousAt
  | succ n ih =>
    apply euler_order (hd.mono fun _ hw => hw.differentiableAt (by simp))
    obtain ⟨C,hc,hh⟩ := ih
    obtain ⟨B,hb,hv⟩ := hu n
    refine ⟨|K| * (B+C),by positivity,?_⟩
    filter_upwards [hh,hv,near_slice ht] with w hw hw' hq
    apply hq.2.trans
    change ‖w‖ * (K * (‖slice D.u x w‖ + ‖slice D.z x w‖)) ≤ _
    have he := mul_le_mul (le_abs_self K) (add_le_add hw' hw) (by positivity) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg w)).trans (by rw [pow_succ]; exact le_of_eq (by ring))

/-- On a patch with a noncharacteristic conormal all ambient spatial
derivatives vanish, so zero is an admissible frozen gravity. -/
theorem Chart.transverse_flat {v : Scalar} (h : Chart g U ψ)
    (hr : Transverse R (level g U ψ t a) t (reL g) (imL g) v) (hp : p ∈ R)
    (hz : IsLift (A g 1) (A g 2) p Z) : Flat (slice (onDisk g Z).u (0,p)) := by
  have hi := invariant_spatial h.toStationary (fun q hq => h.reg (hr.sub hq).1) hp
  have hj := h.all_jets hr
  apply flat_state
  · exact hi.flat hz (fun n => (hj n).1)
  · intro i
    apply hi.flat hz
    intro n
    refine ((hj (n+1)).1.lower i).congr ?_
    intro q _
    filter_upwards with r
    simp [P, part, Xd]
  · intro i
    apply hi.flat hz
    intro n
    refine ((hj (n+1)).2.lower i).congr ?_
    intro q hq
    exact (h.regular_nhds (h.reg (hr.sub hq).1)).mono fun _ hv => h.deriv hv.mem a i

end TruthMines.Results.ErnstFiberRigidity
end
