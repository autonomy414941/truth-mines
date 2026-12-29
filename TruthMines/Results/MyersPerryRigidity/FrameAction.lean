module
public import TruthMines.Results.MyersPerryRigidity.SmoothFamily
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiate the action on value and differential in the velocity parameter. -/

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

variable {D : Tube} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  (σ : Q →ₗ[ℝ] fields D)

def move (F : VecField5) (j : Frame) : Frame :=
  (F j.1,(fderiv ℝ F j.1).comp j.2)

theorem move_base (F : VecField5) (x : Vec5) : move F (base x) = jet F x := by
  simp [move,base,jet]

theorem move_comp {F G : VecField5} {x : Vec5} (hf : DifferentiableAt ℝ F (G x))
    (hg : DifferentiableAt ℝ G x) : move F (jet G x) = jet (F ∘ G) x := by
  simp only [jet,move,fderiv_comp x hf hg]
  rfl

theorem move_zero {x : Vec5} (hx : x ∈ D.region) :
    move (expMap σ 0) (base x) = base x := by
  have he := (exp_zero σ).eventuallyEq_of_mem (D.open_region.mem_nhds hx)
  rw [move_base,jet,exp_zero σ hx,he.fderiv_eq,fderiv_id]
  rfl

theorem line_rate {x : Vec5} (hx : x ∈ D.region) (w : Q) :
    HasDerivAt (fun s : ℝ => move (expMap σ (s • w)) (base x)) (jet (σ w).val x) 0 := by
  have d := (family_generates σ w).1
  have h₀ := d.ode _ hx 0
  rw [d.initial _ hx] at h₀
  obtain ⟨hi,hd⟩ := d.variational hx 0
  rw [d.initial _ hx,hi,ContinuousLinearMap.comp_id] at hd
  refine (h₀.prodMk hd).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have he := (exp_line σ w s).eventuallyEq_of_mem (D.open_region.mem_nhds hx)
  dsimp only
  rw [move_base,jet,exp_line σ w s hx,he.fderiv_eq]

variable [FiniteDimensional ℝ Q]

theorem smooth_derivative :
    ContDiffOn ℝ ∞ (fun p : Q × Vec5 => fderiv ℝ (expMap σ p.1) p.2) (univ ×ˢ D.region) := by
  let f := fun p : Q × Vec5 => expMap σ p.1 p.2
  have ho : IsOpen ((univ : Set Q) ×ˢ D.region) := isOpen_univ.prod D.open_region
  let L := ContinuousLinearMap.inr ℝ Q Vec5
  have h := ((smooth_expMap σ).fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_comp
    (contDiffOn_const (c := L))
  apply h.congr
  intro p hp
  have hd : DifferentiableAt ℝ f (p.1,p.2) :=
    ((smooth_expMap σ).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hh : HasFDerivAt (fun y => (p.1,y)) L p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  exact (hd.hasFDerivAt.comp p.2 hh).fderiv

def frames (D : Tube) : Set Frame := {j | j.1 ∈ D.region}

theorem smooth_move :
    ContDiffOn ℝ ∞ (fun q : Q × Frame => move (expMap σ q.1) q.2) (univ ×ˢ frames D) := by
  let A := fun p : Q × Frame => (p.1,p.2.1)
  have ha : ContDiffOn ℝ ∞ A (univ ×ˢ frames D) := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hm : MapsTo A (univ ×ˢ frames D) (univ ×ˢ D.region) := fun _ hx => ⟨hx.1,hx.2⟩
  exact ((smooth_expMap σ).comp ha hm).prodMk
    (((smooth_derivative σ).comp ha hm).clm_comp contDiffOn_snd.snd)

end Returns

end TruthMines.Results.MyersPerryRigidity
