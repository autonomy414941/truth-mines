module
public import TruthMines.Results.MyersPerryRigidity.VelocityBound
public import TruthMines.Results.MyersPerryRigidity.RadialTravel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First integrals of a stationary Killing field, valid before proving completeness. -/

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

variable {m : Sym2Field5} {Z : VecField5} {U : Set Vec5}
  {x : Vec5} {l r t : ℝ} {f : ℝ → Vec5}

/-- Both Z along its own trajectory and T along that trajectory obey
the variational equation. -/
theorem invariant_pair (h : Patch m U) (hz : StationaryKilling m U Z)
    (hf : solution Z U f (Ioo l r)) {v : ℝ → Vec5}
    (hv : ∀ s ∈ Ioo l r, HasDerivAt v (fderiv ℝ Z (f s) (v s)) s)
    (ht : t ∈ Ioo l r) (h₀ : (0:ℝ) ∈ Ioo l r) :
    form (m (f t)) (coords (Z (f t))) (coords (v t)) =
      form (m (f 0)) (coords (Z (f 0))) (coords (v 0)) := by
  apply Crossing.constant (f := fun s => form (m (f s)) (coords (Z (f s))) (coords (v s)))
    _ ht h₀
  intro s hs
  obtain ⟨hd,hy⟩ := hf _ hs
  have ha := (hz.smooth.contDiffAt (h.ho.mem_nhds hy)).differentiableAt (by simp)
  have he := contract m ha (Z (f s)) (v s)
  simp only [hz.killing _ hy,mul_zero,Finset.sum_const_zero] at he
  rw [he]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hg := (Multiplier.diff h hy (h.hg i j)).hasFDerivAt.comp_hasDerivAt s hd
  have hi := (proj5CLM i).hasFDerivAt.comp_hasDerivAt s (ha.hasFDerivAt.comp_hasDerivAt s hd)
  have hj := (proj5CLM j).hasFDerivAt.comp_hasDerivAt s (hv _ hs)
  exact (hg.mul hi).mul hj

theorem time_rate (ho : IsOpen U) (hz : StationaryKilling m U Z) (hx : x ∈ U) :
    fderiv ℝ Z x (basisVec5 0) = 0 := by
  have hd := (hz.smooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hc : HasDerivAt (fun s : ℝ => translate s x) (basisVec5 0) 0 := by
    simpa [translate] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (basisVec5 0)).const_add x)
  have he : (fun s : ℝ => translate s x) 0 = x := by simp [translate]
  have hd' := (show DifferentiableAt ℝ Z (translate 0 x) from
    by simpa [translate] using hd).hasFDerivAt.comp_hasDerivAt 0 hc
  have heq : Z ∘ (fun s : ℝ => translate s x) = fun _ => Z x :=
    funext fun s => hz.stationary _ hx s
  rw [heq,show translate 0 x = x from he] at hd'
  exact hd'.unique (hasDerivAt_const 0 _)

def control (m : Sym2Field5) (Z : VecField5) (x : Vec5) :=
  8 * form (m x) (coords (Z x)) (coords (Z x)) +
    32 * (form (m x) (coords (Z x)) (e 0))^2

theorem control_constant (h : Patch m U) (hz : StationaryKilling m U Z)
    (hf : solution Z U f (Ioo l r))
    (ht : t ∈ Ioo l r) (h₀ : (0:ℝ) ∈ Ioo l r) :
    control m Z (f t) = control m Z (f 0) := by
  have hz' (s) (hs : s ∈ Ioo l r) : HasDerivAt (fun z => Z (f z))
      (fderiv ℝ Z (f s) (Z (f s))) s :=
    ((hz.smooth.contDiffAt (h.ho.mem_nhds (hf s hs).2)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hf s hs).1
  have ht' (s) (hs : s ∈ Ioo l r) : HasDerivAt (fun _ => basisVec5 0)
      (fderiv ℝ Z (f s) (basisVec5 0)) s := by
    rw [time_rate h.ho hz (hf s hs).2]
    exact hasDerivAt_const s _
  have ha := invariant_pair h hz hf (v := fun z => Z (f z)) hz' ht h₀
  have hb := invariant_pair h hz hf (v := fun _ => basisVec5 0) ht' ht h₀
  rw [show coords (basisVec5 0) = e 0 by rfl] at hb
  unfold control
  rw [ha,hb]

end Flow

end TruthMines.Results.MyersPerryRigidity
