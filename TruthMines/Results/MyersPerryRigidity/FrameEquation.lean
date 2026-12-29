module
public import TruthMines.Results.MyersPerryRigidity.VelocityFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An isometry jet follows a smooth ordinary differential equation on a straight segment. -/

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
open Rigid

abbrev Phase := (Vec5 × Vec5) × Frame

def allowed (U : Set Vec5) : Set Phase := {q | q.1.1 ∈ U ∧ q.2.1 ∈ U}

def equation (m : Sym2Field5) (q : Phase) : Phase :=
  let v := q.1.2
  let A := q.2.2
  ((v,0),A v,A.comp (connection m q.1.1 v) - (connection m q.2.1 (A v)).comp A)

variable {m : Sym2Field5} {U : Set Vec5} {G : VecField5} {x : Vec5}

theorem system (h : Patch m U) : Flow.System (equation m) (allowed U) := by
  have ho : IsOpen (allowed U) := (h.ho.preimage continuous_fst.fst).inter
    (h.ho.preimage continuous_snd.fst)
  have hx : ContDiffOn ℝ ∞ (fun q : Phase => connection m q.1.1) (allowed U) :=
    (smooth_connection h).comp contDiffOn_fst.fst (fun _ hq => hq.1)
  have hy : ContDiffOn ℝ ∞ (fun q : Phase => connection m q.2.1) (allowed U) :=
    (smooth_connection h).comp contDiffOn_snd.fst (fun _ hq => hq.2)
  have hv : ContDiffOn ℝ ∞ (fun q : Phase => q.1.2) (allowed U) := contDiffOn_fst.snd
  have ha : ContDiffOn ℝ ∞ (fun q : Phase => q.2.2) (allowed U) := contDiffOn_snd.snd
  have hw := ha.clm_apply hv
  exact ⟨ho,(hv.prodMk contDiffOn_const).prodMk (hw.prodMk
    ((ha.clm_comp (hx.clm_apply hv)).sub ((hy.clm_apply hw).clm_comp ha)))⟩

def point (x v : Vec5) (t : ℝ) := x + t • v

theorem point_rate (x v : Vec5) (t : ℝ) : HasDerivAt (point x v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at h
  exact h

theorem jet_rate (h : Patch m U) (hg : Preserves m U G) (hx : x ∈ U) (v : Vec5) :
    fderiv ℝ (jet G) x v = (equation m ((x,v),jet G x)).2 := by
  have h₀ := (hg.smooth.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)
  have h₁ := ((hg.smooth.fderiv_of_isOpen h.ho (by simp : ∞ + 1 ≤ ∞)).contDiffAt
    (h.ho.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (fun z => (G z,fderiv ℝ G z)) x v = _
  rw [(h₀.hasFDerivAt.prodMk h₁.hasFDerivAt).fderiv]
  exact Prod.ext rfl (ContinuousLinearMap.ext fun w => hg.equation h hx v w)

theorem jet_path (h : Patch m U) (hg : Preserves m U G) (x v : Vec5) {S : Set ℝ}
    (hp : MapsTo (point x v) S U) : Flow.solution (equation m) (allowed U)
      (fun t => ((point x v t,v),jet G (point x v t))) S := by
  have hj : ContDiffOn ℝ ∞ (jet G) U :=
    hg.smooth.prodMk (hg.smooth.fderiv_of_isOpen h.ho (by simp))
  intro s hs
  have hd := (hj.contDiffAt (h.ho.mem_nhds (hp hs))).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt s (point_rate x v s)
  rw [jet_rate h hg (hp hs)] at he
  exact ⟨((point_rate x v s).prodMk (hasDerivAt_const s v)).prodMk he,
    hp hs,hg.maps (hp hs)⟩

end Returns

end TruthMines.Results.MyersPerryRigidity
