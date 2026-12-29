module
public import TruthMines.Results.MyersPerryRigidity.FlowAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a smooth isometric flow with the common integer kernel to the public coordinates. -/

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

variable {Z : VecField5} {F : ℝ → VecField5} {g : MetricField} {G : Set E}

def action (F : ℝ → VecField5) (s : ℝ) := coords ∘ F s ∘ coords.symm

theorem reindex {x : E} (hx : x ∈ exterior) : coords.symm x ∈ outside := by
  change 1 < r (coords (coords.symm x))
  rwa [coords.apply_symm_apply]

theorem from_coords {x : Vec5} (hx : x ∈ outside) : coords x ∈ exterior := hx

theorem Solves.slice (d : Solves Z outside F) (t : ℝ) :
    ContDiffOn ℝ ∞ (F t) outside :=
  d.joint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)

theorem Solves.reindex (d : Solves Z outside F) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => action F p.1 p.2) (univ ×ˢ exterior) :=
  coords.contDiff.comp_contDiffOn (d.joint.comp
    (contDiffOn_fst.prodMk (coords.symm.contDiff.comp_contDiffOn contDiffOn_snd))
    (fun _ hx => ⟨mem_univ _,Flow.reindex hx.2⟩))

theorem Solves.jac_action (d : Solves Z outside F) (t : ℝ) {x : E} (hx : x ∈ exterior)
    (u : E) : fderiv ℝ (action F t) x u =
      coords (fderiv ℝ (F t) (coords.symm x) (coords.symm u)) := by
  have hd := ((d.slice t).contDiffAt (open_outside.mem_nhds (Flow.reindex hx))).differentiableAt
    (by simp)
  rw [action,fderiv_comp _ coords.differentiableAt (hd.comp _ coords.symm.differentiableAt),
    fderiv_comp _ hd coords.symm.differentiableAt,ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.fderiv]
  rfl

theorem Solves.rotation (d : Solves Z outside F) (h : StationaryVacuum g G)
    (hz : StationaryKilling (g ∘ coords) outside Z)
    (hk : ∀ s : ℝ, (∀ x ∈ outside, F s x = x) ↔ ∃ n : ℤ, s = n) :
    Rotation g (action F) := by
  refine ⟨d.reindex,fun s _ hx => from_coords (d.maps s (Flow.reindex hx)),?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [action,Function.comp_apply,d.initial _ (Flow.reindex hx),coords.apply_symm_apply]
  · intro s t x hx
    simp only [action,Function.comp_apply,coords.symm_apply_apply,d.add s t (Flow.reindex hx)]
  · intro s
    rw [← hk]
    constructor
    · intro hs x hx
      have he := hs _ (from_coords hx)
      simp only [action,Function.comp_apply,coords.symm_apply_apply] at he
      exact coords.injective he
    · intro hs x hx
      simp only [action,Function.comp_apply,hs _ (Flow.reindex hx),coords.apply_symm_apply]
  · intro s t x hx
    have he : coords.symm (shift t x) = translate t (coords.symm x) := by
      apply coords.injective
      simp only [coords_translate,coords.apply_symm_apply]
    simp only [action,Function.comp_apply,he,d.commute hz.stationary s t (Flow.reindex hx),
      coords_translate]
  · intro s x hx u v
    have hi := Flow.reindex hx
    have hh := d.isometry (exterior_patch h) hi (fun t => hz.killing _ (d.maps _ hi))
      s (coords.symm u) (coords.symm v)
    rw [d.jac_action s hx,d.jac_action s hx]
    have he (M : Matrix I I ℝ) (u v : Vec5) :
        bilinForm5 M u v = form M (coords u) (coords v) := rfl
    simpa only [he,coords.apply_symm_apply,Function.comp_apply,action] using hh

end Flow

end TruthMines.Results.MyersPerryRigidity
