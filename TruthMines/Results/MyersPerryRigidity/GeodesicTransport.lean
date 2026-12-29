module
public import TruthMines.Results.MyersPerryRigidity.AffineTransport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return from unit radial rate to the original affine parameter. -/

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
open Congruence
namespace Crossing

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m : Sym2Field5} {L : VecField5} {F : Vec5 × Y → Y} {R a : ℝ}
  {U : Set Vec5} {u v : Vec5 → Y}

def adjusted (L : VecField5) (F : Vec5 × Y → Y) (p : Vec5 × Y) :=
  speed L p.1 • F p

theorem Coeff.adjust (h : Coeff F (zone R a)) (d : Affine m L R a) :
    Coeff (adjusted L F) (zone R a) := by
  refine ⟨((speed_smooth d).comp contDiffOn_fst (fun _ hx => hx.1)).smul h.smooth,?_⟩
  intro x hx t y
  simp only [adjusted,speed_stationary d _ hx t,h.stable x hx]

theorem adjust_affine (h : affineRhs F U) (L : VecField5) : affineRhs (adjusted L F) U := by
  intro x hx c y
  simp only [adjusted,h _ hx,smul_add,smul_comm (speed L x)]

theorem solves.adjust (h : solves L F u U) : solves (unit L) (adjusted L F) u U := by
  intro x hx
  rw [unit,map_smul,h x hx,adjusted]

theorem solves.restore (h : solves (unit L) (adjusted L F) u U) (d : Affine m L R a)
    (hi : U ⊆ zone R a) : solves L F u U := by
  intro x hx
  have hv := h x hx
  rw [unit,map_smul,adjusted] at hv
  exact smul_right_injective Y (inv_ne_zero (d.outward _ (hi hx)).ne') hv

theorem extend [FiniteDimensional ℝ Y] (d : Affine m L R a)
    (hF : Coeff F (zone R a)) (hm : affineRhs F (zone R a))
    (hu : Data u (inner R a)) (hd : solves L F u (inner R a)) :
    extendsAcross L F R a u := by
  obtain ⟨b,hb,ha,v,hv,hv',he⟩ :=
    extend_affine (normalize d) (hF.adjust d) (adjust_affine hm L) hu hd.adjust
  exact ⟨b,hb,ha,v,hv,hv'.restore d (Radial.sub ha.le),he⟩

theorem coincide [FiniteDimensional ℝ Y] (d : Affine m L R a)
    (hF : Coeff F (zone R a)) (hu : Data u (zone R a)) (hv : Data v (zone R a))
    (h₁ : solves L F u (zone R a)) (h₂ : solves L F v (zone R a))
    (he : EqOn u v (inner R a)) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ EqOn u v (zone R b) :=
  agree (normalize d) (hF.adjust d) hu hv h₁.adjust h₂.adjust he

theorem zero_coeff : Coeff (fun _ : Vec5 × Y => (0:Y)) U :=
  ⟨contDiffOn_const,fun _ _ _ _ => rfl⟩

theorem zero_affine : affineRhs (fun _ : Vec5 × Y => (0:Y)) U :=
  fun _ _ _ _ => by simp

end Crossing

end TruthMines.Results.MyersPerryRigidity
