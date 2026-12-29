module
public import TruthMines.Results.MyersPerryRigidity.TransportShot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness and continuation across an entire stationary level.
Scale at one fixed inner level, with no endpoint bound on the incoming field. -/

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
  {L X : VecField5} {F : Vec5 × Y → Y} {R a : ℝ} {U : Set Vec5} {u v : Vec5 → Y}

theorem agree [FiniteDimensional ℝ Y] (h : Outward X R a) (hF : Coeff F (zone R a))
    (hu : Data u (zone R a)) (hv : Data v (zone R a))
    (h₁ : solves X F u (zone R a)) (h₂ : solves X F v (zone R a))
    (he : EqOn u v (inner R a)) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ EqOn u v (zone R b) := by
  obtain ⟨P⟩ := table h hF
  refine ⟨P.width,P.pos,P.width_lt,fun x hx => ?_⟩
  have hp := P.base_box h hx (y := 0) (by simp)
  let y := fun t => (P.path (t,P.basePt x,(0:Y))).1
  have hy := base_solution (P.ode _ hp)
  have hf := Table.graph (open_zone _ _) (Subset.refl _) hu h₁ hy
  have hg := Table.graph (open_zone _ _) (Subset.refl _) hv h₂ hy
  have ha : y 0 ∈ inner R a := by
    unfold y
    rw [P.initial _ hp]
    exact P.base_inner h hx
  have H := (hF.invariant h).unique P.zero_time hf hg (Prod.ext rfl (he ha)) (P.valid hx)
  have hh : y (P.elapsed x) = x := P.return_point h hx (y := 0) (by simp)
  have he' : u (y (P.elapsed x)) = v (y (P.elapsed x)) := congrArg Prod.snd H
  rwa [hh] at he'

def homogeneous (F : Vec5 × Y → Y) (U : Set Vec5) :=
  ∀ x ∈ U, ∀ (c : ℝ) (y : Y), F (x,c • y) = c • F (x,y)

theorem Data.scale (h : Data u U) (c : ℝ) : Data (fun x => c • u x) U :=
  ⟨contDiffOn_const.smul h.smooth,fun _ hx t => by rw [h.stable _ hx t]⟩

theorem Data.restrict {V : Set Vec5} (h : Data u U) (hi : V ⊆ U) : Data u V :=
  ⟨h.smooth.mono hi,h.stable.restrict hi⟩

theorem Coeff.restrict {V : Set Vec5} (h : Coeff F U) (hi : V ⊆ U) : Coeff F V :=
  ⟨h.smooth.mono (fun _ hx => ⟨hi hx.1,hx.2⟩),fun _ hx => h.stable _ (hi hx)⟩

theorem solves.scale (hd : solves X F u U) (ho : IsOpen U) (hu : Data u U)
    (hm : homogeneous F U) (c : ℝ) :
    solves X F (fun x => c • u x) U := by
  intro x hx
  have h := (hu.smooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (c • u) x (X x) = F (x,c • u x)
  rw [(h.hasFDerivAt.const_smul c).fderiv,_root_.smul_apply,hd x hx,hm x hx]

theorem bound (P : Table X F R a) (h : Outward X R a) (hu : Data u (inner R a)) :
    ∃ c : ℝ, 0 < c ∧ P.bounded (fun z => c • u z) := by
  have hi : Section.level (R-2*P.width) ⊆ inner R a := by
    intro x hx
    exact ⟨by linarith [P.pos,P.small,hx.2],by linarith [P.pos,hx.2]⟩
  obtain ⟨C,hC⟩ := (Section.compact_level _).exists_bound_of_continuousOn
    (hu.smooth.continuousOn.mono hi)
  refine ⟨(|C|+1)⁻¹,by positivity,fun x hx => ?_⟩
  have hp := P.base_inner h hx
  have h₁ := hC _ (show zeroTime (P.basePt x) ∈ Section.level (R-2*P.width) from
    ⟨time_zero _,(zero_radius _).trans (P.base_radius h hx)⟩)
  rw [zeroTime,hu.stable _ hp] at h₁
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (|C|+1)⁻¹)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < |C|+1)).mpr (by linarith [le_abs_self C])

def extendsAcross (X : VecField5) (F : Vec5 × Y → Y) (R a : ℝ) (u : Vec5 → Y) :=
  ∃ b : ℝ, 0 < b ∧ b < a ∧ ∃ v, Data v (zone R b) ∧ solves X F v (zone R b) ∧
    EqOn v u (inner R b)

theorem extend_homogeneous [FiniteDimensional ℝ Y] (h : Outward X R a)
    (hF : Coeff F (zone R a)) (hm : homogeneous F (zone R a))
    (hu : Data u (inner R a)) (hd : solves X F u (inner R a)) :
    extendsAcross X F R a u := by
  obtain ⟨P⟩ := table h hF
  obtain ⟨c,hc,hb⟩ := bound P h hu
  have hv := hu.scale c
  have hd' := hd.scale (Sweep.open_band _ _) hu (fun _ hx => hm _ (inner_subset h.pos hx)) c
  have H := P.shot_data h hv hb
  have H' := P.shot_solves h hv hb
  refine ⟨P.width,P.pos,P.width_lt,_,H.scale c⁻¹,
    H'.scale (open_zone _ _) H (fun _ hx => hm _ (Radial.sub P.width_lt.le hx)) c⁻¹,?_⟩
  intro x hx
  dsimp only
  rw [P.shot_agrees h hF hv hb hd' hx,inv_smul_smul₀ hc.ne']

end Crossing

end TruthMines.Results.MyersPerryRigidity
