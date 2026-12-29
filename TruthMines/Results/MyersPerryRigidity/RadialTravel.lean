module
public import TruthMines.Results.MyersPerryRigidity.AffineCongruence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use radius as time for the transport equations along a geodesic field. -/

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

variable {m : Sym2Field5} {L X : VecField5} {R a : ℝ}

def inner (R a : ℝ) := band (R-a) R

theorem inner_subset (ha : 0 < a) : inner R a ⊆ zone R a :=
  fun _ hx => ⟨hx.1,hx.2.trans (lt_add_of_pos_right _ ha)⟩

theorem smaller {b : ℝ} (h : b ≤ a) : inner R b ⊆ inner R a :=
  fun _ hx => ⟨(sub_le_sub_left h _).trans_lt hx.1,hx.2⟩

def speed (L : VecField5) (x : Vec5) := (along L radius x)⁻¹
def unit (L : VecField5) (x : Vec5) := speed L x • L x

structure Outward (X : VecField5) (R a : ℝ) : Prop where
  pos : 0 < a
  small : a < R
  smooth : ContDiffOn ℝ ∞ X (zone R a)
  stable : stationaryOn X (zone R a)
  rate : ∀ x ∈ zone R a, fderiv ℝ radius x (X x) = 1

theorem speed_smooth (d : Affine m L R a) : ContDiffOn ℝ ∞ (speed L) (zone R a) := by
  have hs := smooth_radius.mono (shrink (show a < R by linarith [d.inner]))
  have ho := open_zone R a
  have hc : ContDiffOn ℝ ∞ (along L radius) (zone R a) :=
    ContDiffOn.sum fun i _ => (smoothComponent5 d.smooth i).mul
      ((hs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const)
  exact hc.inv fun x hx => (d.outward x hx).ne'

theorem speed_stationary (d : Affine m L R a) : TimeInvariant (zone R a) (speed L) := by
  have hi : TimeInvariant (zone R a) radius := fun x _ t => radius_translate t x
  intro x hx t
  simp only [speed,along,d.stable _ hx t,fun i => hi.pd (open_zone _ _) i x hx t]

theorem normalize (d : Affine m L R a) : Outward (unit L) R a := by
  refine ⟨d.pos,by linarith [d.inner],(speed_smooth d).smul d.smooth,?_,?_⟩
  · intro x hx t
    simp only [unit,d.stable _ hx t,speed_stationary d _ hx t]
  · intro x hx
    rw [unit,map_smul,smul_eq_mul,evaluate]
    exact inv_mul_cancel₀ (d.outward _ hx).ne'

theorem Outward.system (h : Outward X R a) : Flow.System X (zone R a) :=
  ⟨open_zone _ _,h.smooth⟩

theorem constant {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    {l b : ℝ} (h : ∀ s ∈ Ioo l b, HasDerivAt f 0 s)
    {t u : ℝ} (ht : t ∈ Ioo l b) (hu : u ∈ Ioo l b) : f t = f u :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hs => (h _ hs).differentiableAt.differentiableWithinAt) (fun _ hs => (h _ hs).deriv)
    ht hu

theorem Outward.travel (h : Outward X R a) {l b : ℝ} {f : ℝ → Vec5}
    (hf : Flow.solution X (zone R a) f (Ioo l b)) (h₀ : (0:ℝ) ∈ Ioo l b)
    {t : ℝ} (ht : t ∈ Ioo l b) : radius (f t) = radius (f 0) + t := by
  have hd (s) (hs : s ∈ Ioo l b) :
      HasDerivAt (fun t => radius (f t) - t) 0 s := by
    have hx := (hf _ hs).2
    have hh := (radius_diff (shrink h.small hx)).hasFDerivAt.comp_hasDerivAt s (hf _ hs).1
    have he := hh.sub (hasDerivAt_id' s)
    rw [h.rate _ hx,sub_self] at he
    exact he
  have he := constant hd ht h₀
  linarith

end Crossing

end TruthMines.Results.MyersPerryRigidity
