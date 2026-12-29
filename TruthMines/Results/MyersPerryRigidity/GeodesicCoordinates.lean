module
public import TruthMines.Results.MyersPerryRigidity.TransverseDerivative
public import TruthMines.Results.MyersPerryRigidity.TransverseSide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single open product around the full horizon from transverse geodesics. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
namespace Tube.Spray
variable {m : Sym2Field5} {G : Set E} {N : VecField5} (P : Spray m G N)
  {x : Vec5} {a s : ℝ}

theorem labels (ha : a ≤ P.span) (hx : x ∈ horizon) (hs : s ∈ Ioo (-a) a) :
    line x s ∈ zone 1 a ∧ radius (line x s) - 1 = s ∧
    start 1 (line x s) = x ∧ P.position (line x s) = P.chart (s,x) := by
  have hp := Cylinder.sphere_mem hx
  have hr : radius x = 1 := hx
  have hh : 0 < radius x + s := by linarith [hs.1,P.span_small]
  have he : radius (line x s) - 1 = s := by rw [line_radius hp hh,hr]; ring
  have ht : start 1 (line x s) = x := by simpa only [hr] using line_start hp hh
  have hl : line x s ∈ zone 1 a := Radial.mem.mpr (by rw [he]; exact abs_lt.mpr hs)
  refine ⟨hl,he,ht,?_⟩
  rw [position,he,chart,P.base _ (shrink (ha.trans_lt P.span_small) hl),ht]
  rfl

theorem coordinates (hn : ∀ p ∈ horizon, 0 < fderiv ℝ radius p (N p)) :
    ∃ T : SignedTube, T.chart = P.chart ∧ T.width ≤ P.width := by
  obtain ⟨I⟩ := Tube.inverse P.span_pos (show ContDiffOn ℝ ∞ P.position (zone 1 P.span) from
    P.regular.fst) (fun _ hy => P.fixed_position hy)
    (fun _ hy => P.position_time (shrink P.span_small hy)) (fun _ hy => P.invertible hy (hn _ hy))
  obtain ⟨b,hb,hside⟩ := P.side hn
  let a := min I.width b
  have ha : 0 < a := lt_min I.pos hb
  have hai : a ≤ I.width := min_le_left _ _
  have hasp := hai.trans I.small
  have hw := hasp.trans P.span_le
  let U := I.domain ∩ I.inverse ⁻¹' zone 1 a
  let J := fun y => (radius (I.inverse y) - 1,start 1 (I.inverse y))
  have ho : IsOpen U := I.smooth.continuousOn.isOpen_inter_preimage I.isOpen (open_zone _ _)
  have hi : MapsTo I.inverse U Ref.domain := fun _ hy => shrink (hasp.trans_lt P.span_small) hy.2
  have hs : MapsTo P.chart (Ioo (-a) a ×ˢ horizon) U := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    obtain ⟨hl,_,_,he⟩ := P.labels hasp hp hs
    have hI := Radial.sub hai hl
    rw [← he]
    exact ⟨I.inside hI,show I.inverse (P.position (line p s)) ∈ zone 1 a by rw [I.left hI]; exact hl⟩
  have hi' : ContDiffOn ℝ ∞ I.inverse U := I.smooth.mono inter_subset_left
  refine ⟨⟨a,ha,U,ho,P.chart,J,P.smooth.fst.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hw)
    hw) (fun _ hy => Cylinder.sphere_mem hy)),?_,hs,?_,?_,?_,fun _ hp => P.fixed hp,?_,?_⟩,rfl,hw⟩
  · exact ((smooth_radius.comp hi' hi).sub contDiffOn_const).prodMk
      ((smooth_start _).comp hi' hi)
  · intro y hy
    exact ⟨abs_lt.mp (Radial.mem.mp hy.2),start_radius (hi hy) zero_lt_one⟩
  · rintro ⟨s,p⟩ ⟨h₁,h₂⟩
    obtain ⟨hl,hr,ht,he⟩ := P.labels hasp h₂ h₁
    simp only [J,← he,I.left (Radial.sub hai hl),hr,ht]
  · intro y hy
    change P.chart (radius (I.inverse y) - 1,start 1 (I.inverse y)) = y
    rw [chart,← P.base _ (hi hy)]
    exact I.right hy.1
  · exact fun s hs p hp => hside p hp s (Ioo_subset_Ioo (neg_le_neg
      (min_le_right _ _)) (min_le_right _ _) hs)
  · intro t s _ p hp
    simp only [chart,P.time p (Cylinder.sphere_mem hp),Flow.shiftPhase]

end Tube.Spray

end TruthMines.Results.MyersPerryRigidity
