module
public import TruthMines.Results.MyersPerryRigidity.GeodesicSpray
public import TruthMines.Results.MyersPerryRigidity.EquivariantInverse
public import TruthMines.Results.MyersPerryRigidity.SphereProjection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geodesics from an arbitrary stationary horizon velocity, with ambient radial labels. -/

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
namespace Tube
structure Spray (m : Sym2Field5) (G : Set E) (N : VecField5) where
  width : ℝ
  pos : 0 < width
  path : ℝ × Vec5 → Vec5 × Vec5
  smooth : ContDiffOn ℝ ∞ path (Ioo (-width) width ×ˢ Ref.domain)
  initial : ∀ x ∈ Ref.domain, path (0,x) = (start 1 x,N (start 1 x))
  base : ∀ x ∈ Ref.domain, ∀ s, path (s,x) = path (s,start 1 x)
  time : ∀ x ∈ Ref.domain, ∀ s t, path (s,translate t x) = Flow.shiftPhase t (path (s,x))
  ode : ∀ x ∈ Ref.domain, ∀ s ∈ Ioo (-width) width,
    HasDerivAt (fun t => path (t,x)) (spray m (path (s,x))) s ∧ (path (s,x)).1 ∈ region G

variable {g : MetricField} {G : Set E} {N : VecField5} {x : Vec5}

theorem exists_spray (h : StationaryVacuum g G) (hn : ContDiffOn ℝ ∞ N horizon)
    (ht : stationaryOn N horizon) : Nonempty (Spray (g ∘ coords) G N) := by
  let J := fun x : Vec5 => (x,N x)
  have hj : ContDiffOn ℝ ∞ J horizon := contDiffOn_id.prodMk hn
  have hi : Section.level 1 ⊆ horizon := fun _ hx => hx.2
  have hk := (Section.compact_level 1).image_of_continuousOn (hj.continuousOn.mono hi)
  have hu : J '' Section.level 1 ⊆ region G ×ˢ (univ : Set Vec5) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨covers h hx.2,mem_univ _⟩
  have hS := invariant_spray (region_patch h) (TimeInvariant.metric h inter_subset_left)
    (translate_mem h)
  obtain ⟨a,W,ha,_,hw,⟨D⟩⟩ := hS.near hk hu
  have hm : MapsTo (J ∘ start 1) Ref.domain (Flow.resetPhase ⁻¹' W) := by
    intro x hx
    have hs := start_radius hx zero_lt_one
    have he : Flow.resetPhase (J (start 1 x)) = J (zeroTime (start 1 x)) := by
      simp only [Flow.resetPhase,J,zeroTime,ht _ hs]
    rw [mem_preimage,Function.comp_apply,he]
    exact hw (mem_image_of_mem J (show zeroTime (start 1 x) ∈ Section.level 1 from
      ⟨time_zero _,(zero_radius _).trans hs⟩))
  refine ⟨⟨a,ha,fun z => D.flow z.1 (J (start 1 z.2)),?_,fun _ hx => D.initial _ (hm hx),
    ?_,?_,fun _ hx s hs => ⟨(D.ode _ (hm hx) s hs).1,(D.ode _ (hm hx) s hs).2.1⟩⟩⟩
  · exact D.smooth.comp (contDiffOn_fst.prodMk ((hj.comp (smooth_start 1)
      (fun _ hx => start_radius hx zero_lt_one)).comp contDiffOn_snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1,hm hz.2⟩)
  · intro y hy s
    simp only [start_at (start_radius hy zero_lt_one)]
  · intro y hy s t
    have he : J (start 1 (translate t y)) = Flow.shiftPhase t (J (start 1 y)) := by
      simp only [J,start_shift,ht _ (start_radius hy zero_lt_one),Flow.shiftPhase]
    simp only [he,D.equivariant]

namespace Spray
variable {m : Sym2Field5} (P : Spray m G N) {s : ℝ}

def chart (z : ℝ × Vec5) := (P.path z).1
def velocity (z : ℝ × Vec5) := (P.path z).2

theorem center_time : (0:ℝ) ∈ Ioo (-P.width) P.width := ⟨neg_lt_zero.mpr P.pos,P.pos⟩

theorem fixed (hx : x ∈ horizon) : P.chart (0,x) = x := by
  rw [chart,P.initial _ (Cylinder.sphere_mem hx),start_at hx]

theorem start_velocity (hx : x ∈ horizon) : P.velocity (0,x) = N x := by
  rw [velocity,P.initial _ (Cylinder.sphere_mem hx),start_at hx]

theorem travel (hs : s ∈ Ioo (-P.width) P.width) (hx : x ∈ Ref.domain) :
    HasDerivAt (fun t => P.chart (t,x)) (P.velocity (s,x)) s :=
  (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ (P.ode x hx s hs).1

theorem acceleration (hs : s ∈ Ioo (-P.width) P.width) (hx : x ∈ Ref.domain) :
    HasDerivAt (fun t => P.velocity (t,x)) (force m (P.chart (s,x)) (P.velocity (s,x))) s :=
  (ContinuousLinearMap.snd ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ (P.ode x hx s hs).1

theorem interval (hx : x ∈ zone 1 P.width) : radius x - 1 ∈ Ioo (-P.width) P.width :=
  abs_lt.mp (Radial.mem.mp hx)

end Spray

end Tube

end TruthMines.Results.MyersPerryRigidity
