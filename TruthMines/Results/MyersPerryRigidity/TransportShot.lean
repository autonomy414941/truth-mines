module
public import TruthMines.Results.MyersPerryRigidity.InnerLevel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Shoot from bounded data on the inner level. Uniqueness gives agreement
on the open inner side and the differential equation on the larger band. -/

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
namespace Crossing.Table

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : VecField5} {F : Vec5 × Y → Y} {R a : ℝ} {x : Vec5} {u : Vec5 → Y}
  (P : Table X F R a)

def bounded (u : Vec5 → Y) := ∀ x ∈ zone R P.width, ‖u (P.basePt x)‖ ≤ 1

def shoot (u : Vec5 → Y) (x : Vec5) :=
  (P.path (P.elapsed x,P.basePt x,u (P.basePt x))).2

theorem shot_data (h : Outward X R a) (hu : Data u (inner R a)) (hb : P.bounded u) :
    Data (P.shoot u) (zone R P.width) := by
  refine ⟨?_,?_⟩
  · exact (P.smooth.comp ((P.elapsed_smooth h).prodMk ((P.base_smooth h).prodMk
      (hu.smooth.comp (P.base_smooth h) (P.base_inner h))))
      (fun _ hx => ⟨P.valid hx,P.base_box h hx (hb _ hx)⟩)).snd
  · intro x hx t
    unfold shoot
    rw [P.elapsed_shift,P.base_shift,hu.stable _ (P.base_inner h hx)]
    have he := congrArg Prod.snd (P.shift (P.elapsed x) t (P.basePt x,u (P.basePt x)))
    exact he

theorem shot_solves (h : Outward X R a) (hu : Data u (inner R a)) (hb : P.bounded u) :
    solves X F (P.shoot u) (zone R P.width) := by
  intro x hx
  let p := (P.basePt x,u (P.basePt x))
  let z := fun s => P.path (s,p)
  let t := P.elapsed x
  have hp : p ∈ box R P.width Y := P.base_box h hx (hb _ hx)
  have ht := P.valid hx
  have he : z t = (x,P.shoot u x) := Prod.ext (P.return_point h hx (hb _ hx)) rfl
  have hd : HasDerivAt z (system X F (z t)) t := (P.ode p hp _ ht).1
  rw [he] at hd
  have h₁ : HasDerivAt (fun s => (z s).1) (X x) t :=
    (ContinuousLinearMap.fst ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ : HasDerivAt (fun s => (z s).2) (F (x,P.shoot u x)) t :=
    (ContinuousLinearMap.snd ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _ hd
  have hz : (z t).1 ∈ zone R P.width := by rw [he]; exact hx
  have hs := ((P.shot_data h hu hb).smooth.contDiffAt
    ((open_zone _ _).mem_nhds hx)).differentiableAt (by simp)
  have hD : HasFDerivAt (P.shoot u) (fderiv ℝ (P.shoot u) x) (z t).1 := by
    rw [he]; exact hs.hasFDerivAt
  apply (hD.comp_hasDerivAt _ h₁).unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    h₁.continuousAt.preimage_mem_nhds ((open_zone _ _).mem_nhds hz)] with s hs hv
  obtain ⟨h₃,h₄⟩ := P.same_base h hp (P.base_radius h hx) hs hv
  change (P.path (P.elapsed (P.path (s,p)).1,P.basePt (P.path (s,p)).1,
    u (P.basePt (P.path (s,p)).1))).2 = _
  rw [h₃,h₄]

theorem graph {U : Set Vec5} {I : Set ℝ} {y : ℝ → Vec5}
    (ho : IsOpen U) (hi : U ⊆ zone R a) (hu : Data u U) (hd : solves X F u U)
    (hy : Flow.solution X U y I) :
    Flow.solution (system X F) (zone R a ×ˢ univ) (fun s => (y s,u (y s))) I := by
  intro s hs
  obtain ⟨hy',hm⟩ := hy s hs
  have hw := ((hu.smooth.contDiffAt (ho.mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt _ hy'
  rw [hd _ hm] at hw
  exact ⟨HasDerivAt.prodMk hy' hw,hi hm,mem_univ _⟩

theorem shot_agrees (h : Outward X R a) (hF : Coeff F (zone R a))
    (hu : Data u (inner R a)) (hb : P.bounded u) (hd : solves X F u (inner R a)) :
    EqOn (P.shoot u) u (inner R P.width) := by
  intro x hx
  have hx' := inner_subset P.pos hx
  let p := (P.basePt x,u (P.basePt x))
  have hp : p ∈ box R P.width Y := P.base_box h hx' (hb _ hx')
  let z := fun s => P.path (s,p)
  let y := fun s => (z s).1
  let I := Ioo (-P.width) (2*P.width)
  have h₀ : (0:ℝ) ∈ I := ⟨neg_lt_zero.mpr P.pos,by linarith [P.pos]⟩
  have hsub : I ⊆ Ioo (-(5*P.width)) (5*P.width) :=
    Ioo_subset_Ioo (by linarith [P.pos]) (by linarith [P.pos])
  have hz := P.ode _ hp
  have hy := base_solution hz
  have hm (s) (hs : s ∈ I) : y s ∈ inner R a := by
    have H : radius (y s) = R-2*P.width+s := by
      change radius (P.path (s,p)).1 = _
      rw [h.travel hy P.zero_time (hsub hs),P.initial _ hp,P.base_radius h hx']
    exact ⟨by linarith [hs.1,P.small,P.pos],by linarith [hs.2]⟩
  have hh := graph (Sweep.open_band _ _) (inner_subset h.pos) hu hd (I := I) (y := y)
    (fun s hs => ⟨(hy s (hsub hs)).1,hm _ hs⟩)
  have ht : P.elapsed x ∈ I :=
    ⟨by linarith [(P.time_bounds hx').1,P.pos],by unfold elapsed; linarith [hx.2]⟩
  have he : z 0 = (y 0,u (y 0)) := by unfold y z; rw [P.initial _ hp]
  have H := (hF.invariant h).unique h₀ (f := z)
    (fun s hs => hz s (hsub hs)) hh he ht
  have hret : y (P.elapsed x) = x := P.return_point h hx' (hb _ hx')
  exact (congrArg Prod.snd H).trans (congrArg u hret)

end Crossing.Table

end TruthMines.Results.MyersPerryRigidity
