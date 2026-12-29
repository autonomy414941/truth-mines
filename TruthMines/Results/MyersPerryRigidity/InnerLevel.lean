module
public import TruthMines.Results.MyersPerryRigidity.TransportTable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reach a common inner level and return along the same characteristic. -/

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
  {X : VecField5} {F : Vec5 × Y → Y} {R a : ℝ} {x : Vec5}

theorem Outward.reverse (h : Outward X R a) {f g : ℝ → Vec5} {b t : ℝ}
    (hf : Flow.solution X (zone R a) f (Ioo (-b) b))
    (hg : Flow.solution X (zone R a) g (Ioo (-b) b)) (ht : t ∈ Ioo (-b) b)
    (he : g 0 = f t) : g (-t) = f 0 := by
  let I := Ioo (max (-b) (-b-t)) (min b (b-t))
  have hi (s : ℝ) : s ∈ I ↔ s ∈ Ioo (-b) b ∧ s+t ∈ Ioo (-b) b := by
    simp only [I,mem_Ioo,max_lt_iff,lt_min_iff]
    constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have h₁ : (0:ℝ) ∈ I := (hi _).mpr
    ⟨⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩,by simpa using ht⟩
  have h₂ : -t ∈ I := (hi _).mpr
    ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩⟩
  have H : Flow.solution X (zone R a) (fun s => f (s+t)) I := by
    intro s hs
    obtain ⟨hd,hm⟩ := hf _ ((hi _).mp hs).2
    have h' := hd.scomp s ((hasDerivAt_id' s).add_const t)
    rw [one_smul] at h'
    exact ⟨h',hm⟩
  have hge : Flow.solution X (zone R a) g I := fun _ hs => hg _ ((hi _).mp hs).1
  have hv := h.system.unique h₁ hge H (by simpa using he) h₂
  simpa only [neg_add_cancel] using hv

namespace Table

variable (P : Table X F R a)

def elapsed (x : Vec5) := radius x - (R - 2*P.width)
def basePt (x : Vec5) := (P.path (-P.elapsed x,x,0)).1

theorem width_lt : P.width < a := by linarith [P.pos,P.small]

theorem time_bounds (hx : x ∈ zone R P.width) :
    P.width < P.elapsed x ∧ P.elapsed x < 3*P.width := by
  unfold elapsed
  constructor <;> linarith [hx.1,hx.2]

theorem zero_time : (0:ℝ) ∈ Ioo (-(5*P.width)) (5*P.width) :=
  ⟨by linarith [P.pos],by linarith [P.pos]⟩

theorem valid (hx : x ∈ zone R P.width) :
    P.elapsed x ∈ Ioo (-(5*P.width)) (5*P.width) :=
  ⟨by linarith [(P.time_bounds hx).1,P.pos],by linarith [(P.time_bounds hx).2,P.pos]⟩

theorem backwards (hx : x ∈ zone R P.width) :
    -P.elapsed x ∈ Ioo (-(5*P.width)) (5*P.width) :=
  ⟨neg_lt_neg (P.valid hx).2,by linarith [(P.valid hx).1]⟩

theorem seed (hx : x ∈ zone R P.width) : (x,(0:Y)) ∈ box R P.width Y :=
  ⟨Radial.sub (by linarith [P.pos]) hx,Metric.mem_closedBall_self zero_le_one⟩

theorem base_radius (h : Outward X R a) (hx : x ∈ zone R P.width) :
    radius (P.basePt x) = R - 2*P.width := by
  have hd := h.travel (base_solution (P.ode _ (P.seed hx))) P.zero_time (P.backwards hx)
  rw [P.initial _ (P.seed hx)] at hd
  unfold basePt
  rw [hd]
  unfold elapsed
  ring

theorem base_inner (h : Outward X R a) : MapsTo P.basePt (zone R P.width) (inner R a) := by
  intro x hx
  have he := P.base_radius h hx
  exact ⟨by linarith [P.small,P.pos],by linarith [P.pos]⟩

theorem base_box (h : Outward X R a) (hx : x ∈ zone R P.width)
    {y : Y} (hy : ‖y‖ ≤ 1) : (P.basePt x,y) ∈ box R P.width Y := by
  have he := P.base_radius h hx
  exact ⟨⟨by linarith [P.pos],by linarith [P.pos]⟩,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy⟩

theorem elapsed_smooth (h : Outward X R a) : ContDiffOn ℝ ∞ P.elapsed (zone R P.width) :=
  (smooth_radius.mono (shrink (P.width_lt.trans h.small))).sub contDiffOn_const

theorem base_smooth (h : Outward X R a) : ContDiffOn ℝ ∞ P.basePt (zone R P.width) :=
  (P.smooth.comp ((P.elapsed_smooth h).neg.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    (fun _ hx => ⟨P.backwards hx,P.seed hx⟩)).fst

theorem elapsed_shift (x : Vec5) (t : ℝ) : P.elapsed (translate t x) = P.elapsed x :=
  by rw [elapsed,radius_translate]; rfl

theorem base_shift (x : Vec5) (t : ℝ) : P.basePt (translate t x) = translate t (P.basePt x) := by
  unfold basePt
  rw [P.elapsed_shift,show (translate t x,(0:Y)) = Flow.shiftPhase t (x,(0:Y)) from rfl,
    P.shift]
  rfl

theorem return_point (h : Outward X R a) (hx : x ∈ zone R P.width)
    {y : Y} (hy : ‖y‖ ≤ 1) :
    (P.path (P.elapsed x,P.basePt x,y)).1 = x := by
  have h₀ := P.seed hx
  have h₁ := P.base_box h hx hy
  have he : (P.path (0,P.basePt x,y)).1 = P.basePt x := by rw [P.initial _ h₁]
  have H := h.reverse (base_solution (P.ode _ h₀)) (base_solution (P.ode _ h₁)) (P.backwards hx) he
  simpa only [neg_neg,P.initial _ h₀] using H

theorem same_base (h : Outward X R a) {p : Vec5 × Y}
    (hp : p ∈ box R P.width Y) (hr : radius p.1 = R-2*P.width)
    {s : ℝ} (hs : s ∈ Ioo (-(5*P.width)) (5*P.width))
    (hx : (P.path (s,p)).1 ∈ zone R P.width) :
    P.elapsed (P.path (s,p)).1 = s ∧ P.basePt (P.path (s,p)).1 = p.1 := by
  have hf := base_solution (P.ode _ hp)
  have he : P.elapsed (P.path (s,p)).1 = s := by
    unfold elapsed
    rw [h.travel hf P.zero_time hs,P.initial _ hp,hr]
    ring
  refine ⟨he,?_⟩
  unfold basePt
  rw [he]
  have H := h.reverse hf (base_solution (P.ode _ (P.seed hx))) hs
    (by rw [P.initial _ (P.seed hx)])
  simpa only [P.initial _ hp] using H

end Table

end Crossing

end TruthMines.Results.MyersPerryRigidity
