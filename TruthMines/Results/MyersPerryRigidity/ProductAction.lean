module
public import TruthMines.Results.MyersPerryRigidity.AffineTube
public import TruthMines.Results.MyersPerryRigidity.CylinderFlow
public import TruthMines.Results.MyersPerryRigidity.ProductDifferential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport of horizon fields by constant extension in affine product coordinates. -/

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
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N V : VecField5} (T : Affine m G N)
  {x : Vec5}

def action (V : VecField5) (t : ℝ) (x : Vec5) :=
  T.chart (T.param x,Cylinder.action V t (T.foot x))

def extend (V : VecField5) (x : Vec5) : Vec5 :=
  fderiv ℝ T.chart (T.inverse x) (0,V (T.foot x))

theorem chart_deriv (hx : x ∈ T.region) : DifferentiableAt ℝ T.chart (T.inverse x) :=
  (T.full.contDiffAt ((isOpen_Ioo.prod Ref.open_ref).mem_nhds (show T.inverse x ∈
    Ioo (-T.width) T.width ×ˢ Ref.domain from
      ⟨T.valid hx,Cylinder.sphere_mem (T.base hx)⟩))).differentiableAt (by simp)

theorem extend_smooth (d : Cylinder.Field V) : ContDiffOn ℝ ∞ (T.extend V) T.region := by
  have hs := (T.full.fderiv_of_isOpen (isOpen_Ioo.prod Ref.open_ref)
    (by simp : ∞ + 1 ≤ ∞)).comp T.smooth_inverse
      (fun _ hy => ⟨T.valid hy,Cylinder.sphere_mem (T.base hy)⟩)
  exact hs.clm_apply (contDiffOn_const.prodMk (d.smooth.comp T.foot_smooth (fun _ hy => T.base hy)))

theorem acts (d : Cylinder.Field V) (t : ℝ) : MapsTo (T.action V t) T.region T.region :=
  fun _ hy => T.coordinates ⟨T.valid hy,d.horizon_mem t (T.base hy)⟩

theorem read_action (d : Cylinder.Field V) (t : ℝ) (hx : x ∈ T.region) :
    T.inverse (T.action V t x) = (T.param x,Cylinder.action V t (T.foot x)) :=
  T.left ⟨T.valid hx,d.horizon_mem t (T.base hx)⟩

theorem start (d : Cylinder.Field V) (hx : x ∈ T.region) : T.action V 0 x = x := by
  rw [action,d.complete.initial _ (Cylinder.sphere_mem (T.base hx)),T.recover_point hx]

theorem solves (d : Cylinder.Field V) : Flow.Solves (T.extend V) T.region (T.action V) := by
  refine ⟨T.open_region,T.extend_smooth d,T.acts d,fun _ hy => T.start d hy,?_⟩
  intro y hy t
  have hh := d.horizon_mem t (T.base hy)
  have hd := T.chart_deriv (T.acts d t hy)
  rw [T.read_action d t hy] at hd
  have ht := (hasDerivAt_const t (T.param y)).prodMk
    (d.complete.ode _ (Cylinder.sphere_mem (T.base hy)) t)
  rw [d.agrees hh] at ht
  have he := hd.hasFDerivAt.comp_hasDerivAt t ht
  rw [extend,SignedTube.foot,T.read_action d t hy]
  exact he

theorem action_chart {p : Vec5} (hp : p ∈ horizon) {s : ℝ} (hs : s ∈ Ioo (-T.width) T.width)
    (t : ℝ) : T.action V t (T.chart (s,p)) = T.chart (s,Cylinder.action V t p) := by
  rw [action,SignedTube.param,SignedTube.foot,
    T.left (show (s,p) ∈ Ioo (-T.width) T.width ×ˢ horizon from ⟨hs,hp⟩)]

theorem action_face (d : Cylinder.Field V) (hx : x ∈ horizon) (t : ℝ) :
    T.action V t x = Cylinder.action V t x := by
  have he := T.action_chart (V := V) hx (s := 0) ⟨neg_lt_zero.mpr T.pos,T.pos⟩ t
  rwa [T.zero _ hx,T.zero _ (d.horizon_mem t hx)] at he

theorem agrees (d : Cylinder.Field V) : EqOn (T.extend V) V horizon := by
  intro y hy
  have he := (T.solves d).ode y (T.contains hy) 0
  have hf := d.complete.ode y (Cylinder.sphere_mem hy) 0
  rw [T.start d (T.contains hy)] at he
  rw [d.complete.initial _ (Cylinder.sphere_mem hy),d.agrees hy] at hf
  exact he.unique (hf.congr_of_eventuallyEq (Eventually.of_forall (T.action_face d hy)))

theorem commutes (d : Cylinder.Field V) (t u : ℝ) (hx : x ∈ T.region) :
    T.action V t (translate u x) = translate u (T.action V t x) := by
  rw [action,action,T.time_param hx,T.time_foot hx,
    d.commutes t u (Cylinder.sphere_mem (T.base hx)),T.time_chart _ _ (T.valid hx)
      _ (d.horizon_mem t (T.base hx))]

theorem extend_stationary (d : Cylinder.Field V) : stationaryOn (T.extend V) T.region := by
  intro y hy t
  have he := (T.solves d).ode _ (T.stable t hy) 0
  have hf := (T.solves d).ode _ hy 0
  rw [T.start d (T.stable t hy)] at he
  rw [T.start d hy] at hf
  exact he.unique ((hf.add_const (t • basisVec5 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => T.commutes d s t hy))

theorem product (d : Cylinder.Field V) (t : ℝ) {s : ℝ} (hs : s ∈ Ioo (-T.width) T.width)
    (hx : x ∈ horizon) :
    T.action V t (T.chart (s,x)) = T.chart (s,T.action V t x) := by
  rw [T.action_chart hx hs,T.action_face d hx]

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
