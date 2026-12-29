module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundPole
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional derivatives in the flat model -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V

/-- Smoothness and directional derivative at a single point. -/
def First {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x X : V) (f : V → E) (b : E) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x X = b

namespace First

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x X : V} {f g : V → E} {b c : E} {u v : V → ℝ} {a d : ℝ}

theorem diff (h : First x X f b) : DifferentiableAt ℝ f x := h.1.differentiableAt (by simp)

theorem const (x X : V) (a : E) : First x X (fun _ => a) 0 :=
  ⟨contDiffAt_const,by rw [fderiv_const_apply,zero_apply]⟩

theorem add (hf : First x X f b) (hg : First x X g c) :
    First x X (fun y => f y + g y) (b+c) :=
  ⟨hf.1.add hg.1,by rw [fderiv_fun_add hf.diff hg.diff,add_apply,hf.2,hg.2]⟩

theorem sub (hf : First x X f b) (hg : First x X g c) :
    First x X (fun y => f y - g y) (b-c) :=
  ⟨hf.1.sub hg.1,by rw [fderiv_fun_sub hf.diff hg.diff,sub_apply,hf.2,hg.2]⟩

theorem smul (hu : First x X u a) (hf : First x X f b) :
    First x X (fun y => u y • f y) (u x • b + a • f x) :=
  ⟨hu.1.smul hf.1,by rw [fderiv_fun_smul hu.diff hf.diff,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,hu.2,hf.2]⟩

theorem mul (hu : First x X u a) (hv : First x X v d) :
    First x X (fun y => u y * v y) (u x*d+v x*a) :=
  ⟨hu.1.mul hv.1,by rw [fderiv_fun_mul hu.diff hv.diff,add_apply,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul,hu.2,hv.2]⟩

theorem div (hu : First x X u a) (hv : First x X v d) (hn : v x ≠ 0) :
    First x X (fun y => u y / v y) ((a-(u x/v x)*d)/v x) := by
  have hc : ContDiffAt ℝ ∞ (fun y => u y / v y) x := hu.1.div hv.1 hn
  refine ⟨hc,?_⟩
  have he : (fun y => u y / v y * v y) =ᶠ[𝓝 x] u :=
    (hv.1.continuousAt.eventually_ne hn).mono (fun _ hy => div_mul_cancel₀ _ hy)
  have h := congrArg (fun B : V →L[ℝ] ℝ => B X) he.fderiv_eq
  simp only [fderiv_fun_mul (hc.differentiableAt (by simp)) hv.diff,
    add_apply, smul_apply, smul_eq_mul,hu.2,hv.2] at h
  rw [eq_div_iff hn]
  linarith

theorem log (hu : First x X u a) (hn : u x ≠ 0) :
    First x X (fun y => Real.log (u y)) ((u x)⁻¹*a) :=
  ⟨hu.1.log hn,by rw [(hu.diff.hasFDerivAt.log hn).fderiv,smul_apply,hu.2];rfl⟩

theorem dot {f : V → V} {b : V} (hf : First x X f b) (y : V) :
    First x X (fun z => η y (f z)) (η y b) := by
  refine ⟨(η y).contDiff.contDiffAt.comp _ hf.1,?_⟩
  change fderiv ℝ (⇑(η y) ∘ f) x X = _
  rw [fderiv_comp _ (η y).differentiableAt hf.diff,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,hf.2]

end First

def r (x : V) : ℝ := -u x
def ratio (x : V) : ℝ := r x / radius x

theorem time_zero (x : V) : time (outward x) = 0 := by simp [outward,radial_time]

theorem spatial {x : V} (hx : x ∈ side) : radius x • outward x = radial x :=
  smul_inv_smul₀ (Real.sqrt_pos.mpr hx.2).ne' _

theorem rho (x : V) : radius x = w x - u x := by
  change radius x = (2:ℝ)⁻¹ * (time x + 1 * radius x) -
    (2:ℝ)⁻¹ * (time x + -1 * radius x)
  ring

theorem rpos {x : V} (hx : x ∈ side) : 0 < r x := by
  obtain ⟨h1,h2,_⟩ := coord_bounds hx.1
  exact neg_pos.mpr (h1.trans_lt h2)

theorem radius_pos {x : V} (hx : x ∈ side) : 0 < radius x := Real.sqrt_pos.mpr hx.2

theorem radius_rate {x : V} (hx : x ∈ side) (X : V) :
    First x X radius (η (outward x) X) := by
  refine ⟨sqR_smooth.contDiffAt.sqrt hx.2.ne',?_⟩
  have h := ((sqR_smooth.differentiable (by simp) x).hasFDerivAt.sqrt hx.2.ne')
  unfold radius outward
  rw [h.fderiv,smul_apply,smul_eq_mul,rate_sqR,map_smul,smul_apply,smul_eq_mul,radius]
  ring

theorem r_rate {x : V} (hx : x ∈ side) (X : V) :
    First x X r ((η (outward x) X - time X)/2) := by
  have dt : First x X time (time X) := ⟨time.contDiff.contDiffAt,by rw [time.fderiv]⟩
  have hr := ((First.const x X (1/2:ℝ)).mul ((radius_rate hx X).sub dt))
  have he : r = fun y => 1/2*(radius y-time y) := by
    funext y
    change -((2:ℝ)⁻¹ * (time y + -1 * radius y)) = _
    ring
  rw [he]
  convert hr using 1
  ring

theorem outward_rate {x : V} (hx : x ∈ side) (X : V) :
    First x X outward ((radius x)⁻¹ •
      (X - time X • T - η (outward x) X • outward x)) := by
  have dt : First x X time (time X) := ⟨time.contDiff.contDiffAt,by rw [time.fderiv]⟩
  have di : First x X (fun y => y) X := ⟨contDiffAt_id,by change fderiv ℝ (id : V → V) x X = X; rw [fderiv_id];rfl⟩
  have hr : First x X radial (X - time X • T) := by
    have h := di.sub (dt.smul (First.const _ _ T))
    rw [smul_zero,zero_add] at h
    exact h
  have dr := radius_rate hx X
  have hp := (radius_pos hx).ne'
  have hc : ContDiffAt ℝ ∞ outward x := (dr.1.inv hp).smul hr.1
  refine ⟨hc,?_⟩
  have he : (fun y => radius y • outward y) =ᶠ[𝓝 x] radial :=
    ((show IsOpen side from collar.side_open).eventually_mem hx).mono fun _ => spatial
  have h := congrArg (fun B : V →L[ℝ] V => B X) he.fderiv_eq
  simp only [fderiv_fun_smul dr.diff (hc.differentiableAt (by simp)),add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,dr.2,hr.2] at h
  rw [eq_inv_smul_iff₀ hp]
  exact eq_sub_of_add_eq h

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
