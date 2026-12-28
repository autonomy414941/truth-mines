module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The round affine marking and its area normalization -/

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

def q (x : V) := -w x / r x
def z (x : V) := Real.sqrt (Real.sqrt (q x))

def A : Marking V where
  u := u
  w := w
  z := z
  F := 0
  R := R
  L := L
  f := fun x => 2 * Real.log (radius x / r x)
  e := fun x => 2 - 2 * ratio x
  a := fun x => 2 * ratio x
  l := fun x => -2 * ratio x
  X := fun x => (2 * ratio x)^2/2
  Y := 0
  κ := 0

variable {x : V}

theorem qpos (hx : x ∈ side) : 0 < q x :=
  div_pos (neg_pos.mpr (coord_bounds hx.1).2.1) (rpos hx)

theorem zpos (hx : x ∈ side) : 0 < z x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (qpos hx))

theorem fourth (hx : x ∈ side) : z x^4 = q x := by
  rw [show 4 = 2 * 2 from rfl,pow_mul,z,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (qpos hx).le]

theorem z_diff (hx : x ∈ side) : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) z x := by
  have h : DifferentiableAt ℝ w x := by
    have h := collar.diff_w x hx
    rwa [mdifferentiableAt_iff_differentiableAt] at h
  have g : DifferentiableAt ℝ q x := by
    have e : q = fun y => -w y * (r y)⁻¹ := by ext; rw [q,div_eq_mul_inv]
    rw [e]
    exact h.neg.mul ((((r_rate hx 0).1.inv (rpos hx).ne').differentiableAt (by simp)))
  exact ((g.sqrt (qpos hx).ne').sqrt (Real.sqrt_pos.mpr (qpos hx)).ne').mdifferentiableAt

theorem area_rate (hx : x ∈ side) (X : V) :
    First x X A.f
      (2 * ((radius x/r x)⁻¹ *
        ((η (outward x) X - radius x/r x*((η (outward x) X - time X)/2))/r x))) := by
  have e := ((radius_rate hx X).div (r_rate hx X) (rpos hx).ne').log
    (div_pos (radius_pos hx) (rpos hx)).ne'
  have h := (First.const _ _ (2:ℝ)).mul e
  rw [mul_zero,add_zero] at h
  exact h

theorem First.mvf {X : V} {f : V → ℝ} {b : ℝ} (h : First x X f b) :
    mvfderiv I₄ f x X = b := by
  rw [mvfderiv_eq_fderiv]
  exact h.2

theorem area (hx : x ∈ side) :
    mvfderiv I₄ A.f x (A.out x) = A.a x ∧ mvfderiv I₄ A.f x (A.inc x) = A.e x := by
  have h : η (outward x) T = 0 := by rw [ConeExample.symm,T_form,time_zero,neg_zero]
  have rp := (rpos hx).ne'
  have hp := (radius_pos hx).ne'
  change mvfderiv I₄ A.f x (r x • R x) = 2 * ratio x ∧
    mvfderiv I₄ A.f x (r x • L x) = 2 - 2 * ratio x
  constructor <;> rw [(area_rate hx _).mvf] <;>
    simp only [R,L,map_smul,map_add,map_sub,h,unit_out hx,time_zero,time_T,smul_eq_mul,ratio] <;>
    field_simp <;> ring

theorem nullPair {S : Set V} (h : S ⊆ side) : NullPair flat observer A S where
  diff_u := fun x hx => collar.diff_u x (h hx)
  diff_w := fun x hx => collar.diff_w x (h hx)
  scales := fun x hx => collar.scales x (h hx)
  null_frame := fun x hx => collar.null_frame x (h hx)
  du := fun x hx => collar.du x (h hx)
  dw := fun x hx => collar.dw x (h hx)

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
