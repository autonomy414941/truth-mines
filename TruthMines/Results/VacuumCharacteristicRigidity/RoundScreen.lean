module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spherical spin and the rotation coefficients -/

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

namespace Pole
variable (a : Pole) {x : V}

def W : Set V := {y | y ∈ side ∧ a.den (outward y) ≠ 0}
def unit (b : V) (y : V) := a.turn (outward y) b
def coeff (b : V) (y : V) := a.h (outward y) b

theorem den_rate {X d : V} (dn : First x X outward d) :
    First x X (fun y => a.den (outward y)) (η a.n d) := by
  have h := (First.const x X (1:ℝ)).add (dn.dot a.n)
  rw [zero_add] at h
  exact h

theorem opened : IsOpen a.W := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h := a.den_rate (outward_rate hx.1 0)
  exact inter_mem ((show IsOpen side from collar.side_open).mem_nhds hx.1)
    (h.1.continuousAt.eventually_ne hx.2)

theorem coeff_rate {X d : V} (hx : x ∈ a.W) (b : V) (dn : First x X outward d) :
    First x X (a.coeff b)
      ((η b d - a.coeff b x * η a.n d) / a.den (outward x)) :=
  (dn.dot b).div (a.den_rate dn) hx.2

theorem turn_rate {X d : V} {b : V} {s : ℝ} (dn : First x X outward d)
    (ds : First x X (a.coeff b) s) :
    First x X (a.unit b) (-(a.coeff b x • d + s • (a.n + outward x))) := by
  have h := (First.const x X b).sub
    (ds.smul ((First.const x X a.n).add dn))
  rw [zero_sub,zero_add] at h
  exact h

theorem tangential {b : V} (tb : time b = 0) (nb : η a.n b = 0) (hx : x ∈ a.W) :
    time (a.unit b x) = 0 ∧ η (outward x) (a.unit b x) = 0 ∧
    η a.n (a.unit b x) = -a.coeff b x * a.den (outward x) :=
  ⟨a.time_turn _ _ (time_zero x) tb,a.normal _ _ hx.2 (unit_out hx.1),
    a.normal_base _ _ nb hx.2⟩

theorem tangent_out (b : V) (tb : time b = 0) (nb : η a.n b = 0) (hx : x ∈ a.W) :
    First x (r x • a.unit b x) outward (ratio x • a.unit b x) ∧
    First x (r x • a.unit b x) r 0 := by
  obtain ⟨t,n,_⟩ := a.tangential tb nb hx
  have u := outward_rate hx.1 (r x • a.unit b x)
  have v := r_rate hx.1 (r x • a.unit b x)
  simp only [map_smul,smul_eq_mul,n,t,mul_zero,zero_smul,sub_zero,zero_div] at u v
  refine ⟨?_,v⟩
  rw [smul_smul,mul_comm,← div_eq_mul_inv] at u
  exact u

theorem tangent_coeff (b c : V) (tb : time b = 0) (nb : η a.n b = 0)
    (nc : η a.n c = 0) (hx : x ∈ a.W) :
    First x (r x • a.unit b x) (a.coeff c)
      (ratio x * η c b / a.den (outward x)) := by
  have e := a.coeff_rate hx c (a.tangent_out b tb nb hx).1
  have h : η c (a.unit b x) =
      η c b - a.coeff b x * (a.coeff c x * a.den (outward x)) := by
    change η c (a.turn (outward x) b) =
      η c b - a.h (outward x) b * (a.h (outward x) c * a.den (outward x))
    rw [turn,map_sub,map_smul,smul_eq_mul,map_add,ConeExample.symm c a.n,nc,zero_add,
      a.h_mul _ _ hx.2]
  rw [map_smul,smul_eq_mul,map_smul,smul_eq_mul,h,(a.tangential tb nb hx).2.2] at e
  convert e using 1
  ring

theorem tangent_diagonal (hx : x ∈ a.W) :
    First x (r x • a.unit a.i x) (a.unit a.i)
      (ratio x • (-outward x + a.coeff a.j x • a.unit a.j x)) ∧
    First x (r x • a.unit a.j x) (a.unit a.j)
      (ratio x • (-outward x + a.coeff a.i x • a.unit a.i x)) := by
  have z := a.decompose _ (time_zero x) (unit_out hx.1) hx.2
  change a.n + outward x = a.den (outward x) •
    (outward x - a.coeff a.i x • a.unit a.i x - a.coeff a.j x • a.unit a.j x) at z
  have hi := a.turn_rate (a.tangent_out _ a.ti a.ni hx).1
    (a.tangent_coeff _ _ a.ti a.ni a.ni hx)
  have hj := a.turn_rate (a.tangent_out _ a.tj a.nj hx).1
    (a.tangent_coeff _ _ a.tj a.nj a.nj hx)
  rw [a.ii,z,smul_smul _ (a.den (outward x)),div_mul_cancel₀ _ hx.2] at hi
  rw [a.jj,z,smul_smul _ (a.den (outward x)),div_mul_cancel₀ _ hx.2] at hj
  constructor
  · convert hi using 1
    module
  · convert hj using 1
    module

theorem tangent_off (hx : x ∈ a.W) :
    First x (r x • a.unit a.i x) (a.unit a.j)
      (-(a.coeff a.j x • (ratio x • a.unit a.i x))) ∧
    First x (r x • a.unit a.j x) (a.unit a.i)
      (-(a.coeff a.i x • (ratio x • a.unit a.j x))) := by
  have hi := a.turn_rate (a.tangent_out _ a.ti a.ni hx).1
    (a.tangent_coeff _ _ a.ti a.ni a.nj hx)
  have hj := a.turn_rate (a.tangent_out _ a.tj a.nj hx).1
    (a.tangent_coeff _ _ a.tj a.nj a.ni hx)
  rw [ConeExample.symm a.j a.i,a.ij,mul_zero,zero_div,zero_smul,add_zero] at hi
  rw [a.ij,mul_zero,zero_div,zero_smul,add_zero] at hj
  exact ⟨hi,hj⟩

end Pole

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
