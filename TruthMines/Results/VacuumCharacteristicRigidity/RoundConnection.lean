module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundScreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The round cone frame and its connection -/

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

private theorem First.trans_eq {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x X : V} {f : V → B} {a b : B}
    (h : First x X f a) (e : a = b) : First x X f b := e ▸ h

def R (x : V) := T + outward x
def L (x : V) := T - outward x

theorem normals {x : V} (hx : x ∈ side) :
    (First x (r x • R x) outward 0 ∧ First x (r x • R x) r 0) ∧
    (First x (r x • L x) outward 0 ∧ First x (r x • L x) r (-r x)) := by
  have h : η (outward x) T = 0 := by rw [ConeExample.symm,T_form,time_zero,neg_zero]
  have a := outward_rate hx (r x • R x)
  have b := outward_rate hx (r x • L x)
  have c := r_rate hx (r x • R x)
  have d := r_rate hx (r x • L x)
  simp only [R,L,map_smul,map_sub,map_add,smul_eq_mul,h,time_T,time_zero,unit_out hx] at a b c d
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine a.trans_eq ?_
    module
  · refine c.trans_eq ?_
    ring
  · refine b.trans_eq ?_
    module
  · refine d.trans_eq ?_
    ring

namespace Pole

variable (a : Pole) {x : V}

def dir : Fin 4 → V → V := ![R,L,a.unit a.i,a.unit a.j]
def E (i : Fin 4) (x : V) : V := r x • a.dir i x
def spin : Spin (V → ℝ) :=
  ⟨fun x => 2*ratio x,0,0,fun x => -2*ratio x,0,0,0,0,0,0,0,0,0,
   fun x => ratio x * a.coeff a.j x,fun x => -ratio x * a.coeff a.i x⟩

theorem normal_rate {X : V} (hx : x ∈ a.W) (h : First x X outward 0) (i : Fin 4) :
    First x X (a.dir i) 0 := by
  have hh (b : V) : First x X (a.unit b) 0 := by
    have r := a.turn_rate h (a.coeff_rate hx b h)
    simp only [map_zero,mul_zero,sub_zero,zero_div,smul_zero,zero_smul,add_zero,neg_zero] at r
    exact r
  fin_cases i
  · have t := (First.const x X T).add h
    rw [zero_add] at t
    exact t
  · have t := (First.const x X T).sub h
    rw [sub_zero] at t
    exact t
  · exact hh _
  · exact hh _

theorem rate₂ (hx : x ∈ a.W) (i : Fin 4) :
    First x (a.E 2 x) (a.dir i)
      (![ratio x • a.unit a.i x, -(ratio x • a.unit a.i x),
        ratio x • (-outward x + a.coeff a.j x • a.unit a.j x),
        -(a.coeff a.j x • (ratio x • a.unit a.i x))] i) := by
  have h := (a.tangent_out _ a.ti a.ni hx).1
  fin_cases i
  · have t := (First.const _ _ T).add h
    rw [zero_add] at t
    exact t
  · have t := (First.const _ _ T).sub h
    rw [zero_sub] at t
    exact t
  · exact (a.tangent_diagonal hx).1
  · exact (a.tangent_off hx).1

theorem rate₃ (hx : x ∈ a.W) (i : Fin 4) :
    First x (a.E 3 x) (a.dir i)
      (![ratio x • a.unit a.j x, -(ratio x • a.unit a.j x),
        -(a.coeff a.i x • (ratio x • a.unit a.j x)),
        ratio x • (-outward x + a.coeff a.i x • a.unit a.i x)] i) := by
  have h := (a.tangent_out _ a.tj a.nj hx).1
  fin_cases i
  · have t := (First.const _ _ T).add h
    rw [zero_add] at t
    exact t
  · have t := (First.const _ _ T).sub h
    rw [zero_sub] at t
    exact t
  · exact (a.tangent_off hx).2
  · exact (a.tangent_diagonal hx).2

theorem transport (hx : x ∈ a.W) (i j : Fin 4) :
    First x (a.E i x) (a.E j)
      (∑ k, ((a.spin.map (fun f => f x)).Γ 1 i j k) • a.E k x) := by
  have h0 := (normals hx.1).1
  have h1 := (normals hx.1).2
  fin_cases i
  · refine (h0.2.smul (a.normal_rate hx h0.1 j)).trans_eq ?_
    fin_cases j <;> simp [Fin.sum_univ_four,Spin.Γ,spin,Spin.map]
  · refine (h1.2.smul (a.normal_rate hx h1.1 j)).trans_eq ?_
    fin_cases j <;> simp [Fin.sum_univ_four,Spin.Γ,spin,Spin.map,E]
  · refine ((a.tangent_out _ a.ti a.ni hx).2.smul (a.rate₂ hx j)).trans_eq ?_
    fin_cases j <;> simp [Fin.sum_univ_four,Spin.Γ,spin,Spin.map,E,dir,R,L] <;> module
  · refine ((a.tangent_out _ a.tj a.nj hx).2.smul (a.rate₃ hx j)).trans_eq ?_
    fin_cases j <;> simp [Fin.sum_univ_four,Spin.Γ,spin,Spin.map,E,dir,R,L] <;> module

end Pole

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
