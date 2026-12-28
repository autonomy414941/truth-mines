module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement
public import TruthMines.Results.VacuumSimilarityRigidity.FlatConeZooms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local orthonormal screens for the round cone -/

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

/-- A spatial orthonormal triple, with the pole first. -/
structure Pole where
  n : V
  i : V
  j : V
  tn : time n = 0
  ti : time i = 0
  tj : time j = 0
  nn : η n n = 1
  ii : η i i = 1
  jj : η j j = 1
  ni : η n i = 0
  nj : η n j = 0
  ij : η i j = 0

namespace Pole
variable (a : Pole) (x y : V)

def den : ℝ := 1 + η a.n x
def h (b : V) : ℝ := η b x / a.den x
def turn (b : V) : V := b - a.h x b • (a.n + x)

theorem h_mul (b : V) (d : a.den x ≠ 0) : a.h x b * a.den x = η b x :=
  div_mul_cancel₀ _ d

theorem time_turn (tx : time x = 0) (ty : time y = 0) : time (a.turn x y) = 0 := by
  simp [turn,ty,tx,a.tn]

theorem normal (d : a.den x ≠ 0) (hx : η x x = 1) :
    η x (a.turn x y) = 0 := by
  rw [turn,map_sub,map_smul,map_add,hx,smul_eq_mul,ConeExample.symm x a.n,
    ConeExample.symm x y,add_comm (η a.n x)]
  exact sub_eq_zero.mpr (a.h_mul x y d).symm

theorem normal_base (hy : η a.n y = 0) (_d : a.den x ≠ 0) :
    η a.n (a.turn x y) = -a.h x y * a.den x := by
  rw [turn,map_sub,map_smul,map_add,hy,a.nn,smul_eq_mul,zero_sub,neg_mul,den]

theorem isometry (z : V) (d : a.den x ≠ 0) (hx : η x x = 1)
    (hy : η a.n y = 0) (hz : η a.n z = 0) :
    η (a.turn x y) (a.turn x z) = η y z := by
  have e := a.normal x z d hx
  have f := a.normal_base x z hz d
  rw [turn, map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,map_add,add_apply,e,f]
  conv_lhs => lhs; rw [turn,map_sub,map_smul,map_add,smul_eq_mul,ConeExample.symm y a.n,hy]
  rw [← a.h_mul x y d]
  ring

def moved (tx : time x = 0) (hx : η x x = 1) (d : a.den x ≠ 0) : Pole :=
  ⟨x,a.turn x a.i,a.turn x a.j,tx,a.time_turn x _ tx a.ti,a.time_turn x _ tx a.tj,hx,
    (a.isometry x _ _ d hx a.ni a.ni).trans a.ii,
    (a.isometry x _ _ d hx a.nj a.nj).trans a.jj,
    a.normal x _ d hx,a.normal x _ d hx,(a.isometry x _ _ d hx a.ni a.nj).trans a.ij⟩

theorem expand (x : V) (tx : time x = 0) :
    x = η a.n x • a.n + η a.i x • a.i + η a.j x • a.j := by
  let v : Fin 4 → V := ![T,a.n,a.i,a.j]
  have h (i j : Fin 4) : η (v i) (v j) =
      if i = j then (if i = 0 then (-1:ℝ) else 1) else 0 := by
    have en := ConeExample.symm a.n T
    have ei := ConeExample.symm a.i T
    have ej := ConeExample.symm a.j T
    have eni := ConeExample.symm a.i a.n
    have enj := ConeExample.symm a.j a.n
    have eij := ConeExample.symm a.j a.i
    fin_cases i <;> fin_cases j <;> norm_num [v,en,ei,ej,eni,enj,eij,
      a.nn,a.ni,a.nj,a.ii,a.ij,a.jj,a.tn,a.ti,a.tj]
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg (η (v i)) hc
    simp only [map_sum,map_smul,smul_eq_mul,h,map_zero] at he
    by_cases hi : i = 0 <;> simpa [hi] using he
  have card : Fintype.card (Fin 4) = Module.finrank ℝ V := by simp [V]
  let b := basisOfLinearIndependentOfCardEqFinrank li card
  have bv (i) : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank li card) i
  have e (i) : η (v i) x =
      η (v i) (η a.n x • a.n + η a.i x • a.i + η a.j x • a.j) := by
    have eni := ConeExample.symm a.i a.n
    have enj := ConeExample.symm a.j a.n
    have eij := ConeExample.symm a.j a.i
    fin_cases i <;> simp [v,map_add,map_smul,eni,enj,eij,a.nn,a.ni,a.nj,
      a.ii,a.ij,a.jj,tx,a.tn,a.ti,a.tj]
  apply flat.nondegenerate (0:V)
  change η x = η _
  apply ContinuousLinearMap.ext
  intro y
  rw [← b.sum_repr y,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,bv,ConeExample.symm x (v i),e, ConeExample.symm (v i)]

theorem decompose (tx : time x = 0) (hx : η x x = 1) (d : a.den x ≠ 0) :
    a.n + x = a.den x • (x - a.h x a.i • a.turn x a.i - a.h x a.j • a.turn x a.j) := by
  have e := (a.moved x tx hx d).expand (a.n+x) (by rw [map_add,tx,a.tn,add_zero])
  change a.n + x = η x _ • x + η (a.turn x a.i) _ • a.turn x a.i +
    η (a.turn x a.j) _ • a.turn x a.j at e
  rw [ConeExample.symm (a.turn x a.i),ConeExample.symm (a.turn x a.j),
    map_add η,add_apply,add_apply,a.normal_base _ _ a.ni d,a.normal_base _ _ a.nj d,
    a.normal _ _ d hx,a.normal _ _ d hx,map_add,ConeExample.symm x a.n,hx,
    add_comm (η a.n x)] at e
  change a.n+x = a.den x • x + _ + _ at e
  exact e.trans (by module)

end Pole

private def north : Pole :=
  ⟨axes 1,axes 2,axes 3,by change axes 1 0 = 0;norm_num [axis],
    by change axes 2 0 = 0; norm_num [axis],by change axes 3 0 = 0;norm_num [axis],
    (ConeExample.frame 0).2 1 1,(ConeExample.frame 0).2 2 2,(ConeExample.frame 0).2 3 3,
    (ConeExample.frame 0).2 1 2,(ConeExample.frame 0).2 1 3,(ConeExample.frame 0).2 2 3⟩

theorem pole_at (x : V) (tx : time x = 0) (hx : η x x = 1) : ∃ a : Pole, a.n = x := by
  by_cases he : north.den x = 0
  · let b : Pole := ⟨-north.n,north.i,north.j,by simp [north.tn],north.ti,north.tj,
      by simp [north.nn],north.ii,north.jj,by simp [north.ni],by simp [north.nj],north.ij⟩
    have hd : b.den x ≠ 0 := by
      change 1 + η (-north.n) x ≠ 0
      rw [map_neg,neg_apply]
      unfold Pole.den at he
      linarith
    exact ⟨b.moved x tx hx hd,rfl⟩
  exact ⟨north.moved x tx hx he,rfl⟩

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
