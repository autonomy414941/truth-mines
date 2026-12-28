module

public import TruthMines.Results.VacuumCumulativeContinuation.ShapeRate
public import TruthMines.Results.VacuumCumulativeContinuation.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Magnetic curvature as a spatial curl and rotation cancellation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

def comm (B K : A3) (i : J) := ∑ j, cross (column B j) (column K j) i

def mag2 (B : A3) := inn B B

def magFlux (B K : A3) (i : J) := mag2 B * comm B K i

def varyMag (B K Y Z : A3) (i : J) :=
  2 * inn B Y * comm B K i + mag2 B * (comm Y K i + comm B Z i)

theorem comm_add (A B M : A3) (i : J) :
    comm (A+B) M i = comm A M i + comm B M i := by
  simp only [comm,column,cross,Pi.add_apply,add_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem comm_add' (M A B : A3) (i : J) :
    comm M (A+B) i = comm M A i + comm M B i := by
  simp only [comm,column,cross,Pi.add_apply,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

theorem inn_sym (A B : A3) : inn A B = inn B A := by
  simp only [inn]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem inn_add (B Y Z : A3) : inn B (Y+Z) = inn B Y + inn B Z := by
  simp only [inn,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem spin_zero (v : Triple) (B : A3) : inn B (spinBoth v B) = 0 := by
  norm_num [inn,spinBoth,oneSide,Fin.sum_univ_three]
  ring

theorem spin_commutes (v : Triple) (B K : A3) (i : J) :
    comm (spinBoth v B) K i + comm B (spinBoth v K) i +
      ∑ k : J, generator v 0 k.succ i.succ * comm B K k = 0 := by
  fin_cases i <;>
    norm_num [comm,column,cross,spinBoth,oneSide,generator,Fin.sum_univ_three] <;> ring

theorem spin_cancel (v u : Triple) (B K Y Z : A3) (i : J) :
    varyMag B K (Y + spinBoth v B) (Z + spinBoth v K) i +
      (∑ k : J, generator v u k.succ i.succ * magFlux B K k) =
      varyMag B K Y Z i := by
  have eq (k : J) : generator v u k.succ i.succ = generator v 0 k.succ i.succ := by
    fin_cases i <;> fin_cases k <;> simp [generator]
  simp only [eq,varyMag,inn_add,spin_zero,add_zero,comm_add,comm_add',magFlux,
    mul_left_comm _ (mag2 B),← Finset.mul_sum]
  have h := spin_commutes v B K i
  rw [show (∑ k : J, generator v 0 k.succ i.succ * comm B K k) =
    -(comm (spinBoth v B) K i + comm B (spinBoth v K) i) from
    eq_neg_of_add_eq_zero_right h]
  ring

theorem curl_contract (B : A3) (Z : J → A3)
    (hz : ∀ i j, Z (i+2) (i+1) j - Z (i+1) (i+2) j = B i j) :
    ∑ i, comm B (Z i) i = mag2 B := by
  have eq : (∑ i, comm B (Z i) i) =
      ∑ i, ∑ j, B i j * (Z (i+2) (i+1) j - Z (i+1) (i+2) j) := by
    norm_num [comm,column,cross,Fin.sum_univ_three]
    ring
  rw [eq]
  simp only [hz]
  rfl

end TruthMines.Results.VacuumCumulativeContinuation
