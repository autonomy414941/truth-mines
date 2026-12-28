module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spherical frame on each generator -/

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

theorem ratio_rate {x : V} (hx : x ∈ side) (X : V) :
    First x X ratio (((η (outward x) X - time X)/2 - ratio x * η (outward x) X)/radius x) :=
  (r_rate hx X).div (radius_rate hx X) (radius_pos hx).ne'

namespace Pole
variable (a : Pole) {x : V}

theorem gram (hx : x ∈ a.W) (i j : Fin 4) :
    η (a.E i x) (a.E j x) = r x ^ 2 * nullGram i j := by
  obtain ⟨ti,ni,_⟩ := a.tangential a.ti a.ni hx
  obtain ⟨tj,nj,_⟩ := a.tangential a.tj a.nj hx
  have ii : η (a.unit a.i x) (a.unit a.i x) = 1 :=
    (a.isometry _ _ _ hx.2 (unit_out hx.1) a.ni a.ni).trans a.ii
  have jj : η (a.unit a.j x) (a.unit a.j x) = 1 :=
    (a.isometry _ _ _ hx.2 (unit_out hx.1) a.nj a.nj).trans a.jj
  have ij : η (a.unit a.i x) (a.unit a.j x) = 0 :=
    (a.isometry _ _ _ hx.2 (unit_out hx.1) a.ni a.nj).trans a.ij
  have h := ConeExample.symm (outward x) T
  have iT := ConeExample.symm (a.unit a.i x) T
  have jT := ConeExample.symm (a.unit a.j x) T
  have iN := ConeExample.symm (a.unit a.i x) (outward x)
  have jN := ConeExample.symm (a.unit a.j x) (outward x)
  have ji := ConeExample.symm (a.unit a.j x) (a.unit a.i x)
  unfold E
  rw [map_smul η,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  congr 1
  fin_cases i <;> fin_cases j <;> norm_num [dir,R,L,nullGram,ii,ij,ji,jj,iT,jT,h,iN,jN,
    time_zero,ti,tj,ni,nj,unit_out hx.1]

theorem indep (hx : x ∈ a.W) : LinearIndependent ℝ (fun i => a.E i x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have e (j) := congrArg (η (a.E j x)) hc
  simp only [map_sum,map_smul,smul_eq_mul,a.gram hx,map_zero] at e
  have h := (rpos hx.1).ne'
  fin_cases i
  · simpa [Fin.sum_univ_four,nullGram,h] using e 1
  · simpa [Fin.sum_univ_four,nullGram,h] using e 0
  · simpa [Fin.sum_univ_four,nullGram,h] using e 2
  · simpa [Fin.sum_univ_four,nullGram,h] using e 3

theorem regular (hx : x ∈ a.W) :
    a.spin.every (fun f => MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f x) := by
  have s := (ratio_rate hx.1 0).diff
  have dn := outward_rate hx.1 0
  have k := (a.coeff_rate hx a.i dn).diff
  have l := (a.coeff_rate hx a.j dn).diff
  exact ⟨((differentiableAt_const _).mul s).mdifferentiableAt,
    mdifferentiableAt_const,mdifferentiableAt_const,
    ((differentiableAt_const _).mul s).mdifferentiableAt,mdifferentiableAt_const,
    mdifferentiableAt_const,mdifferentiableAt_const,mdifferentiableAt_const,
    mdifferentiableAt_const,mdifferentiableAt_const,mdifferentiableAt_const,
    mdifferentiableAt_const,mdifferentiableAt_const,
    (s.mul l).mdifferentiableAt,(s.neg.mul k).mdifferentiableAt⟩

def basis (hx : x ∈ a.W) : Frame flat ∂₀ r x where
  E := fun i => a.E i
  c := a.spin
  W := a.W
  op := a.opened
  mem := hx
  smooth := by
    intro i y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_section]
    simp only [trivializationAt_model_space_apply]
    exact (a.transport hy 0 i).1.contMDiffAt
  regular := a.regular hx
  basis := basisOfLinearIndependentOfCardEqFinrank (V := V) (a.indep hx) (by simp [V])
  basis_eq := fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (a.indep hx) (by simp [V])) i
  gram := fun i j => (a.opened.eventually_mem hx).mono fun _ hy => a.gram hy i j
  connection := by
    intro i j
    filter_upwards [a.opened.eventually_mem hx] with y hy
    rw [chosenFlat_model_eq_fderiv]
    exact (a.transport hy i j).2

end Pole

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
