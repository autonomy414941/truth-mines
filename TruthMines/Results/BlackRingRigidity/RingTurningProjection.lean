/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingComparisonData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous projection to the true stationary tangent plane.
The physical ring-angle vector is tangent and pairs nontrivially
with time on every level strictly below the ring axis. This avoids
approximating a null vector by nearby null vectors at a latitude pole
or at the collapsing cone. -/

@[expose] public noncomputable section
open Set Matrix Filter Topology
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison (levelDomain radial radial_level radial_cd)

def psiVector (x : E) : E := ![0,0,0,-x 4,x 3]

def levelPair (ν : ℝ) (x u : E) := ∑ i,rhoCov ν x i*u i

theorem psi_tangent {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈ringRegular) :
    levelPair ν x (psiVector x)=0 := by
  unfold levelPair rhoCov
  simp only [Fin.sum_univ_five,psiVector,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,zero_mul,mul_zero,zero_add]
  rw [D_rho_eta hν hx 3,D_rho_eta hν hx 4,D_ringEta hx 3,D_ringEta hx 4]
  simp [scaledDEta,ringDu1,ringDu2,e,Pi.single_apply]
  ring

theorem time_psi_pair {ν : ℝ} (x : E) :
    form (reference ν x) (e 0) (psiVector x)=refTimeOm ν x*u2 x := by
  unfold form
  simp only [Fin.sum_univ_five,e,Pi.single_apply,psiVector]
  simp only [Fin.reduceFinMk,if_true,if_false,ofNat_eq_natCast,one_mul,zero_mul,mul_zero,
    zero_add,add_zero]
  rw [reference_folded,reference_folded]
  simp [plane12,plane34,scaledDXi,scaledDEta,ringDu1,ringDu2,ringOm1,ringOm2,e,
    Pi.single_apply,u2]
  ring

theorem time_psi_ne_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈levelDomain ν) : form (reference ν x) (e 0) (psiVector x)≠0 := by
  have hu : 0<u2 x := lt_of_le_of_ne (u2_nonneg x)
    (fun h=>hx.2 ((mem_ringAxis_iff x).mpr h.symm))
  have hη : ringEta x≤ -1 := ringEta_le_neg_one hx.1
  have hη' : ringEta x-1≠0 := by linarith
  have hF := F_ref_pos hν hν1 hx.1
  have hF' : rawF ν (ringXi x)≠0 := by
    intro h
    rw [F_raw,h,zero_div] at hF
    exact hF.false
  have hσ : 0<sigma0 x := hx.1
  rw [time_psi_pair]
  unfold refTimeOm
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero (Real.sqrt_pos_of_pos (by positivity)).ne'
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hν.ne')
        (by positivity)) (pow_ne_zero _ (one_div_ne_zero hσ.ne'))))
      (mul_ne_zero (mul_ne_zero (sub_pos.mpr hν1).ne' hη') hF')) hu.ne'

def tangentPart (ν : ℝ) (x u : E) := u-levelPair ν x u • radial ν x

def stationaryTangentPart (ν : ℝ) (x u : E) :=
  let v := tangentPart ν x u
  v-(form (reference ν x) (e 0) v/form (reference ν x) (e 0) (psiVector x)) • psiVector x

theorem levelPair_sub (ν : ℝ) (x u v : E) :
    levelPair ν x (u-v)=levelPair ν x u-levelPair ν x v := by
  unfold levelPair
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem levelPair_smul (ν c : ℝ) (x u : E) :
    levelPair ν x (c • u)=c*levelPair ν x u := by
  unfold levelPair
  simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem tangentPart_tangent {ν : ℝ} (hν : 0<ν) {x u : E} (hx : x∈levelDomain ν) :
    levelPair ν x (tangentPart ν x u)=0 := by
  unfold tangentPart
  rw [levelPair_sub,levelPair_smul,show levelPair ν x (radial ν x)=1 from radial_level hν hx]
  ring

theorem stationaryTangentPart_tangent {ν : ℝ} (hν : 0<ν) {x u : E} (hx : x∈levelDomain ν) :
    levelPair ν x (stationaryTangentPart ν x u)=0 := by
  unfold stationaryTangentPart
  dsimp only
  rw [levelPair_sub,levelPair_smul,tangentPart_tangent hν hx,psi_tangent hν hx.1]
  ring

theorem form_sub_right (m : Matrix I I ℝ) (u v w : E) :
    form m u (v-w)=form m u v-form m u w := by
  simp [form,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem form_smul_right (m : Matrix I I ℝ) (u v : E) (c : ℝ) :
    form m u (c • v)=c*form m u v := by
  simp [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

theorem stationaryTangentPart_stationary {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {x u : E} (hx : x∈levelDomain ν) :
    form (reference ν x) (e 0) (stationaryTangentPart ν x u)=0 := by
  unfold stationaryTangentPart
  dsimp only
  rw [form_sub_right,form_smul_right,div_mul_cancel₀ _ (time_psi_ne_zero hν hν1 hx)]
  ring

theorem stationaryTangentPart_eq {ν : ℝ} {x u : E} (hu : levelPair ν x u=0)
    (ht : form (reference ν x) (e 0) u=0) :
    stationaryTangentPart ν x u=u := by
  simp [stationaryTangentPart,tangentPart,hu,ht]

end TruthMines.Results.BlackRingRigidity.RingModel
