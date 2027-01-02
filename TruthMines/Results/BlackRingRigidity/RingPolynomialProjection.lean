/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingReferenceTurning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A denominator-free projection onto the stationary tangent plane.
It is a scalar multiple of the original vector on that plane. This
lets the identical compact jet estimates apply even before a lower
bound on the projection scale has been established. -/

@[expose] public noncomputable section
open Set Matrix
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.MyersPerryRigidity.Comparison (Data state mat)

def normalSquare (ν : ℝ) (x : E) := levelPair ν x (rhoCov ν x)

def polynomialTangent (ν : ℝ) (x X : E) :=
  normalSquare ν x • X-levelPair ν x X • rhoCov ν x

def polynomialStationary (ν : ℝ) (p : Data) : E :=
  let x := p.1.1
  let W := polynomialTangent ν x p.1.2
  form (mat p) (e 0) (psiVector x) • W-form (mat p) (e 0) W • psiVector x

def projectionScale (ν : ℝ) (p : Data) :=
  form (mat p) (e 0) (psiVector p.1.1)*normalSquare ν p.1.1

def projectedData (ν : ℝ) (p : Data) : Data := ((p.1.1,polynomialStationary ν p),p.2)

def projectedHess (ν : ℝ) (p : Data) := jetHess ν (projectedData ν p)

def projectedForm (ν : ℝ) (p : Data) :=
  form (mat p) (polynomialStationary ν p) (polynomialStationary ν p)

theorem polynomialTangent_tangent (ν : ℝ) (x X : E) :
    levelPair ν x (polynomialTangent ν x X)=0 := by
  unfold polynomialTangent
  rw [levelPair_sub,levelPair_smul,levelPair_smul]
  unfold normalSquare
  ring

theorem polynomialStationary_tangent {ν : ℝ} (hν : 0<ν) {p : Data}
    (hp : p.1.1∈ringRegular) :
    levelPair ν p.1.1 (polynomialStationary ν p)=0 := by
  unfold polynomialStationary
  rw [levelPair_sub,levelPair_smul,levelPair_smul,polynomialTangent_tangent,psi_tangent hν hp]
  ring

theorem polynomialStationary_stationary (ν : ℝ) (p : Data) :
    form (mat p) (e 0) (polynomialStationary ν p)=0 := by
  unfold polynomialStationary
  rw [form_sub_right,form_smul_right,form_smul_right]
  ring

theorem polynomialStationary_scale (ν : ℝ) (p : Data) (hN : levelPair ν p.1.1 p.1.2=0)
    (hT : form (mat p) (e 0) p.1.2=0) :
    polynomialStationary ν p=projectionScale ν p • p.1.2 := by
  unfold polynomialStationary polynomialTangent projectionScale
  simp [hN,form_smul_right,hT,mul_smul]

theorem rhoCov_time_zero {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈ringRegular) :
    rhoCov ν x 0=0 := by
  unfold rhoCov
  rw [D_rho_eta hν hx,D_ringEta hx 0]
  simp [scaledDEta,ringDu1,ringDu2,e,Pi.single_apply]

theorem polynomialStationary_time {ν : ℝ} (hν : 0<ν) {p : Data}
    (hp : p.1.1∈ringRegular) :
    polynomialStationary ν p 0=projectionScale ν p*p.1.2 0 := by
  unfold polynomialStationary polynomialTangent projectionScale psiVector
  simp [rhoCov_time_zero hν hp,mul_assoc]

theorem normalSquare_pos {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈levelDomain ν) :
    0<normalSquare ν x := by
  have hN : rhoCov ν x≠0 := by
    intro hz
    have he := radial_level hν hx
    rw [hz] at he
    simp at he
  have hn : ∃ i : I,rhoCov ν x i≠0 := by
    by_contra! h
    exact hN (funext h)
  obtain ⟨i,hi⟩ := hn
  unfold normalSquare levelPair
  exact Finset.sum_pos' (fun _ _=>mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem referenceProjection_ne {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x X : E}
    (hx : x∈levelDomain ν) : projectionScale ν (state (reference ν) x X)≠0 :=
  mul_ne_zero (time_psi_ne_zero hν hν1 hx) (normalSquare_pos hν hx).ne'

theorem cd_projection {ν : ℝ} (hν : 0<ν) :
    ContDiffOn ℝ ∞ (polynomialStationary ν) (good ν) := by
  have hx : ContDiffOn ℝ ∞ (fun p : Data=>p.1.1) (good ν) :=
    contDiffOn_fst.comp contDiffOn_fst (fun _ _=>mem_univ _)
  have hX : ContDiffOn ℝ ∞ (fun p : Data=>p.1.2) (good ν) :=
    contDiffOn_snd.comp contDiffOn_fst (fun _ _=>mem_univ _)
  have hn : ContDiffOn ℝ ∞ (fun p : Data=>rhoCov ν p.1.1) (good ν) :=
    contDiffOn_pi.mpr fun i=>(rhoCov_smooth hν i).comp hx (fun _ hp=>hp.1)
  have hψ : ContDiffOn ℝ ∞ (fun p : Data=>psiVector p.1.1) (good ν) := by
    refine contDiffOn_pi.mpr fun i=>?_
    fin_cases i <;> simp [psiVector] <;> fun_prop
  have hm (i j : I) : ContDiffOn ℝ ∞ (fun p : Data=>mat p i j) (good ν) := by
    simp only [mat,of_apply]
    fun_prop
  have hT : ContDiffOn ℝ ∞ (fun _ : Data=>e 0) (good ν) := contDiffOn_const
  have hd (u v : Data→E) (hu : ContDiffOn ℝ ∞ u (good ν))
      (hv : ContDiffOn ℝ ∞ v (good ν)) :
      ContDiffOn ℝ ∞ (fun p=>∑ i,u p i*v p i) (good ν) :=
    ContDiffOn.sum fun i _=>((contDiffOn_pi.mp hu) i).mul ((contDiffOn_pi.mp hv) i)
  have hW : ContDiffOn ℝ ∞ (fun p : Data=>polynomialTangent ν p.1.1 p.1.2) (good ν) :=
    ((hd _ _ hn hn).smul hX).sub ((hd _ _ hn hX).smul hn)
  exact ((form_cd hm hT hψ).smul hW).sub ((form_cd hm hT hW).smul hψ)

theorem cd_projectedHess {ν : ℝ} (hν : 0<ν) :
    ContDiffOn ℝ ∞ (projectedHess ν) (good ν) := by
  have hX : ContDiffOn ℝ ∞ (projectedData ν) (good ν) :=
    ((contDiffOn_fst.comp contDiffOn_fst (fun _ _=>mem_univ _)).prodMk (cd_projection hν)).prodMk
      contDiffOn_snd
  exact (cd_jetHess hν).comp hX (fun _ hp=>hp)

theorem cd_projectedForm {ν : ℝ} (hν : 0<ν) :
    ContDiffOn ℝ ∞ (projectedForm ν) (good ν) :=
  form_cd (fun i j=>by simp only [mat,of_apply]; fun_prop) (cd_projection hν) (cd_projection hν)

theorem projectedData_state (ν : ℝ) (g : MetricField) (x X : E) :
    projectedData ν (state g x X)=state g x (polynomialStationary ν (state g x X)) := rfl

theorem projectedHess_state (ν : ℝ) (g : MetricField) (x X : E) :
    projectedHess ν (state g x X)=
      form (scalarHessian g (rho ν) x) (polynomialStationary ν (state g x X))
        (polynomialStationary ν (state g x X)) := by
  rw [projectedHess,projectedData_state,jetHess_state]

theorem projectedHess_scale (ν : ℝ) (g : MetricField) (x X : E)
    (hN : levelPair ν x X=0) (hT : form (g x) (e 0) X=0) :
    projectedHess ν (state g x X)=(projectionScale ν (state g x X))^2*
      form (scalarHessian g (rho ν) x) X X := by
  have hTm : form (mat (state g x X)) (e 0) X=0 := by
    simpa [show mat (state g x X) = g x by ext a b; rfl] using hT
  rw [projectedHess_state,polynomialStationary_scale ν _ hN hTm]
  unfold form
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  dsimp only [state]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  ring

end TruthMines.Results.BlackRingRigidity.RingComparison
