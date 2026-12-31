/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularFredholm

/-! # The full compact Schauder estimate on the big Hölder space -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

open scoped NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

private theorem submoduleInverseBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Submodule ℝ E) (B : Submodule ℝ F)
    (e : A ≃L[ℝ] B) : ∃ M : ℝ,0≤M ∧ ∀ w : A, ‖w.val‖≤M*‖(e w).val‖ := by
  refine ⟨‖e.symm.toContinuousLinearMap‖,e.symm.toContinuousLinearMap.opNorm_nonneg,?_⟩
  intro w
  have h := e.symm.toContinuousLinearMap.le_opNorm (e w)
  change ‖e.symm (e w)‖≤‖e.symm.toContinuousLinearMap‖*‖e w‖ at h
  rw [e.symm_apply_apply] at h
  exact h

/-- The actual compact Schauder bound holds for every member of the
true Hölder domain, not just the polynomial approximation class.
For zero shift the constant component is controlled by the ordinary
uniform norm; for positive shift the inverse alone suffices. -/
theorem exists_weightedAngular_schauder_estimate (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+u.uniformNorm) := by
  by_cases hz : ν=0
  · subst ν
    let e := weightedAngularEquiv_zero (m:=m) hα hα₁ i j hk
    let L := weightedAngularOperator (m:=m) hα hα₁.le i j k 0
    let A : Submodule ℝ (EvenPeriodic2 (m+2) α) := (angularMeanCLM i j).ker
    let B : Submodule ℝ (EvenPeriodic2 m α) := (angularMeanCLM i j).ker
    obtain ⟨M,hM,hE⟩ := submoduleInverseBound A B e
    let C := 1+M+‖angularOne (m+2) α hα₁.le‖
    have hC : 0<C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro u
    let w : AngularMeanZero (m+2) α i j :=
      ⟨angularCenter hα₁.le i j 0 u,angularCenter_mean hα₁.le i j 0 u rfl⟩
    let f : AngularMeanZero m α i j :=
      ⟨L u,(weightedAngular_range_iff hα hα₁ i j hk le_rfl (L u)).1 ⟨u,rfl⟩ rfl⟩
    have hw : e w=f := by
      change weightedAngularEquiv_zero hα hα₁ i j hk w=f
      rw [weightedAngularEquiv_zero_apply]
      apply Subtype.ext
      change L (angularCenter hα₁.le i j 0 u)=L u
      exact angularOperator_center hα hα₁.le i j k 0 u
    have hwb : ‖w.val‖≤M*‖L u‖ := by
      have h := hE w
      change ‖w.val‖≤M*‖(e w).val‖ at h
      rw [hw] at h
      exact h
    have hu : u=w.val+angularMeanCLM i j u • angularOne (m+2) α hα₁.le := by
      change u=angularCenter hα₁.le i j 0 u+_
      rw [angularCenter_apply,ite_eq_left rfl,sub_add_cancel]
    have hnorm : ‖u‖≤M*‖L u‖+
        u.uniformNorm*‖angularOne (m+2) α hα₁.le‖ := by
      conv_lhs => rw [hu]
      refine (_root_.norm_add_le _ _).trans (add_le_add hwb ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (angularMean_uniform_le i j u) (norm_nonneg _)
    have hCM : M≤C := by
      change M≤1+M+‖angularOne (m+2) α hα₁.le‖
      exact (le_add_of_nonneg_left (show (0:ℝ)≤1 from zero_le_one)).trans
        (le_add_of_nonneg_right (norm_nonneg (angularOne (m+2) α hα₁.le)))
    have hCO : ‖angularOne (m+2) α hα₁.le‖≤C := by
      change ‖angularOne (m+2) α hα₁.le‖≤1+M+‖angularOne (m+2) α hα₁.le‖
      exact le_add_of_nonneg_left (add_nonneg zero_le_one hM)
    change ‖u‖≤C*(‖L u‖+u.uniformNorm)
    refine hnorm.trans ?_
    calc
      M*‖L u‖+u.uniformNorm*‖angularOne (m+2) α hα₁.le‖
          ≤ C*‖L u‖+u.uniformNorm*C :=
        add_le_add (mul_le_mul_of_nonneg_right hCM (norm_nonneg (L u)))
          (mul_le_mul_of_nonneg_left hCO u.uniformNorm_nonneg)
      _ = _ := by ring
  · have hv := lt_of_le_of_ne hν (Ne.symm hz)
    let e := weightedAngularEquiv_pos (m:=m) hα hα₁ i j hk hv
    refine ⟨‖e.symm.toContinuousLinearMap‖+1,by positivity,?_⟩
    intro u
    have hu : u=e.symm (weightedAngularOperator hα hα₁.le i j k ν u) :=
      (e.symm_apply_apply u).symm
    have h : ‖u‖≤‖e.symm.toContinuousLinearMap‖*‖weightedAngularOperator hα hα₁.le i j k ν u‖ :=
      (congrArg norm hu).trans_le (e.symm.toContinuousLinearMap.le_opNorm _)
    have hM : ‖e.symm.toContinuousLinearMap‖≤‖e.symm.toContinuousLinearMap‖+1 := by linarith
    exact h.trans ((mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.uniformNorm_nonneg) (by positivity)))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
