/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularCoercivity
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerPolynomials

/-! # Actual solvability of the compact weighted angular operator

The finite polynomial solutions are bounded by the compact Schauder
estimate. Their uniform jets converge along a subsequence, retaining
the full ordinary big-Hölder bound and solving the true equation.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

open Filter Set
open scoped NNReal Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

theorem angularCenter_mean (hα : α≤1) (i j : ℕ) (ν : ℝ) (u : EvenPeriodic2 m α)
    (hν : ν=0) : angularMeanCLM i j (angularCenter hα i j ν u)=0 := by
  rw [angularCenter_apply,ite_eq_left hν,map_sub,map_smul,angularMeanCLM_one,smul_eq_mul,mul_one,sub_self]

theorem angularOne_poly (m : ℕ) (α : ℝ≥0) (hα : α≤1) :
    IsCosinePolynomial (angularOne m α hα : ℝ × ℝ→ℝ) :=
  cosineMonomialHolder_mem hα 0 0

theorem angularCenter_poly (hα : α≤1) (i j : ℕ) (ν : ℝ) (u : EvenPeriodic2 m α)
    (hu : IsCosinePolynomial (u : ℝ × ℝ→ℝ)) :
    IsCosinePolynomial (angularCenter hα i j ν u : ℝ × ℝ→ℝ) := by
  rw [angularCenter_apply]
  split
  · exact (nativeCosineSubmodule m α).sub_mem hu ((nativeCosineSubmodule m α).smul_mem _ (angularOne_poly m α hα))
  · exact hu

theorem angularOperator_one_zero (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k : ℝ) :
    weightedAngularOperator (m:=m) hα hα₁ i j k 0 (angularOne (m+2) α hα₁)=0 := by
  rw [angularOne,weightedAngularOperator_monomial]
  simp

/-- Removing the constant part of a solution does not change its image
at zero shift. -/
theorem angularOperator_center (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (k ν : ℝ)
    (u : EvenPeriodic2 (m+2) α) :
    weightedAngularOperator hα hα₁ i j k ν (angularCenter hα₁ i j ν u)=
      weightedAngularOperator hα hα₁ i j k ν u := by
  rw [angularCenter_apply]
  by_cases hν : ν=0
  · subst ν
    rw [ite_eq_left rfl,map_sub,map_smul,angularOperator_one_zero,smul_zero,sub_zero]
  · rw [ite_eq_right hν]

theorem angularCenter_fejer_tendsto (hα : 0<α) (hα₁ : α≤1) (i j : ℕ) (ν : ℝ)
    (f : EvenPeriodic2 m α) (hf : ν=0→angularMeanCLM i j f=0) (z : ℝ × ℝ) :
    Tendsto (fun n=>angularCenter hα₁ i j ν (fejerPolynomial hα hα₁ n f) z) atTop (𝓝 (f z)) := by
  have h := fejerPolynomial_uniform_jets hα hα₁ f (0:Fin (m+1))
  have hp := tendsto_eval_of_tendsto_jet0 h z
  by_cases hν : ν=0
  · subst ν
    have hm := angularMean_tendsto_jet0 i j h
    rw [hf rfl] at hm
    have hp' : Tendsto (fun n=>fejerPolynomial hα hα₁ n f z) atTop (𝓝 (f z)) := by
      simpa only [EvenPeriodic2.coe_val] using hp
    have hlim := hp'.sub hm
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [] with n
    rw [angularCenter_apply,ite_eq_left rfl,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
      angularOne_apply,mul_one]
  · have hp' : Tendsto (fun n=>fejerPolynomial hα hα₁ n f z) atTop (𝓝 (f z)) := by
      simpa only [EvenPeriodic2.coe_val] using hp
    apply hp'.congr'
    filter_upwards [] with n
    rw [angularCenter_apply,ite_eq_right hν]

/-- Genuine existence for every ordinary even periodic Hölder forcing
at positive shift, and at zero shift precisely for those of weighted
mean zero. The zero-shift solution is normalized to weighted mean zero. -/
theorem exists_weightedAngular_solution (hα : 0<α) (hα₁ : α<1) (i j : ℕ)
    {k ν : ℝ} (hk : 0<k) (hν : 0≤ν) (f : EvenPeriodic2 m α)
    (hf : ν=0→angularMeanCLM i j f=0) :
    ∃ u : EvenPeriodic2 (m+2) α,
      weightedAngularOperator hα hα₁.le i j k ν u=f ∧ (ν=0→angularMeanCLM i j u=0) := by
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  let P := angularCenter (m:=m) hα₁.le i j ν
  obtain ⟨C,hC,hB⟩ := exists_angularPolynomial_coercive m α hα hα₁ i j hk hν
  have hsol (N : ℕ) := exists_cosinePolynomial_solution hα hα₁.le i j hk hν
    (fejerPolynomial hα hα₁.le N f) (fejerPolynomial_mem hα hα₁.le N f)
  choose w hw hwEq using hsol
  let u : ℕ→EvenPeriodic2 (m+2) α := fun n=>angularCenter hα₁.le i j ν (w n)
  have huPoly (n : ℕ) : IsCosinePolynomial (u n : ℝ × ℝ→ℝ) :=
    angularCenter_poly hα₁.le i j ν _ (hw n)
  have huMean (n : ℕ) (h0 : ν=0) : angularMeanCLM i j (u n)=0 :=
    angularCenter_mean hα₁.le i j ν _ h0
  have huEq (n : ℕ) : L (u n)=P (fejerPolynomial hα hα₁.le n f) := by
    change weightedAngularOperator hα hα₁.le i j k ν
      (angularCenter hα₁.le i j ν (w n))=_
    rw [angularOperator_center]
    exact hwEq n
  let B : ℝ := C*‖P‖*(4*‖f‖)
  have hB0 : 0≤B := by dsimp [B]; positivity
  have huB (n : ℕ) : ‖u n‖≤B := by
    have h := hB (u n) (huPoly n) (huMean n)
    rw [huEq] at h
    refine h.trans ?_
    unfold B
    have hF := fejerPolynomial_norm hα hα₁.le n f
    have hP : ‖P (fejerPolynomial hα hα₁.le n f)‖ ≤ ‖P‖ * ‖fejerPolynomial hα hα₁.le n f‖ :=
      P.le_opNorm _
    have hpn : 0 ≤ ‖P‖ := norm_nonneg P
    exact (mul_le_mul_of_nonneg_left (hP.trans
      (mul_le_mul_of_nonneg_left hF hpn)) hC.le).trans_eq (by ring)
  obtain ⟨v,φ,hφ,hv,hjets⟩ := exists_subseq_evenPeriodicJets hα hα₁.le u B.toNNReal
    (by simpa only [Real.coe_toNNReal B hB0] using huB)
  have hpoint (z : ℝ × ℝ) : Tendsto (fun n=>L (u (φ n)) z) atTop (𝓝 (f z)) := by
    have h := (angularCenter_fejer_tendsto hα hα₁.le i j ν f hf z).comp hφ.tendsto_atTop
    apply h.congr'
    filter_upwards [] with n
    change P (fejerPolynomial hα hα₁.le (φ n) f) z = L (u (φ n)) z
    rw [huEq]
  refine ⟨v,angularOperator_eq_of_jetLimit hα hα₁.le i j k ν hjets hpoint,?_⟩
  intro h0
  have h := angularMean_tendsto_jet0 i j (hjets 0)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(huMean (φ n) h0).symm))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
