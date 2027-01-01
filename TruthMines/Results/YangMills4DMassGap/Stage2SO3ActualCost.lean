/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2SO3CharacterProfile
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Actual rotation character, Dynkin index and representation ceiling

The quadratic index is the negative second derivative of the actual
rotation trace at zero. Native character decomposition gives the
source's exact Casimir index formula, including every multiplicity.
The cost below is the explicit one-π/twenty-π/4 trial cost of the paper.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel CompactGraph
open CompactGraph.RepCoeff
open scoped BigOperators Classical InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

def rotationTrace (ρ : Representation ℂ SO3 H) (θ : ℝ) : ℝ :=
  (ρ.character (spinRotation θ)).re

/-- Actual quadratic rotation index, using the physical rotation angle. -/
def rotationIndex (ρ : Representation ℂ SO3 H) : ℝ := -deriv (deriv (rotationTrace ρ)) 0

def actualLoopCost (ρ : Representation ℂ SO3 H) : ℝ :=
  (1-rotationTrace ρ Real.pi/(Module.finrank ℂ H:ℝ))+
    20*(1-rotationTrace ρ (Real.pi/4)/(Module.finrank ℂ H:ℝ))

def actualVolumeCost (ρ : Representation ℂ SO3 H) : ℝ :=
  96*Real.pi^2*rotationIndex ρ/(11*(Module.finrank ℂ H:ℝ)*2)

/-- Second angle derivative of a Weyl polynomial at the identity. -/
theorem polynomial_cos_second_zero (P : Polynomial ℝ) :
    deriv (deriv (fun θ : ℝ=>P.eval (Real.cos (θ/2)))) 0 =
      -P.derivative.eval 1/4 := by
  have hdiv (θ : ℝ) : HasDerivAt (fun t : ℝ=>t/2) (1/2) θ :=
    (hasDerivAt_id θ).div_const 2
  have hcos (θ : ℝ) : HasDerivAt (fun t : ℝ=>Real.cos (t/2)) (-Real.sin (θ/2)/2) θ := by
    simpa only [Function.comp_def,div_eq_mul_inv,one_mul] using (Real.hasDerivAt_cos (θ/2)).comp θ (hdiv θ)
  have h₁ : deriv (fun θ : ℝ=>P.eval (Real.cos (θ/2))) =
      fun θ=>P.derivative.eval (Real.cos (θ/2))*(-Real.sin (θ/2)/2) := by
    funext θ
    exact ((P.hasDerivAt (Real.cos (θ/2))).comp θ (hcos θ)).deriv
  rw [h₁]
  have h₂ := ((Real.hasDerivAt_sin (0/2)).comp 0 (hdiv 0)).neg.div_const 2
  have h₃ := ((P.derivative.hasDerivAt (Real.cos (0/2))).comp 0 (hcos 0)).mul h₂
  have h := h₃.deriv
  change deriv (fun θ=>P.derivative.eval (Real.cos (θ/2))*(-Real.sin (θ/2)/2)) 0 = _ at h
  norm_num [Function.comp_apply] at h
  linarith

omit [FiniteDimensional ℂ H] in
/-- The actual rotation index is the sum of the genuine integer-spin
indices, with no input alleging a Casimir or representation dimension. -/
theorem rotationIndex_eq_profile (ρ : Representation ℂ SO3 H)
    {l : ℕ} (j : Fin l→ℕ)
    (hχ : ∀ g : SUN 2, ρ.character (su2ToSO3 g)=∑ i,(spinCharacter (2*j i) g:ℂ)) :
    rotationIndex ρ=profileIndex j := by
  let P : Polynomial ℝ := ∑ i, Polynomial.Chebyshev.U ℝ ((2*j i:ℕ):ℤ)
  have he : rotationTrace ρ=(fun θ=>P.eval (Real.cos (θ/2))) := by
    funext θ
    unfold rotationTrace spinRotation
    rw [hχ,Complex.re_sum]
    simp only [P,Polynomial.eval_finsetSum,Complex.ofReal_re,spinCharacter,spinRotationLift_halfTrace]
  unfold rotationIndex
  rw [he,polynomial_cos_second_zero]
  unfold profileIndex
  simp_rw [spinIndex_eq_derivative]
  rw [show -(-P.derivative.eval 1/4)=P.derivative.eval 1/4 by ring]
  simp only [P,Polynomial.derivative_sum,Polynomial.eval_finsetSum,Finset.sum_div]

omit [FiniteDimensional ℂ H] in
/-- The actual trial trace normalization agrees with the profile's
dimension weights. -/
theorem actualLoopCost_eq_profile (ρ : Representation ℂ SO3 H)
    {l : ℕ} (j : Fin l→ℕ)
    (hd : Module.finrank ℂ H=∑ i,(2*j i+1))
    (hχ : ∀ g : SUN 2, ρ.character (su2ToSO3 g)=∑ i,(spinCharacter (2*j i) g:ℂ))
    (hne : 0<profileDimension j) :
    actualLoopCost ρ=profileLoopCost j := by
  have hdR : (Module.finrank ℂ H:ℝ)=profileDimension j := by
    rw [hd]
    simp [profileDimension,spinDimension]
  have htrace (θ : ℝ) (hθ : Real.sin (θ/2)≠0) :
      rotationTrace ρ θ = ∑ i, spinDimension (j i)*integerSpinCharacter (j i) θ := by
    unfold rotationTrace spinRotation
    rw [hχ,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_re,integerSpinCharacter_native _ _ _ (spinRotationLift_halfTrace _) hθ]
    unfold spinDimension
    field_simp
  have hπ : Real.sin (Real.pi/2)≠0 := by simp
  have hπ4 : Real.sin (Real.pi/4/2)≠0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  unfold actualLoopCost profileLoopCost
  rw [hdR,htrace _ hπ,htrace _ hπ4]
  have hsum (θ : ℝ) :
      (∑ i,spinDimension (j i)*(1-integerSpinCharacter (j i) θ))=
        profileDimension j-∑ i,spinDimension (j i)*integerSpinCharacter (j i) θ := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,profileDimension]
  have hcost : (∑ i,spinDimension (j i)*spinLoopCost (j i)) =
      (∑ i,spinDimension (j i)*(1-integerSpinCharacter (j i) Real.pi))+
        20*(∑ i,spinDimension (j i)*(1-integerSpinCharacter (j i) (Real.pi/4))) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold spinLoopCost
    ring
  rw [hcost,hsum,hsum]
  field_simp [hne.ne']

/-- The source ceiling for every actual finite unitary SO(3) action
with positive quadratic rotation index (nontrivial spin content).
Equality preserves the exact spin-one/trivial multiplicity condition. -/
theorem actual_SO3_cost_ratio (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ) (hI : 0<rotationIndex ρ) :
    actualLoopCost ρ/actualVolumeCost ρ≤spinRatioCeiling ∧
      ∃ (l : ℕ) (j : Fin l→ℕ),
        (Module.finrank ℂ H=∑ i,(2*j i+1)) ∧
        (∀ g : SUN 2, ρ.character (su2ToSO3 g)=∑ i,(spinCharacter (2*j i) g:ℂ)) ∧
        (actualLoopCost ρ/actualVolumeCost ρ=spinRatioCeiling ↔ ∀ i, j i=0 ∨ j i=1) := by
  obtain ⟨l,j,hd,hχ⟩ := so3_unitary_character_profile ρ hρ hc
  have hindex := rotationIndex_eq_profile ρ j hχ
  have hn : ∃ i, 0<j i := by
    by_contra! h
    have hg : profileIndex j=0 := by
      unfold profileIndex
      apply Finset.sum_eq_zero
      intro i _
      have hz : j i=0 := Nat.eq_zero_of_le_zero (h i)
      simp [spinIndex,hz]
    linarith
  have hp : 0<profileDimension j := by
    obtain ⟨i,_⟩ := hn
    exact (show 0<spinDimension (j i) by unfold spinDimension; positivity).trans_le
      (Finset.single_le_sum (f:=fun i=>spinDimension (j i)) (fun j _=>by unfold spinDimension; positivity)
        (Finset.mem_univ i))
  have hdR : (Module.finrank ℂ H:ℝ)=profileDimension j := by
    rw [hd]
    simp [profileDimension,spinDimension]
  have he : actualVolumeCost ρ=profileVolumeCost j := by
    rw [profileVolumeCost_eq_index]
    unfold actualVolumeCost
    rw [hindex,hdR]
  rw [actualLoopCost_eq_profile ρ j hd hχ hp,he]
  exact ⟨profile_ratio_bound j hn,l,j,hd,hχ,profile_ratio_eq_iff j hn⟩

end TruthMines.Results.YangMills4DMassGap.Stage2
