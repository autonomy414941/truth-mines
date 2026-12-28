-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GaussianResidueSequence4
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Multipole contour shift by genuine Gaussian pole subtraction -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Complex
open scoped Classical Topology BigOperators Interval

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Divide by every prescribed distinct simple zero, by successive
holomorphic divided differences on the actual open region. -/
theorem divideZeros4 (P : Finset ℝ) (U : Set ℂ) (hU : IsOpen U) (F : ℂ→ℂ)
    (hF : DifferentiableOn ℂ F U) (hP : ∀ p∈P,(p:ℂ)∈U) (hz : ∀ p∈P,F (p:ℂ)=0) :
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G U ∧
      ∀ z : ℂ,(∀ p∈P,z≠(p:ℂ))→G z=F z/(∏ p∈P,(z-(p:ℂ))) := by
  induction P using Finset.induction_on generalizing F with
  | empty => exact ⟨F,hF,fun z _=>by simp⟩
  | @insert p P hp ih =>
    let H := dslope F (p:ℂ)
    have hH : DifferentiableOn ℂ H U := (Complex.differentiableOn_dslope
      (hU.mem_nhds (hP p (Finset.mem_insert_self _ _)))).mpr hF
    have hEq (z : ℂ) (hne : z≠(p:ℂ)) : H z=F z/(z-(p:ℂ)) := by
      have h := sub_smul_dslope F (p:ℂ) z
      rw [hz p (Finset.mem_insert_self _ _),sub_zero,smul_eq_mul] at h
      exact (eq_div_iff (sub_ne_zero.mpr hne)).mpr (by rw [mul_comm]; exact h)
    have hHz (q : ℝ) (hq : q∈P) : H (q:ℂ)=0 := by
      have hne : (q:ℂ)≠(p:ℂ) := fun h=>hp ((Complex.ofReal_injective h) ▸ hq)
      rw [hEq _ hne,hz q (Finset.mem_insert_of_mem hq),zero_div]
    obtain ⟨G,hG,hG_eq⟩ := ih H hH (fun q hq=>hP q (Finset.mem_insert_of_mem hq)) hHz
    refine ⟨G,hG,fun z hne=>?_⟩
    rw [hG_eq _ (fun q hq=>hne q (Finset.mem_insert_of_mem hq)),hEq _ (hne p (Finset.mem_insert_self _ _)),
      Finset.prod_insert hp,div_div]

def realPoleProduct4 (P : Finset ℝ) (z : ℂ) : ℂ := ∏ p∈P,(z-(p:ℂ))

def gaussianPole4 (p : ℝ) (z : ℂ) : ℂ := gaussianMellinTilde (z-(p:ℂ))

def gaussianPoleNumerator4 (P : Finset ℝ) (R : ℝ→ℂ) (z : ℂ) : ℂ :=
  ∑ p∈P,R p*Complex.exp ((z-(p:ℂ))^2)*realPoleProduct4 (P.erase p) z

theorem gaussianPoleNumerator4_differentiable (P : Finset ℝ) (R : ℝ→ℂ) :
    Differentiable ℂ (gaussianPoleNumerator4 P R) := by
  unfold gaussianPoleNumerator4 realPoleProduct4
  fun_prop

theorem gaussianPoleNumerator4_atPole (P : Finset ℝ) (R : ℝ→ℂ) (p : ℝ) (hp : p∈P) :
    gaussianPoleNumerator4 P R (p:ℂ)=R p*realPoleProduct4 (P.erase p) (p:ℂ) := by
  unfold gaussianPoleNumerator4
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    have he : realPoleProduct4 (P.erase q) (p:ℂ)=0 := by
      unfold realPoleProduct4
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hqp,hp⟩) (sub_self _)
    simp [he]
  · simp [hp]

theorem realPoleProduct4_ne_zero (P : Finset ℝ) (z : ℂ) (hz : ∀ p∈P,z≠(p:ℂ)) :
    realPoleProduct4 P z≠0 := Finset.prod_ne_zero_iff.mpr fun p hp=>sub_ne_zero.mpr (hz p hp)

theorem gaussianPoleNumerator4_eq_div (P : Finset ℝ) (R : ℝ→ℂ) (z : ℂ)
    (hz : ∀ p∈P,z≠(p:ℂ)) :
    gaussianPoleNumerator4 P R z/realPoleProduct4 P z=∑ p∈P,R p*gaussianPole4 p z := by
  unfold gaussianPoleNumerator4
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  have hD : realPoleProduct4 P z=(z-(p:ℂ))*realPoleProduct4 (P.erase p) z := by
    unfold realPoleProduct4
    exact (Finset.mul_prod_erase P (fun q : ℝ=>z-(q:ℂ)) hp).symm
  rw [hD,gaussianPole4,gaussianMellinTilde]
  field_simp [sub_ne_zero.mpr (hz p hp),realPoleProduct4_ne_zero _ _ (fun q hq=>hz q (Finset.mem_of_mem_erase hq))]

/-- Remove all poles without changing any residue: the remaining function
is genuinely holomorphic, and agrees with the exact subtraction at every
nonpole, including the vertical contours. -/
theorem gaussianPoleRemoval4 (P : Finset ℝ) (U : Set ℂ) (hU : IsOpen U)
    (F H : ℂ→ℂ) (R : ℝ→ℂ) (hH : DifferentiableOn ℂ H U)
    (hP : ∀ p∈P,(p:ℂ)∈U)
    (hEq : ∀ z∈U,(∀ p∈P,z≠(p:ℂ))→H z=F z*realPoleProduct4 P z)
    (hR : ∀ p∈P,H (p:ℂ)=R p*realPoleProduct4 (P.erase p) (p:ℂ)) :
    ∃ G : ℂ→ℂ,DifferentiableOn ℂ G U ∧ ∀ z∈U,(∀ p∈P,z≠(p:ℂ))→
      G z=F z-∑ p∈P,R p*gaussianPole4 p z := by
  let J := H-gaussianPoleNumerator4 P R
  have hJ : DifferentiableOn ℂ J U := hH.sub (gaussianPoleNumerator4_differentiable P R).differentiableOn
  have hz (p : ℝ) (hp : p∈P) : J (p:ℂ)=0 := by
    change H (p:ℂ)-gaussianPoleNumerator4 P R (p:ℂ)=0
    rw [hR p hp,gaussianPoleNumerator4_atPole P R p hp,sub_self]
  obtain ⟨G,hG,he⟩ := divideZeros4 P U hU J hJ hP hz
  refine ⟨G,hG,fun z hzU hzP=>?_⟩
  rw [he z hzP]
  change (H z-gaussianPoleNumerator4 P R z)/realPoleProduct4 P z=_
  rw [hEq z hzU hzP,sub_div,mul_div_cancel_right₀ _ (realPoleProduct4_ne_zero P z hzP),
    gaussianPoleNumerator4_eq_div P R z hzP]

theorem gaussianPole_vertical4 (p x : ℝ) (hpx : x≠p) :
    Integrable (fun t : ℝ=>gaussianPole4 p (vertical4 x t)) ∧
      ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,gaussianPole4 p (vertical4 x t))=
        if p<x then 1/2 else -(1/2) := by
  have he (t : ℝ) : gaussianPole4 p (vertical4 x t)=gaussianMellinTilde (vertical4 (x-p) t) := by
    unfold gaussianPole4 vertical4
    congr 1
    push_cast
    ring
  simp_rw [he]
  refine ⟨integrable_gaussianMellin_vertical4 _ (sub_ne_zero.mpr hpx),?_⟩
  rcases lt_or_gt_of_ne hpx with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),show x-p= -(p-x) by ring,gaussianMellin_center_neg4 _ (sub_pos.mpr h)]
  · rw [ite_eq_left h,gaussianMellin_center4 _ (sub_pos.mpr h)]

end TruthMines.Results.GL4BeyondEndoscopy
