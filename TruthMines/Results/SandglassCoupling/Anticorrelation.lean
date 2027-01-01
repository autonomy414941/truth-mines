module

public import TruthMines.Results.SandglassCoupling.Charge

/-!
# Coupling two draws with a prescribed set of exposed coordinates

On the exposed projection we collect the gain at every coordinate.
Outside the projection the covariance bound suffices. In the application,
a member of the other family supplies a projection that is injective.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

variable (p : Law Ω) (X : Ω → Finset I) (w : I → ℝ)
  (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) [Fintype I]

include hw hw' in
theorem exposed (s : Finset I) : ∃ q : Controlled p,
    0.594 * p.info (Law.proj X s) +
      (∑ i ∈ s, 0.203 * productMean q.joint (miss X i) * w i) ≤
        ∑ i ∈ s, charge (p.absent X i) (w i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Controlled.independent p,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := ih
    let o := Law.proj X s
    let q' := q.expose X i o
    have he (j : I) (hj : j ∈ s) :
        productMean q'.joint (miss X j) = productMean q.joint (miss X j) := by
      apply q.retained o (fun a ↦ bitSignal (Law.posterior p o (o a)) X i)
      intro a b hab
      have hh := Finset.ext_iff.mp hab j
      simp only [o,Law.proj,mem_inter,hj,and_true] at hh
      simp [miss,off,hh]
    have hs : (∑ j ∈ s, 0.203 * productMean q'.joint (miss X j) * w j) =
        ∑ j ∈ s, 0.203 * productMean q.joint (miss X j) * w j :=
      sum_congr rfl fun j hj ↦ by rw [he j hj]
    refine ⟨q',?_⟩
    rw [sum_insert hi,sum_insert hi,p.grow,hs]
    have hc := q.charge_step X i (Law.proj X s) (hw i) (hw' i)
    unfold q' o
    linarith only [hq,hc]

include hw hw' in
theorem coupled (b : Finset I) (hi : Function.Injective (Law.proj X bᶜ)) :
    ∃ q : Controlled p, 0.594 * p.entropy +
      (∑ i, 0.203 * productMean q.joint (miss X i) * w i) ≤
        ∑ i, (off i b * credit (p.absent X i) (w i) + 0.203 * baseline (p.absent X i) * w i) := by
  obtain ⟨q,hq⟩ := exposed p X w hw hw' bᶜ
  rw [p.info_injective _ hi] at hq
  have hh : (∑ i ∈ b, 0.203 * productMean q.joint (miss X i) * w i) ≤
      ∑ i ∈ b, 0.203 * baseline (p.absent X i) * w i := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (q.basic X i) (by norm_num)) (hw i)
  refine ⟨q,?_⟩
  have he (f : I → ℝ) : ∑ i, off i b * f i = ∑ i ∈ bᶜ, f i := by
    rw [show bᶜ = univ.filter (fun i ↦ i ∉ b) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b <;> simp [h,off]
  simp only [charge,sum_add_distrib] at hq
  rw [sum_add_distrib,he,← sum_add_sum_compl b,← sum_add_sum_compl b
    (fun i ↦ 0.203 * baseline (p.absent X i) * w i)]
  linarith only [hq,hh]


end TruthMines.Sandglass.Antithetic
