module

public import TruthMines.Results.SevenQuadratics.OuterMass
public import TruthMines.Results.SevenQuadratics.Narrow

/-! A summable offset tail. The three spacing factors in the second moment
become decay of order J^(-3/2) for the first moment. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {Q : Form} {X M q J : ℕ} [NeZero M] [NeZero X]
  {S : Finset (Sample M X)} {r : Sample M X → ℕ}
  {f : I → ℤ → ℂ} {g h : ℤ → ℂ}

def sampleShifts (Q : Form) (S : Finset (Sample M X)) :=
  (S ×ˢ cube (spanBox X)).filter (tested Q)

omit [NeZero M] [NeZero X] in
lemma sum_sampleShifts (Q : Form) (S : Finset (Sample M X)) (F : Shift M X → ℝ) :
    ∑ s ∈ sampleShifts Q S, F s =
      ∑ k ∈ S, ∑ d ∈ testDiff Q (spanBox X) (central k), F (k,d) := by
  rw [sampleShifts,sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  rw [testDiff,sum_filter]
  apply sum_congr rfl
  intro d hd
  simp only [tested,testDiff,mem_filter,hd,true_and]

lemma sample_sq (Q : Form) (hM : 32 ≤ M) (S : Finset (Sample M X))
    (hf : BoxInputs X f g h) :
    ∑ k ∈ S, ‖expBox Q (wave k) (interval X) f g h‖^2 ≤
      (4*(M:ℝ))^2 * (X:ℝ)^9 * ∑ s ∈ sampleShifts Q S, five (outerG Q f) s := by
  rw [sum_sampleShifts,mul_sum]
  apply sum_le_sum
  intro k _
  have ht : ∀ x ∈ interval X, ∀ y ∈ interval X, x-y ∈ spanBox X := by
    intro x hx y hy
    have := mem_Icc.mp hx
    have := mem_Icc.mp hy
    rw [spanBox,mem_Icc]
    omega
  refine (five_corr Q (fejer_window hM k) (wave_norm k) ht f hf.snd hf.thd).trans ?_
  rw [card_interval,← mul_assoc,mul_sum,mul_sum]
  apply sum_le_sum
  intro d _
  simp only [five,outerG,corrVal,prod_div_distrib,prod_const,card_univ,
    show Fintype.card I = 5 by rfl]
  have hx := qpos X
  exact le_of_eq (by field_simp)

variable [NeZero q]

lemma sampleShifts_bound (hQ : Q.Generic) (hq : q ≤ X) (hJ : 0 < J)
    (ha : ∀ k ∈ S, Arc k q J (r k)) (hf : ∀ i x, x ∈ interval X → ‖f i x‖ ≤ 1) :
    ((q:ℝ)*J)^3 * ∑ s ∈ sampleShifts Q S, five (outerG Q f) s ≤
      Q.massCost M * #q.divisors * (X:ℝ)^5 := by
  have hp : 0 < ((q:ℝ)*J)^3 := pow_pos (mul_pos (qpos _) (by positivity)) _
  rw [← le_div_iff₀' hp]
  apply sum_five (outerG_nonneg Q f) (fun i s ↦ corrVal_le s.1 (hf i) _ _)
  intro i j hij
  rw [le_div_iff₀' hp]
  exact outer_pair hQ hij (fun _ hs ↦ (mem_filter.mp hs).2)
    (fun s hs ↦ ha _ (mem_product.mp (mem_filter.mp hs).1).1) hq hf

def Form.wideCost (Q : Form) (M : ℕ) :=
  (multiplicity M:ℝ) * (4*(M:ℝ))^2 * Q.massCost M

lemma wide_sq (hQ : Q.Generic) (hM : 32 ≤ M) (hq : q ≤ X) (hJ : 0 < J)
    (ha : ∀ k ∈ S, Arc k q J (r k)) (hf : BoxInputs X f g h) :
    (q:ℝ)^2 * (J:ℝ)^3 * sampleMass Q X f g h S ^ 2 ≤
      Q.wideCost M * #q.divisors * (X:ℝ)^14 := by
  have he : (#S:ℝ) ≤ (multiplicity M:ℝ)*q := by exact_mod_cast arc_count ha
  have hs := sample_sq Q hM S hf
  have hg := sampleShifts_bound hQ hq hJ ha hf.fst
  calc
    _ ≤ (q:ℝ)^2 * (J:ℝ)^3 * ((#S:ℝ) *
        ∑ k ∈ S, ‖expBox Q (wave k) (interval X) f g h‖^2) :=
      mul_le_mul_of_nonneg_left (real_cs _ _) (by positivity)
    _ ≤ (q:ℝ)^2 * (J:ℝ)^3 * ((multiplicity M * (q:ℝ)) *
        ((4*(M:ℝ))^2 * (X:ℝ)^9 * ∑ s ∈ sampleShifts Q S, five (outerG Q f) s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hs (sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)) (by positivity)
    _ = (multiplicity M:ℝ) * (4*(M:ℝ))^2 * (X:ℝ)^9 *
        (((q:ℝ)*J)^3 * ∑ s ∈ sampleShifts Q S, five (outerG Q f) s) := by ring
    _ ≤ (multiplicity M:ℝ) * (4*(M:ℝ))^2 * (X:ℝ)^9 *
        (Q.massCost M * #q.divisors * (X:ℝ)^5) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by unfold Form.wideCost; ring

end TruthMines.Results.SevenQuadratics
