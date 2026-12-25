module

public import TruthMines.Results.AngularLehmer.Euler

/-!
# A large next discrepancy at the first costly prefix
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- `T` is the stopping threshold for the squared integral exponents. -/
structure Scale (R : ℕ) (T : ℝ) : Prop where
  pos : 1 ≤ R
  base : 1 ≤ T
  enough : 400 * T * level R ^ 2 ≤ R

variable {U A : Series} {e : ℕ → ℤ} {N R : ℕ} {T : ℝ}

theorem Scale.tail_bound (h : Scale R T) {s t : Finset ℕ}
    (hc : (s.card : ℝ) ≤ 2*T ∨ (t.card : ℝ) ≤ 2*T) :
    tailWeight R s t * level R ^ 2 ≤ 1/100 := by
  have he : tailWeight R s t ≤ 2*T * (2/((R : ℝ)+1)) := by
    rcases hc with h | h
    · exact (tail_input ..).trans (by gcongr)
    · exact (tail_output ..).trans (by gcongr)
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
  field_simp
  linarith only [h.enough]

theorem forward_mass (h : Scale R T) (hf : fits U e N) (hc : ((active e N).card : ℝ) ≤ 2*T) :
    mass (Icc 1 N) (sample U) ≤ 4 * level R ^ 2 * cost e N := by
  have hp := level_one h.pos
  have hh (i : ℕ) (hi : i ∈ Icc 1 N) := forward hf hi
  simp_rw [act_split R] at hh
  refine (combine (fun i _ => sample_nonneg U i) hh).trans ?_
  have h₁ := schur h.pos (active e N) (Icc 1 N) (digits e)
  have h₂ := tail R (active e N) (Icc 1 N) (digits e)
  rw [cost_active] at h₁ h₂
  have ht := h.tail_bound (t := Icc 1 N) (.inl hc)
  have hv : 0 ≤ tailWeight R (active e N) (Icc 1 N) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have small : tailWeight R (active e N) (Icc 1 N) ≤ level R ^ 2 := by
    nlinarith only [ht,hv,hp,mul_le_mul_of_nonneg_left (one_le_pow₀ hp (n := 2)) hv]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right small
    (show 0 ≤ cost e N from mass_pos ..)]

theorem backward_mass (h : Scale R T) (hf : fits U e N)
    (hc : ((active e N).card : ℝ) ≤ 2*T) {b : ℝ} (hb : 0 ≤ b)
    (approx : ∀ i ∈ Icc 1 N, sample U i ≤ sample A i + b) :
    cost e N ≤ 4 * level R ^ 2 * mass (Icc 1 N) (sample A) +
      8 * T * (level R ^ 2 * b^2) + (1/10) * cost e N := by
  let s := active e N
  let t := Icc 1 N
  let u := act (near R) t (sample A)
  let v := act (far R) t (sample U)
  have hl := level_one h.pos
  have ht := h.tail_bound (s := t) (.inr hc)
  have he (i : ℕ) (hi : i ∈ s) : digits e i ≤ (u i + level R * b) + v i := by
    have hh := backward hf (mem_filter.mp hi).1
    rw [act_split R] at hh
    refine hh.trans (add_le_add_left ?_ _)
    have hd : act (near R) t (sample U) i ≤
        act (near R) t (fun j => sample A j + b) i :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (approx j hj) (near_nonneg ..)
    rw [act_add _ _ (sample A) (fun _ => b)] at hd
    refine hd.trans (add_le_add_right ?_ _)
    unfold act
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (near_row t R i) hb
  have total := combine (s := s) (u := digits e) (v := fun i => u i + level R * b)
    (w := v) (fun i _ => abs_nonneg _) he
  rw [cost_active] at total
  have hv : mass s v ≤ (1/20) * cost e N := by
    have hm : 0 ≤ tailWeight R t s := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    refine (tail R t s (sample U)).trans ((mul_le_mul_of_nonneg_left (forward_mass h hf hc) hm).trans ?_)
    have hx : tailWeight R t s * (4 * level R ^ 2) ≤ 1/20 := by linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (mass_pos ..)
  have hu := schur h.pos t s (sample A)
  have hconst : mass s (fun _ => level R * b) ≤ 2 * T * (level R ^ 2 * b ^ 2) := by
    simp only [mass,sum_const,nsmul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hnear := combine (s := s) (u := fun i => u i + level R * b)
    (v := u) (w := fun _ => level R * b)
    (fun i _ => add_nonneg (act_nonneg (near_nonneg R) t (sample_nonneg A) i)
      (mul_nonneg (zero_le_one.trans hl) hb)) (fun _ _ => le_rfl)
  change mass s u ≤ level R ^ 2 * mass t (sample A) at hu
  linarith only [total,hv,hnear,hu,hconst]

end TruthMines.Results.AngularLehmer
