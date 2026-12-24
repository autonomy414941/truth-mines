module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.Minkowski

/-! # Temperedness of every full suffix-translation distribution test -/

@[expose] public section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff Topology

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger

private theorem shifted_seminorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E,ℂ)) (k j : ℕ) (b : E) :
    SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ b) ≤
      2^k * (SchwartzMap.seminorm ℂ k j f + ‖b‖^k * SchwartzMap.seminorm ℂ 0 j f) := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => f (y-b)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  have hx : ‖x‖ ≤ ‖x-b‖ + ‖b‖ := by
    calc
      _ = ‖x-b+b‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  by_cases h : ‖b‖ ≤ ‖x-b‖
  · have hy : ‖x‖ ≤ 2*‖x-b‖ := by linarith
    calc
      _ ≤ (2*‖x-b‖)^k * ‖iteratedFDeriv ℝ j (f:E→ℂ) (x-b)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
      _ = 2^k * (‖x-b‖^k * ‖iteratedFDeriv ℝ j (f:E→ℂ) (x-b)‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((SchwartzMap.le_seminorm ℂ k j f (x-b)).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · have hy : ‖x‖ ≤ 2*‖b‖ := by linarith [le_of_not_ge h]
    calc
      _ ≤ (2*‖b‖)^k * ‖iteratedFDeriv ℝ j (f:E→ℂ) (x-b)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
      _ = 2^k * (‖b‖^k * ‖iteratedFDeriv ℝ j (f:E→ℂ) (x-b)‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j (x-b))
          (by positivity)).trans (le_add_of_nonneg_left (apply_nonneg _ _))) (by positivity)

private theorem suffix_shift_norm (m n : ℕ) (a : Euclidean4) :
    ‖Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a)‖ ≤ ‖a‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Fin.append_left]
  · intro j
    simp [Fin.append_right]

private theorem suffix_shift_continuous (m n : ℕ) :
    Continuous (fun a : Euclidean4 => Fin.append (0 : Fin m → Euclidean4) (fun _ : Fin n => a)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.append_left, Pi.zero_apply]
    exact continuous_const
  · intro j
    simp only [Fin.append_right]
    exact continuous_id

/-- For every genuine tempered distribution, not just the separated
vacuum matrix coefficients, the partial-momentum pairing in
`DistributionSpectrum` is a true Lebesgue integral. Thus the support
condition is not relying on the convention that an undefined Bochner
integral is zero. -/
theorem suffix_spectrum_pairing_integrable (W : DistributionFamily) (m n : ℕ)
    (f : Test (m+n)) (g : 𝓢(Euclidean4,ℂ)) :
    Integrable (fun a : Euclidean4 =>
      W (m+n) (suffixTranslation m n a f) * (𝓕 g) a) := by
  classical
  let E := Fin (m+n) → Euclidean4
  let T := W (m+n)
  let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s,C,_,h⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) P
    (continuous_norm.comp T.continuous)
  let B (i : ℕ×ℕ) (a : Euclidean4) :=
    2^i.1 * (SchwartzMap.seminorm ℂ i.1 i.2 f +
      ‖a‖^i.1 * SchwartzMap.seminorm ℂ 0 i.2 f)
  have hB (i : ℕ×ℕ) (a : Euclidean4) :
      SchwartzMap.seminorm ℂ i.1 i.2 (suffixTranslation m n a f) ≤ B i a := by
    refine (shifted_seminorm_bound f i.1 i.2 _).trans ?_
    dsimp [B]
    gcongr
    exact suffix_shift_norm m n a
  let φ : 𝓢(Euclidean4,ℂ) := 𝓕 g
  have hφI : Integrable (φ : Euclidean4 → ℂ) volume := φ.integrable
  have hφ : Integrable (fun a : Euclidean4 => ‖φ a‖) := hφI.norm
  have hBI (i : ℕ×ℕ) : Integrable (fun a : Euclidean4 => B i a * ‖φ a‖) := by
    let p := SchwartzMap.seminorm ℂ i.1 i.2 f
    let q := SchwartzMap.seminorm ℂ 0 i.2 f
    have hP : Integrable (fun a : Euclidean4 => ‖a‖^i.1 * ‖φ a‖) :=
      φ.integrable_pow_mul (volume : Measure Euclidean4) i.1
    have hh := (hφ.const_mul (2^i.1 * p)).add (hP.const_mul (2^i.1 * q))
    apply hh.congr
    filter_upwards with a
    change (2^i.1*p)*‖φ a‖ + (2^i.1*q)*(‖a‖^i.1*‖φ a‖) = B i a * ‖φ a‖
    dsimp [B,p,q]
    ring
  have hI : Integrable (fun a : Euclidean4 => (C:ℝ) * ∑ i ∈ s, B i a * ‖φ a‖) :=
    (integrable_finsetSum s (fun i _ => hBI i)).const_mul _
  have hCont : Continuous (fun a : Euclidean4 => W (m+n) (suffixTranslation m n a f)) :=
    T.continuous.comp ((translation_parameter_continuous f).comp (suffix_shift_continuous m n))
  apply hI.mono'
  · exact (hCont.mul φ.continuous).aestronglyMeasurable
  · filter_upwards with a
    change ‖T (suffixTranslation m n a f) * φ a‖ ≤ (C:ℝ)*∑ i ∈ s,B i a*‖φ a‖
    rw [norm_mul, ← Finset.sum_mul]
    have hh := h (suffixTranslation m n a f)
    change ‖T (suffixTranslation m n a f)‖ ≤
      (C:ℝ)*(∑ i ∈ s, schwartzSeminormFamily ℂ E ℂ i) (suffixTranslation m n a f) at hh
    have hsum : (∑ i ∈ s, schwartzSeminormFamily ℂ E ℂ i) (suffixTranslation m n a f) =
      ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 (suffixTranslation m n a f) := by
      clear hh h
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => simp [Finset.sum_insert hj,schwartzSeminormFamily,ih]
    rw [hsum] at hh
    calc
      _ ≤ ((C:ℝ)*(∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 (suffixTranslation m n a f))) * ‖φ a‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact hB i a

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
