module

public import TruthMines.Results.TorusShaping.Triangular

/-!
# Lifting a table into selected frequencies

The amplitudes and the integer witnesses are chosen together. Nothing is
assumed about the magnitude or the regularity of the given profile.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

/-- The full or discarded mass of a bounded filter. -/
private lemma gain_mass {N n : ℕ} (hN : 0 < N)
    {e : ℕ → ℝ} (he : ∀ i, |e i| ≤ 1) {H : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) {s : Finset ℕ} (hs : s ⊆ range N)
    (hH : ∀ j ∈ s, ‖H (pt N j)‖ ≤ B) :
    ∑ j ∈ s, ‖gain N n H e j‖ ≤ (n+1 : ℝ) * B := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have point : ∀ j ∈ s, ‖gain N n H e j‖ ≤ B * (n+1 : ℝ) / N := by
    intro j hj
    rw [gain, norm_div, Complex.norm_natCast, norm_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul (hH j hj) ?_ (norm_nonneg _) hB) hNr.le
    calc
      _ ≤ ∑ _i ∈ range (n+1), (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro i _
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          norm_pt, one_pow, mul_one] using he i
      _ = _ := by simp
  calc
    _ ≤ ∑ _j ∈ s, B * (n+1 : ℝ) / N := sum_le_sum point
    _ = (s.card : ℝ) * (B * (n+1 : ℝ) / N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (B * (n+1 : ℝ) / N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    _ = _ := by field_simp

/-- If a filter is bounded by B everywhere and δ outside the selected set,
any real table has a lift with good-frequency coefficient mass at most
(n+1)B and pointwise real error at most (n+1)δ. -/
theorem filtered_lift {d k : ℕ} {A : ℂ → ℂ} (hA : PositiveFreq d A)
    (good : ℂ → Prop) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hall : ∀ z : ℂ, ‖z‖ = 1 → ‖(1 + A z) ^ k‖ ≤ B)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → ¬good (conj z) → ‖(1 + A z) ^ k‖ ≤ δ)
    (n : ℕ) (f : ℕ → ℝ) :
    ∃ (N : ℕ) (s : Finset ℕ) (b : ℕ → ℂ),
      (∀ j ∈ s, good (conj (pt N j))) ∧
      (∑ j ∈ s, ‖b j‖) ≤ (n+1 : ℝ) * B ∧
      ∀ t ≤ n, ∃ r : ℤ,
        |(∑ j ∈ s, b j * conj (pt N j) ^ t).re - f t - (r : ℝ)| ≤ (n+1 : ℝ) * δ := by
  classical
  let N := n + k*d + 1
  let H := fun z => (1 + A z) ^ k
  let s := (range N).filter (fun j => good (conj (pt N j)))
  have hs : s ⊆ range N := filter_subset _ _
  have hN : 0 < N := Nat.succ_pos _
  obtain ⟨e,he,ht⟩ := gain_inverts (k := k) (n := n) (N := N) hA (by unfold N; omega) f
  let b := gain N n H e
  refine ⟨N,s,b,fun j hj => (mem_filter.mp hj).2,?_,?_⟩
  · exact gain_mass hN he hB hs (fun j _ => hall _ (norm_pt _ _))
  have hm : ∑ j ∈ range N \ s, ‖b j‖ ≤ (n+1 : ℝ) * δ := by
    refine gain_mass hN he hδ sdiff_subset (fun j hj => hout _ (norm_pt _ _) ?_)
    exact fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  intro t ht'
  obtain ⟨r,hr⟩ := ht t ht'
  refine ⟨r,?_⟩
  let v := fun j => b j * conj (pt N j) ^ t
  have hsum : (∑ j ∈ range N \ s, v j).re + (∑ j ∈ s, v j).re - f t = (r : ℝ) := by
    rw [← Complex.add_re, sum_sdiff hs]
    exact hr
  have heq : (∑ j ∈ s, v j).re - f t - (r : ℝ) = -(∑ j ∈ range N \ s, v j).re := by
    linarith
  change |(∑ j ∈ s, v j).re - f t - (r : ℝ)| ≤ _
  rw [heq, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simpa only [v, norm_mul, norm_pow, Complex.norm_conj, norm_pt, one_pow, mul_one] using hm

end TruthMines.Results.TorusShaping

end
