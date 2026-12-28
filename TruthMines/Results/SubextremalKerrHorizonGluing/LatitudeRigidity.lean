module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeRotation

/-!
# Rigidity of the fourth-order latitude system for every subextremal spin
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


/-- When either the spin or the Fourier index is zero the coupling is small
in the uniform norm, including the two endpoints. -/
lemma coupling_bound {b m δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) (h : b = 0 ∨ m = 0) (z : ℝ) :
    ‖coupling b m δ z‖ ≤ 6 := by
  have h₁ : frequency b m δ = (δ : ℂ) := by
    rcases h with rfl | rfl <;> simp [frequency, Complex.ext_iff]
  have h₂ : (2 * rate b m δ * z).re = 0 := by
    rcases h with rfl | rfl <;> simp [rate]
  have hd : 0 < 1 - b^2 := by nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  unfold coupling
  rw [norm_mul, norm_mul, h₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ.1,
    Complex.norm_exp, h₂, Real.exp_zero, mul_one]
  norm_num
  nlinarith [sq_nonneg b, hδ.2]

theorem small_zero {s t b m δ : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) (hsmall : b = 0 ∨ m = 0) {f g : Fn} (hf : Regular f)
    (hg : Regular g) {n p : ℕ} (gap : Gap n p) (h : System b m δ s t n p f g) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  have h₀ := coupled_zero hs (Or.inr rfl) ht (Or.inl rfl) hf hg gap
    (fun z hz => by
      rw [(h z hz).1, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (coupling_bound hb hδ hsmall _) (norm_nonneg _))
    (fun z hz => by
      rw [(h z hz).2, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (coupling_bound hb hδ hsmall _) (norm_nonneg _))
  exact fun z hz => h₀ z (Ioo_subset_Icc_self hz)

/-- For m = 0 the two double zeros give a clamped fourth derivative. -/
theorem zero_frequency {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h : System b 0 δ 1 (-1) 2 0 f g) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 :=
  small_zero (Or.inl rfl) (Or.inr rfl) hb hδ (Or.inr rfl) hf hg gap_split h

/-- For m = n+2 positive and even all four zeros occur at the same pole.
Negative frequencies give this same system with reversed spin and helicities. -/
theorem positive_frequency {b δ : ℝ} (hb : |b| < 1) (hδ : δ ∈ Icc 0 (1-b^2)) {n : ℕ} (hn : Even n)
    {f g : Fn} (hf : Regular f) (hg : Regular g)
    (h : System b (n+2) δ (-1) 1 n (n+2) f g) :
    ∀ z ∈ inside, f z = 0 ∧ g z = 0 := by
  by_cases h0 : b = 0
  · exact small_zero (Or.inr rfl) (Or.inl rfl) hb hδ (Or.inl h0) hf hg (gap_single n) h
  · exact rotating_zero hb hδ h0 (by simp) hn hf hg h

end TruthMines.SubextremalKerrHorizonGluing.Latitude
