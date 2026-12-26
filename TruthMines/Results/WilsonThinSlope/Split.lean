module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Central


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def mix (t : ℝ) := (1+t^2)⁻¹

def blend (t : ℝ) (a b : Block) := mix t • a + (1-mix t) • b

def cov (n : ℕ) (k : X) := blend (width n * ‖k‖) (low n k) (high n k)

lemma inv_scalar {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u : X) :
    inv (vector (s*t) (t • u)) = s^2 • inv (rayA s t u) := by
  rw [← vector_rescale hs.ne' ht.ne', ← Complex.ofReal_pow, inv_scale (by
    exact_mod_cast (pow_pos hs 2).ne'),
    ← Complex.ofReal_inv, Complex.coe_smul, smul_inv_smul₀ (by positivity)]

lemma contribution_eq {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0)
    (h : Lattice) :
    sandwich (wave n k h) (inv (vector (‖k‖/n) (fine n k h))) =
      (if h = 0 then low n k else 0) + (‖k‖/n)^2 • amp n k h := by
  have hn' := cast_pos hn
  have hr := norm_pos_iff.mpr h0
  by_cases hh : h = 0
  · subst h
    have h₁ := inv_scalar zero_lt_one (div_pos hr hn') (direction k)
    rw [one_pow, one_smul, one_mul, ← fine_central] at h₁
    simp [h₁, low, centerA, amp]
  have hp := norm_pos_iff.mpr (high_ne hn hk hh)
  have hs : 0 < aliasRatio n k h := by unfold aliasRatio; positivity
  have h₁ := inv_scalar hs hp (direction (fine n k h))
  rw [radial_direction, aliasRatio, div_mul_cancel₀ _ hp.ne', div_pow,
    div_eq_mul_inv _ (‖fine n k h‖^2), ← Complex.coe_smul] at h₁
  rw [ite_eq_right hh, zero_add, h₁, sandwich_scale, Complex.coe_smul,
    mul_smul, amp, ite_eq_right hh, ampInv, aliasRatio]

lemma prop_eq {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    propagator n k = low n k + (width n * ‖k‖)^2 • high n k := by
  have hn' := cast_pos hn
  change (∑ h ∈ aliases n,
    sandwich (wave n k h) (inv (vector (‖k‖/n) (fine n k h)))) = _
  simp_rw [contribution_eq hn hk h0]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (zero_alias n),
    ← Finset.smul_sum, high, smul_smul]
  congr 2
  rw [width, mul_pow, Real.sq_sqrt hn'.le]
  field_simp

lemma mix_pos (t : ℝ) : 0 < mix t := by unfold mix; positivity
lemma mix_le (t : ℝ) : mix t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)

lemma mix_eq (t : ℝ) : 1 - mix t = mix t * t^2 := by
  unfold mix
  field_simp
  ring

lemma cov_eq {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    cov n k = mix (width n * ‖k‖) • propagator n k := by
  rw [prop_eq hn hk h0, cov, blend, mix_eq, smul_add, smul_smul]

lemma cov_identity {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    ‖k‖^4 * constraint n k = correction (gradient k) (cov n k) := by
  rw [constraint, mul_div_cancel₀ _ (pow_ne_zero 4 (norm_ne_zero_iff.mpr h0)),
    cov_eq hn hk h0, ← Complex.coe_smul, correction_scale (by
      exact_mod_cast (mix_pos (width n * ‖k‖)).ne')]
  rfl

end

end TruthMines.Results.WilsonThinSlope
