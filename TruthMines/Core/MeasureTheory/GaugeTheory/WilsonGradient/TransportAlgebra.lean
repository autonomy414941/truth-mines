module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith

/-!
# Weighted energy transport identities
A local complete-the-square estimate and the integrating-factor theorem.
They are used for the volume-independent Wilson plaquette energy bound.
-/

@[expose] public section

open scoped InnerProductSpace
open Finset Set

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_smul_complexOfReal_left (c : ℝ) (u v : H) :
    (inner ℂ ((c : ℂ) • u) v).re = c * (inner ℂ u v).re := by
  rw [inner_smul_left]
  simp [Complex.mul_re]

private theorem re_inner_smul_complexOfReal_right (c : ℝ) (u v : H) :
    (inner ℂ u ((c : ℂ) • v)).re = c * (inner ℂ u v).re := by
  rw [inner_smul_right]
  simp [Complex.mul_re]

private theorem neg_re_inner_le_sq_diff (r : ℝ) (hr : 0 < r) (u v : H) :
    - (inner ℂ u v).re ≤ ‖u - (r : ℂ) • v‖ ^ 2 / (4*r) := by
  have he : ‖u - (r : ℂ) • v‖ ^ 2 =
      ‖u + (r : ℂ) • v‖ ^ 2 - 4*r*(inner ℂ u v).re := by
    have hnorm (x : H) : ‖x‖^2 = (inner ℂ x x).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
    rw [hnorm (u - (r : ℂ) • v), hnorm (u + (r : ℂ) • v),
      inner_sub_sub_self, inner_add_add_self]
    simp only [Complex.add_re, Complex.sub_re, re_inner_smul_complexOfReal_left,
      re_inner_smul_complexOfReal_right]
    have hsym : (inner ℂ v u).re = (inner ℂ u v).re := by
      rw [← inner_conj_symm u v]
      exact (Complex.conj_re _).symm
    rw [hsym]
    ring
  rw [le_div_iff₀ (by positivity), he]
  nlinarith [sq_nonneg ‖u + (r : ℂ) • v‖]

omit [InnerProductSpace ℂ H] in
private theorem norm_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (v : ι → H) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) _
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Completing the square in the local weighted energy derivative. The count
is a bound on the number of interaction slots at a site, not a volume bound. -/
theorem local_weighted_transport_le {ι : Type*} (s : Finset ι)
    (g : ι → H) (w : ι → ℝ) (b ε : ℝ) (k : ℕ)
    (hb : 0 < b) (_hε : 0 ≤ ε) (hk : s.card ≤ k)
    (hw : ∀ i ∈ s, b ≤ w i ∧ w i ≤ (1+ε)*b) :
    -(inner ℂ (∑ i ∈ s, (w i : ℂ) • g i) (∑ i ∈ s, g i)).re
      ≤ ((k : ℝ) * ε^2 / 4) * ∑ i ∈ s, w i * ‖g i‖ ^ 2 := by
  let G := ∑ i ∈ s, g i
  let W := ∑ i ∈ s, (w i : ℂ) • g i
  let R := ∑ i ∈ s, ((w i - b : ℝ) : ℂ) • g i
  have hR : W - (b : ℂ) • G = R := by
    simp only [W, G, R, smul_sum, ← sum_sub_distrib, Complex.ofReal_sub, sub_smul]
  have hterm (i : ι) (hi : i ∈ s) :
      ‖((w i - b : ℝ) : ℂ) • g i‖ ^ 2 ≤
        b * ε^2 * (w i * ‖g i‖ ^ 2) := by
    have h₀ : 0 ≤ w i - b := sub_nonneg.mpr (hw i hi).1
    have h₁ : w i - b ≤ ε * b := by linarith [(hw i hi).2]
    have hsq : (w i - b)^2 ≤ (ε*b)^2 := pow_le_pow_left₀ h₀ h₁ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, mul_pow]
    calc
      _ ≤ (ε*b)^2 * ‖g i‖^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (b*ε^2) * (b*‖g i‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hw i hi).1 (sq_nonneg _)) (by positivity)
  have hsum : 0 ≤ ∑ i ∈ s, w i * ‖g i‖ ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hb.le.trans (hw i hi).1) (sq_nonneg _)
  have hbound : ‖R‖^2 ≤ (k : ℝ) * (b*ε^2) * ∑ i ∈ s, w i * ‖g i‖^2 := by
    calc
      _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖((w i - b : ℝ) : ℂ) • g i‖ ^ 2 :=
        norm_sum_sq_le_card_mul s _
      _ ≤ (s.card : ℝ) * ∑ i ∈ s, (b*ε^2) * (w i*‖g i‖^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = (s.card : ℝ) * ((b*ε^2) * ∑ i ∈ s, w i*‖g i‖^2) := by rw [← mul_sum]
      _ ≤ (k : ℝ) * ((b*ε^2) * ∑ i ∈ s, w i*‖g i‖^2) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg (by positivity) hsum)
      _ = _ := by ring
  calc
    -(inner ℂ W G).re ≤ ‖R‖ ^ 2 / (4*b) := by rw [← hR]; exact neg_re_inner_le_sq_diff b hb W G
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      convert hbound using 1
      ring

end

/-- An integrating factor for a real differentiable energy function. -/
theorem weighted_energy_le_exp_mul {f f' : ℝ → ℝ} (c : ℝ)
    (h : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ≥ 0, f' t ≤ c * f t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ Real.exp (c*t) * f 0 := by
  let g (s : ℝ) := Real.exp (-c*s) * f s
  have hd (s : ℝ) : HasDerivAt g (Real.exp (-c*s) * (f' s - c*f s)) s := by
    have hlin : HasDerivAt (fun x : ℝ => -c*x) (-c) s := by
      simpa only [id, mul_one] using (hasDerivAt_id s).const_mul (-c)
    have h₁ := hlin.exp.mul (h s)
    change HasDerivAt g _ s at h₁
    convert h₁ using 1
    ring
  have ha : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hb s (by simpa using le_of_lt (show 0 < s by simpa using hs))))
  have hh := ha (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht) ht
  change Real.exp (-c*t) * f t ≤ Real.exp (-c*0) * f 0 at hh
  rw [mul_zero, Real.exp_zero, one_mul, neg_mul, Real.exp_neg] at hh
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp hh

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

end
