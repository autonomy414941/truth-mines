module

public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.LeftBoundary

/-!
# Spherical Größencharakter strip growth

Qualitative strip growth estimates for inverse archimedean factors and centered Tate integrals.
-/

open Finset Filter MeasureTheory Set NumberField
open scoped Classical Topology ComplexConjugate FourierTransform

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open TruthMines.Core.NumberTheory

namespace SphericalGrossenchar

variable {F : Type*} [Field F] [NumberField F]

private lemma norm_gamma_bounded_strip {ζ : ℂ} (h1 : 1 ≤ ζ.re) (h4 : ζ.re ≤ 4) :
    ‖Complex.Gamma ζ‖ ≤ Real.Gamma 1 + Real.Gamma 4 := by
  rw [Complex.Gamma_eq_integral (zero_lt_one.trans_le h1), Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ x ∈ Ioi (0 : ℝ),
      ‖(((-x).exp : ℝ) : ℂ) * (x : ℂ) ^ (ζ - 1)‖ ≤
        (-x).exp * x ^ ((1 : ℝ) - 1) + (-x).exp * x ^ ((4 : ℝ) - 1) := by
    intro x hx
    have hx_pos : 0 < x := hx
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_total x 1 with hx1 | hx1
    · exact le_add_of_le_of_nonneg
        (by simpa using Real.rpow_le_one hx_pos.le hx1 (by linarith))
        (Real.rpow_nonneg hx_pos.le _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hi_g1 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((1 : ℝ) - 1))
      (Measure.restrict volume (Ioi (0 : ℝ))) :=
    Real.GammaIntegral_convergent zero_lt_one
  have hi_g4 : Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((4 : ℝ) - 1))
      (Measure.restrict volume (Ioi (0 : ℝ))) :=
    Real.GammaIntegral_convergent (by norm_num)
  refine (setIntegral_mono_on (Complex.GammaIntegral_convergent (zero_lt_one.trans_le h1)).norm
    (hi_g1.add hi_g4) measurableSet_Ioi hle).trans ?_
  change (∫ x in Ioi (0 : ℝ),
      (Real.exp (-x) * x ^ ((1 : ℝ) - 1)) + (Real.exp (-x) * x ^ ((4 : ℝ) - 1))) ≤ _
  rw [integral_add hi_g1 hi_g4,
    ← Real.Gamma_eq_integral zero_lt_one, ← Real.Gamma_eq_integral (by norm_num)]

private lemma norm_gammaℝ_inv_strip_le {s : ℂ}
    (hlo : (-1 / 2 : ℝ) ≤ s.re) (hhi : s.re ≤ 3) (him : 1 ≤ |s.im|) :
    ‖(Complex.Gammaℝ s)⁻¹‖ ≤
      (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4) *
        Real.exp (2 * Real.pi + Real.pi * |s.im|) := by
  have him_ne : s.im ≠ 0 := fun h0 => by simp [h0] at him; linarith
  have hGs_ne : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp [him_ne] at this
  have hG2s_ne : Complex.Gammaℝ (2 - s) ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp [him_ne] at this
  have hrefl := Complex.Gammaℝ_one_sub_mul_Gammaℝ_one_add (s - 1)
  have h1sub : 1 - (s - 1) = 2 - s := by ring
  have h1add : 1 + (s - 1) = s := by ring
  rw [h1sub, h1add] at hrefl
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) ≠ 0 := by
    intro h0
    have hprod_ne := mul_ne_zero hG2s_ne hGs_ne
    rw [hrefl, h0, inv_zero] at hprod_ne
    exact hprod_ne rfl
  have hinv_eq : (Complex.Gammaℝ s)⁻¹ =
      Complex.Gammaℝ (2 - s) * Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by
    apply inv_eq_of_mul_eq_one_right
    calc
      Complex.Gammaℝ s * (Complex.Gammaℝ (2 - s) * Complex.cos ((Real.pi : ℂ) * (s - 1) / 2)) =
          (Complex.Gammaℝ (2 - s) * Complex.Gammaℝ s) *
            Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by ring
      _ = (Complex.cos ((Real.pi : ℂ) * (s - 1) / 2))⁻¹ *
            Complex.cos ((Real.pi : ℂ) * (s - 1) / 2) := by rw [hrefl]
      _ = 1 := inv_mul_cancel₀ hcos_ne
  have h2s_ne : 2 - s ≠ 0 := fun h0 => him_ne (by
    have := congrArg Complex.im h0; simp at this; linarith)
  have h4s_ne : 4 - s ≠ 0 := fun h0 => him_ne (by
    have := congrArg Complex.im h0; simp at this; linarith)
  have hshift1 := Complex.Gammaℝ_add_two h2s_ne
  have hshift2 := Complex.Gammaℝ_add_two h4s_ne
  have h2add : (2 - s) + 2 = 4 - s := by ring
  have h4add : (4 - s) + 2 = 6 - s := by ring
  rw [h2add] at hshift1
  rw [h4add] at hshift2
  have hG2s_bound : ‖Complex.Gammaℝ (2 - s)‖ ≤
      (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4) := by
    have h2_ge : 1 ≤ ‖2 - s‖ := him.trans (by simpa using Complex.abs_im_le_norm (2 - s))
    have h4_ge : 1 ≤ ‖4 - s‖ := him.trans (by simpa using Complex.abs_im_le_norm (4 - s))
    have hG4_le : ‖Complex.Gammaℝ (4 - s)‖ ≤ 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := by
      have hn := congrArg norm hshift2
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le] at hn
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : ‖Complex.Gammaℝ (4 - s)‖ * ‖4 - s‖ = 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := by
        linarith [(div_eq_iff h2pi_pos.ne').mp hn.symm]
      calc
        ‖Complex.Gammaℝ (4 - s)‖ ≤ ‖Complex.Gammaℝ (4 - s)‖ * ‖4 - s‖ :=
          le_mul_of_one_le_right (norm_nonneg _) h4_ge
        _ = 2 * Real.pi * ‖Complex.Gammaℝ (6 - s)‖ := h1
    have hG2_le : ‖Complex.Gammaℝ (2 - s)‖ ≤ 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := by
      have hn := congrArg norm hshift1
      rw [div_div, norm_div, norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le] at hn
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : ‖Complex.Gammaℝ (2 - s)‖ * ‖2 - s‖ = 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := by
        linarith [(div_eq_iff h2pi_pos.ne').mp hn.symm]
      calc
        ‖Complex.Gammaℝ (2 - s)‖ ≤ ‖Complex.Gammaℝ (2 - s)‖ * ‖2 - s‖ :=
          le_mul_of_one_le_right (norm_nonneg _) h2_ge
        _ = 2 * Real.pi * ‖Complex.Gammaℝ (4 - s)‖ := h1
    have hG6_le : ‖Complex.Gammaℝ (6 - s)‖ ≤ Real.Gamma 1 + Real.Gamma 4 := by
      rw [Complex.Gammaℝ_def, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hpow_le : Real.pi ^ ((-(6 - s) / 2).re) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
        simp; linarith
      have hgam_le : ‖Complex.Gamma ((6 - s) / 2)‖ ≤ Real.Gamma 1 + Real.Gamma 4 :=
        norm_gamma_bounded_strip (by simp; linarith) (by simp; linarith)
      calc
        Real.pi ^ ((-(6 - s) / 2).re) * ‖Complex.Gamma ((6 - s) / 2)‖ ≤
            1 * (Real.Gamma 1 + Real.Gamma 4) :=
          mul_le_mul hpow_le hgam_le (norm_nonneg _) zero_le_one
        _ = Real.Gamma 1 + Real.Gamma 4 := one_mul _
    nlinarith [Real.pi_pos]
  have hcos_bound : ‖Complex.cos ((Real.pi : ℂ) * (s - 1) / 2)‖ ≤
      Real.exp (2 * Real.pi + Real.pi * |s.im|) := by
    have hcos_exp : ∀ w : ℂ, ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := fun w => by
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
      have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
      linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))]
    refine (hcos_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have hnorm_s1 : ‖s - 1‖ ≤ 4 + |s.im| := by
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have h2 : |(s - 1).re| ≤ 4 := by
        rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
      have h3 : |(s - 1).im| = |s.im| := by simp
      linarith
    nlinarith [Real.pi_pos]
  rw [hinv_eq, norm_mul]
  exact mul_le_mul hG2s_bound hcos_bound (norm_nonneg _)
    (mul_nonneg (by positivity) (by positivity))

/-- Exponential growth control for the reciprocal archimedean product on the convexity strip. -/
lemma exists_norm_invArch_strip_le (ψ : SphericalGrossenchar F) :
    ∃ C_arch B_arch : ℝ, 0 < C_arch ∧ 0 < B_arch ∧
      ∀ {z : ℂ}, (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 2 → ψ.archNorm + 2 ≤ |z.im| →
        ‖ψ.invArch z‖ ≤ C_arch * Real.exp (B_arch * |z.im|) := by
  let A₀ : ℝ := (2 * Real.pi) ^ 2 * (Real.Gamma 1 + Real.Gamma 4)
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos zero_lt_one
    have hG4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  let C_w : ℝ := max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
    Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm)
  have hCw_pos : 0 < C_w := by positivity
  let n_inf : ℕ := Fintype.card (InfinitePlace F)
  refine ⟨C_w ^ n_inf, (n_inf : ℝ) * (2 * Real.pi) + 1, pow_pos hCw_pos _, by positivity,
    fun {z} hlo hhi him => ?_⟩
  unfold invArch
  rw [norm_prod]
  have hfactor : ∀ w : InfinitePlace F,
      ‖(ψ.gammaFactor w z)⁻¹‖ ≤ C_w * Real.exp (2 * Real.pi * |z.im|) := by
    intro w
    let s : ℂ := z + Complex.I * (ψ.archFreq w : ℂ)
    have hs_re : s.re = z.re := by simp [s]
    have hs_im_ge : 1 ≤ |s.im| := by
      have h1 : |z.im| - |ψ.archFreq w| ≤ |z.im + ψ.archFreq w| := by
        have := abs_add_le (z.im + ψ.archFreq w) (-ψ.archFreq w)
        simpa using this
      have h2 := ψ.abs_archFreq_le_archNorm w
      have h3 : s.im = z.im + ψ.archFreq w := by simp [s]
      rw [h3]; linarith
    have hs_im_le : |s.im| ≤ |z.im| + ψ.archNorm := by
      have h3 : s.im = z.im + ψ.archFreq w := by simp [s]
      rw [h3]
      exact (abs_add_le _ _).trans (add_le_add_right (ψ.abs_archFreq_le_archNorm w) _)
    unfold gammaFactor CFT.Hecke.gammaFactor
    change ‖(if w.IsReal then Complex.Gammaℝ (s + ↑((1 : CFT.Hecke F).parityBit w))
      else ↑Real.pi * Complex.Gammaℂ s)⁻¹‖ ≤ _
    rcases w.isReal_or_isComplex with hw | hw
    · rw [ite_eq_left hw, CFT.Hecke.parityBit_one, Nat.cast_zero, add_zero]
      have hb := norm_gammaℝ_inv_strip_le (s := s) (by linarith) (by linarith) hs_im_ge
      refine hb.trans ?_
      have hA_le : A₀ ≤ max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hexp_le : Real.exp (2 * Real.pi + Real.pi * |s.im|) ≤
          Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [Real.pi_pos, abs_nonneg z.im, ψ.archNorm_nonneg]
      calc
        A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|) ≤
            max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
              (Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|)) :=
          mul_le_mul hA_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = C_w * Real.exp (2 * Real.pi * |z.im|) := by ring
    · have hnotR : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
      rw [ite_eq_right hnotR, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv,
        norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg Real.pi_pos.le]
      have hb1 := norm_gammaℝ_inv_strip_le (s := s) (by linarith) (by linarith) hs_im_ge
      have hb2 := norm_gammaℝ_inv_strip_le (s := s + 1)
        (by simp [hs_re]; linarith) (by simp [hs_re]; linarith) (by simpa using hs_im_ge)
      have hs1_im : |(s + 1).im| = |s.im| := by simp
      rw [hs1_im] at hb2
      have hprod_b : (Real.pi)⁻¹ * (‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖) ≤
          ((Real.pi)⁻¹ * A₀ ^ 2) * Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) := by
        have hm := mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr Real.pi_pos.le)
        refine hmul.trans_eq ?_
        have : A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|) *
            (A₀ * Real.exp (2 * Real.pi + Real.pi * |s.im|)) =
            A₀ ^ 2 * (Real.exp (2 * Real.pi + Real.pi * |s.im|) *
              Real.exp (2 * Real.pi + Real.pi * |s.im|)) := by ring
        rw [this, ← Real.exp_add]
        ring_nf
      refine hprod_b.trans ?_
      have hA_le : (Real.pi)⁻¹ * A₀ ^ 2 ≤ max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hexp_le : Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) ≤
          Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [Real.pi_pos]
      calc
        ((Real.pi)⁻¹ * A₀ ^ 2) * Real.exp (4 * Real.pi + 2 * Real.pi * |s.im|) ≤
            max 1 (max A₀ ((Real.pi)⁻¹ * A₀ ^ 2)) *
              (Real.exp (4 * Real.pi + 2 * Real.pi * ψ.archNorm) * Real.exp (2 * Real.pi * |z.im|)) :=
          mul_le_mul hA_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = C_w * Real.exp (2 * Real.pi * |z.im|) := by ring
  calc
    (∏ w : InfinitePlace F, ‖(ψ.gammaFactor w z)⁻¹‖) ≤
        ∏ _w : InfinitePlace F, (C_w * Real.exp (2 * Real.pi * |z.im|)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => hfactor w
    _ = C_w ^ n_inf * (Real.exp (2 * Real.pi * |z.im|)) ^ n_inf := by
      rw [prod_const, card_univ, mul_pow]
    _ = C_w ^ n_inf * Real.exp ((n_inf : ℝ) * (2 * Real.pi) * |z.im|) := by
      rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ C_w ^ n_inf * Real.exp (((n_inf : ℝ) * (2 * Real.pi) + 1) * |z.im|) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hCw_pos.le _)
      nlinarith [abs_nonneg z.im]

/-- Uniform centered-integral bound over modulus parameters in a fixed compact positive interval. -/
lemma exists_norm_zetaCentered_strip_le {f : Thesis.Tests F} (hf : Thesis.Test f) :
    ∃ C_zc : ℝ, 0 < C_zc ∧
      ∀ (ψ : SphericalGrossenchar F) {b : Idele F},
        1 ≤ Idele.moduleCharacter b → Idele.moduleCharacter b ≤ Real.exp 1 →
          ∀ {z : ℂ}, (-3 : ℝ) ≤ z.re → z.re ≤ 3 →
            ‖zetaCentered f ψ b z‖ ≤ C_zc := by
  have hint_pos : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r →
      Integrable (fun t : Idele F => ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) := by
    intro g hg r hr
    have h1 := ((1 : SphericalGrossenchar F).unfolded_test hg (u := (r : ℂ)) (by simpa using hr)).1.norm
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist, Complex.ofReal_re]
  have hshift_int : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r → ∀ d : Idele F,
      Integrable (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) ∧
      (∫ t : Idele F, ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r
        ∂Idele.classSlice F) =
        Idele.moduleCharacter d ^ (-r) *
          ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
            ∂Idele.classSlice F := by
    intro g hg r hr d
    let F_c : Idele F → ℂ :=
      fun t => ((‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r : ℝ) : ℂ)
    have hp : Idele.Periodic F_c := by
      intro t x
      dsimp only [F_c]
      rw [Thesis.periodic_thetaStar, map_mul, Idele.moduleCharacter_diag, mul_one]
    have hsh := hp.shift d
    have hF0_int : Integrable F_c (Idele.classSlice F) :=
      (hint_pos hg hr).ofReal
    have hFd_int_c : Integrable (fun t => F_c (d * t)) (Idele.classSlice F) :=
      hsh.1.mpr hF0_int
    have hFd_int : Integrable
        (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r)
        (Idele.classSlice F) := by
      have := hFd_int_c.re
      simpa [F_c] using this
    have hFd_eq :
        (∫ t : Idele F, ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r
          ∂Idele.classSlice F) =
        ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
          ∂Idele.classSlice F := by
      have hre1 := Complex.reCLM.integral_comp_comm hFd_int_c
      have hre2 := Complex.reCLM.integral_comp_comm hF0_int
      have hce : Complex.reCLM (∫ t : Idele F, F_c (d * t) ∂Idele.classSlice F) =
          Complex.reCLM (∫ t : Idele F, F_c t ∂Idele.classSlice F) :=
        congrArg Complex.reCLM hsh.2
      rw [← hre1, ← hre2] at hce
      simpa [F_c] using hce
    have heq : (fun t : Idele F => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r) =
        fun t => Idele.moduleCharacter d ^ (-r) *
          (‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter (d * t) ^ r) := by
      funext t
      rw [map_mul, Real.mul_rpow (Idele.moduleCharacter_pos d).le (Idele.moduleCharacter_pos t).le,
        mul_left_comm ‖Thesis.thetaStar g (d * t)‖, ← mul_assoc (Idele.moduleCharacter d ^ (-r)),
        ← Real.rpow_add (Idele.moduleCharacter_pos d), neg_add_cancel, Real.rpow_zero, one_mul]
    rw [heq]
    exact ⟨hFd_int.const_mul _, (integral_const_mul _ _).trans (by rw [hFd_eq])⟩
  have hcentered_r : ∀ {g : Thesis.Tests F}, Thesis.Test g → ∀ {r : ℝ}, 1 < r →
      ∀ (d : Idele F),
        Integrable (fun t : Idele F =>
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r)
          (Idele.classSlice F) ∧
        (∫ t : Idele F,
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r
          ∂Idele.classSlice F) ≤
          (1 + Idele.moduleCharacter d ^ (-r) +
            Idele.moduleCharacter d * Idele.moduleCharacter d ^ (-r) +
            Idele.moduleCharacter d * Idele.moduleCharacter d ^ (-(2 * r))) *
            ∫ t : Idele F, ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
              ∂Idele.classSlice F := by
    intro g hg r hr d
    have hi0 := hint_pos hg hr
    obtain ⟨hi1, he1⟩ := hshift_int hg hr d
    obtain ⟨hi2, he2⟩ := hshift_int hg hr (d * d)
    have hdd : Idele.moduleCharacter (d * d) ^ (-r) = Idele.moduleCharacter d ^ (-(2 * r)) := by
      rw [map_mul, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (Idele.moduleCharacter_pos d).le]
      push_cast; ring_nf
    rw [hdd] at he2
    let maj : Idele F → ℝ := fun t =>
      ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r +
      ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r +
      Idele.moduleCharacter d * (‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r) +
      Idele.moduleCharacter d * (‖Thesis.thetaStar g ((d * d) * t)‖ * Idele.moduleCharacter t ^ r)
    have hmaj_int : Integrable maj (Idele.classSlice F) :=
      ((hi0.add hi1).add (hi1.const_mul _)).add (hi2.const_mul _)
    have hpt : ∀ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r ≤ maj t := by
      intro t
      have ht_pos : 0 ≤ Idele.moduleCharacter t ^ r :=
        Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      dsimp only [Thesis.Tate.centered, Thesis.Tate.diff, maj]
      rw [mul_assoc d d t]
      have hn1 := norm_sub_le (Thesis.thetaStar g t - Thesis.thetaStar g (d * t))
        ((Idele.moduleCharacter d : ℂ) *
          (Thesis.thetaStar g (d * t) - Thesis.thetaStar g (d * (d * t))))
      have hn2 := norm_sub_le (Thesis.thetaStar g t) (Thesis.thetaStar g (d * t))
      have hn3 := norm_sub_le (Thesis.thetaStar g (d * t)) (Thesis.thetaStar g (d * (d * t)))
      rw [norm_mul, Complex.norm_of_nonneg (Idele.moduleCharacter_pos d).le] at hn1
      have htot : ‖Thesis.thetaStar g t - 1 * Thesis.thetaStar g (d * t) -
          (Idele.moduleCharacter d : ℂ) *
            (Thesis.thetaStar g (d * t) - 1 * Thesis.thetaStar g (d * (d * t)))‖ ≤
          ‖Thesis.thetaStar g t‖ + ‖Thesis.thetaStar g (d * t)‖ +
            Idele.moduleCharacter d * ‖Thesis.thetaStar g (d * t)‖ +
            Idele.moduleCharacter d * ‖Thesis.thetaStar g (d * (d * t))‖ := by
        simp only [one_mul]
        nlinarith [(Idele.moduleCharacter_pos d).le]
      nlinarith
    have hc_int : Integrable
        (fun t : Idele F =>
          ‖Thesis.Tate.centered (Thesis.thetaStar g) d t‖ * Idele.moduleCharacter t ^ r)
        (Idele.classSlice F) := by
      have hi_c := integrable_zetaCentered hg (1 : SphericalGrossenchar F) d (r : ℂ)
      refine hi_c.norm.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist, Complex.ofReal_re]
    refine ⟨hc_int, (integral_mono hc_int hmaj_int hpt).trans ?_⟩
    let q0 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g t‖ * Idele.moduleCharacter t ^ r
    let q1 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g (d * t)‖ * Idele.moduleCharacter t ^ r
    let q2 : Idele F → ℝ := fun t => ‖Thesis.thetaStar g ((d * d) * t)‖ * Idele.moduleCharacter t ^ r
    have hm1 : Integrable (fun t => q0 t + q1 t) (Idele.classSlice F) := hi0.add hi1
    have hm2 : Integrable (fun t => Idele.moduleCharacter d * q1 t) (Idele.classSlice F) :=
      hi1.const_mul _
    have hm12 : Integrable (fun t => (q0 t + q1 t) + Idele.moduleCharacter d * q1 t)
        (Idele.classSlice F) := hm1.add hm2
    have hm3 : Integrable (fun t => Idele.moduleCharacter d * q2 t) (Idele.classSlice F) :=
      hi2.const_mul _
    have hint_eq : ∫ t, maj t ∂Idele.classSlice F =
        (∫ t, q0 t ∂Idele.classSlice F) +
        (∫ t, q1 t ∂Idele.classSlice F) +
        Idele.moduleCharacter d * (∫ t, q1 t ∂Idele.classSlice F) +
        Idele.moduleCharacter d * (∫ t, q2 t ∂Idele.classSlice F) := by
      change (∫ t, ((q0 t + q1 t) + Idele.moduleCharacter d * q1 t) +
        Idele.moduleCharacter d * q2 t ∂Idele.classSlice F) = _
      rw [integral_add hm12 hm3, integral_add hm1 hm2, integral_add hi0 hi1,
        integral_const_mul, integral_const_mul]
    rw [hint_eq]
    dsimp only [q0, q1, q2] at he1 he2 ⊢
    rw [he1, he2]
    linarith
  let M3 : ℝ := ∫ t : Idele F, ‖Thesis.thetaStar f t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
    ∂Idele.classSlice F
  let M4 : ℝ := ∫ t : Idele F, ‖Thesis.thetaStar (Thesis.hat f) t‖ * Idele.moduleCharacter t ^ (4 : ℝ)
    ∂Idele.classSlice F
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun t =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _)
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun t =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _)
  let C_zc : ℝ := 1 + 4 * M3 + 4 * Real.exp 8 * M4
  refine ⟨C_zc, by positivity, fun ψ {b} hb1 hbe {z} hzlo hzhi => ?_⟩
  have hr3 : (1 : ℝ) < 3 := by norm_num
  have hr4 : (1 : ℝ) < 4 := by norm_num
  obtain ⟨hi_pos_b, hle_pos_b⟩ := hcentered_r hf hr3 b
  obtain ⟨hi_hat_binv, hle_hat_binv⟩ := hcentered_r hf.hat hr4 b⁻¹
  have hpair := (hf.thetaStar_pair).centered b
  have hneg_eq :
      (fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))) =
      fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t⁻¹‖ *
          Idele.moduleCharacter t⁻¹ ^ (4 : ℝ) := by
    funext t
    have hp := hpair t
    simp only [add_zero] at hp
    rw [hp, norm_mul, norm_inv, Complex.norm_of_nonneg (Idele.moduleCharacter_pos t).le,
      map_inv Idele.moduleCharacter,
      Real.inv_rpow (Idele.moduleCharacter_pos t).le,
      show (4 : ℝ) = 1 + 3 by norm_num,
      Real.rpow_add (Idele.moduleCharacter_pos t), Real.rpow_one, mul_inv_rev,
      Real.rpow_neg (Idele.moduleCharacter_pos t).le]
    ring
  let G_hat_c : Idele F → ℂ := fun t =>
    ((‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
      Idele.moduleCharacter t ^ (4 : ℝ) : ℝ) : ℂ)
  have hp_hat : Idele.Periodic G_hat_c := by
    intro t x
    dsimp only [G_hat_c]
    have hper := periodic_centered_twist (Thesis.hat f) (1 : SphericalGrossenchar F) b⁻¹ (4 : ℂ) t x
    have hn := congrArg (fun w : ℂ => (‖w‖ : ℂ)) hper
    simpa [norm_mul, (1 : SphericalGrossenchar F).norm_zetaTwist] using hn
  have hi_neg_b : Integrable
      (fun t : Idele F =>
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ)))
      (Idele.classSlice F) := by
    rw [hneg_eq]
    have hc_inv : Integrable (fun t => G_hat_c (t⁻¹)) (Idele.classSlice F) :=
      hp_hat.invert.1.mpr hi_hat_binv.ofReal
    refine (Complex.reCLM.integrable_comp hc_inv).congr (Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_def, G_hat_c]
    rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hint_neg_eq :
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))
        ∂Idele.classSlice F) =
      ∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
          Idele.moduleCharacter t ^ (4 : ℝ) ∂Idele.classSlice F := by
    rw [hneg_eq]
    have hG0_int : Integrable G_hat_c (Idele.classSlice F) := hi_hat_binv.ofReal
    have hc_inv : Integrable (fun t => G_hat_c (t⁻¹)) (Idele.classSlice F) :=
      hp_hat.invert.1.mpr hG0_int
    have hre1 := Complex.reCLM.integral_comp_comm hc_inv
    have hre2 := Complex.reCLM.integral_comp_comm hG0_int
    have hce : Complex.reCLM (∫ t : Idele F, G_hat_c (t⁻¹) ∂Idele.classSlice F) =
        Complex.reCLM (∫ t : Idele F, G_hat_c t ∂Idele.classSlice F) :=
      congrArg Complex.reCLM hp_hat.invert.2
    rw [← hre1, ← hre2] at hce
    simpa only [Function.comp_def, G_hat_c, Complex.reCLM_apply, Complex.ofReal_re] using hce
  have hle_int : ‖zetaCentered f ψ b z‖ ≤
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
        ∂Idele.classSlice F) +
      (∫ t : Idele F,
        ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (-(3 : ℝ))
        ∂Idele.classSlice F) := by
    unfold zetaCentered
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_add hi_pos_b hi_neg_b]
    refine integral_mono (integrable_zetaCentered hf ψ b z).norm (hi_pos_b.add hi_neg_b) fun t => ?_
    dsimp only
    rw [norm_mul, ψ.norm_zetaTwist, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have htp : 0 ≤ Idele.moduleCharacter t := (Idele.moduleCharacter_pos t).le
    rcases le_total 1 (Idele.moduleCharacter t) with ht | ht
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le ht hzhi)
        (Real.rpow_nonneg htp _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg htp _)
        (Real.rpow_le_rpow_of_exponent_ge (Idele.moduleCharacter_pos t) ht hzlo)
  have hcoef1 : 1 + Idele.moduleCharacter b ^ (-(3 : ℝ)) +
      Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(3 : ℝ)) +
      Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(2 * (3 : ℝ))) ≤ 4 := by
    have h1 : Idele.moduleCharacter b ^ (-(3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    have h2 : Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(3 : ℝ)) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b)]
      rw [← Real.rpow_add (zero_lt_one.trans_le hb1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    have h3 : Idele.moduleCharacter b * Idele.moduleCharacter b ^ (-(2 * (3 : ℝ))) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b)]
      rw [← Real.rpow_add (zero_lt_one.trans_le hb1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    linarith
  have hcoef2 : 1 + Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) +
      Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) +
      Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(2 * (4 : ℝ))) ≤
      4 * Real.exp 8 := by
    have hbp : 0 < Idele.moduleCharacter b := zero_lt_one.trans_le hb1
    have hexp_ge : ∀ α : ℝ, 0 ≤ α → α ≤ 8 → Idele.moduleCharacter b ^ α ≤ Real.exp 8 := by
      intro α hα0 hα8
      calc
        Idele.moduleCharacter b ^ α ≤ (Real.exp 1) ^ α :=
          Real.rpow_le_rpow hbp.le hbe hα0
        _ = Real.exp α := by rw [← Real.exp_mul, one_mul]
        _ ≤ Real.exp 8 := Real.exp_le_exp.mpr hα8
    have h1 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
    have h2 : Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) ≤ Real.exp 8 := by
      rw [map_inv, Real.inv_rpow hbp.le, Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 4 (by norm_num) (by norm_num)
    have h3 : Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(4 : ℝ)) ≤ Real.exp 8 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b⁻¹)]
      rw [← Real.rpow_add (Idele.moduleCharacter_pos b⁻¹),
        map_inv, Real.inv_rpow hbp.le, show (1 : ℝ) + -4 = -3 by norm_num,
        Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 3 (by norm_num) (by norm_num)
    have h4 : Idele.moduleCharacter b⁻¹ * Idele.moduleCharacter b⁻¹ ^ (-(2 * (4 : ℝ))) ≤
        Real.exp 8 := by
      nth_rw 1 [← Real.rpow_one (Idele.moduleCharacter b⁻¹)]
      rw [← Real.rpow_add (Idele.moduleCharacter_pos b⁻¹),
        map_inv, Real.inv_rpow hbp.le, show (1 : ℝ) + -(2 * 4) = -7 by norm_num,
        Real.rpow_neg hbp.le, inv_inv]
      exact hexp_ge 7 (by norm_num) (by norm_num)
    linarith
  rw [hint_neg_eq] at hle_int
  have hb_M3 : (∫ t : Idele F,
      ‖Thesis.Tate.centered (Thesis.thetaStar f) b t‖ * Idele.moduleCharacter t ^ (3 : ℝ)
      ∂Idele.classSlice F) ≤ 4 * M3 :=
    hle_pos_b.trans (mul_le_mul_of_nonneg_right hcoef1 hM3_nn)
  have hb_M4 : (∫ t : Idele F,
      ‖Thesis.Tate.centered (Thesis.thetaStar (Thesis.hat f)) b⁻¹ t‖ *
        Idele.moduleCharacter t ^ (4 : ℝ) ∂Idele.classSlice F) ≤ 4 * Real.exp 8 * M4 :=
    hle_hat_binv.trans (mul_le_mul_of_nonneg_right hcoef2 hM4_nn)
  dsimp only [C_zc]
  linarith

/-- Choose one archimedean idele so that the Tate difference denominator stays away from zero at large ordinate. -/
lemma exists_single_inf_denom_ge_one (ψ : SphericalGrossenchar F)
    {z : ℂ} (him : ψ.archNorm + 4 ≤ |z.im|) :
    ∃ b : Idele F, Idele.moduleCharacter b ≠ 1 ∧
      1 ≤ Idele.moduleCharacter b ∧ Idele.moduleCharacter b ≤ Real.exp 1 ∧
      1 ≤ ‖ψ.denom b z‖ := by
  let w₀ : InfinitePlace F := Classical.arbitrary _
  let τ : ℝ := z.im + ψ.archFreq w₀
  have hτ_ge : 4 ≤ |τ| := by
    have h1 : |z.im| - |ψ.archFreq w₀| ≤ |z.im + ψ.archFreq w₀| := by
      have := abs_add_le (z.im + ψ.archFreq w₀) (-ψ.archFreq w₀)
      simpa using this
    linarith [ψ.abs_archFreq_le_archNorm w₀]
  have hτ_pos : 0 < |τ| := by linarith
  have hτ_ne : τ ≠ 0 := abs_pos.mp hτ_pos
  let c : ℝ := Real.pi / (2 * |τ|)
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  obtain ⟨zu, hzu⟩ := exists_moduleCharacter_eq_exp w₀ c
  let b : Idele F := Idele.single (.inf w₀) zu
  have hmc_b : Idele.moduleCharacter b = Real.exp c := by
    rw [Idele.moduleCharacter_single, hzu]
  have hmc_ne : Idele.moduleCharacter b ≠ 1 := by
    rw [hmc_b]; exact (Real.one_lt_exp_iff.mpr hc_pos).ne'
  refine ⟨b, hmc_ne, by rw [hmc_b]; exact Real.one_le_exp hc_pos.le,
    by rw [hmc_b]; exact Real.exp_le_exp.mpr hc_le1, ?_⟩
  have hfac_ge1 : ∀ s : ℂ, s.im = z.im → 1 ≤ ‖1 - ψ.zetaTwist s b⁻¹‖ := by
    intro s hs_im
    have hmc_z : ((Place.inf w₀).moduleCharacter zu : ℂ) ≠ 0 := by
      rw [hzu]; exact_mod_cast (Real.exp_pos c).ne'
    have htw : ψ.zetaTwist s b⁻¹ =
        Complex.exp (-(c : ℂ) * (s + Complex.I * (ψ.archFreq w₀ : ℂ))) := by
      rw [map_inv, zetaTwist_apply, ψ.apply_single_inf', Idele.moduleCharacter_single,
        ← Complex.cpow_add _ _ hmc_z, add_comm, ← Complex.cpow_neg,
        Complex.cpow_def_of_ne_zero hmc_z,
        ← Complex.ofReal_log ((Place.inf w₀).moduleCharacter_pos zu).le,
        hzu, Real.log_exp]
      congr 1; ring
    have hre_zero : (ψ.zetaTwist s b⁻¹).re = 0 := by
      rw [htw, Complex.exp_re]
      have him_arg : (-(c : ℂ) * (s + Complex.I * (ψ.archFreq w₀ : ℂ))).im = -(c * τ) := by
        simp [τ, hs_im]
      rw [him_arg, Real.cos_neg]
      rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
      · have : c * τ = -(Real.pi / 2) := by
          dsimp [c]; rw [abs_of_neg hneg]; field_simp
        rw [this, Real.cos_neg, Real.cos_pi_div_two]; simp
      · have : c * τ = Real.pi / 2 := by
          dsimp [c]; rw [abs_of_pos hpos]; field_simp
        rw [this, Real.cos_pi_div_two]; simp
    have h1 : (1 : ℝ) = (1 - ψ.zetaTwist s b⁻¹).re := by
      rw [Complex.sub_re, Complex.one_re, hre_zero, sub_zero]
    exact h1.le.trans (Complex.re_le_norm _)
  rw [denom, norm_mul]
  exact one_le_mul_of_one_le_of_one_le (hfac_ge1 z rfl) (hfac_ge1 (z - 1) (by simp))

end SphericalGrossenchar

end TruthMines.Core.NumberTheory.Arith
