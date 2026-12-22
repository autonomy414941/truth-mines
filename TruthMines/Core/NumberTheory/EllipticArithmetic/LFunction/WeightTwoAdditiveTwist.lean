module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularCurves.Gamma0Cusps
public import Mathlib.NumberTheory.ModularForms.LFunction
public import Mathlib.NumberTheory.ModularForms.NormTrace
import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.PrimeTwists
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Rational additive twists of weight-two cusp forms

A rational shift of a weight-two cusp form is a native Mathlib cusp form on
the conjugate arithmetic group. Its strict width is unchanged. The resulting
entire L-function agrees with the Fourier coefficient twist for `2 < s.re`.
The limit of the normalized holomorphic primitive on the
vertical ray at a rational point recovers the twisted central value, with
the strict width as the normalization factor (one at level Γ₀(N)).
For a determinant-one matrix with first cusp `a/c`, the completed function
has the classical functional equation with the slashed form at `-d/c`,
the square of `c`, and the weight-two sign.

The normalized primitive comes from a primitive of the divided difference
of Mathlib's cusp function on the open unit disk. This construction does
not assume a coefficient bound, modularity of an elliptic curve, or
existence of algebraically normalized periods.

For the relation of rational central L-values and periods, see Bettin and
Drappeau, *Limit laws for rational continued fractions and value distribution
of quantum modular forms*, §9.1, https://doi.org/10.1112/plms.12485.
For the additive functional equation, see Nordentoft, *Central values of
additive twists of cuspidal L-functions*, §3.3 and Proposition 3.3,
https://arxiv.org/abs/1812.08378.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter UpperHalfPlane Function.Periodic MeasureTheory Set Matrix.GeneralLinearGroup ConjAct
open Matrix.SpecialLinearGroup TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open scoped MatrixGroups UpperHalfPlane Topology Pointwise ModularForm

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

/-- A holomorphic primitive of `2 * π * I * f` tending to zero at infinity. -/
theorem exists_normalizedPrimitive (f : CuspForm Γ 2) :
    ∃ P : ℂ → ℂ, (∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ)) ∧
      Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0) := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hΓ : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f hΓ
  let F := cuspFunction h f
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hper (ModularFormClass.holo f)
      (ModularFormClass.bdd_at_infty f)
  have hF0 : F 0 = 0 := (CuspFormClass.zero_at_infty f).cuspFunction_apply_zero hh
  have hb : (Metric.ball (0 : ℂ) 1) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ zero_lt_one
  have hD : DifferentiableOn ℂ (dslope F 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope hb).mpr hF
  obtain ⟨G, hG0, hG⟩ := hD.isExactOn_ball.with_val_at 0 0
  refine ⟨fun z : ℂ ↦ (h : ℂ) * G (qParam h z), ?_, ?_⟩
  · intro z
    let q := qParam h (z : ℂ)
    have hq : q ≠ 0 := qParam_ne_zero _
    have hqb : q ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact Function.Periodic.norm_qParam_lt_one hh z.im_pos
    have hdiff : dslope F 0 q = f z / q := by
      rw [dslope_of_ne _ hq, slope_def_field, hF0, sub_zero, sub_zero]
      congr 1
      exact eq_cuspFunction z hh.ne' hper
    have hd : HasDerivAt (qParam h) (q * (twoPiI / (h : ℂ))) (z : ℂ) := by
      have hbase : HasDerivAt (fun x : ℂ ↦ twoPiI * x / (h : ℂ))
          (twoPiI / (h : ℂ)) (z : ℂ) := by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id' (z : ℂ)).const_mul twoPiI).div_const (h : ℂ)
      exact hbase.cexp
    have H := (((hG q hqb).comp (z : ℂ) hd).const_mul (h : ℂ))
    rw [hdiff] at H
    have he : (h : ℂ) * (f z / q * (q * (twoPiI / (h : ℂ)))) =
        twoPiI * f z := by
      field_simp [hq, Complex.ofReal_ne_zero.mpr hh.ne']
    rw [he] at H
    exact H
  · have ht : Tendsto G (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa only [hG0] using (hG 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto
    simpa only [mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (ht.comp (qParam_tendsto_atImInfty hh))

private theorem tendsto_vertical :
    Tendsto (fun t : ℝ ↦ ofComplex (Complex.I * (t : ℂ))) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [ofComplex_apply_of_im_pos, ht, ← coe_im]

/-- The normalized primitive evaluated radially at the cusp zero equals the
native, analytically continued modular-form L-function at its central point. -/
theorem tendsto_normalizedPrimitive_at_zero (f : CuspForm Γ 2) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPinf : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ P (Complex.I * (t : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 (ModularForm.L (by norm_num : (0 : ℤ) < 2) f 1)) := by
  let hk : (0 : ℤ) < 2 := by norm_num
  let F (t : ℝ) := f (ofComplex (Complex.I * (t : ℂ)))
  let d (t : ℝ) := -(2 * Real.pi : ℂ) * F t
  let V (t : ℝ) := P (Complex.I * (t : ℂ))
  have hM : HasMellin F 1 (ModularForm.Λ hk f 1) := (CuspForm.isStrongFEPair hk f).hasMellin 1
  have hFint : IntegrableOn F (Ioi 0) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using hM.1
  have hdint : IntegrableOn d (Ioi 0) := hFint.const_mul _
  have hMval : (∫ t in Ioi 0, F t) = ModularForm.Λ hk f 1 := by
    simpa only [mellin, sub_self, Complex.cpow_zero, one_smul] using hM.2
  have hLval : ModularForm.L hk f 1 = -(∫ t in Ioi 0, d t) := by
    rw [ModularForm.L, ← hMval, Complex.Gammaℂ_one]
    dsimp only [d]
    rw [integral_const_mul]
    field_simp
  have hVinf : Tendsto V atTop (𝓝 0) := by
    refine (hPinf.comp tendsto_vertical).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [V, ofComplex_apply_of_im_pos, ht]
  have hV' (t : ℝ) (ht : 0 < t) : HasDerivAt V (d t) t := by
    have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    have hc : ((ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ) =
        Complex.I * (t : ℂ) := congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)
    have H := hP (ofComplex (Complex.I * (t : ℂ)))
    rw [hc] at H
    have hI : HasDerivAt (fun x : ℂ ↦ Complex.I * x) Complex.I (t : ℂ) := by
      simpa only [mul_one] using (hasDerivAt_id' (t : ℂ)).const_mul Complex.I
    have hd : twoPiI * F t * Complex.I = d t := by
      dsimp only [d]
      calc
        2 * ↑Real.pi * Complex.I * F t * Complex.I =
            (2 * ↑Real.pi * F t) * Complex.I ^ 2 := by ring
        _ = -(2 * ↑Real.pi) * F t := by rw [Complex.I_sq]; ring
    have H' := ((H.comp (t : ℂ) hI).comp_ofReal)
    change HasDerivAt V (twoPiI * F t * Complex.I) t at H'
    rwa [hd] at H'
  have htail (t : ℝ) (ht : 0 < t) : (∫ s in Ioi t, d s) = -V t := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto
      (hV' t ht).continuousAt.continuousWithinAt
      (fun s hs ↦ hV' s (ht.trans hs)) (hdint.mono_set (Ioi_subset_Ioi ht.le)) hVinf
    simpa only [zero_sub] using this
  have hint : IntervalIntegrable d volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hdint.mono_set (fun _ h ↦ h.1))
  have hcont : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, d s)
      (𝓝[Icc (0 : ℝ) 1] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [uIcc_of_le zero_le_one, ContinuousWithinAt, intervalIntegral.integral_same] using
      (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc) 0 left_mem_uIcc
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      (show ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1] with t ha hb
    exact ⟨ha.le, hb.le⟩
  have hlt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (0 : ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem)
  rw [show ModularForm.L (by norm_num : (0 : ℤ) < 2) f 1 =
    -(∫ t in Ioi 0, d t) from hLval]
  have hz : Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, d s) - (∫ s in Ioi 0, d s))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∫ s in Ioi 0, d s))) := by
    simpa only [zero_sub] using (hcont.mono_left hlt).sub
      (tendsto_const_nhds (x := (∫ s in Ioi 0, d s)))
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hdint ht.le, htail t ht]
  ring

/-- The rational translation matrix, acting on the real upper half-plane. -/
def additiveMatrix (r : ℚ) : GL (Fin 2) ℝ :=
  (upperRightHom r).map (Rat.castHom ℝ)

private theorem additiveMatrix_eq (r : ℚ) :
    additiveMatrix r = upperRightHom (r : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [additiveMatrix, upperRightHom_apply]

/-- The arithmetic level after rational translation by `r`. -/
def additiveLevel (Γ : Subgroup (GL (Fin 2) ℝ)) (r : ℚ) :
    Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (additiveMatrix r)⁻¹ • Γ

instance additiveLevel_isArithmetic (r : ℚ) : (additiveLevel Γ r).IsArithmetic := by
  simpa only [additiveLevel, additiveMatrix, map_inv] using
    Subgroup.IsArithmetic.conj Γ (upperRightHom r)⁻¹

omit [Γ.IsArithmetic] in
theorem additiveLevel_strictPeriods (r : ℚ) :
    (additiveLevel Γ r).strictPeriods = Γ.strictPeriods := by
  ext x
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_strictPeriods_iff]
  rw [additiveLevel, map_inv, Γ.mem_inv_pointwise_smul_iff, toConjAct_smul]
  rw [additiveMatrix_eq, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  have h : (r : ℝ) + x + -(r : ℝ) = x := by ring
  rw [h]

theorem additiveLevel_strictWidth (r : ℚ) :
    (additiveLevel Γ r).strictWidthInfty = Γ.strictWidthInfty := by
  have hp := (additiveLevel Γ r).strictWidthInfty_pos
  have hq := Γ.strictWidthInfty_pos
  have he := additiveLevel_strictPeriods (Γ := Γ) r
  rw [(additiveLevel Γ r).strictPeriods_eq_zmultiples_strictWidthInfty,
    Γ.strictPeriods_eq_zmultiples_strictWidthInfty,
    AddSubgroup.zmultiples_eq_zmultiples_iff
      (not_isOfFinAddOrder_of_isAddTorsionFree hp.ne')] at he
  rcases he with h | h <;> linarith

private theorem additiveMatrix_eq_translation (r : ℚ) :
    additiveMatrix r = (translation (r : ℝ)).toGL := by
  rw [additiveMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translation, upperRightHom_apply] <;> rfl

private theorem additiveMatrix_det (r : ℚ) : (additiveMatrix r).det.val = 1 := by
  rw [additiveMatrix_eq_translation]
  exact (translation (r : ℝ)).property

private theorem additiveMatrix_smul (r : ℚ) (z : ℍ) :
    additiveMatrix r • z = (r : ℝ) +ᵥ z := by
  apply UpperHalfPlane.ext
  have h := slash_translation_apply (fun w : ℍ ↦ (w : ℂ)) 0 (r : ℝ) z
  rw [← additiveMatrix_eq_translation r] at h
  have hd : (additiveMatrix r : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := additiveMatrix_det r
  simpa [ModularForm.slash_def, UpperHalfPlane.σ, hd] using h

/-- The native cusp-form translate by a rational additive twist. -/
def additiveTranslate (f : CuspForm Γ 2) (r : ℚ) : CuspForm (additiveLevel Γ r) 2 :=
  CuspForm.translate f (additiveMatrix r)

omit [Γ.IsArithmetic] in
theorem additiveTranslate_apply (f : CuspForm Γ 2) (r : ℚ) (z : ℍ) :
    additiveTranslate f r z = f ((r : ℝ) +ᵥ z) := by
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] additiveMatrix r) z = _
  rw [additiveMatrix_eq_translation]
  exact slash_translation_apply f 2 (r : ℝ) z

private theorem qParam_add (h : ℝ) (x y : ℂ) :
    qParam h (x + y) = qParam h x * qParam h y := by
  simp only [qParam, ← Complex.exp_add]
  congr 1
  ring

theorem additiveTranslate_qExpansion_coeff (f : CuspForm Γ 2) (r : ℚ) (n : ℕ) :
    (qExpansion Γ.strictWidthInfty (additiveTranslate f r)).coeff n =
      (qExpansion Γ.strictWidthInfty f).coeff n * qParam Γ.strictWidthInfty (r : ℂ) ^ n := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hΓ : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have ht : h ∈ (additiveLevel Γ r).strictPeriods := by
    rwa [additiveLevel_strictPeriods]
  symm
  refine ModularFormClass.qExpansion_coeff_unique hh ht (f := additiveTranslate f r)
    (c := fun m ↦ (qExpansion h f).coeff m * qParam h (r : ℂ)^m) ?_ n
  intro z
  have hz := ModularForm.hasSum_qExpansion f hh hΓ ((r : ℝ) +ᵥ z)
  rw [additiveTranslate_apply]
  refine hz.congr_fun ?_
  intro m
  have hc : ((((r : ℝ) +ᵥ z : ℍ) : ℂ)) = (r : ℂ) + (z : ℂ) := by simp
  rw [hc, qParam_add, mul_pow, smul_eq_mul]
  ring

/-- The Mellin L-function of the native translated cusp form, normalized to
use the integer indices of the Fourier expansion at the original width. -/
def additiveL (f : CuspForm Γ 2) (r : ℚ) (s : ℂ) : ℂ :=
  (Γ.strictWidthInfty : ℂ) ^ (-s) *
    ModularForm.L (by norm_num : (0 : ℤ) < 2) (additiveTranslate f r) s

/-- The additive phase on each Fourier coefficient gives the continued
L-function on the half-plane `2 < re s`. -/
theorem hasSum_additiveL (f : CuspForm Γ 2) (r : ℚ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ (qExpansion Γ.strictWidthInfty f).coeff n *
      qParam Γ.strictWidthInfty (r : ℂ) ^ n / (n : ℂ) ^ s) (additiveL f r s) := by
  have H := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 2) (additiveTranslate f r)
    (s := s) (by
      convert hs using 1
      norm_num)
  rw [additiveLevel_strictWidth] at H
  simpa only [additiveTranslate_qExpansion_coeff, additiveL] using H

theorem differentiable_additiveL (f : CuspForm Γ 2) (r : ℚ) :
    Differentiable ℂ (additiveL f r) := by
  have hh : (Γ.strictWidthInfty : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'
  unfold additiveL
  fun_prop (disch := first | exact Or.inl hh | exact hh | norm_num)

/-- The radial limit at a rational point is the twisted central value
multiplied by the strict width at infinity. -/
theorem tendsto_normalizedPrimitive_at_rational (f : CuspForm Γ 2) (r : ℚ) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPinf : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ P ((r : ℂ) + Complex.I * (t : ℂ))) (𝓝[>] (0 : ℝ))
      (𝓝 ((Γ.strictWidthInfty : ℂ) * additiveL f r 1)) := by
  have hD (z : ℍ) :
      HasDerivAt (fun w : ℂ ↦ P ((r : ℂ) + w)) (twoPiI * additiveTranslate f r z) (z : ℂ) := by
    rw [additiveTranslate_apply]
    have hc : ((((r : ℝ) +ᵥ z : ℍ) : ℂ)) = (r : ℂ) + (z : ℂ) := by simp
    have hd := hP ((r : ℝ) +ᵥ z)
    rw [hc] at hd
    simpa only [Function.comp_def, id_eq, mul_one] using
      hd.comp (z : ℂ) ((hasDerivAt_id' (z : ℂ)).const_add (r : ℂ))
  have hT : Tendsto (fun z : ℍ ↦ (r : ℝ) +ᵥ z) atImInfty atImInfty := by
    simp only [← additiveMatrix_smul]
    exact tendsto_smul_atImInfty (by simp [additiveMatrix_eq, upperRightHom_apply])
  have hi : Tendsto (fun z : ℍ ↦ P ((r : ℂ) + (z : ℂ))) atImInfty (𝓝 0) := by
    refine (hPinf.comp hT).congr fun z ↦ ?_
    exact congrArg P (by simp)
  have hscale : (Γ.strictWidthInfty : ℂ) * additiveL f r 1 =
      ModularForm.L (by norm_num : (0 : ℤ) < 2) (additiveTranslate f r) 1 := by
    unfold additiveL
    rw [Complex.cpow_neg, Complex.cpow_one, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'), one_mul]
  rw [hscale]
  exact tendsto_normalizedPrimitive_at_zero (additiveTranslate f r) hD hi

/-- For Γ₀(N) the width is one, so the same normalized primitive gives
the central values of all rational additive twists without a width factor. -/
theorem exists_normalizedPrimitive_additiveL_Gamma0 (N : ℕ) [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) :
    ∃ P : ℂ → ℂ, (∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ)) ∧
      Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0) ∧
      ∀ r : ℚ, Tendsto (fun t : ℝ ↦ P ((r : ℂ) + Complex.I * (t : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (additiveL f r 1)) := by
  obtain ⟨P, hP, hi⟩ := exists_normalizedPrimitive f
  refine ⟨P, hP, hi, fun r ↦ ?_⟩
  simpa only [CongruenceSubgroup.strictWidthInfty_Gamma0, Complex.ofReal_one, one_mul] using
    tendsto_normalizedPrimitive_at_rational f r hP hi

/-- The conjugate arithmetic level of a rational matrix. -/
def rationalLevel (Γ : Subgroup (GL (Fin 2) ℝ)) (g : GL (Fin 2) ℚ) :
    Subgroup (GL (Fin 2) ℝ) :=
  toConjAct ((g.map (Rat.castHom ℝ))⁻¹) • Γ

instance rationalLevel_isArithmetic (g : GL (Fin 2) ℚ) : (rationalLevel Γ g).IsArithmetic := by
  simpa only [rationalLevel, map_inv] using Subgroup.IsArithmetic.conj Γ g⁻¹

/-- For an integral cusp coordinate, the rational conjugate level is
the existing real Γ₀(N) cusp coordinate. -/
theorem rationalLevel_gamma0CuspCoordinate (N : ℕ) (g : SL(2, ℤ)) :
    rationalLevel (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (mapGL ℚ g) =
      gamma0CuspCoordinate N g := by
  have hg : (mapGL ℚ g).map (Rat.castHom ℝ) = mapGL ℝ g :=
    Matrix.SpecialLinearGroup.map_mapGL (S := ℚ) (T := ℝ) g
  rw [rationalLevel, hg, gamma0CuspCoordinate, Subgroup.pointwise_smul_def]
  rfl

/-- The analytic coordinate has the integral Γ₀(N) cusp width. -/
theorem rationalLevel_gamma0Cusp_strictWidthInfty (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (rationalLevel (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (mapGL ℚ g)).strictWidthInfty =
      (gamma0CuspWidth N g : ℝ) := by
  rw [rationalLevel_gamma0CuspCoordinate, gamma0Cusp_strictWidthInfty]

/-- The Mathlib slash of a cusp form by a rational matrix. -/
def rationalTranslate (f : CuspForm Γ 2) (g : GL (Fin 2) ℚ) :
    CuspForm (rationalLevel Γ g) 2 :=
  CuspForm.translate f (g.map (Rat.castHom ℝ))

/-- The phased expansion of the slashed companion is measured using
the existing width of the integral cusp, not a separately chosen width. -/
theorem hasSum_additiveL_gamma0Cusp (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (r : ℚ) {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun n : ℕ ↦ (qExpansion (gamma0CuspWidth N g : ℝ)
        (rationalTranslate f (mapGL ℚ g))).coeff n *
      qParam (gamma0CuspWidth N g : ℝ) (r : ℂ) ^ n / (n : ℂ) ^ s)
      (additiveL (rationalTranslate f (mapGL ℚ g)) r s) := by
  simpa only [rationalLevel_gamma0Cusp_strictWidthInfty] using hasSum_additiveL
    (rationalTranslate f (mapGL ℚ g)) r hs

private def diagonalDilation (c : ℝ) (hc : c ≠ 0) : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![c⁻¹, 0; 0, c] (by simp [Matrix.det_fin_two, hc])

private theorem diagonalDilation_det (c : ℝ) (hc : c ≠ 0) :
    (diagonalDilation c hc).det.val = 1 := by
  rw [val_det_apply]
  simp [diagonalDilation, Matrix.det_fin_two, hc]

private theorem diagonalDilation_smul_axis (c : ℝ) (hc : c ≠ 0) (t : ℝ) (ht : 0 < t) :
    diagonalDilation c hc • ofComplex (Complex.I * (t : ℂ)) =
      ofComplex (Complex.I * ((1 / c^2 * t : ℝ) : ℂ)) := by
  apply UpperHalfPlane.ext
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  have him' : 0 < (Complex.I * ((1 / c^2 * t : ℝ) : ℂ)).im := by
    simpa only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul,
      one_mul, zero_add] using mul_pos (one_div_pos.mpr (sq_pos_of_ne_zero hc)) ht
  rw [coe_smul_of_det_pos (by rw [diagonalDilation_det]; norm_num),
    ofComplex_apply_of_im_pos him, ofComplex_apply_of_im_pos him']
  simp [num, denom, diagonalDilation]
  field_simp [Complex.ofReal_ne_zero.mpr hc]

private theorem additive_matrix_factorization (g : GL (Fin 2) ℚ)
    (hg : g.det.val = 1) (hc : g 1 0 ≠ 0) :
    additiveMatrix (g 0 0 / g 1 0) * (ModularGroup.S : GL (Fin 2) ℝ) =
      g.map (Rat.castHom ℝ) * additiveMatrix (-(g 1 1) / g 1 0) *
        diagonalDilation (g 1 0 : ℝ) (by exact_mod_cast hc) := by
  have hgQ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℚ) := by
    rwa [← Matrix.det_fin_two, ← val_det_apply]
  have hgR : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast hgQ
  have hcR : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hgc := congrArg (fun x : ℝ ↦ (g 1 0 : ℝ) * x) hgR
  have hS : ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -1; 1, 0] := by
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ModularGroup.S]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, hS]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, additiveMatrix_eq, diagonalDilation,
      upperRightHom_apply, Rat.cast_div, Rat.cast_neg] <;>
    field_simp [hcR]
  all_goals first
    | nlinarith only [hgR, hgc]
    | left; norm_num

private theorem slashDilation_axis (F : ℍ → ℂ) (c : ℝ) (hc : c ≠ 0) (t : ℝ) (ht : 0 < t) :
    (F ∣[(2 : ℤ)] diagonalDilation c hc) (ofComplex (Complex.I * (t : ℂ))) =
      ((1 / c^2 : ℝ) : ℂ) * F (ofComplex (Complex.I * ((1 / c^2 * t : ℝ) : ℂ))) := by
  rw [ModularForm.slash_def]
  dsimp only
  rw [diagonalDilation_smul_axis c hc t ht]
  simp [UpperHalfPlane.σ, UpperHalfPlane.denom, diagonalDilation, hc,
    zpow_neg, Complex.ofReal_pow, mul_comm]

/-- The completed rational additive twist at `a/c` is related to the
twist of the slashed cusp form at `-d/c`. The factor is the square of
the lower-left entry to the exponent `s - 1`, with the weight-two sign. -/
theorem completed_additiveL_functionalEquation (f : CuspForm Γ 2)
    (g : GL (Fin 2) ℚ) (hg : g.det.val = 1) (hc : g 1 0 ≠ 0) (s : ℂ) :
    ModularForm.Λ (by norm_num : (0 : ℤ) < 2) (additiveTranslate f (g 0 0 / g 1 0)) (2 - s) =
      -((((g 1 0 : ℝ)^2 : ℝ) : ℂ) ^ (s - 1)) *
        ModularForm.Λ (by norm_num : (0 : ℤ) < 2)
          (additiveTranslate (rationalTranslate f g) (-(g 1 1) / g 1 0)) s := by
  let k : (0 : ℤ) < 2 := by norm_num
  let F := additiveTranslate f (g 0 0 / g 1 0)
  let G := additiveTranslate (rationalTranslate f g) (-(g 1 1) / g 1 0)
  let c : ℝ := g 1 0
  have hcnz : c ≠ 0 := by
    change (g 1 0 : ℝ) ≠ 0
    exact_mod_cast hc
  let C := c^2
  let A := 1 / C
  have hC : 0 < C := sq_pos_of_ne_zero hcnz
  have hA : 0 < A := one_div_pos.mpr hC
  let FR (t : ℝ) :=
    ((F : ℍ → ℂ) ∣[(2 : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ)) (ofComplex (Complex.I * (t : ℂ)))
  let GR (t : ℝ) := G (ofComplex (Complex.I * (t : ℂ)))
  have hFR (t : ℝ) (ht : t ∈ Ioi 0) : FR t = (A : ℂ) * GR (A * t) := by
    change (((f : ℍ → ℂ) ∣[(2 : ℤ)] additiveMatrix (g 0 0 / g 1 0)) ∣[(2 : ℤ)]
      (ModularGroup.S : GL (Fin 2) ℝ)) (ofComplex (Complex.I * (t : ℂ))) = _
    rw [← SlashAction.slash_mul, additive_matrix_factorization g hg hc,
      SlashAction.slash_mul, SlashAction.slash_mul]
    exact slashDilation_axis (G : ℍ → ℂ) c hcnz t ht
  have heq := (ModularForm.weakFEPair k F).functional_equation s
  change ModularForm.Λ k F (2-s) =
    Complex.I ^ (2 : ℤ) • (ModularForm.weakFEPair k F).symm.Λ s at heq
  rw [(CuspForm.isStrongFEPair k F).symm_Λ_eq] at heq
  change ModularForm.Λ k F (2-s) = Complex.I ^ (2 : ℤ) • mellin FR s at heq
  rw [show Complex.I ^ (2 : ℤ) = -1 by simp [Complex.I_sq]] at heq
  have hm : mellin FR s = mellin (fun t : ℝ ↦ (A : ℂ) * GR (A * t)) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hFR t ht]
  have hm' : mellin (fun t : ℝ ↦ (A : ℂ) * GR (A * t)) s =
      (A : ℂ) * mellin (fun t : ℝ ↦ GR (A * t)) s := by
    simpa only [smul_eq_mul] using mellin_const_smul (fun t : ℝ ↦ GR (A * t)) s (A : ℂ)
  have hpow : (A : ℂ)^(-s) = (C : ℂ)^s := by
    change (((1 / C : ℝ) : ℂ) ^ (-s)) = _
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg zero_le_one hC.le, Complex.ofReal_one,
      Complex.one_cpow, one_div, Complex.cpow_neg, inv_inv]
  have hn : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hCpow : (C : ℂ)^(s - 1) = (C : ℂ)^s * (C : ℂ)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hn, Complex.cpow_neg, Complex.cpow_one]
  change ModularForm.Λ k F (2-s) = -((C : ℂ)^(s-1)) * ModularForm.Λ k G s
  rw [heq, hm, hm', mellin_comp_mul_left GR s hA, hpow, hCpow]
  rw [CuspForm.Λ_eq_mellin k G]
  change (-1 : ℂ) * ((A : ℂ) * ((C : ℂ)^s * mellin GR s)) =
    -((C : ℂ)^s * (C : ℂ)⁻¹) * mellin GR s
  have hAC : (A : ℂ) = (C : ℂ)⁻¹ := by simp [A]
  rw [hAC]
  ring

end TruthMines.Core.NumberTheory.EllipticArithmetic.WeightTwoAdditiveTwist
