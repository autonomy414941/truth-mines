module

public import TruthMines.UniversalBsdRegulatorAndPeriods.UniversalRegulatorAndHeightTranscendence
public import TruthMines.NumberFieldBsdRegulatorAndPeriods.AdelicGl2AndMultiEmbeddingHeisenberg

/-!
# Base Period–`π` Independence, `ℚ(i, ω₃)` Galois Closures, and CM Weierstrass Automorphisms

Provides the base period and CM endomorphism infrastructure for multi-place transcendence of
Birch–Swinnerton-Dyer regulators and canonical heights on sextic-twist (`j = 0`) and quartic-twist
(`j = 1728`) elliptic curves over arbitrary number fields:

1. **Section 1 (`RealPeriodPiIndependence`)**:
   Establishes `AlgebraicIndependent ℚ ![realPeriod W, Real.pi]` for every elliptic curve
   `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`, including rank-`0` curves) by combining
   `exists_positive_quadratic_twist_nonTorsion` and `algebraicIndependent_realPeriod_pi_bsdRegulator`
   with exact quadratic-twist period scaling `(realPeriod E)² = D · (realPeriod E_D)²` (`D > 0`).
2. **Section 2 (`GaloisClosureWithIAndOmega3`)**:
   Embeds any algebraic number field `K` (`[Field K] [NumberField K]`) into a finite Galois
   extension `L : IntermediateField ℚ ℂ` (`[NumberField L] [IsGalois ℚ L]`) containing both `I`
   and `ω₃ = (-1 + I · √3) / 2` (`ω₃² + ω₃ + 1 = 0`).
3. **Section 3 (`UnifiedCmAutomorphisms`)**:
   Constructs the unified degree-`1` `VariableChange` group automorphisms `cmEndoEquiv` (`[ω₃]` on
   `y² = x³ + B` for `j = 0`, `[i]` on `y² = x³ + A x` for `j = 1728`), proves their quadratic
   characteristic equation `cmEndo² - t_tr · cmEndo + 1 = 0` (`t_tr ∈ {-1, 0}`) on all affine
   points, and establishes `GK L`-equivariance on `qbar`-points.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial MvPolynomial MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
open NumberField TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods
open TruthMines.NumberFieldBsdRegulatorAndPeriods
open scoped Matrix BigOperators Polynomial

namespace TruthMines.CmNumberFieldBsdRegulator

/-! ## Section 1: Universal `(realPeriod W, π)` Algebraic Independence Across All `W / ℚ` -/

section RealPeriodPiIndependence

private lemma poly_even_odd_decomp {R : Type*} [CommRing R] (P : Polynomial R) :
    ∃ Pe Po : Polynomial R,
      P = Pe.comp (Polynomial.X ^ 2) + Polynomial.X * Po.comp (Polynomial.X ^ 2) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨Pe₁, Po₁, h₁⟩ := ih₁
    obtain ⟨Pe₂, Po₂, h₂⟩ := ih₂
    refine ⟨Pe₁ + Pe₂, Po₁ + Po₂, ?_⟩
    rw [h₁, h₂, Polynomial.add_comp, Polynomial.add_comp]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨Polynomial.monomial k a, 0, ?_⟩
      rw [Polynomial.zero_comp, mul_zero, add_zero, Polynomial.monomial_comp,
        ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
    · refine ⟨0, Polynomial.monomial k a, ?_⟩
      rw [Polynomial.zero_comp, zero_add, Polynomial.monomial_comp, ← pow_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      ring

private theorem algebraicIndependent_of_sq_rat_mul_pi
    {x y : ℝ} {q : ℚ} (hq : q ≠ 0) (hsq : x ^ 2 = (q : ℝ) * y ^ 2)
    (hy : AlgebraicIndependent ℚ ![y, Real.pi]) :
    AlgebraicIndependent ℚ ![x, Real.pi] := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro f hf
  let R := MvPolynomial (Fin 1) ℚ
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial R := MvPolynomial.finSuccEquiv ℚ 1
  let P : Polynomial R := e f
  suffices hP0 : P = 0 by
    exact e.injective (hP0.trans (map_zero e).symm)
  let evR : R →+* ℝ := (MvPolynomial.aeval (![Real.pi] : Fin 1 → ℝ)).toRingHom
  have hev_spec : ∀ (z : ℝ) (Q : Polynomial R),
      Polynomial.eval z (Q.map evR) = MvPolynomial.aeval (![z, Real.pi] : Fin 2 → ℝ) (e.symm Q) := by
    intro z Q
    let lhsHom : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ :=
      { toRingHom := (Polynomial.evalRingHom z).comp
          ((Polynomial.mapRingHom evR).comp e.toAlgHom.toRingHom)
        commutes' := fun r ↦ by
          change Polynomial.eval z (Polynomial.map evR (e (algebraMap ℚ _ r))) = algebraMap ℚ ℝ r
          rw [e.commutes]
          change Polynomial.eval z (Polynomial.map evR (Polynomial.C (MvPolynomial.C r))) = _
          rw [Polynomial.map_C, Polynomial.eval_C]
          exact (MvPolynomial.aeval (![Real.pi] : Fin 1 → ℝ)).commutes r }
    have hhom : lhsHom = MvPolynomial.aeval (![z, Real.pi] : Fin 2 → ℝ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change Polynomial.eval z (Polynomial.map evR (e (MvPolynomial.X 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.aeval_X]
        rfl
      · change Polynomial.eval z (Polynomial.map evR (e (MvPolynomial.X 1))) = _
        change Polynomial.eval z (Polynomial.map evR (e (MvPolynomial.X (0 : Fin 1).succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C]
        dsimp [evR]
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rfl
    simpa [lhsHom, e.apply_symm_apply] using DFunLike.congr_fun hhom (e.symm Q)
  have hP_at_x : Polynomial.eval x (P.map evR) = 0 := by
    have h1 := hev_spec x P
    rw [e.symm_apply_apply] at h1
    exact h1.trans hf
  obtain ⟨Pe, Po, hP_decomp⟩ := poly_even_odd_decomp P
  let P_neg : Polynomial R := Pe.comp (Polynomial.X ^ 2) - Polynomial.X * Po.comp (Polynomial.X ^ 2)
  let Q_norm : Polynomial R := Pe ^ 2 - Polynomial.X * Po ^ 2
  have hQ_comp : Q_norm.comp (Polynomial.X ^ 2) = P * P_neg := by
    dsimp only [Q_norm, P_neg]
    rw [hP_decomp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hQ_at_x2 : Polynomial.eval (x ^ 2) (Q_norm.map evR) = 0 := by
    have h1 : (Q_norm.comp (Polynomial.X ^ 2)).map evR =
        (Q_norm.map evR).comp (Polynomial.X ^ 2) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    have h2 : Polynomial.eval x ((Q_norm.comp (Polynomial.X ^ 2)).map evR) = 0 := by
      rw [hQ_comp, Polynomial.map_mul, Polynomial.eval_mul, hP_at_x, zero_mul]
    rw [h1, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at h2
    exact h2
  let c_q : R := MvPolynomial.C q
  let Q_y : Polynomial R := Q_norm.comp (Polynomial.C c_q * Polynomial.X ^ 2)
  have hQy_at_y : Polynomial.eval y (Q_y.map evR) = 0 := by
    dsimp only [Q_y]
    have h1 : (Q_norm.comp (Polynomial.C c_q * Polynomial.X ^ 2)).map evR =
        (Q_norm.map evR).comp (Polynomial.C (evR c_q) * Polynomial.X ^ 2) := by
      rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
    have hc_ev : evR c_q = (q : ℝ) := MvPolynomial.aeval_C _ q
    rw [h1, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, hc_ev,
      Polynomial.eval_pow, Polynomial.eval_X, ← hsq]
    exact hQ_at_x2
  have hQy_zero : Q_y = 0 := by
    have hsymm0 : e.symm Q_y = 0 := hy (e.symm Q_y) ((hev_spec y Q_y).symm.trans hQy_at_y)
    simpa using congrArg e hsymm0
  have hQ_norm_zero : Q_norm = 0 := by
    have hc_ne0 : c_q ≠ 0 := by
      intro h0
      have hq0 : MvPolynomial.aeval (0 : Fin 1 → ℚ) c_q = 0 := by rw [h0, map_zero]
      rw [MvPolynomial.aeval_C] at hq0
      exact hq (Rat.cast_eq_zero.mp hq0)
    refine Polynomial.ext fun k ↦ ?_
    rw [Polynomial.coeff_zero]
    have hcoeff_2k : Q_y.coeff (2 * k) = Q_norm.coeff k * c_q ^ k := by
      dsimp only [Q_y]
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hterm : ∀ n : ℕ,
          (Polynomial.C (Q_norm.coeff n) * (Polynomial.C c_q * Polynomial.X ^ 2) ^ n).coeff (2 * k) =
            if n = k then Q_norm.coeff k * c_q ^ k else 0 := by
        intro n
        have hpow : (Polynomial.C c_q * Polynomial.X ^ 2) ^ n =
            Polynomial.monomial (2 * n) (c_q ^ n) := by
          rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
        rw [← Polynomial.smul_eq_C_mul, hpow, Polynomial.smul_monomial, smul_eq_mul,
          Polynomial.coeff_monomial]
        by_cases hnk : n = k
        · subst hnk; simp
        · have h2 : 2 * n ≠ 2 * k := by omega
          simp [hnk, h2]
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
      by_cases hk : k ∈ Q_norm.support
      · rw [Finset.sum_ite_eq' Q_norm.support k, ite_eq_left hk]
      · rw [Finset.sum_ite_eq' Q_norm.support k, ite_eq_right hk,
          Polynomial.notMem_support_iff.mp hk, zero_mul]
    have h0 : Q_y.coeff (2 * k) = 0 := by rw [hQy_zero, Polynomial.coeff_zero]
    rw [hcoeff_2k] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero k hc_ne0)
  have hprod0 : P * P_neg = 0 := by rw [← hQ_comp, hQ_norm_zero, Polynomial.zero_comp]
  rcases mul_eq_zero.mp hprod0 with hP0 | hPneg0
  · exact hP0
  · have hnx2 : (-Polynomial.X : Polynomial R) ^ 2 = Polynomial.X ^ 2 := by ring
    have hneg_comp : P_neg.comp (-Polynomial.X) = P := by
      dsimp only [P_neg]
      rw [hP_decomp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, hnx2]
      ring
    rw [← hneg_comp, hPneg0, Polynomial.zero_comp]

private theorem realPeriod_quadraticTwist_sq (A B : ℤ) {D : ℤ} (hD : 0 < D) :
    (realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ))) ^ 2 =
      ((D : ℚ) : ℝ) *
        (realPeriod (shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ))) ^ 2 := by
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  set d_r : ℝ := (D : ℝ)
  have hd_pos : 0 < d_r := Int.cast_pos.mpr hD
  have hd3_pos : 0 < d_r ^ 3 := pow_pos hd_pos 3
  have hcub : ∀ x : ℝ, realCubic E_D (d_r * x) = d_r ^ 3 * realCubic E x := by
    intro x
    unfold realCubic
    dsimp [E, E_D, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    push_cast
    ring
  let f : ℝ → ℝ := fun x ↦ d_r * x
  have hf_inj : Set.InjOn f (realPosLocus E) := by
    intro x₁ _ x₂ _ h
    exact mul_left_cancel₀ hd_pos.ne' h
  have hf_deriv : ∀ x ∈ realPosLocus E, HasDerivWithinAt f d_r (realPosLocus E) x := by
    intro x _
    have hd : HasDerivAt f (d_r * 1) x := (hasDerivAt_id x).const_mul d_r
    rw [mul_one] at hd
    exact hd.hasDerivWithinAt
  have himg : f '' realPosLocus E = realPosLocus E_D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 < realCubic E_D (d_r * x)
      rw [hcub x]
      exact mul_pos hd3_pos hx
    · intro hy
      refine ⟨y / d_r, ?_, mul_div_cancel₀ y hd_pos.ne'⟩
      change 0 < realCubic E (y / d_r)
      have hy' : 0 < d_r ^ 3 * realCubic E (y / d_r) := by
        rw [← hcub (y / d_r), mul_div_cancel₀ y hd_pos.ne']
        exact hy
      exact pos_of_mul_pos_right hy' hd3_pos.le
  have hchg : realPeriod E_D =
      ∫ x in realPosLocus E, |d_r| • (2 / Real.sqrt (realCubic E_D (f x))) := by
    unfold realPeriod
    rw [← himg]
    exact MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_realPosLocus E) hf_deriv hf_inj
      (fun y ↦ 2 / Real.sqrt (realCubic E_D y))
  have hsqrt_d3 : Real.sqrt (d_r ^ 3) = d_r * Real.sqrt d_r := by
    have h1 : d_r ^ 3 = d_r ^ 2 * d_r := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg d_r), Real.sqrt_sq hd_pos.le]
  have hint_eq :
      (∫ x in realPosLocus E, |d_r| • (2 / Real.sqrt (realCubic E_D (f x)))) =
        (Real.sqrt d_r)⁻¹ * realPeriod E := by
    unfold realPeriod
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_realPosLocus E) fun x _ ↦ ?_
    dsimp only [f, smul_eq_mul]
    rw [abs_of_pos hd_pos, hcub x, Real.sqrt_mul hd3_pos.le, hsqrt_d3]
    have hsd_ne : Real.sqrt d_r ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hd_pos.ne', hsd_ne]
  rw [hchg, hint_eq]
  push_cast
  have hsd_ne : Real.sqrt d_r ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  calc (realPeriod E) ^ 2
      = (Real.sqrt d_r) ^ 2 * ((Real.sqrt d_r)⁻¹ * realPeriod E) ^ 2 := by
          field_simp [hsd_ne]
    _ = d_r * ((Real.sqrt d_r)⁻¹ * realPeriod E) ^ 2 := by
          rw [Real.sq_sqrt hd_pos.le]

private theorem linearIndependent_fin_one_of_not_tors
    {A : Type*} [AddCommGroup A] {P : A} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → A) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
  by_contra hg0
  have hnsmul : (g 0).natAbs • P = 0 := by
    rcases Int.natAbs_eq (g 0) with hpos | hneg
    · have h1 : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
      simpa [natCast_zsmul] using h1
    · have h1 : -(((g 0).natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hg
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)

/-- Internal base step establishing `AlgebraicIndependent ℚ ![realPeriod W, Real.pi]` for every
elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`, including rank-`0` and non-CM curves,
extending Chudnovsky's classical CM period–`π` theorem via a positive rank-`≥ 1` quadratic twist,
projection of `algebraicIndependent_realPeriod_pi_bsdRegulator`, and quadratic-twist `realPeriod`
rescaling). -/
theorem algebraicIndependent_realPeriod_pi
    (W : WeierstrassCurve ℚ) [hEll : W.IsElliptic] :
    AlgebraicIndependent ℚ ![realPeriod W, Real.pi] := by
  let C₀ : VariableChange ℚ := shortIntegralChange W
  let A : ℤ := shortIntegralA W
  let B : ℤ := shortIntegralB W
  let E : WeierstrassCurve ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq₀ : C₀ • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
    apply E.isUnit_Δ.ne_zero
    dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -16 * hq0
  obtain ⟨D, hD_pos, hED_ell, P_D, hPD_inf⟩ :=
    exists_positive_quadratic_twist_nonTorsion A B hΔ_ne0
  let E_D := shortWeierstrassCurve ((A * D ^ 2 : ℤ) : ℚ) ((B * D ^ 3 : ℤ) : ℚ)
  let _ : E_D.IsElliptic := hED_ell
  have hAI_3 :=
    algebraicIndependent_realPeriod_pi_bsdRegulator E_D Nat.one_pos
      (linearIndependent_fin_one_of_not_tors hPD_inf)
  let emb2 : Fin 2 → Fin 3 := ![0, 1]
  have hemb2_inj : Function.Injective emb2 := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | cases h
  have hAI_ED : AlgebraicIndependent ℚ ![realPeriod E_D, Real.pi] := by
    have hc := hAI_3.comp emb2 hemb2_inj
    have heq : (![realPeriod E_D, Real.pi, bsdRegulator E_D ![P_D]] ∘ emb2) =
        ![realPeriod E_D, Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hc
  have hD_rat_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  have hAI_E : AlgebraicIndependent ℚ ![realPeriod E, Real.pi] :=
    algebraicIndependent_of_sq_rat_mul_pi hD_rat_ne (realPeriod_quadraticTwist_sq A B hD_pos) hAI_ED
  have hper_scale : realPeriod E = |((C₀.u : ℚ) : ℝ)| * realPeriod W := by
    rw [← hEq₀, realPeriod_variableChange]
  have hu_ne : (C₀.u : ℚ) ≠ 0 := Units.ne_zero C₀.u
  let c_vec : Fin 2 → ℚ := ![|(C₀.u : ℚ)|⁻¹, 1]
  have hc_vec : ∀ i : Fin 2, c_vec i ≠ 0 := by
    intro i; fin_cases i
    · exact inv_ne_zero (abs_ne_zero.mpr hu_ne)
    · exact one_ne_zero
  have hscaled := algebraicIndependent_scale_rat hAI_E c_vec hc_vec
  have htarget :
      (fun i : Fin 2 ↦ (c_vec i : ℝ) * ![realPeriod E, Real.pi] i) =
        ![realPeriod W, Real.pi] := by
    ext i; fin_cases i
    · dsimp [c_vec]
      rw [hper_scale, Rat.cast_inv, Rat.cast_abs, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hu_ne)), one_mul]
    · simp [c_vec]
  rwa [htarget] at hscaled

end RealPeriodPiIndependence

/-! ## Section 2: Galois Closure Containing Both `I` and `ω₃` -/

section GaloisClosureWithIAndOmega3

/-- Embeds any algebraic number field `K` (`[Field K] [NumberField K]`) into a finite Galois
number field `L : IntermediateField ℚ ℂ` (`[NumberField L] [IsGalois ℚ L]`) containing both `I`
and a primitive cube root of unity `ω₃ : L` (`ω₃ ^ 2 + ω₃ + 1 = 0`). -/
theorem exists_galois_closure_with_I_and_omega3 (K : Type*) [Field K] [NumberField K] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : IsGalois ℚ L),
      I ∈ L ∧ (∃ ω₃ : L, ω₃ ^ 2 + ω₃ + 1 = 0) ∧ Nonempty (K →ₐ[ℚ] L) := by
  obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
  let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
  let _ : FiniteDimensional ℚ φ_K.fieldRange := e_K.toLinearEquiv.finiteDimensional
  let s3_C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs3_sq_C : s3_C ^ 2 = 3 := by
    dsimp [s3_C]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3_int : IsIntegral ℚ s3_C := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 3, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 3 two_ne_zero
    · simp [hs3_sq_C]
  let F_s3 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({s3_C} : Set ℂ)
  let _ : FiniteDimensional ℚ F_s3 := IntermediateField.adjoin.finiteDimensional hs3_int
  let K_ext : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ F_s3
  let _ : NumberField K_ext := ⟨⟩
  obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨ι_ext⟩⟩ := exists_galois_closure_with_I K_ext
  let _ : NumberField L := hL_nf
  let _ : IsGalois ℚ L := hL_gal
  have hs3_mem : s3_C ∈ K_ext :=
    (@le_sup_right (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_s3)
      (IntermediateField.mem_adjoin_simple_self ℚ s3_C)
  let s3_L : L := ι_ext ⟨s3_C, hs3_mem⟩
  have hs3_sq_L : s3_L ^ 2 = 3 := by
    dsimp [s3_L]
    rw [← map_pow]
    have hsq_ext : (⟨s3_C, hs3_mem⟩ : K_ext) ^ 2 = 3 := Subtype.ext hs3_sq_C
    rw [hsq_ext, map_ofNat]
  let i_L : L := ⟨I, hI_L⟩
  have hi_sq_L : i_L ^ 2 = -1 := Subtype.ext Complex.I_sq
  let ω₃ : L := (-1 + i_L * s3_L) / 2
  have hω₃_quad : ω₃ ^ 2 + ω₃ + 1 = 0 := by
    dsimp only [ω₃]
    have h2 : (2 : L) ≠ 0 := two_ne_zero
    field_simp [h2]
    linear_combination hi_sq_L * (s3_L ^ 2) - hs3_sq_L
  let ι_KL : K →ₐ[ℚ] L :=
    ι_ext.comp ((IntermediateField.inclusion le_sup_left).comp e_K.toAlgHom)
  exact ⟨L, hL_nf, hL_gal, hI_L, ⟨ω₃, hω₃_quad⟩, ⟨ι_KL⟩⟩

end GaloisClosureWithIAndOmega3

/-! ## Section 3: Unified Degree-`1` CM Automorphisms on `j = 0` and `j = 1728` Models -/

section UnifiedCmAutomorphisms

/-- Trace `t_tr ∈ {-1, 0}` of the canonical CM generator `ζ` (`ω₃` with `t_tr = -1` when
`isJ0 = true`; `i` with `t_tr = 0` when `isJ0 = false`), so `ζ² - t_tr · ζ + 1 = 0`. -/
def cmTrace (isJ0 : Bool) : ℤ :=
  if isJ0 then -1 else 0

/-- Short Weierstrass coefficient condition (`A = 0` for `j = 0`, `B = 0` for `j = 1728`). -/
def cmShortCond (isJ0 : Bool) (A B : ℤ) : Prop :=
  if isJ0 then A = 0 else B = 0

/-- Selects `ω₃` when `isJ0 = true` and `⟨I, hI_L⟩` when `isJ0 = false`. -/
def cmZeta (isJ0 : Bool) {L : IntermediateField ℚ ℂ} (hI_L : I ∈ L) (ω₃ : L) : L :=
  if isJ0 then ω₃ else ⟨I, hI_L⟩

theorem cmZeta_quad (isJ0 : Bool) {L : IntermediateField ℚ ℂ} (hI_L : I ∈ L)
    {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0) :
    (cmZeta isJ0 hI_L ω₃) ^ 2 - (cmTrace isJ0 : L) * cmZeta isJ0 hI_L ω₃ + 1 = 0 := by
  cases isJ0
  · apply Subtype.ext
    simp [cmZeta, cmTrace, Complex.I_sq]
  · dsimp [cmZeta, cmTrace]
    linear_combination hω₃

theorem cmGen_ne_zero {F : Type*} [Field F] (isJ0 : Bool) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0) : ζ ≠ 0 := by
  rintro rfl
  simp at hζ

/-- Scaling unit `u` of the CM `VariableChange`: `ω₃²` (`u² = ω₃, u³ = 1`) for `j = 0`, and
`-i` (`u² = -1, u³ = i`) for `j = 1728`. -/
def cmVarUnit {F : Type*} [Field F] (isJ0 : Bool) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0) : Fˣ :=
  if isJ0 then
    Units.mk0 (ζ ^ 2) (pow_ne_zero 2 (cmGen_ne_zero isJ0 hζ))
  else
    Units.mk0 (-ζ) (neg_ne_zero.mpr (cmGen_ne_zero isJ0 hζ))

/-- Weierstrass `VariableChange` realizing `[ω₃](x, y) = (ω₃ x, y)` (`isJ0 = true`) and
`[i](x, y) = (-x, i y)` (`isJ0 = false`). -/
def cmVarChange {F : Type*} [Field F] (isJ0 : Bool) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0) : VariableChange F :=
  ⟨cmVarUnit isJ0 hζ, 0, 0, 0⟩

theorem cmVarChange_smul_eq {F : Type*} [Field F] (isJ0 : Bool) {A B : ℤ}
    (hAB : cmShortCond isJ0 A B) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0) :
    cmVarChange isJ0 hζ • shortWeierstrassCurve (A : F) (B : F) =
      shortWeierstrassCurve (A : F) (B : F) := by
  cases isJ0
  · have hB0 : B = 0 := hAB
    dsimp [cmTrace] at hζ
    have hu_inv : (↑((cmVarChange false hζ).u⁻¹) : F) = (-ζ)⁻¹ := by
      rw [Units.val_inv_eq_inv_val]; rfl
    have hu4 : ((-ζ)⁻¹ : F) ^ 4 = 1 := by
      have h4 : (-ζ) ^ 4 = (1 : F) := by
        linear_combination (ζ ^ 2 - 1) * hζ
      rw [inv_pow, h4, inv_one]
    ext
    · rw [variableChange_a₁, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₂, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₃, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₄, hu_inv]
      dsimp [cmVarChange, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      rw [hu4]; ring
    · rw [variableChange_a₆, hu_inv]
      dsimp [cmVarChange, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      rw [hB0]; simp
  · have hA0 : A = 0 := hAB
    dsimp [cmTrace] at hζ
    have hu_inv : (↑((cmVarChange true hζ).u⁻¹) : F) = (ζ ^ 2)⁻¹ := by
      rw [Units.val_inv_eq_inv_val]; rfl
    have hu6 : ((ζ ^ 2)⁻¹ : F) ^ 6 = 1 := by
      have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
      have h12 : (ζ ^ 2) ^ 6 = (1 : F) := by
        calc (ζ ^ 2) ^ 6 = (ζ ^ 3) ^ 4 := by ring
          _ = 1 := by rw [h3, one_pow]
      rw [inv_pow, h12, inv_one]
    ext
    · rw [variableChange_a₁, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₂, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₃, hu_inv]; simp [cmVarChange, shortWeierstrassCurve]
    · rw [variableChange_a₄, hu_inv]
      dsimp [cmVarChange, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      rw [hA0]; simp
    · rw [variableChange_a₆, hu_inv]
      dsimp [cmVarChange, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      rw [hu6]; ring

def pointEquivOfEqCurve {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

theorem pointEquivOfEqCurve_some {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (x y : F)
    (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    pointEquivOfEqCurve h (Point.some x y hns₁) = Point.some x y hns₂ := by
  subst h; rfl

/-- Additive group automorphism `[ζ]` on `shortWeierstrassCurve (A : F) (B : F)` (`[ω₃]` when
`isJ0 = true` and `A = 0`; `[i]` when `isJ0 = false` and `B = 0`). -/
def cmEndoEquiv {F : Type*} [Field F] [DecidableEq F] (isJ0 : Bool) {A B : ℤ}
    (hAB : cmShortCond isJ0 A B) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0) :
    (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point ≃+
      (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point :=
  (pointEquivOfEqCurve (cmVarChange_smul_eq isJ0 hAB hζ).symm).trans
    (variableChangePointEquiv (cmVarChange isJ0 hζ) (shortWeierstrassCurve (A : F) (B : F)))

theorem cmEndoEquiv_some_x_y {F : Type*} [Field F] [DecidableEq F] (isJ0 : Bool) {A B : ℤ}
    (hAB : cmShortCond isJ0 A B) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0)
    (x y : F) (hns : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Nonsingular x y) :
    ∃ hns',
      cmEndoEquiv isJ0 hAB hζ (Point.some x y hns) =
        Point.some (if isJ0 then ζ * x else -x) (if isJ0 then y else ζ * y) hns' := by
  let W := shortWeierstrassCurve (A : F) (B : F)
  let C := cmVarChange isJ0 hζ
  have hsmul : C • W = W := cmVarChange_smul_eq isJ0 hAB hζ
  have hnsC : (C • W).toAffine.Nonsingular x y := hsmul.symm ▸ hns
  have hns_img : W.toAffine.Nonsingular (variableChangeX C x) (variableChangeY C x y) :=
    (variableChange_nonsingular_iff C W x y).mp hnsC
  have happly : cmEndoEquiv isJ0 hAB hζ (Point.some x y hns) =
      Point.some (variableChangeX C x) (variableChangeY C x y) hns_img := by
    dsimp [cmEndoEquiv]
    rw [pointEquivOfEqCurve_some hsmul.symm x y hns hnsC]
    rfl
  have hx_eq : variableChangeX C x = (if isJ0 then ζ * x else -x) := by
    cases isJ0
    · dsimp [cmTrace] at hζ
      dsimp [variableChangeX, C, cmVarChange, cmVarUnit]
      linear_combination x * hζ
    · dsimp [cmTrace] at hζ
      dsimp [variableChangeX, C, cmVarChange, cmVarUnit]
      linear_combination (ζ ^ 2 - ζ) * x * hζ
  have hy_eq : variableChangeY C x y = (if isJ0 then y else ζ * y) := by
    cases isJ0
    · dsimp [cmTrace] at hζ
      dsimp [variableChangeY, C, cmVarChange, cmVarUnit]
      linear_combination (-ζ * y) * hζ
    · dsimp [cmTrace] at hζ
      dsimp [variableChangeY, C, cmVarChange, cmVarUnit]
      linear_combination (ζ ^ 4 - ζ ^ 3 + ζ - 1) * y * hζ
  refine ⟨hx_eq ▸ hy_eq ▸ hns_img, ?_⟩
  rw [happly]
  congr 1

/-- Quadratic characteristic relation `[ζ]² P - t_tr • [ζ] P + P = 0` on all affine points
(`t_tr = -1`, `[ω₃]² P + [ω₃] P + P = 0` for `j = 0`; `t_tr = 0`, `[i]² P + P = 0` for `j = 1728`). -/
theorem cmEndoEquiv_quad {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (isJ0 : Bool) {A B : ℤ}
    [hEll : (shortWeierstrassCurve (A : F) (B : F)).IsElliptic]
    (hAB : cmShortCond isJ0 A B) {ζ : F}
    (hζ : ζ ^ 2 - (cmTrace isJ0 : F) * ζ + 1 = 0)
    (P : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point) :
    let φ := cmEndoEquiv isJ0 hAB hζ
    φ (φ P) - cmTrace isJ0 • φ P + P = 0 := by
  dsimp only
  cases P with
  | zero =>
    change (cmEndoEquiv isJ0 hAB hζ) ((cmEndoEquiv isJ0 hAB hζ) 0) -
      cmTrace isJ0 • (cmEndoEquiv isJ0 hAB hζ) 0 + 0 = 0
    rw [map_zero, map_zero, smul_zero, sub_zero, add_zero]
  | some x y hns =>
    obtain ⟨hns₁, hφ₁⟩ := cmEndoEquiv_some_x_y isJ0 hAB hζ x y hns
    obtain ⟨hns₂, hφ₂⟩ := cmEndoEquiv_some_x_y isJ0 hAB hζ
      (if isJ0 then ζ * x else -x) (if isJ0 then y else ζ * y) hns₁
    rw [hφ₁, hφ₂]
    cases isJ0
    · -- `isJ0 = false` (`j = 1728`, `cmTrace = 0`, `ζ² + 1 = 0`): `(-(-x), ζ (ζ y)) = (x, -y) = -P`
      dsimp [cmTrace] at hζ ⊢
      rw [zero_zsmul, sub_zero]
      have hneg : Point.some (- -x) (ζ * (ζ * y)) hns₂ = -(Point.some x y hns) := by
        rw [Point.neg_some hns]
        congr 1
        · ring
        · dsimp [WeierstrassCurve.Affine.negY, shortWeierstrassCurve]
          linear_combination y * hζ
      rw [hneg, neg_add_cancel]
    · -- `isJ0 = true` (`j = 0`, `cmTrace = -1`, `ζ² + ζ + 1 = 0`, `A = 0`):
      have hA0 : A = 0 := hAB
      dsimp [cmTrace] at hζ ⊢
      rw [neg_one_zsmul, sub_neg_eq_add]
      have heq_xy : y ^ 2 = x ^ 3 + (B : F) := by
        have heq := (WeierstrassCurve.Affine.nonsingular_iff' x y).mp hns |>.1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        dsimp [shortWeierstrassCurve] at heq
        rw [hA0] at heq
        linear_combination heq
      have hB_ne0 : (B : F) ≠ 0 := by
        intro hB0
        apply hEll.1.ne_zero
        dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        rw [hA0, hB0]
        ring
      by_cases hx0 : x = 0
      · subst hx0
        have hy_ne0 : y ≠ 0 := by
          intro hy0
          rw [hy0] at heq_xy
          norm_num at heq_xy
          exact hB_ne0 heq_xy.symm
        have hp1 : Point.some (ζ * 0) y hns₁ = Point.some 0 y hns := by
          congr 1; ring
        have hp2 : Point.some (ζ * (ζ * 0)) y hns₂ = Point.some 0 y hns := by
          congr 1; ring
        rw [hp1, hp2]
        have hYne : y ≠ (shortWeierstrassCurve (A : F) (B : F)).toAffine.negY 0 y := by
          dsimp [WeierstrassCurve.Affine.negY, shortWeierstrassCurve]
          intro h; apply hy_ne0
          have h2 : (2 : F) * y = 0 := by linear_combination h
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        have h2P : Point.some 0 y hns + Point.some 0 y hns = -(Point.some 0 y hns) := by
          rw [Point.add_self_of_Y_ne hYne, Point.neg_some hns]
          have hsl : (shortWeierstrassCurve (A : F) (B : F)).toAffine.slope 0 0 y y = 0 := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne]
            dsimp [shortWeierstrassCurve]
            rw [hA0]; simp
          congr 1
          · rw [WeierstrassCurve.Affine.addX, hsl]
            dsimp [shortWeierstrassCurve]; ring
          · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hsl]
            dsimp [shortWeierstrassCurve]; ring
        rw [h2P, neg_add_cancel]
      · have hζ_ne0 : ζ ≠ 0 := cmGen_ne_zero true (by simpa [cmTrace] using hζ)
        have hζ_ne1 : ζ ≠ 1 := by
          rintro rfl
          have h3 : (3 : F) = 0 := by linear_combination hζ
          exact (Nat.cast_ne_zero.mpr (by decide : (3 : ℕ) ≠ 0)) h3
        have hXne : ζ * (ζ * x) ≠ ζ * x := by
          intro h
          have hsub : ζ * (ζ - 1) * x = 0 := by linear_combination h
          exact mul_ne_zero (mul_ne_zero hζ_ne0 (sub_ne_zero.mpr hζ_ne1)) hx0 hsub
        have h12 : Point.some (ζ * (ζ * x)) y hns₂ + Point.some (ζ * x) y hns₁ =
            -(Point.some x y hns) := by
          rw [Point.add_of_X_ne hXne, Point.neg_some hns]
          have hsl : (shortWeierstrassCurve (A : F) (B : F)).toAffine.slope
              (ζ * (ζ * x)) (ζ * x) y y = 0 := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hXne, sub_self, zero_div]
          congr 1
          · rw [WeierstrassCurve.Affine.addX, hsl]
            dsimp [shortWeierstrassCurve]
            linear_combination -x * hζ
          · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hsl]
            dsimp [shortWeierstrassCurve]
            ring
        rw [h12, neg_add_cancel]

end UnifiedCmAutomorphisms

end TruthMines.CmNumberFieldBsdRegulator

end
