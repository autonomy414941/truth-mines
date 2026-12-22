module

public import TruthMines.CyclicCubicTwoPartBsd.X024ModularFormAndPeriod
public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion
public import TruthMines.CyclicCubicTwoPartBsd.CyclicCubicClassGroupAndKummerUnits
public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Character Twists of `f₂₄`, Sign-Free Vandermonde Cubic Trace, and `CyclicCubicField p` Artin `L`-Factorizations

Constructs the `Γ₁(24 r²)` additive-shift and Dirichlet-character-twisted weight-`2` cusp forms attached
to `x024CuspForm ∈ S₂(Γ₀(24))`, evaluates the prime quadratic, prime cubic, and composite sextic Gauss
sums (including `gaussSum (quadTwistChar q) ZMod.stdAddChar = √q` for `q ∈ {5, 29, 53, 101}`), proves
the characteristic-odd sign-free Vandermonde cubic extension trace identity `a_E = a_F³ - 3 ℓ a_F`, and
establishes the complete `ArithmeticFunction` Euler-product / Dirichlet-convolution and `LSeries`
factorizations for `x024Twist q`, `x024Curve.baseChange (CyclicCubicField p)`, and
`(x024Twist q).baseChange (CyclicCubicField p)` together with their entire Hasse–Weil `L`-continuations
and central `s = 1` real-part period-sum formulas.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter Function MeasureTheory Set Polynomial WeierstrassCurve NumberField
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups CongruenceSubgroup ModularForm Pointwise

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: `Γ₁(24 r²)` Additive-Shift Cusp Forms `shiftX024CuspForm` and Shifted Periods `phiCusp` -/

section ShiftCuspFormsAndPeriods

instance instHasDetOneGamma1GL (N : ℕ) : Subgroup.HasDetOne (gamma1GL N) where
  det_eq {g} hg := by
    rcases hg with ⟨γ, _, rfl⟩
    simp

theorem one_mem_strictPeriods_gamma0GL (N : ℕ) :
    (1 : ℝ) ∈ (gamma0GL N).strictPeriods := by
  simp [gamma0GL, AddSubgroup.mem_zmultiples]

theorem one_mem_strictPeriods_gamma1GL (N : ℕ) :
    (1 : ℝ) ∈ (gamma1GL N).strictPeriods := by
  simp [gamma1GL, AddSubgroup.mem_zmultiples]

/-- Upper-triangular shift matrix `!![1, b / r; 0, 1] ∈ GL₂(ℝ)` with determinant `1`. -/
def shiftGL (b : ℤ) (r : ℕ) : GL (Fin 2) ℝ where
  val := !![(1 : ℝ), (b : ℝ) / (r : ℝ); (0 : ℝ), (1 : ℝ)]
  inv := !![(1 : ℝ), -((b : ℝ) / (r : ℝ)); (0 : ℝ), (1 : ℝ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem shiftGL_det (b : ℤ) (r : ℕ) : (shiftGL b r).det = 1 := by
  ext
  change Matrix.det !![(1 : ℝ), (b : ℝ) / (r : ℝ); (0 : ℝ), (1 : ℝ)] = 1
  simp [Matrix.det_fin_two]

@[simp]
theorem shiftGL_inv (b : ℤ) (r : ℕ) : (shiftGL b r)⁻¹ = shiftGL (-b) r := by
  ext i j
  change (shiftGL b r).inv i j = (shiftGL (-b) r).val i j
  fin_cases i <;> fin_cases j <;> simp [shiftGL, neg_div]

theorem shiftGL_denom (b : ℤ) (r : ℕ) (z : ℂ) :
    UpperHalfPlane.denom (shiftGL b r) z = 1 := by
  simp [UpperHalfPlane.denom, shiftGL]

theorem shiftGL_smul_coe (b : ℤ) (r : ℕ) (τ : ℍ) :
    ((shiftGL b r • τ : ℍ) : ℂ) = (τ : ℂ) + ((b : ℝ) / (r : ℝ) : ℝ) := by
  have hdet : (0 : ℝ) < (shiftGL b r).det.val := by
    rw [shiftGL_det]; exact zero_lt_one
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, shiftGL_denom, div_one]
  simp [UpperHalfPlane.num, shiftGL, Complex.ofReal_div]

theorem slash_two_shiftGL_apply (f : ℍ → ℂ) (b : ℤ) (r : ℕ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] shiftGL b r) τ = f (shiftGL b r • τ) := by
  have hdet : (shiftGL b r).det.val = 1 := by
    rw [shiftGL_det]; rfl
  have hpos : (0 : ℝ) < (shiftGL b r).det.val := by
    rw [hdet]; exact zero_lt_one
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hpos, ContinuousAlgEquiv.refl_apply,
    hdet, abs_one, shiftGL_denom]
  simp

/-- Level compatibility `Γ₁(24 r²) ≤ (shiftGL b r)⁻¹ • Γ₀(24)` inside `GL₂(ℝ)` for `0 < r`. -/
theorem gamma1GL_le_conj_shiftGL (b : ℤ) {r : ℕ} (hr : 0 < r) :
    gamma1GL (24 * r ^ 2) ≤ ConjAct.toConjAct (shiftGL b r)⁻¹ • gamma0GL 24 := by
  rintro g ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  have hγ' : γ ∈ CongruenceSubgroup.Gamma1 (24 * r ^ 2) := hγ
  rw [CongruenceSubgroup.Gamma1_mem] at hγ'
  rcases hγ' with ⟨hA1, hD1, hC0⟩
  let A : ℤ := γ 0 0
  let B : ℤ := γ 0 1
  let C : ℤ := γ 1 0
  let D : ℤ := γ 1 1
  have hC_dvd : ((24 * r ^ 2 : ℕ) : ℤ) ∣ C := by
    rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨k, hk⟩ := hC_dvd
  have hDA_zmod : ((D - A : ℤ) : ZMod (24 * r ^ 2)) = 0 := by
    push_cast
    rw [hD1, hA1, sub_self]
  have hDA_dvd_full : ((24 * r ^ 2 : ℕ) : ℤ) ∣ (D - A) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hDA_zmod
  have hr_dvd_full : (r : ℤ) ∣ ((24 * r ^ 2 : ℕ) : ℤ) :=
    ⟨24 * (r : ℤ), by push_cast; ring⟩
  obtain ⟨m, hm⟩ := dvd_trans hr_dvd_full hDA_dvd_full
  have hdetγ : A * D - B * C = 1 := by
    have hd := γ.prop
    rw [Matrix.det_fin_two] at hd
    exact hd
  let M' : Matrix (Fin 2) (Fin 2) ℤ :=
    !![A + 24 * b * (r : ℤ) * k, B + b * m - 24 * b ^ 2 * k;
       C, D - 24 * b * (r : ℤ) * k]
  have hdet' : M'.det = 1 := by
    dsimp [M']
    rw [Matrix.det_fin_two]
    have hC_eq : C = 24 * (r : ℤ) ^ 2 * k := by push_cast at hk; linarith
    have hD_eq : D = A + (r : ℤ) * m := by linarith
    calc (A + 24 * b * (r : ℤ) * k) * (D - 24 * b * (r : ℤ) * k) -
          (B + b * m - 24 * b ^ 2 * k) * C
        = (A * D - B * C) + 24 * b * (r : ℤ) * k * (D - A - (r : ℤ) * m) -
            b * k * (24 * b * (C - 24 * (r : ℤ) ^ 2 * k)) := by
              rw [hC_eq, hD_eq]; ring
      _ = 1 := by
          rw [hdetγ]
          have h1 : D - A - (r : ℤ) * m = 0 := by linarith
          have h2 : C - 24 * (r : ℤ) ^ 2 * k = 0 := by linarith
          rw [h1, h2]; ring
  let γ' : SL(2, ℤ) := ⟨M', hdet'⟩
  have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 24 := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change (C : ZMod 24) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(r : ℤ) ^ 2 * k, ?_⟩
    push_cast at hk ⊢
    linarith
  refine ⟨γ', hγ'_mem, ?_⟩
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hC_real : (C : ℝ) = 24 * (r : ℝ) ^ 2 * (k : ℝ) := by
    have : C = 24 * (r : ℤ) ^ 2 * k := by push_cast at hk; linarith
    exact_mod_cast this
  have hDA_real : (D : ℝ) - (A : ℝ) = (r : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hmapGL : ∀ (g₀ : SL(2, ℤ)) (i₀ j₀ : Fin 2),
      (Matrix.SpecialLinearGroup.mapGL ℝ g₀).val i₀ j₀ = (g₀ i₀ j₀ : ℝ) :=
    fun _ _ _ ↦ rfl
  ext i j
  change (Matrix.SpecialLinearGroup.mapGL ℝ γ').val i j =
    (shiftGL b r * Matrix.SpecialLinearGroup.mapGL ℝ γ * (shiftGL b r)⁻¹).val i j
  rw [shiftGL_inv, hmapGL]
  fin_cases i <;> fin_cases j
  · change ((A + 24 * b * (r : ℤ) * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((A + 24 * b * (r : ℤ) * k : ℤ) : ℝ) =
      ((1 : ℝ) * (A : ℝ) + ((b : ℝ) / (r : ℝ)) * (C : ℝ)) * 1 +
      ((1 : ℝ) * (B : ℝ) + ((b : ℝ) / (r : ℝ)) * (D : ℝ)) * 0
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    ring
  · change ((B + b * m - 24 * b ^ 2 * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((B + b * m - 24 * b ^ 2 * k : ℤ) : ℝ) =
      ((1 : ℝ) * (A : ℝ) + ((b : ℝ) / (r : ℝ)) * (C : ℝ)) * (((-b : ℤ) : ℝ) / (r : ℝ)) +
      ((1 : ℝ) * (B : ℝ) + ((b : ℝ) / (r : ℝ)) * (D : ℝ)) * 1
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    linear_combination -(b : ℝ) * hDA_real
  · change (C : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change (C : ℝ) = ((0 : ℝ) * (A : ℝ) + (1 : ℝ) * (C : ℝ)) * 1 +
      ((0 : ℝ) * (B : ℝ) + (1 : ℝ) * (D : ℝ)) * 0
    ring
  · change ((D - 24 * b * (r : ℤ) * k : ℤ) : ℝ) = _
    simp only [Units.val_mul, shiftGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmapGL]
    change ((D - 24 * b * (r : ℤ) * k : ℤ) : ℝ) =
      ((0 : ℝ) * (A : ℝ) + (1 : ℝ) * (C : ℝ)) * (((-b : ℤ) : ℝ) / (r : ℝ)) +
      ((0 : ℝ) * (B : ℝ) + (1 : ℝ) * (D : ℝ)) * 1
    push_cast
    rw [hC_real]
    field_simp [hr_ne]
    ring

/-- The additive-shift cusp form `τ ↦ x024CuspForm (τ + b / r)` in `S₂(Γ₁(24 r²))`. -/
def shiftX024CuspForm (b : ℤ) (r : ℕ) (hr : 0 < r) :
    CuspForm (gamma1GL (24 * r ^ 2)) 2 :=
  CuspForm.restrict (gamma1GL_le_conj_shiftGL b hr) (CuspForm.translate x024CuspForm (shiftGL b r))

theorem shiftX024CuspForm_apply (b : ℤ) (r : ℕ) (hr : 0 < r) (τ : ℍ) :
    shiftX024CuspForm b r hr τ = x024CuspForm (shiftGL b r • τ) := by
  change ((x024CuspForm : ℍ → ℂ) ∣[(2 : ℤ)] shiftGL b r) τ = _
  exact slash_two_shiftGL_apply x024CuspForm b r τ

/-- `q`-expansion coefficients of `shiftX024CuspForm b r hr`:
`(qExpansion 1 (shiftX024CuspForm b r hr)).coeff n = stdAddChar ((n * b : ℤ) : ZMod r) * x024An n`. -/
theorem qExpansion_shiftX024CuspForm_coeff (b : ℤ) (r : ℕ) [NeZero r] (hr : 0 < r) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (shiftX024CuspForm b r hr)).coeff n =
      ZMod.stdAddChar ((n * b : ℤ) : ZMod r) * (x024An n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique
    (c := fun m : ℕ ↦ ZMod.stdAddChar (((m : ℤ) * b : ℤ) : ZMod r) * (x024An m : ℂ))
    zero_lt_one (one_mem_strictPeriods_gamma1GL (24 * r ^ 2)) (f := shiftX024CuspForm b r hr)
    (fun τ ↦ ?_) n
  rw [shiftX024CuspForm_apply]
  have hsum := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) (shiftGL b r • τ)
  refine hsum.congr_fun fun m ↦ ?_
  rw [qExpansion_x024CuspForm_coeff m, smul_eq_mul]
  have hqparam :
      Function.Periodic.qParam 1 ((shiftGL b r • τ : ℍ) : ℂ) ^ m =
        ZMod.stdAddChar (((m : ℤ) * b : ℤ) : ZMod r) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    have hcoe := shiftGL_smul_coe b r τ
    rw [ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam, hcoe]
    simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hqparam]
  ring

/-- `1`-periodicity of `x024CuspForm`: `x024CuspForm ⟨z + k, hz⟩ = x024CuspForm ⟨z, hz⟩` for `k : ℤ`. -/
theorem x024CuspForm_periodic_int (τ : ℍ) (k : ℤ) :
    x024CuspForm (shiftGL k 1 • τ) = x024CuspForm τ := by
  have hper : Function.Periodic ((x024CuspForm : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex x024CuspForm (one_mem_strictPeriods_gamma0GL 24)
  have h1 : ((x024CuspForm : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ((τ : ℂ) + (k : ℂ)) =
      ((x024CuspForm : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
    simpa using hper.int_mul k (τ : ℂ)
  have him1 : 0 < ((τ : ℂ) + (k : ℂ)).im := by
    simpa using τ.im_pos
  have hshift_eq : shiftGL k 1 • τ = ⟨(τ : ℂ) + (k : ℂ), him1⟩ := by
    ext
    rw [shiftGL_smul_coe]
    simp
  rw [hshift_eq]
  simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him1,
    UpperHalfPlane.ofComplex_apply τ] using h1

/-- Reflection symmetry `x024CuspForm (-star τ) = star (x024CuspForm τ)` from integer Fourier
coefficients `x024An n ∈ ℤ`. -/
theorem x024CuspForm_neg_conj (τ : ℍ) :
    have him : 0 < (-star (τ : ℂ)).im := by simpa using τ.im_pos
    x024CuspForm ⟨-star (τ : ℂ), him⟩ = star (x024CuspForm τ) := by
  intro him
  let τ' : ℍ := ⟨-star (τ : ℂ), him⟩
  have hsum := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) τ
  have hsum_star :
      HasSum (fun m : ℕ ↦ (starRingEnd ℂ) ((UpperHalfPlane.qExpansion 1 x024CuspForm).coeff m *
        Function.Periodic.qParam 1 τ ^ m)) (star (x024CuspForm τ)) := by
    simpa [Complex.star_def] using Complex.conjCLE.toContinuousLinearMap.hasSum hsum
  have hsum' := ModularForm.hasSum_qExpansion (f := x024CuspForm) zero_lt_one
    (one_mem_strictPeriods_gamma0GL 24) τ'
  refine hsum'.unique (hsum_star.congr_fun fun m ↦ ?_)
  rw [qExpansion_x024CuspForm_coeff m, map_mul, map_intCast, map_pow]
  have hqp : Function.Periodic.qParam 1 (τ' : ℂ) =
      (starRingEnd ℂ) (Function.Periodic.qParam 1 (τ : ℂ)) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    have hτ'_coe : (τ' : ℂ) = -star (τ : ℂ) := rfl
    rw [hτ'_coe, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat]
  rw [hqp]

/-- Shifted cuspidal period `Φ_cusp(b / r) := L(shiftX024CuspForm b r, 1) = 2π ∫_0^∞ f₂₄(b/r + i u) du`. -/
def phiCusp (b : ℤ) (r : ℕ) (hr : 0 < r) : ℂ :=
  letI : NeZero (24 * r ^ 2) := ⟨by positivity⟩
  modularHasseWeilLGamma1 (24 * r ^ 2) (shiftX024CuspForm b r hr) 1

theorem phiCusp_eq_period_integral (b : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp b r hr =
      (2 * (Real.pi : ℂ)) *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))) := by
  have : NeZero (24 * r ^ 2) := ⟨by positivity⟩
  unfold phiCusp
  rw [modularHasseWeilLGamma1_one_eq_period_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  exact shiftX024CuspForm_apply b r hr _

theorem phiCusp_zero (r : ℕ) (hr : 0 < r) :
    phiCusp 0 r hr = modularHasseWeilL 24 x024CuspForm 1 := by
  rw [phiCusp_eq_period_integral, modularHasseWeilL_one_eq_period_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  congr 1
  ext
  rw [shiftGL_smul_coe]
  simp

theorem phiCusp_periodic (b k : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp (b + k * (r : ℤ)) r hr = phiCusp b r hr := by
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [phiCusp_eq_period_integral, phiCusp_eq_period_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hsmul :
      shiftGL (b + k * (r : ℤ)) r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)) =
        shiftGL k 1 • (shiftGL b r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))) := by
    ext
    rw [shiftGL_smul_coe, shiftGL_smul_coe, shiftGL_smul_coe]
    push_cast
    field_simp [hr_ne]
    ring
  rw [hsmul, x024CuspForm_periodic_int]

theorem phiCusp_mod (b : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp (b % (r : ℤ)) r hr = phiCusp b r hr := by
  conv_rhs => rw [← Int.emod_add_mul_ediv b (r : ℤ), mul_comm (r : ℤ) (b / (r : ℤ))]
  exact (phiCusp_periodic (b % (r : ℤ)) (b / (r : ℤ)) r hr).symm

theorem phiCusp_neg (b : ℤ) (r : ℕ) (hr : 0 < r) :
    phiCusp (-b) r hr = star (phiCusp b r hr) := by
  have : NeZero (24 * r ^ 2) := ⟨by positivity⟩
  rw [phiCusp_eq_period_integral, phiCusp_eq_period_integral, star_mul]
  have h2pi : star (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by simp
  rw [h2pi, mul_comm _ (2 * (Real.pi : ℂ))]
  congr 1
  have hcomm :
      star (∫ u : ℝ in Set.Ioi (0 : ℝ),
        x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        star (x024CuspForm (shiftGL b r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) := by
    simp only [Complex.star_def]
    exact integral_conj.symm
  rw [hcomm]
  refine MeasureTheory.setIntegral_congr_fun (E := ℂ) measurableSet_Ioi fun u hu ↦ ?_
  simp only [Set.mem_Ioi] at hu
  let τ : ℍ := shiftGL b r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))
  have him_u : 0 < (Complex.I * (u : ℂ)).im := by simp [hu]
  have hτ_coe : (τ : ℂ) = Complex.I * (u : ℂ) + ((b : ℝ) / (r : ℝ) : ℝ) := by
    dsimp [τ]
    rw [shiftGL_smul_coe, UpperHalfPlane.ofComplex_apply_of_im_pos him_u]
  have him_neg : 0 < (-star (τ : ℂ)).im := by simpa using τ.im_pos
  have hneg_eq :
      shiftGL (-b) r • UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)) =
        ⟨-star (τ : ℂ), him_neg⟩ := by
    ext
    rw [shiftGL_smul_coe, UpperHalfPlane.ofComplex_apply_of_im_pos him_u]
    change Complex.I * (u : ℂ) + (((-b : ℤ) : ℝ) / (r : ℝ) : ℝ) = -star (τ : ℂ)
    rw [hτ_coe]
    simp [neg_div, add_comm]
  rw [hneg_eq]
  exact x024CuspForm_neg_conj τ

/-- For any even `ℂ`-valued function `Φ : ZMod r → ℂ` (`Φ 0 = 0`, `∀ x, Φ (-x) = Φ x`),
`∑ a : ZMod r, Φ a * phiCusp a.val r hr = ∑ a : ZMod r, Φ a * ((phiCusp a.val r hr).re : ℂ)`. -/
theorem sum_even_mul_phiCusp_eq_re {r : ℕ} [NeZero r] (hr : 0 < r)
    (Φ : ZMod r → ℂ) (h0 : Φ 0 = 0) (heven : ∀ x : ZMod r, Φ (-x) = Φ x) :
    (∑ a : ZMod r, Φ a * phiCusp (a.val : ℤ) r hr) =
      ∑ a : ZMod r, Φ a * ((phiCusp (a.val : ℤ) r hr).re : ℂ) := by
  have hneg_sum :
      (∑ a : ZMod r, Φ a * phiCusp (a.val : ℤ) r hr) =
        ∑ a : ZMod r, Φ a * star (phiCusp (a.val : ℤ) r hr) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod r))
      (fun a ↦ Φ a * phiCusp (a.val : ℤ) r hr)
      (fun a ↦ Φ a * star (phiCusp (a.val : ℤ) r hr)) fun a ↦ ?_
    dsimp [Equiv.neg]
    by_cases ha0 : a = 0
    · subst ha0; simp [h0]
    · have hΦ : Φ (-a) = Φ a := heven a
      have hval_neg : ((-a).val : ℤ) = -(a.val : ℤ) + 1 * (r : ℤ) := by
        rw [ZMod.neg_val, ite_eq_right ha0]
        have hle : a.val ≤ r := (ZMod.val_lt a).le
        omega
      have hphi : phiCusp (a.val : ℤ) r hr = star (phiCusp ((-a).val : ℤ) r hr) := by
        rw [hval_neg, phiCusp_periodic, phiCusp_neg, star_star]
      rw [hphi, ← hΦ]
      rfl
  have hdouble :
      (2 : ℂ) * (∑ a : ZMod r, Φ a * phiCusp (a.val : ℤ) r hr) =
        (2 : ℂ) * (∑ a : ZMod r, Φ a * ((phiCusp (a.val : ℤ) r hr).re : ℂ)) := by
    calc (2 : ℂ) * (∑ a : ZMod r, Φ a * phiCusp (a.val : ℤ) r hr)
        = (∑ a : ZMod r, Φ a * phiCusp (a.val : ℤ) r hr) +
            (∑ a : ZMod r, Φ a * star (phiCusp (a.val : ℤ) r hr)) := by
              rw [← hneg_sum]; ring
      _ = ∑ a : ZMod r, Φ a * (phiCusp (a.val : ℤ) r hr + star (phiCusp (a.val : ℤ) r hr)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (2 : ℂ) * (∑ a : ZMod r, Φ a * ((phiCusp (a.val : ℤ) r hr).re : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hre : phiCusp (a.val : ℤ) r hr + star (phiCusp (a.val : ℤ) r hr) =
                2 * ((phiCusp (a.val : ℤ) r hr).re : ℂ) := by
              rw [Complex.star_def, Complex.add_conj]
              push_cast; ring
            rw [hre]; ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hdouble

end ShiftCuspFormsAndPeriods

/-! ## Section 2: Prime Quadratic, Prime Cubic, and Composite Sextic Gauss Sums and Twisted Cusp Forms -/

section CharacterTwistsAndGaussSums

/-- Over a prime field `ZMod r`, for any nontrivial `χ : MulChar (ZMod r) ℂ` and any `n : ℕ`,
`∑ b : ZMod r, χ⁻¹ b * stdAddChar ((n * b : ℤ) : ZMod r) = χ (n : ZMod r) * gaussSum χ⁻¹ stdAddChar`. -/
theorem sum_inv_mul_stdAddChar_prime {r : ℕ} [hr : Fact r.Prime]
    {χ : MulChar (ZMod r) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    (∑ b : ZMod r, χ⁻¹ b * ZMod.stdAddChar (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod r)) =
      χ (n : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hcast : ∀ b : ZMod r, (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod r) = (n : ZMod r) * b := by
    intro b; push_cast; rw [ZMod.natCast_zmod_val]
  simp_rw [hcast]
  by_cases hn0 : (n : ZMod r) = 0
  · rw [hn0, MulChar.map_zero, zero_mul]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hχ_inv : χ⁻¹ ≠ 1 := by
      intro h1
      apply hχ
      rw [← inv_inv χ, h1, inv_one]
    exact MulChar.sum_eq_zero_of_ne_one hχ_inv
  · let u : (ZMod r)ˣ := Units.mk0 (n : ZMod r) hn0
    have hshift :
        (∑ b : ZMod r, χ⁻¹ b * ZMod.stdAddChar ((n : ZMod r) * b)) =
          gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift u) := by
      rfl
    rw [hshift, gaussSum_mulShift_eq, inv_inv]
    rfl

/-- Complex-valued quadratic Legendre character `χ_q : MulChar (ZMod q) ℂ`. -/
def quadTwistChar (q : ℕ) [Fact q.Prime] : MulChar (ZMod q) ℂ :=
  (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)

theorem quadTwistChar_apply_intCast (q : ℕ) [Fact q.Prime] (a : ℤ) :
    quadTwistChar q (a : ZMod q) = (legendreSym q a : ℂ) := by
  unfold quadTwistChar legendreSym
  simp

theorem quadTwistChar_apply_natCast (q : ℕ) [Fact q.Prime] (n : ℕ) :
    quadTwistChar q (n : ZMod q) = (legendreSym q (n : ℤ) : ℂ) := by
  simpa using quadTwistChar_apply_intCast q (n : ℤ)

theorem quadTwistChar_ne_one (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    quadTwistChar q ≠ 1 := by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar
  intro h1
  have hval : quadTwistChar q (u : ZMod q) = 1 := by
    rw [h1, MulChar.one_apply u.isUnit]
  have hneg : quadTwistChar q (u : ZMod q) = -1 := by
    unfold quadTwistChar
    simp [hu]
  rw [hneg] at hval
  norm_num at hval

theorem quadTwistChar_isQuadratic (q : ℕ) [Fact q.Prime] :
    (quadTwistChar q).IsQuadratic := by
  intro a
  unfold quadTwistChar
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
  rcases (@quadraticChar_isQuadratic (ZMod q) _ _ _) a with h | h | h <;>
    simp [h]

@[simp]
theorem quadTwistChar_inv (q : ℕ) [Fact q.Prime] :
    (quadTwistChar q)⁻¹ = quadTwistChar q :=
  (quadTwistChar_isQuadratic q).inv

theorem quadTwistChar_neg_one_of_mod_four_eq_one (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    quadTwistChar q (-1 : ZMod q) = 1 := by
  have hsq : IsSquare (-1 : ZMod q) :=
    FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card]; omega)
  have h1 : quadraticChar (ZMod q) (-1 : ZMod q) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero' (ZMod q)))).mpr hsq
  unfold quadTwistChar
  simp [h1]

theorem gaussSum_quadTwistChar_sq (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    gaussSum (quadTwistChar q) ZMod.stdAddChar ^ 2 = (q : ℂ) := by
  have hne1 : quadTwistChar q ≠ 1 := quadTwistChar_ne_one q (by omega)
  rw [gaussSum_sq hne1 (quadTwistChar_isQuadratic q) (ZMod.isPrimitive_stdAddChar q),
    quadTwistChar_neg_one_of_mod_four_eq_one q hq4, ZMod.card, one_mul]

theorem gaussSum_quadTwistChar_eq_sqrt_or_neg_sqrt (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    gaussSum (quadTwistChar q) ZMod.stdAddChar = (Real.sqrt (q : ℝ) : ℂ) ∨
      gaussSum (quadTwistChar q) ZMod.stdAddChar = -(Real.sqrt (q : ℝ) : ℂ) := by
  have hsq : gaussSum (quadTwistChar q) ZMod.stdAddChar ^ 2 = ((Real.sqrt (q : ℝ) : ℂ)) ^ 2 := by
    rw [gaussSum_quadTwistChar_sq q hq4, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

theorem gaussSum_quadTwistChar_ne_zero (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    gaussSum (quadTwistChar q) ZMod.stdAddChar ≠ 0 := by
  intro h0
  have hsq := gaussSum_quadTwistChar_sq q hq4
  rw [h0, zero_pow two_ne_zero] at hsq
  exact (Nat.cast_ne_zero.mpr hq.out.ne_zero) hsq.symm

/-! ### Alternating Taylor Bounds on `Real.cos` and `+√q` Gauss-Sum Evaluation for `q ∈ {5, 29, 53, 101}` -/

private theorem nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun y ↦ (hd y).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hd y).deriv]
        exact hpos y (interior_subset hy))
  have h0_le : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

private theorem hasDerivAt_even_poly2 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-u) u :=
  ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)

private theorem hasDerivAt_odd_poly3 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6) (1 - u ^ 2 / 2) u :=
  ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)

private theorem hasDerivAt_even_poly4 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24) (-(u - u ^ 3 / 6)) u :=
  ((hasDerivAt_even_poly2 u).add ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by ring)

private theorem hasDerivAt_odd_poly5 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120) (1 - u ^ 2 / 2 + u ^ 4 / 24) u :=
  ((hasDerivAt_odd_poly3 u).add ((hasDerivAt_pow 5 u).div_const 120)).congr_deriv (by ring)

private theorem hasDerivAt_even_poly6 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
      (-(u - u ^ 3 / 6 + u ^ 5 / 120)) u :=
  ((hasDerivAt_even_poly4 u).sub ((hasDerivAt_pow 6 u).div_const 720)).congr_deriv (by ring)

private theorem hasDerivAt_odd_poly7 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
      (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) u :=
  ((hasDerivAt_odd_poly5 u).sub ((hasDerivAt_pow 7 u).div_const 5040)).congr_deriv (by ring)

private theorem hasDerivAt_even_poly8 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320)
      (-(u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) u :=
  ((hasDerivAt_even_poly6 u).add ((hasDerivAt_pow 8 u).div_const 40320)).congr_deriv (by ring)

private theorem hasDerivAt_odd_poly9 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880)
      (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) u :=
  ((hasDerivAt_odd_poly7 u).add ((hasDerivAt_pow 9 u).div_const 362880)).congr_deriv (by ring)

private theorem hasDerivAt_even_poly10 (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)
      (-(u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880)) u :=
  ((hasDerivAt_even_poly8 u).sub ((hasDerivAt_pow 10 u).div_const 3628800)).congr_deriv (by ring)

private theorem cos_taylor_bounds_all (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  suffices hpos : ∀ y : ℝ, 0 ≤ y →
      1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 ≤ Real.cos y ∧
        Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 by
    rcases le_total 0 x with hx | hx
    · exact hpos x hx
    · obtain ⟨h1, h2⟩ := hpos (-x) (by linarith)
      rw [Real.cos_neg] at h1 h2
      have hev : ∀ k : ℕ, (-x) ^ (2 * k) = x ^ (2 * k) := fun k ↦ by
        rw [pow_mul, pow_mul, neg_sq]
      simpa [show (-x) ^ 2 = x ^ 2 from hev 1, show (-x) ^ 4 = x ^ 4 from hev 2,
        show (-x) ^ 6 = x ^ 6 from hev 3, show (-x) ^ 8 = x ^ 8 from hev 4,
        show (-x) ^ 10 = x ^ 10 from hev 5] using And.intro h1 h2
  intro y hy
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ ↦ by linarith [Real.cos_le_one t]
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by simp)
      (fun u ↦ (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)) h0 ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (Real.hasDerivAt_cos u).sub (hasDerivAt_even_poly2 u))
      (fun u hu ↦ by linarith [h1 u hu]) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (Real.hasDerivAt_sin u).sub (hasDerivAt_odd_poly3 u)) h2 ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (hasDerivAt_even_poly4 u).sub (Real.hasDerivAt_cos u))
      (fun u hu ↦ by linarith [h3 u hu]) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (hasDerivAt_odd_poly5 u).sub (Real.hasDerivAt_sin u)) h4 ht
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (Real.hasDerivAt_cos u).sub (hasDerivAt_even_poly6 u))
      (fun u hu ↦ by linarith [h5 u hu]) ht
  have h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (Real.hasDerivAt_sin u).sub (hasDerivAt_odd_poly7 u)) h6 ht
  have h8 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (hasDerivAt_even_poly8 u).sub (Real.hasDerivAt_cos u))
      (fun u hu ↦ by linarith [h7 u hu]) ht
  have h9 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (hasDerivAt_odd_poly9 u).sub (Real.hasDerivAt_sin u)) h8 ht
  have h10 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) :=
    fun t ht ↦
    nonneg_of_deriv_nonneg_on_Ici (by norm_num)
      (fun u ↦ (Real.hasDerivAt_cos u).sub (hasDerivAt_even_poly10 u))
      (fun u hu ↦ by linarith [h9 u hu]) ht
  exact ⟨by linarith [h10 y hy], by linarith [h8 y hy]⟩

private def cosTermLo (q a : ℕ) (sgn : ℤ) : ℝ :=
  let xl : ℝ := 2 * (3141592 / 1000000) * (a : ℝ) / (q : ℝ)
  let xh : ℝ := 2 * (3141593 / 1000000) * (a : ℝ) / (q : ℝ)
  if sgn = 1 then
    1 - xh ^ 2 / 2 + xl ^ 4 / 24 - xh ^ 6 / 720 + xl ^ 8 / 40320 - xh ^ 10 / 3628800
  else if sgn = -1 then
    -(1 - xl ^ 2 / 2 + xh ^ 4 / 24 - xl ^ 6 / 720 + xh ^ 8 / 40320)
  else 0

private theorem cosTermLo_le_mul_cos (q a : ℕ) (hq : 0 < q) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1 ∨ sgn = 0) :
    cosTermLo q a sgn ≤ (sgn : ℝ) * Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) := by
  let xl : ℝ := 2 * (3141592 / 1000000) * (a : ℝ) / (q : ℝ)
  let x : ℝ := 2 * Real.pi * (a : ℝ) / (q : ℝ)
  let xh : ℝ := 2 * (3141593 / 1000000) * (a : ℝ) / (q : ℝ)
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [ show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num ] using Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [ show (3.141593 : ℝ) = 3141593 / 1000000 by norm_num ] using Real.pi_lt_d6
  have hxl_nn : 0 ≤ xl := by dsimp [xl]; positivity
  have hxl_le : xl ≤ x := by
    dsimp [xl, x]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg a)) (Nat.cast_nonneg q)
  have hx_le : x ≤ xh := by
    dsimp [x, xh]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg a)) (Nat.cast_nonneg q)
  have hx_nn : 0 ≤ x := le_trans hxl_nn hxl_le
  have hp2_l : xl ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxl_nn hxl_le 2
  have hp2_h : x ^ 2 ≤ xh ^ 2 := pow_le_pow_left₀ hx_nn hx_le 2
  have hp4_l : xl ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hxl_nn hxl_le 4
  have hp4_h : x ^ 4 ≤ xh ^ 4 := pow_le_pow_left₀ hx_nn hx_le 4
  have hp6_l : xl ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hxl_nn hxl_le 6
  have hp6_h : x ^ 6 ≤ xh ^ 6 := pow_le_pow_left₀ hx_nn hx_le 6
  have hp8_l : xl ^ 8 ≤ x ^ 8 := pow_le_pow_left₀ hxl_nn hxl_le 8
  have hp8_h : x ^ 8 ≤ xh ^ 8 := pow_le_pow_left₀ hx_nn hx_le 8
  have hp10_h : x ^ 10 ≤ xh ^ 10 := pow_le_pow_left₀ hx_nn hx_le 10
  obtain ⟨hc_lo, hc_hi⟩ := cos_taylor_bounds_all x
  rcases hsgn with rfl | rfl | rfl
  · simp only [cosTermLo, ↓reduceIte, Int.cast_one, one_mul]
    change 1 - xh ^ 2 / 2 + xl ^ 4 / 24 - xh ^ 6 / 720 + xl ^ 8 / 40320 - xh ^ 10 / 3628800 ≤ Real.cos x
    linarith
  · simp only [cosTermLo, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
    change -(1 - xl ^ 2 / 2 + xh ^ 4 / 24 - xl ^ 6 / 720 + xh ^ 8 / 40320) ≤ -Real.cos x
    linarith
  · simp [cosTermLo]

private theorem stdAddChar_re (q : ℕ) [NeZero q] (a : ZMod q) :
    (ZMod.stdAddChar a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) := by
  have ha : ZMod.stdAddChar a = ZMod.stdAddChar ((a.val : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [ha, ZMod.stdAddChar_coe]
  let θ : ℝ := 2 * Real.pi * (a.val : ℝ) / (q : ℝ)
  have hexp :
      (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℤ) : ℂ) / (q : ℂ)) =
        ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private theorem gaussSum_quadTwistChar_re_eq_double_half_sum
    (q : ℕ) [hq : Fact q.Prime] (hq4 : q % 4 = 1) :
    (gaussSum (quadTwistChar q) ZMod.stdAddChar).re =
      2 * ∑ a ∈ Finset.Icc 1 ((q - 1) / 2),
        (quadraticChar (ZMod q) (a : ZMod q) : ℝ) *
          Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hre_sum :
      (gaussSum (quadTwistChar q) ZMod.stdAddChar).re =
        ∑ x : ZMod q,
          (quadraticChar (ZMod q) x : ℝ) * Real.cos (2 * Real.pi * (x.val : ℝ) / (q : ℝ)) := by
    unfold gaussSum quadTwistChar
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul, stdAddChar_re]
  rw [hre_sum]
  let f : ℕ → ℝ := fun a ↦
    (quadraticChar (ZMod q) (a : ZMod q) : ℝ) * Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ))
  have hfin :
      (∑ x : ZMod q,
        (quadraticChar (ZMod q) x : ℝ) * Real.cos (2 * Real.pi * (x.val : ℝ) / (q : ℝ))) =
        ∑ a ∈ Finset.range q, f a := by
    refine Finset.sum_bij (fun (x : ZMod q) _ ↦ x.val)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun x₁ _ x₂ _ h ↦ ZMod.val_injective q h)
      (fun a ha ↦ ⟨(a : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
      (fun x _ ↦ ?_)
    dsimp [f]
    rw [ZMod.natCast_zmod_val]
  rw [hfin, Finset.sum_range_eq_add_Ico _ hq.out.pos]
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [Nat.cast_zero, quadraticChar_zero, Int.cast_zero, zero_mul]
  rw [hf0, zero_add]
  have hq_odd : 2 * ((q - 1) / 2) + 1 = q := by omega
  have hsplit : Finset.Ico 1 q =
      Finset.Icc 1 ((q - 1) / 2) ∪ Finset.Ico ((q - 1) / 2 + 1) q := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 ((q - 1) / 2)) (Finset.Ico ((q - 1) / 2 + 1) q) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at ha1 ha2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hmirror :
      ∑ b ∈ Finset.Ico ((q - 1) / 2 + 1) q, f b =
        ∑ a ∈ Finset.Icc 1 ((q - 1) / 2), f a := by
    refine Finset.sum_bij (fun b _ ↦ q - b)
      (fun b hb ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hb ⊢
        omega)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by
        simp only [Finset.mem_Ico] at hb₁ hb₂
        omega)
      (fun a ha ↦ ⟨q - a, by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at ha ⊢
        omega, by
        simp only [Finset.mem_Icc] at ha
        omega⟩)
      (fun b hb ↦ ?_)
    simp only [Finset.mem_Ico] at hb
    dsimp [f]
    have hcast_sub : ((q - b : ℕ) : ZMod q) = -(b : ZMod q) := by
      rw [Nat.cast_sub hb.2.le, ZMod.natCast_self, zero_sub]
    have hquad_neg : quadraticChar (ZMod q) (-(b : ZMod q)) =
        quadraticChar (ZMod q) (b : ZMod q) := by
      have h1 : (quadTwistChar q (-(b : ZMod q)) : ℂ) = quadTwistChar q (b : ZMod q) := by
        rw [← neg_one_mul, map_mul, quadTwistChar_neg_one_of_mod_four_eq_one q hq4, one_mul]
      unfold quadTwistChar at h1
      exact Int.cast_injective h1
    have hcos_sub :
        Real.cos (2 * Real.pi * ((q - b : ℕ) : ℝ) / (q : ℝ)) =
          Real.cos (2 * Real.pi * (b : ℝ) / (q : ℝ)) := by
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
      rw [Nat.cast_sub hb.2.le]
      have harg :
          2 * Real.pi * ((q : ℝ) - (b : ℝ)) / (q : ℝ) =
            -(2 * Real.pi * (b : ℝ) / (q : ℝ)) + 2 * Real.pi := by
        field_simp [hq_ne]; ring
      rw [harg, Real.cos_add_two_pi, Real.cos_neg]
    rw [hcast_sub, hquad_neg, hcos_sub]
  rw [hmirror]
  ring

/-- Explicit `+√q` evaluation of `gaussSum (quadTwistChar q) ZMod.stdAddChar` for
`q ∈ {5, 29, 53, 101}`. -/
theorem gaussSum_quadTwistChar_eq_sqrt_of_mem
    {q : ℕ} [hq : Fact q.Prime]
    (hmem : q = 5 ∨ q = 29 ∨ q = 53 ∨ q = 101) :
    gaussSum (quadTwistChar q) ZMod.stdAddChar = (Real.sqrt (q : ℝ) : ℂ) := by
  have hq4 : q % 4 = 1 := by rcases hmem with rfl | rfl | rfl | rfl <;> decide
  have hre_pos : 0 < (gaussSum (quadTwistChar q) ZMod.stdAddChar).re := by
    rw [gaussSum_quadTwistChar_re_eq_double_half_sum q hq4]
    have hsum_ge :
        ∑ a ∈ Finset.Icc 1 ((q - 1) / 2),
          cosTermLo q a (if (a ^ ((q - 1) / 2)) % q = 1 then 1 else -1) ≤
        ∑ a ∈ Finset.Icc 1 ((q - 1) / 2),
          (quadraticChar (ZMod q) (a : ZMod q) : ℝ) *
            Real.cos (2 * Real.pi * (a : ℝ) / (q : ℝ)) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      have ha_ne : (a : ZMod q) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd ha.1 h0
        omega
      have hchar2 : ringChar (ZMod q) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]; omega
      have hqc_eq :
          quadraticChar (ZMod q) (a : ZMod q) =
            (if (a ^ ((q - 1) / 2)) % q = 1 then (1 : ℤ) else -1) := by
        have hpow := quadraticChar_eq_pow_of_char_ne_two' hchar2 (a : ZMod q)
        rw [ZMod.card] at hpow
        have hdiv : q / 2 = (q - 1) / 2 := by omega
        rw [hdiv, ← Nat.cast_pow] at hpow
        split_ifs with hmod
        · have h1 : ((a ^ ((q - 1) / 2) : ℕ) : ZMod q) = 1 := by
            rw [← ZMod.val_eq_one (by rcases hmem with rfl | rfl | rfl | rfl <;> decide),
              ZMod.val_natCast]
            exact hmod
          rw [h1] at hpow
          rcases quadraticChar_dichotomy ha_ne with hq1 | hqm1
          · exact hq1
          · rw [hqm1, Int.cast_neg, Int.cast_one] at hpow
            exfalso
            have h20 : (2 : ZMod q) = 0 := by linear_combination -hpow
            rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h20
            rcases hmem with rfl | rfl | rfl | rfl <;> omega
        · rcases quadraticChar_dichotomy ha_ne with hq1 | hqm1
          · exfalso
            rw [hq1, Int.cast_one] at hpow
            have hval := congrArg ZMod.val hpow
            rw [ZMod.val_natCast,
              ZMod.val_one'' (by rcases hmem with rfl | rfl | rfl | rfl <;> decide)] at hval
            exact hmod hval.symm
          · exact hqm1
      rw [← hqc_eq]
      refine cosTermLo_le_mul_cos q a hq.out.pos (quadraticChar (ZMod q) (a : ZMod q)) ?_
      rcases quadraticChar_dichotomy ha_ne with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
    have hpos_lo :
        (0 : ℝ) <
          ∑ a ∈ Finset.Icc 1 ((q - 1) / 2),
            cosTermLo q a (if (a ^ ((q - 1) / 2)) % q = 1 then 1 else -1) := by
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (simp only [Finset.sum_Icc_succ_top, Nat.reduceSub, Nat.reduceDiv, Nat.reduceLeDiff,
          Finset.Icc_self, Finset.sum_singleton, cosTermLo] ; norm_num)
    linarith
  rcases gaussSum_quadTwistChar_eq_sqrt_or_neg_sqrt q hq4 with hpos | hneg
  · exact hpos
  · exfalso
    rw [hneg, Complex.neg_re, Complex.ofReal_re] at hre_pos
    have hsq_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    linarith

/-! ### Prime-Conductor Cubic Character `cubicTwistChar p : MulChar (ZMod p) ℂ` (`p % 3 = 1`) -/

/-- Canonical primitive cube root of unity `ω = exp(2πi / 3) ∈ ℂ`. -/
def cubicOmega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem cubicOmega_cubed : cubicOmega ^ 3 = 1 := by
  unfold cubicOmega
  rw [← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

theorem cubicOmega_ne_one : cubicOmega ≠ 1 := by
  intro h1
  have him : cubicOmega.im = Real.sin (2 * Real.pi / 3) := by
    unfold cubicOmega
    let θ : ℝ := 2 * Real.pi / 3
    have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((θ : ℂ) * Complex.I) := by
      dsimp [θ]; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  rw [h1, Complex.one_im] at him
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hsin] at him
  have : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

theorem cubicOmega_sq_add_cubicOmega_add_one :
    cubicOmega ^ 2 + cubicOmega + 1 = 0 := by
  have hfac : (cubicOmega - 1) * (cubicOmega ^ 2 + cubicOmega + 1) = 0 := by
    calc (cubicOmega - 1) * (cubicOmega ^ 2 + cubicOmega + 1)
        = cubicOmega ^ 3 - 1 := by ring
      _ = 0 := by rw [cubicOmega_cubed, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr cubicOmega_ne_one)

theorem star_cubicOmega : star cubicOmega = cubicOmega ^ 2 := by
  have hnorm : cubicOmega * star cubicOmega = 1 := by
    unfold cubicOmega
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / 3) =
        -(2 * (Real.pi : ℂ) * Complex.I / 3) := by
      simp [map_mul, map_div₀, map_ofNat, neg_div]
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h3 : cubicOmega * (cubicOmega ^ 2) = 1 := by
    simpa [pow_succ'] using cubicOmega_cubed
  have hc_ne : cubicOmega ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h3; exact zero_ne_one h3
  exact mul_left_cancel₀ hc_ne (hnorm.trans h3.symm)

theorem cubicOmega_pow_mod_three (k : ℕ) :
    cubicOmega ^ k = cubicOmega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, cubicOmega_cubed, one_pow, one_mul]

/-- Unique discrete logarithm `dlog_g(u) ∈ {0, 1, 2}` modulo `3` with respect to
`zmodPrimitiveRoot p` on `(ZMod p)ˣ` (`p % 3 = 1`), characterized by
`u ∈ cubicCosetFinset p i`. -/
def cubicCosetIndex (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (u : (ZMod p)ˣ) : Fin 3 :=
  (existsUnique_mem_cubicCosetFinset p hp3 u).choose

theorem mem_cubicCosetFinset_cubicCosetIndex (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) :
    u ∈ cubicCosetFinset p (cubicCosetIndex p hp3 u) :=
  (existsUnique_mem_cubicCosetFinset p hp3 u).choose_spec.1

theorem cubicCosetIndex_eq_iff (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) (i : Fin 3) :
    cubicCosetIndex p hp3 u = i ↔ u ∈ cubicCosetFinset p i := by
  refine ⟨fun h ↦ h ▸ mem_cubicCosetFinset_cubicCosetIndex p hp3 u, fun hi ↦ ?_⟩
  exact ((existsUnique_mem_cubicCosetFinset p hp3 u).choose_spec.2 i hi).symm

theorem cubicCosetIndex_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicCosetIndex p hp3 1 = 0 := by
  rw [cubicCosetIndex_eq_iff, mem_cubicCosetFinset_iff]
  simp

theorem cubicCosetIndex_mul (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u v : (ZMod p)ˣ) :
    cubicCosetIndex p hp3 (u * v) =
      cubicCosetIndex p hp3 u + cubicCosetIndex p hp3 v := by
  rw [cubicCosetIndex_eq_iff]
  have hu := mem_cubicCosetFinset_cubicCosetIndex p hp3 u
  have hv := mem_cubicCosetFinset_cubicCosetIndex p hp3 v
  have hfin : (cubicCosetIndex p hp3 u + cubicCosetIndex p hp3 v : Fin 3) =
      ⟨(((cubicCosetIndex p hp3 v : ℕ) + (cubicCosetIndex p hp3 u : ℕ)) % 3),
        Nat.mod_lt _ (by decide)⟩ := by
    ext
    simp [Fin.val_add, Nat.add_comm]
  rw [hfin]
  exact (mul_mem_cubicCosetFinset_iff p hu v).mpr hv

/-- Canonical order-`3` Dirichlet character `χ_p : MulChar (ZMod p) ℂ` (`p` prime, `p % 3 = 1`)
cutting out `CyclicCubicField p ⊂ CyclotomicField p ℚ`. -/
def cubicTwistChar (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    MulChar (ZMod p) ℂ :=
  MulChar.ofUnitHom
    { toFun := fun u ↦
        ⟨cubicOmega ^ (cubicCosetIndex p hp3 u).val,
         cubicOmega ^ (3 - (cubicCosetIndex p hp3 u).val),
         by rw [← pow_add, Nat.add_sub_of_le (Fin.is_lt _).le, cubicOmega_cubed],
         by rw [← pow_add, Nat.sub_add_cancel (Fin.is_lt _).le, cubicOmega_cubed]⟩
      map_one' := by
        ext; dsimp; rw [cubicCosetIndex_one]; simp
      map_mul' := fun u v ↦ by
        ext; dsimp
        rw [cubicCosetIndex_mul, ← pow_add, Fin.val_add_eq_ite]
        split_ifs with hlt
        · rw [cubicOmega_pow_mod_three ((cubicCosetIndex p hp3 u).val + (cubicCosetIndex p hp3 v).val),
            cubicOmega_pow_mod_three ((cubicCosetIndex p hp3 u).val + (cubicCosetIndex p hp3 v).val - 3)]
          congr 1
          omega
        · rfl }

theorem cubicTwistChar_unit_apply (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) :
    cubicTwistChar p hp3 (u : ZMod p) = cubicOmega ^ (cubicCosetIndex p hp3 u).val := by
  unfold cubicTwistChar
  simp [MulChar.ofUnitHom]

theorem cubicTwistChar_zmodPrimitiveRoot (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicTwistChar p hp3 (zmodPrimitiveRoot p : ZMod p) = cubicOmega := by
  rw [cubicTwistChar_unit_apply]
  have h1 : cubicCosetIndex p hp3 (zmodPrimitiveRoot p) = 1 := by
    rw [cubicCosetIndex_eq_iff, mem_cubicCosetFinset_iff]
    simp
  rw [h1]; simp

theorem cubicTwistChar_ne_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicTwistChar p hp3 ≠ 1 := by
  intro h1
  have hval : cubicTwistChar p hp3 (zmodPrimitiveRoot p : ZMod p) = 1 := by
    rw [h1, MulChar.one_apply (zmodPrimitiveRoot p).isUnit]
  rw [cubicTwistChar_zmodPrimitiveRoot] at hval
  exact cubicOmega_ne_one hval

theorem cubicTwistChar_pow_three (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicTwistChar p hp3 ^ 3 = 1 := by
  ext u
  rw [MulChar.pow_apply' _ (by decide : 3 ≠ 0), MulChar.one_apply u.isUnit,
    cubicTwistChar_unit_apply, ← pow_mul, mul_comm _ 3, pow_mul, cubicOmega_cubed, one_pow]

theorem cubicTwistChar_neg_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    cubicTwistChar p hp3 (-1 : ZMod p) = 1 := by
  have hcube : (cubicTwistChar p hp3 (-1 : ZMod p)) ^ 3 = 1 := by
    have h3 := DFunLike.congr_fun (cubicTwistChar_pow_three p hp3) (-1 : ZMod p)
    rwa [MulChar.pow_apply' _ (by decide : 3 ≠ 0), MulChar.one_apply isUnit_one.neg] at h3
  have hsq : (cubicTwistChar p hp3 (-1 : ZMod p)) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  calc cubicTwistChar p hp3 (-1 : ZMod p)
      = (cubicTwistChar p hp3 (-1 : ZMod p)) ^ 3 /
          (cubicTwistChar p hp3 (-1 : ZMod p)) ^ 2 := by
            have hne : cubicTwistChar p hp3 (-1 : ZMod p) ≠ 0 := by
              intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact zero_ne_one hsq
            field_simp [hne]
    _ = 1 := by rw [hcube, hsq, div_one]

theorem star_cubicTwistChar_apply (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (x : ZMod p) :
    star (cubicTwistChar p hp3 x) = (cubicTwistChar p hp3)⁻¹ x := by
  rw [MulChar.star_apply']

/-- Exact bridge between `cubicTwistChar p hp3 (ℓ : ZMod p)` and `IsInertPrimeInNumberField`:
for every prime `ℓ ≠ p`,
- if `¬ IsInertPrimeInNumberField (CyclicCubicField p) ℓ`, then `cubicTwistChar p hp3 ℓ = 1` and
  `(cubicTwistChar p hp3)⁻¹ ℓ = 1`;
- if `IsInertPrimeInNumberField (CyclicCubicField p) ℓ`, then
  `cubicTwistChar p hp3 ℓ + (cubicTwistChar p hp3)⁻¹ ℓ = -1` and
  `cubicTwistChar p hp3 ℓ * (cubicTwistChar p hp3)⁻¹ ℓ = 1`. -/
theorem cubicTwistChar_prime_dichotomy (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let χ := cubicTwistChar p hp3
    (¬ IsInertPrimeInNumberField (CyclicCubicField p) ℓ →
      χ (ℓ : ZMod p) = 1 ∧ χ⁻¹ (ℓ : ZMod p) = 1) ∧
    (IsInertPrimeInNumberField (CyclicCubicField p) ℓ →
      χ (ℓ : ZMod p) + χ⁻¹ (ℓ : ZMod p) = -1 ∧
      χ (ℓ : ZMod p) * χ⁻¹ (ℓ : ZMod p) = 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hℓ_ne0 : (ℓ : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp h0).symm
  let u : (ZMod p)ˣ := Units.mk0 (ℓ : ZMod p) hℓ_ne0
  have hinert_iff :
      IsInertPrimeInNumberField (CyclicCubicField p) ℓ ↔
        cubicCosetIndex p hp3 u ≠ 0 := by
    rw [isInertPrimeInNumberField_cyclicCubic_iff p hp3 hℓp]
    simp only [hℓ, true_and]
    have hmem0 :
        u ∈ cubicCosetFinset p 0 ↔ (ℓ : ZMod p) ^ ((p - 1) / 3) = 1 := by
      rw [mem_cubicCosetFinset_iff]
      simp only [Fin.val_zero, pow_zero, inv_one, one_mul]
      rw [mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3 u, Units.ext_iff,
        Units.val_pow_eq_pow_val, Units.val_one]
      rfl
    exact not_congr hmem0.symm |>.trans (not_congr (cubicCosetIndex_eq_iff p hp3 u 0).symm)
  constructor
  · intro hnot
    have hidx0 : cubicCosetIndex p hp3 u = 0 := not_ne_iff.mp (mt hinert_iff.mpr hnot)
    have hχ1 : cubicTwistChar p hp3 (ℓ : ZMod p) = 1 := by
      change cubicTwistChar p hp3 (u : ZMod p) = 1
      rw [cubicTwistChar_unit_apply, hidx0]; simp
    refine ⟨hχ1, ?_⟩
    rw [MulChar.inv_apply_eq_inv', hχ1, inv_one]
  · intro hin
    have hidx_ne : cubicCosetIndex p hp3 u ≠ 0 := hinert_iff.mp hin
    have hχ_val : cubicTwistChar p hp3 (ℓ : ZMod p) = cubicOmega ∨
        cubicTwistChar p hp3 (ℓ : ZMod p) = cubicOmega ^ 2 := by
      change cubicTwistChar p hp3 (u : ZMod p) = _ ∨ cubicTwistChar p hp3 (u : ZMod p) = _
      rw [cubicTwistChar_unit_apply]
      generalize cubicCosetIndex p hp3 u = idx at hidx_ne
      fin_cases idx
      · exact False.elim (hidx_ne rfl)
      · exact Or.inl (by simp)
      · exact Or.inr rfl
    have hsum_ω := cubicOmega_sq_add_cubicOmega_add_one
    have hcub_ω := cubicOmega_cubed
    rcases hχ_val with h1 | h2
    · have hinv : (cubicTwistChar p hp3)⁻¹ (ℓ : ZMod p) = cubicOmega ^ 2 := by
        rw [MulChar.inv_apply_eq_inv', h1]
        apply inv_eq_of_mul_eq_one_right
        simpa [pow_succ'] using hcub_ω
      rw [h1, hinv]
      exact ⟨by linear_combination hsum_ω, by simpa [pow_succ'] using hcub_ω⟩
    · have hinv : (cubicTwistChar p hp3)⁻¹ (ℓ : ZMod p) = cubicOmega := by
        rw [MulChar.inv_apply_eq_inv', h2]
        apply inv_eq_of_mul_eq_one_right
        simpa [pow_succ] using hcub_ω
      rw [h2, hinv]
      exact ⟨by linear_combination hsum_ω, by simpa [pow_succ] using hcub_ω⟩

theorem gaussSum_cubicTwistChar_mul_inv (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    gaussSum (cubicTwistChar p hp3)⁻¹ ZMod.stdAddChar *
      gaussSum (cubicTwistChar p hp3) ZMod.stdAddChar = (p : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hne1 : cubicTwistChar p hp3 ≠ 1 := cubicTwistChar_ne_one p hp3
  have hinv_neg1 : (cubicTwistChar p hp3)⁻¹ (-1 : ZMod p) = 1 := by
    rw [MulChar.inv_apply_eq_inv', cubicTwistChar_neg_one p hp3, inv_one]
  have hshift := mul_gaussSum_inv_eq_gaussSum (cubicTwistChar p hp3)⁻¹ (ZMod.stdAddChar (N := p))
  rw [hinv_neg1, one_mul] at hshift
  rw [← hshift, mul_comm,
    gaussSum_mul_gaussSum_eq_card hne1 (ZMod.isPrimitive_stdAddChar p), ZMod.card]

theorem gaussSum_cubicTwistChar_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    gaussSum (cubicTwistChar p hp3) ZMod.stdAddChar ≠ 0 ∧
      gaussSum (cubicTwistChar p hp3)⁻¹ ZMod.stdAddChar ≠ 0 := by
  have hprod := gaussSum_cubicTwistChar_mul_inv p hp3
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero]),
    fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])⟩

/-! ### Prime-Character and Composite-Sextic Twisted Cusp Forms of `x024CuspForm` -/

/-- For a prime `r` and nontrivial `χ : MulChar (ZMod r) ℂ`, the normalized Birch twisted cusp form
`f_{24, χ} = τ(χ⁻¹)⁻¹ ∑_{b ∈ ℤ/rℤ} χ⁻¹(b) f₂₄(z + b/r) ∈ S₂(Γ₁(24 r²))`. -/
def primeTwistCuspForm (r : ℕ) [hr : Fact r.Prime] (χ : MulChar (ZMod r) ℂ) :
    CuspForm (gamma1GL (24 * r ^ 2)) 2 :=
  (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ •
    ∑ b : ZMod r, (χ⁻¹ b) • shiftX024CuspForm (b.val : ℤ) r hr.out.pos

private theorem qExpansion_CuspForm_smul {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (c : ℂ) (f : CuspForm Γ 2) :
    UpperHalfPlane.qExpansion 1 ((c • f : CuspForm Γ 2) : ℍ → ℂ) =
      c • UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ) := by
  change UpperHalfPlane.qExpansion 1 (c • (f : ℍ → ℂ)) = _
  exact ModularForm.qExpansion_smul zero_lt_one hΓ c f

private theorem qExpansion_CuspForm_sum {ι : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ.HasDetOne] (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (s : Finset ι) (F : ι → CuspForm Γ 2) :
    UpperHalfPlane.qExpansion 1 ((∑ i ∈ s, F i : CuspForm Γ 2) : ℍ → ℂ) =
      ∑ i ∈ s, UpperHalfPlane.qExpansion 1 (F i : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact UpperHalfPlane.qExpansion_zero 1
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    change UpperHalfPlane.qExpansion 1
      ((F i : ℍ → ℂ) + ((∑ j ∈ t, F j : CuspForm Γ 2) : ℍ → ℂ)) = _
    exact ModularForm.qExpansion_add zero_lt_one hΓ (F i) (∑ j ∈ t, F j)

theorem qExpansion_primeTwistCuspForm_coeff {r : ℕ} [hr : Fact r.Prime]
    {χ : MulChar (ZMod r) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (primeTwistCuspForm r χ)).coeff n =
      χ (n : ZMod r) * (x024An n : ℂ) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have : NeZero (24 * r ^ 2) := ⟨by have := hr.out.pos; positivity⟩
  have h1 := one_mem_strictPeriods_gamma1GL (24 * r ^ 2)
  have hχ_inv : χ⁻¹ ≠ 1 := fun h ↦ hχ (by rw [← inv_inv χ, h, inv_one])
  have hgs_ne : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial
      (by rw [ZMod.card]; exact Nat.cast_ne_zero.mpr hr.out.ne_zero)
      hχ_inv (ZMod.isPrimitive_stdAddChar r)
  unfold primeTwistCuspForm
  rw [qExpansion_CuspForm_smul h1, qExpansion_CuspForm_sum h1]
  simp only [PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  have hsum :
      (∑ b : ZMod r,
        (UpperHalfPlane.qExpansion 1
          ((((χ⁻¹ b) • shiftX024CuspForm (b.val : ℤ) r hr.out.pos :
            CuspForm (gamma1GL (24 * r ^ 2)) 2) : ℍ → ℂ))).coeff n) =
      (∑ b : ZMod r, χ⁻¹ b * ZMod.stdAddChar (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod r)) *
        (x024An n : ℂ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [qExpansion_CuspForm_smul h1, PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_shiftX024CuspForm_coeff (b.val : ℤ) r hr.out.pos n]
    ring
  rw [hsum, sum_inv_mul_stdAddChar_prime hχ n]
  field_simp [hgs_ne]

private theorem modularHasseWeilLGamma1_one_smul (N : ℕ) [NeZero N] (c : ℂ)
    (f : CuspForm (gamma1GL N) 2) :
    modularHasseWeilLGamma1 N (c • f) 1 = c * modularHasseWeilLGamma1 N f 1 := by
  rw [modularHasseWeilLGamma1_one_eq_period_integral,
    modularHasseWeilLGamma1_one_eq_period_integral]
  have hint :
      (∫ t : ℝ in Set.Ioi (0 : ℝ), (c • f) (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) =
        c * ∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) := by
    simpa using MeasureTheory.integral_const_mul c
      (fun t : ℝ ↦ f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
  rw [hint]
  ring

private theorem modularHasseWeilLGamma1_one_sum {ι : Type*} (N : ℕ) [NeZero N]
    (s : Finset ι) (F : ι → CuspForm (gamma1GL N) 2) :
    modularHasseWeilLGamma1 N (∑ i ∈ s, F i) 1 =
      ∑ i ∈ s, modularHasseWeilLGamma1 N (F i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, modularHasseWeilLGamma1_one_eq_period_integral]
    simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
      modularHasseWeilLGamma1_one_eq_period_integral,
      modularHasseWeilLGamma1_one_eq_period_integral,
      modularHasseWeilLGamma1_one_eq_period_integral]
    have hadd :
        (∫ u : ℝ in Set.Ioi (0 : ℝ),
          (F i + ∑ j ∈ t, F j) (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) =
        (∫ u : ℝ in Set.Ioi (0 : ℝ), F i (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ)))) +
          ∫ u : ℝ in Set.Ioi (0 : ℝ),
            (∑ j ∈ t, F j) (UpperHalfPlane.ofComplex (Complex.I * (u : ℂ))) :=
      MeasureTheory.integral_add (integrableOn_cuspForm_imagAxis (F i))
        (integrableOn_cuspForm_imagAxis (∑ j ∈ t, F j))
    rw [hadd]
    ring

theorem modularHasseWeilLGamma1_primeTwistCuspForm_one {r : ℕ} [hr : Fact r.Prime]
    {χ : MulChar (ZMod r) ℂ} (heven : χ (-1 : ZMod r) = 1) :
    letI : NeZero (24 * r ^ 2) := ⟨by have := hr.out.pos; positivity⟩
    modularHasseWeilLGamma1 (24 * r ^ 2) (primeTwistCuspForm r χ) 1 =
      (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ *
        ∑ b : ZMod r, χ⁻¹ b * ((phiCusp (b.val : ℤ) r hr.out.pos).re : ℂ) := by
  have hr_pos := hr.out.pos
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have : NeZero (24 * r ^ 2) := ⟨by positivity⟩
  unfold primeTwistCuspForm
  rw [modularHasseWeilLGamma1_one_smul, modularHasseWeilLGamma1_one_sum]
  congr 1
  have h1 :
      (∑ b : ZMod r,
        modularHasseWeilLGamma1 (24 * r ^ 2)
          ((χ⁻¹ b) • shiftX024CuspForm (b.val : ℤ) r hr.out.pos) 1) =
        ∑ b : ZMod r, χ⁻¹ b * phiCusp (b.val : ℤ) r hr.out.pos := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [modularHasseWeilLGamma1_one_smul]
    rfl
  rw [h1]
  refine sum_even_mul_phiCusp_eq_re hr.out.pos (fun b ↦ χ⁻¹ b) (MulChar.map_zero _) fun x ↦ ?_
  rw [← neg_one_mul, map_mul, MulChar.inv_apply_eq_inv' χ (-1), heven, inv_one, one_mul]

/-- Composite sextic-twist cusp form `f_{24, χ · χ_q} ∈ S₂(Γ₁(24 (p q)²))` for `p ≠ q` primes and
`χ : MulChar (ZMod p) ℂ` (`χ ∈ {cubicTwistChar p, (cubicTwistChar p)⁻¹}`). -/
def sexticTwistCuspForm (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (χ : MulChar (ZMod p) ℂ) :
    CuspForm (gamma1GL (24 * (p * q) ^ 2)) 2 :=
  ((gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹) •
    ∑ a : ZMod p, ∑ b : ZMod q,
      (χ⁻¹ a * quadTwistChar q b) •
        shiftX024CuspForm ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q)
          (Nat.mul_pos hp.out.pos hq.out.pos)

theorem qExpansion_sexticTwistCuspForm_coeff
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (sexticTwistCuspForm p q χ)).coeff n =
      χ (n : ZMod p) * quadTwistChar q (n : ZMod q) * (x024An n : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  have : NeZero (p * q) := ⟨hpq_pos.ne'⟩
  have : NeZero (24 * (p * q) ^ 2) := ⟨by positivity⟩
  have h1 := one_mem_strictPeriods_gamma1GL (24 * (p * q) ^ 2)
  have hχ_inv : χ⁻¹ ≠ 1 := fun h ↦ hχ (by rw [← inv_inv χ, h, inv_one])
  have hgs_p : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial
      (by rw [ZMod.card]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
      hχ_inv (ZMod.isPrimitive_stdAddChar p)
  have hgs_q : gaussSum (quadTwistChar q) ZMod.stdAddChar ≠ 0 :=
    gaussSum_quadTwistChar_ne_zero q hq4
  unfold sexticTwistCuspForm
  rw [qExpansion_CuspForm_smul h1, qExpansion_CuspForm_sum h1]
  simp only [PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  have hsplit_char : ∀ (a : ZMod p) (b : ZMod q),
      ZMod.stdAddChar (N := p * q)
        (((n : ℤ) * ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) : ℤ) : ZMod (p * q)) =
      ZMod.stdAddChar (N := p) (((n : ℤ) * (a.val : ℤ) : ℤ) : ZMod p) *
        ZMod.stdAddChar (N := q) (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod q) := by
    intro a b
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
    push_cast
    field_simp [hp_ne, hq_ne]
  have hdouble :
      (∑ a : ZMod p,
        (UpperHalfPlane.qExpansion 1
          (((∑ b : ZMod q, (χ⁻¹ a * quadTwistChar q b) •
            shiftX024CuspForm ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
              (p * q) hpq_pos : CuspForm (gamma1GL (24 * (p * q) ^ 2)) 2) : ℍ → ℂ))).coeff n) =
      (∑ a : ZMod p, χ⁻¹ a * ZMod.stdAddChar (((n : ℤ) * (a.val : ℤ) : ℤ) : ZMod p)) *
      (∑ b : ZMod q, quadTwistChar q b * ZMod.stdAddChar (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod q)) *
      (x024An n : ℂ) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [qExpansion_CuspForm_sum h1, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [qExpansion_CuspForm_smul h1, PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_shiftX024CuspForm_coeff _ (p * q) hpq_pos n, hsplit_char a b]
    ring
  have hsum_q :
      (∑ b : ZMod q, quadTwistChar q b * ZMod.stdAddChar (((n : ℤ) * (b.val : ℤ) : ℤ) : ZMod q)) =
        quadTwistChar q (n : ZMod q) * gaussSum (quadTwistChar q) ZMod.stdAddChar := by
    conv_lhs =>
      arg 2; ext b; rw [← quadTwistChar_inv q]
    rw [sum_inv_mul_stdAddChar_prime (quadTwistChar_ne_one q (by omega)) n, quadTwistChar_inv]
  rw [hdouble, sum_inv_mul_stdAddChar_prime hχ n, hsum_q]
  field_simp [hgs_p, hgs_q]

theorem modularHasseWeilLGamma1_sexticTwistCuspForm_one
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hq4 : q % 4 = 1)
    {χ : MulChar (ZMod p) ℂ} (heven : χ (-1 : ZMod p) = 1) :
    letI : NeZero (24 * (p * q) ^ 2) := ⟨by
      have := hp.out.pos; have := hq.out.pos; positivity⟩
    modularHasseWeilLGamma1 (24 * (p * q) ^ 2) (sexticTwistCuspForm p q χ) 1 =
      (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ *
        ∑ a : ZMod p, ∑ b : ZMod q,
          (χ⁻¹ a * quadTwistChar q b) *
            ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
              (p * q) (Nat.mul_pos hp.out.pos hq.out.pos)).re : ℂ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.out.pos hq.out.pos
  have : NeZero (24 * (p * q) ^ 2) := ⟨by positivity⟩
  unfold sexticTwistCuspForm
  rw [modularHasseWeilLGamma1_one_smul, modularHasseWeilLGamma1_one_sum]
  congr 1
  have hraw :
      (∑ a : ZMod p,
        modularHasseWeilLGamma1 (24 * (p * q) ^ 2)
          (∑ b : ZMod q, (χ⁻¹ a * quadTwistChar q b) •
            shiftX024CuspForm ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
              (p * q) hpq_pos) 1) =
      ∑ a : ZMod p, ∑ b : ZMod q,
        (χ⁻¹ a * quadTwistChar q b) *
          phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [modularHasseWeilLGamma1_one_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [modularHasseWeilLGamma1_one_smul]
    rfl
  rw [hraw]
  have hneg_sum :
      (∑ a : ZMod p, ∑ b : ZMod q,
        (χ⁻¹ a * quadTwistChar q b) *
          phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos) =
      ∑ a : ZMod p, ∑ b : ZMod q,
        (χ⁻¹ a * quadTwistChar q b) *
          star (phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun a ↦ ?_
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun b ↦ ?_
    dsimp [Equiv.neg]
    by_cases ha0 : a = 0
    · subst ha0; simp [MulChar.map_zero]
    · by_cases hb0 : b = 0
      · subst hb0; simp [MulChar.map_zero]
      · have hχa : χ⁻¹ (-a) = χ⁻¹ a := by
          rw [← neg_one_mul, map_mul, MulChar.inv_apply_eq_inv' χ (-1), heven, inv_one, one_mul]
        have hχb : quadTwistChar q (-b) = quadTwistChar q b := by
          rw [← neg_one_mul, map_mul, quadTwistChar_neg_one_of_mod_four_eq_one q hq4, one_mul]
        have ha_val : ((-a).val : ℤ) = (p : ℤ) - (a.val : ℤ) := by
          rw [ZMod.neg_val, ite_eq_right ha0]
          have := (ZMod.val_lt a).le; omega
        have hb_val : ((-b).val : ℤ) = (q : ℤ) - (b.val : ℤ) := by
          rw [ZMod.neg_val, ite_eq_right hb0]
          have := (ZMod.val_lt b).le; omega
        have harg :
            ((-a).val : ℤ) * (q : ℤ) + ((-b).val : ℤ) * (p : ℤ) =
              -((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) + 2 * ((p * q : ℕ) : ℤ) := by
          rw [ha_val, hb_val]; push_cast; ring
        have hphi :
            phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos =
              star (phiCusp (((-a).val : ℤ) * (q : ℤ) + ((-b).val : ℤ) * (p : ℤ)) (p * q) hpq_pos) := by
          rw [harg, phiCusp_periodic, phiCusp_neg, star_star]
        rw [hphi, ← hχa, ← hχb]
        rfl
  have hdouble :
      (2 : ℂ) * (∑ a : ZMod p, ∑ b : ZMod q,
        (χ⁻¹ a * quadTwistChar q b) *
          phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos) =
      (2 : ℂ) * (∑ a : ZMod p, ∑ b : ZMod q,
        (χ⁻¹ a * quadTwistChar q b) *
          ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)) := by
    calc (2 : ℂ) * (∑ a : ZMod p, ∑ b : ZMod q,
            (χ⁻¹ a * quadTwistChar q b) *
              phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos)
        = (∑ a : ZMod p, ∑ b : ZMod q,
            (χ⁻¹ a * quadTwistChar q b) *
              phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos) +
          (∑ a : ZMod p, ∑ b : ZMod q,
            (χ⁻¹ a * quadTwistChar q b) *
              star (phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos)) := by
            rw [← hneg_sum]; ring
      _ = ∑ a : ZMod p, ∑ b : ZMod q,
            (χ⁻¹ a * quadTwistChar q b) *
              (phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos +
                star (phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (2 : ℂ) * (∑ a : ZMod p, ∑ b : ZMod q,
            (χ⁻¹ a * quadTwistChar q b) *
              ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hre :
                phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos +
                  star (phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos) =
                2 * ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ) := by
              rw [Complex.star_def, Complex.add_conj]
              push_cast; ring
            rw [hre]; ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hdouble

end CharacterTwistsAndGaussSums

/-! ## Section 3: Sign-Free Finite-Field Vandermonde Cubic Trace Formula (`a_E = a_F³ - 3 ℓ a_F`) -/

section VandermondeCubicExtensionTrace

private theorem int_sign_eq_of_cast_eq {K : Type*} [Field K] (hchar : ringChar K ≠ 2)
    {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (heq : (a : K) = (b : K)) : a = b := by
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    apply hchar
    exact CharP.ringChar_of_prime_eq_zero Nat.prime_two h0
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals try rfl
  all_goals push_cast at heq
  · exact False.elim (one_ne_zero heq.symm)
  · exact False.elim (one_ne_zero (neg_eq_zero.mp heq.symm))
  · exact False.elim (one_ne_zero heq)
  · exfalso; apply h2; linear_combination heq
  · exact False.elim (one_ne_zero (neg_eq_zero.mp heq))
  · exfalso; apply h2; linear_combination -heq

private theorem quadraticChar_sign_cases {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (x : K) :
    quadraticChar K x = 0 ∨ quadraticChar K x = 1 ∨ quadraticChar K x = -1 := by
  by_cases hx : x = 0
  · subst hx; exact Or.inl quadraticChar_zero
  · rcases quadraticChar_dichotomy hx with h1 | hm1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr hm1)

private theorem quadratic_lagrange_vandermonde_sum
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (∑ p : F × F,
      quadraticChar F
        ((e₁ ^ 2 - p.1 * e₁ + p.2) * (e₂ ^ 2 - p.1 * e₂ + p.2) * (e₃ ^ 2 - p.1 * e₃ + p.2))) =
      (Fintype.card F : ℤ) := by
  have hd12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  have hd23 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h₂₃
  have hd31 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h₃₁
  let A : F := (e₃ - e₂) / (e₁ - e₂)
  let B : F := (e₁ - e₃) / (e₁ - e₂)
  let C : F := (e₃ - e₁) * (e₃ - e₂)
  have hB_ne : B ≠ 0 := div_ne_zero (sub_ne_zero.mpr h₃₁.symm) hd12
  let equiv2 : F × F ≃ F × F :=
    { toFun := fun p ↦ (e₁ ^ 2 - p.1 * e₁ + p.2, e₂ ^ 2 - p.1 * e₂ + p.2)
      invFun := fun u ↦
        let s := ((e₁ ^ 2 - e₂ ^ 2) - (u.1 - u.2)) / (e₁ - e₂)
        (s, u.1 - e₁ ^ 2 + s * e₁)
      left_inv := fun ⟨s, r⟩ ↦ by
        ext <;> dsimp <;> field_simp [hd12] <;> ring
      right_inv := fun ⟨u₁, u₂⟩ ↦ by
        ext <;> dsimp <;> field_simp [hd12] <;> ring }
  have hlagrange : ∀ p : F × F,
      e₃ ^ 2 - p.1 * e₃ + p.2 = A * (equiv2 p).1 + B * (equiv2 p).2 + C := by
    intro ⟨s, r⟩
    dsimp [equiv2, A, B, C]
    field_simp [hd12]
    ring
  have hstep1 :
      (∑ p : F × F,
        quadraticChar F
          ((e₁ ^ 2 - p.1 * e₁ + p.2) * (e₂ ^ 2 - p.1 * e₂ + p.2) * (e₃ ^ 2 - p.1 * e₃ + p.2))) =
      ∑ u : F × F, quadraticChar F (u.1 * u.2 * (A * u.1 + B * u.2 + C)) := by
    refine Fintype.sum_equiv equiv2 _ _ fun p ↦ ?_
    rw [hlagrange p]
    rfl
  rw [hstep1, Fintype.sum_prod_type]
  have hsplit0 :
      (∑ u₁ : F, ∑ u₂ : F, quadraticChar F (u₁ * u₂ * (A * u₁ + B * u₂ + C))) =
        ∑ u₁ ∈ Finset.univ.erase (0 : F),
          ∑ u₂ : F, quadraticChar F (u₁ * u₂ * (A * u₁ + B * u₂ + C)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    have h0 : (∑ u₂ : F, quadraticChar F ((0 : F) * u₂ * (A * 0 + B * u₂ + C))) = 0 := by
      simp
    rw [h0, zero_add]
  rw [hsplit0]
  have hreindex : ∀ u₁ ∈ Finset.univ.erase (0 : F),
      (∑ u₂ : F, quadraticChar F (u₁ * u₂ * (A * u₁ + B * u₂ + C))) =
        ∑ t : F, quadraticChar F t * quadraticChar F (u₁ * (A + B * t) + C) := by
    intro u₁ hu₁
    have hu₁_ne : u₁ ≠ 0 := (Finset.mem_erase.mp hu₁).1
    refine Fintype.sum_equiv (Equiv.mulRight₀ u₁ hu₁_ne).symm _ _ fun u₂ ↦ ?_
    set t := (Equiv.mulRight₀ u₁ hu₁_ne).symm u₂
    have hu₂ : u₂ = t * u₁ := by
      dsimp [t]; exact ((Equiv.mulRight₀ u₁ hu₁_ne).apply_symm_apply u₂).symm
    rw [hu₂]
    have hfac : u₁ * (t * u₁) * (A * u₁ + B * (t * u₁) + C) =
        u₁ ^ 2 * (t * (u₁ * (A + B * t) + C)) := by ring
    rw [hfac, map_mul, map_mul, quadraticChar_sq_one' hu₁_ne, one_mul]
  rw [Finset.sum_congr rfl hreindex, Finset.sum_comm]
  have hinner : ∀ t : F,
      (∑ u₁ ∈ Finset.univ.erase (0 : F), quadraticChar F (u₁ * (A + B * t) + C)) =
        if t = -A / B then ((Fintype.card F : ℤ) - 1) * quadraticChar F C
        else -quadraticChar F C := by
    intro t
    split_ifs with ht
    · have hAB0 : A + B * t = 0 := by rw [ht]; field_simp [hB_ne]; ring
      simp only [hAB0, mul_zero, zero_add, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul]
      have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [hpos]
      ring
    · have hAB_ne : A + B * t ≠ 0 := by
        intro h0
        apply ht
        have : B * t = -A := by linear_combination h0
        rw [eq_div_iff hB_ne, mul_comm]; exact this
      have hall : (∑ u₁ : F, quadraticChar F (u₁ * (A + B * t) + C)) = 0 := by
        have hbij : (∑ u₁ : F, quadraticChar F (u₁ * (A + B * t) + C)) =
            ∑ y : F, quadraticChar F y := by
          refine Fintype.sum_equiv
            ((Equiv.mulRight₀ (A + B * t) hAB_ne).trans (Equiv.addRight C)) _ _ fun u₁ ↦ rfl
        rw [hbij, quadraticChar_sum_zero hchar]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))] at hall
      simp only [zero_mul, zero_add] at hall
      linarith
  have hsum_t :
      (∑ t : F, quadraticChar F t *
        (∑ u₁ ∈ Finset.univ.erase (0 : F), quadraticChar F (u₁ * (A + B * t) + C))) =
      (∑ t : F, quadraticChar F t * (-quadraticChar F C)) +
        (Fintype.card F : ℤ) * quadraticChar F (-A / B) * quadraticChar F C := by
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-A / B)),
      ← Finset.add_sum_erase (s := Finset.univ) (f := fun t ↦ quadraticChar F t * (-quadraticChar F C))
        (a := -A / B) (Finset.mem_univ _)]
    simp only [↓reduceIte]
    have herase :
        (∑ t ∈ Finset.univ.erase (-A / B),
          quadraticChar F t * (if t = -A / B then ((Fintype.card F : ℤ) - 1) * quadraticChar F C
            else -quadraticChar F C)) =
        ∑ t ∈ Finset.univ.erase (-A / B), quadraticChar F t * (-quadraticChar F C) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ -A / B := (Finset.mem_erase.mp ht).1
      simp [hne]
    rw [herase]
    ring
  simp_rw [← Finset.mul_sum]
  rw [hsum_t, ← Finset.sum_mul, quadraticChar_sum_zero hchar, zero_mul, zero_add,
    mul_assoc, ← map_mul]
  have hsq_id : (-A / B) * C = (e₃ - e₂) ^ 2 := by
    dsimp [A, B, C]
    have h13 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h₃₁.symm
    field_simp [hd12, h13]
    ring
  rw [hsq_id, quadraticChar_sq_one' (sub_ne_zero.mpr h₂₃.symm), mul_one]

private def isRootlessQuad {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : F × F) : Bool :=
  decide (∀ r : F, r ^ 2 - p.1 * r + p.2 ≠ 0)

private theorem rootless_quadratic_card_and_sum
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    let cub : F → F := fun x ↦ (x - e₁) * (x - e₂) * (x - e₃)
    let aF : ℤ := - ∑ x : F, quadraticChar F (cub x)
    let Q_irr : Finset (F × F) := Finset.univ.filter (fun p ↦ isRootlessQuad p = true)
    let val2 : F × F → ℤ := fun p ↦
      quadraticChar F
        ((e₁ ^ 2 - p.1 * e₁ + p.2) * (e₂ ^ 2 - p.1 * e₂ + p.2) * (e₃ ^ 2 - p.1 * e₃ + p.2))
    2 * Q_irr.card = Fintype.card F * (Fintype.card F - 1) ∧
      2 * (∑ p ∈ Q_irr, val2 p) = (Fintype.card F : ℤ) + 3 - aF ^ 2 := by
  intro cub aF Q_irr val2
  let ℓ := Fintype.card F
  let ψ₂ : F × F → F × F := fun r ↦ (r.1 + r.2, r.1 * r.2)
  let Q_red : Finset (F × F) := Finset.univ.filter (fun p ↦ isRootlessQuad p = false)
  have hpart : (Finset.univ : Finset (F × F)) = Q_irr ∪ Q_red := by
    ext p
    simp only [Q_irr, Q_red, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    cases isRootlessQuad p <;> simp
  have hdisj : Disjoint Q_irr Q_red := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Q_irr, Q_red, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; cases h2.2
  have hψ₂_val : ∀ r : F × F, val2 (ψ₂ r) = quadraticChar F (cub r.1) * quadraticChar F (cub r.2) := by
    intro ⟨r₁, r₂⟩
    dsimp [val2, ψ₂, cub]
    rw [← map_mul]
    congr 1
    ring
  have hmem_red_iff : ∀ p : F × F, p ∈ Q_red ↔ ∃ r : F × F, ψ₂ r = p := by
    intro ⟨s, b⟩
    change (s, b) ∈ Finset.univ.filter (fun p ↦ isRootlessQuad p = false) ↔ _
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isRootlessQuad, decide_eq_false_iff_not, not_forall,
      not_ne_iff]
    constructor
    · rintro ⟨r₁, hr₁⟩
      refine ⟨(r₁, s - r₁), ?_⟩
      ext <;> dsimp [ψ₂]
      · ring
      · linear_combination -hr₁
    · rintro ⟨⟨r₁, r₂⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨r₁, by ring⟩
  have hfiber_ψ₂ : ∀ r : F × F,
      (Finset.univ.filter (fun r' : F × F ↦ ψ₂ r' = ψ₂ r)) =
        if r.1 = r.2 then {(r.1, r.1)} else {(r.1, r.2), (r.2, r.1)} := by
    intro ⟨r₁, r₂⟩
    ext ⟨a₁, a₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff : ψ₂ (a₁, a₂) = ψ₂ (r₁, r₂) ↔ (a₁ = r₁ ∧ a₂ = r₂) ∨ (a₁ = r₂ ∧ a₂ = r₁) := by
      constructor
      · intro hEq
        rcases Prod.mk.inj hEq with ⟨hs, hp⟩
        have hfac : (a₁ - r₁) * (a₁ - r₂) = 0 := by
          calc (a₁ - r₁) * (a₁ - r₂) = a₁ ^ 2 - (r₁ + r₂) * a₁ + r₁ * r₂ := by ring
            _ = a₁ ^ 2 - (a₁ + a₂) * a₁ + a₁ * a₂ := by rw [← hs, ← hp]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have ha1 : a₁ = r₁ := sub_eq_zero.mp h1
          exact Or.inl ⟨ha1, by linear_combination hs - ha1⟩
        · have ha1 : a₁ = r₂ := sub_eq_zero.mp h2
          exact Or.inr ⟨ha1, by linear_combination hs - ha1⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · ext <;> dsimp [ψ₂] <;> ring
    rw [hiff]
    split_ifs with heq
    · subst heq
      simp only [Finset.mem_singleton, Prod.mk.injEq, or_self]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  let D₂ : Finset (F × F) := Finset.univ.filter (fun r : F × F ↦ r.1 = r.2)
  let O₂ : Finset (F × F) := Finset.univ.filter (fun r : F × F ↦ r.1 ≠ r.2)
  have hD₂_eq : D₂ = Finset.univ.image (fun x : F ↦ (x, x)) := by
    ext ⟨a, b⟩
    change (a, b) ∈ Finset.univ.filter (fun r : F × F ↦ r.1 = r.2) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨a, rfl, h⟩, by rintro ⟨x, rfl, rfl⟩; rfl⟩
  have hD₂_card : D₂.card = ℓ := by
    rw [hD₂_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hO₂_card : O₂.card = ℓ * (ℓ - 1) := by
    have hunion : (Finset.univ : Finset (F × F)) = D₂ ∪ O₂ := by
      ext r; simp [D₂, O₂]; tauto
    have hdisj2 : Disjoint D₂ O₂ := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp [D₂, O₂] at h1 h2; exact h2 h1
    have htot : (Finset.univ : Finset (F × F)).card = ℓ * ℓ := by
      simp [ℓ, Fintype.card_prod]
    rw [hunion, Finset.card_union_of_disjoint hdisj2, hD₂_card] at htot
    have hle : 1 ≤ ℓ := Fintype.card_pos
    zify [hle] at htot ⊢
    linarith
  let Q_diag : Finset (F × F) := D₂.image ψ₂
  let Q_off : Finset (F × F) := O₂.image ψ₂
  have hQ_red_split : Q_red = Q_diag ∪ Q_off := by
    ext p
    rw [Finset.mem_union, hmem_red_iff]
    simp only [Q_diag, Q_off, Finset.mem_image, D₂, O₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases h : r.1 = r.2
      · exact Or.inl ⟨r, h, rfl⟩
      · exact Or.inr ⟨r, h, rfl⟩
    · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> exact ⟨r, rfl⟩
  have hQ_do_disj : Disjoint Q_diag Q_off := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r', hr', heq⟩
    simp only [D₂, O₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
    have hmem : r' ∈ Finset.univ.filter (fun x ↦ ψ₂ x = ψ₂ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    rw [hfiber_ψ₂ r] at hmem
    simp only [hr, ↓reduceIte, Finset.mem_singleton] at hmem
    rw [hmem] at hr'
    exact hr' rfl
  have hψ₂_inj_D₂ : Set.InjOn ψ₂ (D₂ : Set (F × F)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hm : r₁ ∈ Finset.univ.filter (fun x ↦ ψ₂ x = ψ₂ r₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    rcases r₂ with ⟨r₂a, r₂b⟩
    have hr₂_eq : r₂a = r₂b := (Finset.mem_filter.mp hr₂).2
    subst hr₂_eq
    rw [hfiber_ψ₂ (r₂a, r₂a)] at hm
    simpa using hm
  have hQ_diag_card : Q_diag.card = ℓ := by
    rw [Finset.card_image_of_injOn hψ₂_inj_D₂, hD₂_card]
  have hO₂_fib_card : ∀ p ∈ Q_off, (O₂.filter (fun r ↦ ψ₂ r = p)).card = 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨r₁, r₂⟩, hr, rfl⟩
    have hne : r₁ ≠ r₂ := (Finset.mem_filter.mp hr).2
    have hfeq : O₂.filter (fun r ↦ ψ₂ r = ψ₂ (r₁, r₂)) = {(r₁, r₂), (r₂, r₁)} := by
      ext x
      have h1 : x ∈ O₂.filter (fun r ↦ ψ₂ r = ψ₂ (r₁, r₂)) ↔
          x ∈ Finset.univ.filter (fun r ↦ ψ₂ r = ψ₂ (r₁, r₂)) ∧ x.1 ≠ x.2 := by
        simp [O₂, and_comm]
      rw [h1, hfiber_ψ₂ (r₁, r₂)]
      simp only [hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr rfl, hne.symm⟩
    rw [hfeq, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
  have hQ_off_two_card : 2 * Q_off.card = ℓ * (ℓ - 1) := by
    have hcount : O₂.card = ∑ p ∈ Q_off, (O₂.filter (fun r ↦ ψ₂ r = p)).card :=
      Finset.card_eq_sum_card_image ψ₂ O₂
    rw [hO₂_card] at hcount
    have hsum2 : (∑ p ∈ Q_off, (O₂.filter (fun r ↦ ψ₂ r = p)).card) = 2 * Q_off.card := by
      rw [Finset.sum_congr rfl hO₂_fib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hcard_irr : 2 * Q_irr.card = ℓ * (ℓ - 1) := by
    have htot : (Finset.univ : Finset (F × F)).card = ℓ * ℓ := by simp [ℓ, Fintype.card_prod]
    rw [hpart, Finset.card_union_of_disjoint hdisj, hQ_red_split,
      Finset.card_union_of_disjoint hQ_do_disj, hQ_diag_card] at htot
    have hle : 1 ≤ ℓ := Fintype.card_pos
    zify [hle] at htot hQ_off_two_card ⊢
    linarith
  refine ⟨hcard_irr, ?_⟩
  -- Sum of val2 over D₂ and O₂
  have hsum_D₂ : (∑ r ∈ D₂, val2 (ψ₂ r)) = (ℓ : ℤ) - 3 := by
    rw [hD₂_eq, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hroots : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]),
        Finset.card_pair h₂₃]
    have hterm : ∀ x : F, val2 (ψ₂ (x, x)) =
        if x ∈ ({e₁, e₂, e₃} : Finset F) then 0 else 1 := by
      intro x
      rw [hψ₂_val, ← sq]
      split_ifs with hx
      · have h0 : cub x = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> dsimp [cub] <;> ring
        rw [h0, quadraticChar_zero]; norm_num
      · have hne : cub x ≠ 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          dsimp [cub]
          exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx.1) (sub_ne_zero.mpr hx.2.1))
            (sub_ne_zero.mpr hx.2.2)
        exact quadraticChar_sq_one hne
    simp_rw [hterm]
    have hfilt :
        Finset.univ.filter (fun x : F ↦ x ∉ ({e₁, e₂, e₃} : Finset F)) =
          Finset.univ \ {e₁, e₂, e₃} := by
      ext x; simp
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hroots]
    have hle3 : 3 ≤ ℓ := by
      rw [← hroots]; exact Finset.card_le_univ _
    simp [ℓ, hle3]
  have hsum_Q_diag : (∑ p ∈ Q_diag, val2 p) = (ℓ : ℤ) - 3 := by
    rw [Finset.sum_image hψ₂_inj_D₂, hsum_D₂]
  have hsum_all_pairs : (∑ r : F × F, val2 (ψ₂ r)) = aF ^ 2 := by
    simp_rw [hψ₂_val]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [aF]
    ring
  have hsum_O₂ : (∑ r ∈ O₂, val2 (ψ₂ r)) = aF ^ 2 - ((ℓ : ℤ) - 3) := by
    have hunion : (Finset.univ : Finset (F × F)) = D₂ ∪ O₂ := by
      ext r; simp [D₂, O₂]; tauto
    have hdisj2 : Disjoint D₂ O₂ := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp [D₂, O₂] at h1 h2; exact h2 h1
    rw [show (∑ r : F × F, val2 (ψ₂ r)) = ∑ r ∈ (Finset.univ : Finset (F × F)), val2 (ψ₂ r) from rfl,
      hunion, Finset.sum_union hdisj2, hsum_D₂] at hsum_all_pairs
    linarith
  have hsum_Q_off : 2 * (∑ p ∈ Q_off, val2 p) = aF ^ 2 - ((ℓ : ℤ) - 3) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := ψ₂) (s := O₂) (t := Q_off)
      (fun r hr ↦ Finset.mem_image_of_mem ψ₂ hr) (fun r ↦ val2 (ψ₂ r))
    have hcongr :
        (∑ p ∈ Q_off, ∑ r ∈ O₂ with ψ₂ r = p, val2 (ψ₂ r)) = 2 * (∑ p ∈ Q_off, val2 p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h1 : (∑ r ∈ O₂ with ψ₂ r = p, val2 (ψ₂ r)) = ∑ _r ∈ O₂ with ψ₂ _r = p, val2 p := by
        refine Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [h1, Finset.sum_const, hO₂_fib_card p hp, nsmul_eq_mul]
      push_cast; rfl
    linarith
  have hsum_tot : (∑ p : F × F, val2 p) = (ℓ : ℤ) :=
    quadratic_lagrange_vandermonde_sum hchar h₁₂ h₂₃ h₃₁
  rw [show (∑ p : F × F, val2 p) = ∑ p ∈ (Finset.univ : Finset (F × F)), val2 p from rfl,
    hpart, Finset.sum_union hdisj, hQ_red_split, Finset.sum_union hQ_do_disj,
    hsum_Q_diag] at hsum_tot
  linarith

private def evalNegCub {R : Type*} [CommRing R] (c : R × R × R) (x : R) : R :=
  -x ^ 3 + c.1 * x ^ 2 - c.2.1 * x + c.2.2

private def isRootlessCub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : F × F × F) : Bool :=
  decide (∀ r : F, evalNegCub c r ≠ 0)

private theorem cubic_vandermonde_sum_eq_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (∑ c : F × F × F,
      quadraticChar F (evalNegCub c e₁ * evalNegCub c e₂ * evalNegCub c e₃)) = 0 := by
  have hd1 : (e₁ - e₂) * (e₁ - e₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₃₁.symm)
  have hd2 : (e₂ - e₁) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃)
  have hd3 : (e₃ - e₁) * (e₃ - e₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h₃₁) (sub_ne_zero.mpr h₂₃.symm)
  let equiv3 : (F × F × F) ≃ (F × F × F) :=
    { toFun := fun c ↦ (evalNegCub c e₁, evalNegCub c e₂, evalNegCub c e₃)
      invFun := fun u ↦
        let w₁ := (u.1 + e₁ ^ 3) / ((e₁ - e₂) * (e₁ - e₃))
        let w₂ := (u.2.1 + e₂ ^ 3) / ((e₂ - e₁) * (e₂ - e₃))
        let w₃ := (u.2.2 + e₃ ^ 3) / ((e₃ - e₁) * (e₃ - e₂))
        (w₁ + w₂ + w₃,
         w₁ * (e₂ + e₃) + w₂ * (e₁ + e₃) + w₃ * (e₁ + e₂),
         w₁ * (e₂ * e₃) + w₂ * (e₁ * e₃) + w₃ * (e₁ * e₂))
      left_inv := fun ⟨s₁, s₂, s₃⟩ ↦ by
        have h12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h₁₂
        have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
        have h23 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h₂₃
        have h32 : e₃ - e₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
        have h31 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h₃₁
        have h13 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h₃₁.symm
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [evalNegCub] <;>
          (field_simp [h12, h21, h23, h32, h31, h13]; ring)
      right_inv := fun ⟨u₁, u₂, u₃⟩ ↦ by
        have h12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h₁₂
        have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
        have h23 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h₂₃
        have h32 : e₃ - e₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
        have h31 : e₃ - e₁ ≠ 0 := sub_ne_zero.mpr h₃₁
        have h13 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h₃₁.symm
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [evalNegCub] <;>
          (field_simp [h12, h21, h23, h32, h31, h13]; ring) }
  have hbij :
      (∑ c : F × F × F,
        quadraticChar F (evalNegCub c e₁ * evalNegCub c e₂ * evalNegCub c e₃)) =
      ∑ u : F × F × F, quadraticChar F (u.1 * u.2.1 * u.2.2) :=
    Fintype.sum_equiv equiv3 _ _ fun _ ↦ rfl
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, map_mul, ← Finset.mul_sum, quadraticChar_sum_zero hchar,
    mul_zero, Finset.sum_const_zero]

private def vietaCub {R : Type*} [CommRing R] (r : R × R × R) : R × R × R :=
  (r.1 + r.2.1 + r.2.2, r.1 * r.2.1 + r.1 * r.2.2 + r.2.1 * r.2.2, r.1 * r.2.1 * r.2.2)

private theorem evalNegCub_vietaCub {R : Type*} [CommRing R] (r : R × R × R) (x : R) :
    evalNegCub (vietaCub r) x = (r.1 - x) * (r.2.1 - x) * (r.2.2 - x) := by
  rcases r with ⟨r₁, r₂, r₃⟩
  dsimp [evalNegCub, vietaCub]
  ring

private theorem vietaCub_eq_iff_perm {F : Type*} [Field F] (a r : F × F × F) :
    vietaCub a = vietaCub r ↔
      (a = (r.1, r.2.1, r.2.2) ∨ a = (r.1, r.2.2, r.2.1) ∨
       a = (r.2.1, r.1, r.2.2) ∨ a = (r.2.1, r.2.2, r.1) ∨
       a = (r.2.2, r.1, r.2.1) ∨ a = (r.2.2, r.2.1, r.1)) := by
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases r with ⟨r₁, r₂, r₃⟩
  dsimp only
  have htwo : ∀ {b₁ b₂ s₁ s₂ : F}, b₁ + b₂ = s₁ + s₂ → b₁ * b₂ = s₁ * s₂ →
      (b₁ = s₁ ∧ b₂ = s₂) ∨ (b₁ = s₂ ∧ b₂ = s₁) := by
    intro b₁ b₂ s₁ s₂ hs hp
    have hfac : (b₁ - s₁) * (b₁ - s₂) = 0 := by
      calc (b₁ - s₁) * (b₁ - s₂) = b₁ ^ 2 - (s₁ + s₂) * b₁ + s₁ * s₂ := by ring
        _ = b₁ ^ 2 - (b₁ + b₂) * b₁ + b₁ * b₂ := by rw [← hs, ← hp]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hb1 : b₁ = s₁ := sub_eq_zero.mp h1
      exact Or.inl ⟨hb1, by linear_combination hs - hb1⟩
    · have hb1 : b₁ = s₂ := sub_eq_zero.mp h2
      exact Or.inr ⟨hb1, by linear_combination hs - hb1⟩
  constructor
  · intro heq
    have hpoly : (r₁ - a₁) * (r₂ - a₁) * (r₃ - a₁) = 0 := by
      rw [← evalNegCub_vietaCub (r₁, r₂, r₃) a₁, ← heq, evalNegCub_vietaCub (a₁, a₂, a₃) a₁]
      ring
    rcases Prod.mk.inj heq with ⟨hs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsp, _⟩
    dsimp [vietaCub] at hs hsp
    rcases mul_eq_zero.mp hpoly with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have ha1 : a₁ = r₁ := (sub_eq_zero.mp h1).symm
        subst ha1
        have hs2 : a₂ + a₃ = r₂ + r₃ := by linear_combination hs
        have hp2 : a₂ * a₃ = r₂ * r₃ := by linear_combination hsp - a₁ * hs2
        rcases htwo hs2 hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have ha1 : a₁ = r₂ := (sub_eq_zero.mp h2).symm
        subst ha1
        have hs2 : a₂ + a₃ = r₁ + r₃ := by linear_combination hs
        have hp2 : a₂ * a₃ = r₁ * r₃ := by linear_combination hsp - a₁ * hs2
        rcases htwo hs2 hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have ha1 : a₁ = r₃ := (sub_eq_zero.mp h3).symm
      subst ha1
      have hs2 : a₂ + a₃ = r₁ + r₂ := by linear_combination hs
      have hp2 : a₂ * a₃ = r₁ * r₂ := by linear_combination hsp - a₁ * hs2
      rcases htwo hs2 hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (h | h | h | h | h | h) <;> rw [h] <;>
      (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [vietaCub] <;> ring)

private theorem fiber_vietaCub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (r : F × F × F) :
    (Finset.univ.filter (fun r' : F × F × F ↦ vietaCub r' = vietaCub r)) =
      if r.1 = r.2.1 ∧ r.2.1 = r.2.2 then {(r.1, r.1, r.1)}
      else if r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2 then
        {(r.1, r.2.1, r.2.2), (r.1, r.2.2, r.2.1), (r.2.1, r.1, r.2.2),
         (r.2.1, r.2.2, r.1), (r.2.2, r.1, r.2.1), (r.2.2, r.2.1, r.1)}
      else if r.1 = r.2.1 then {(r.1, r.1, r.2.2), (r.1, r.2.2, r.1), (r.2.2, r.1, r.1)}
      else if r.1 = r.2.2 then {(r.1, r.1, r.2.1), (r.1, r.2.1, r.1), (r.2.1, r.1, r.1)}
      else {(r.2.1, r.2.1, r.1), (r.2.1, r.1, r.2.1), (r.1, r.2.1, r.2.1)} := by
  rcases r with ⟨r₁, r₂, r₃⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, vietaCub_eq_iff_perm]
  split_ifs with hall hdist h12 h13
  · rcases hall with ⟨rfl, rfl⟩
    simp
  · simp
  · subst h12
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · subst h13
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have h23 : r₂ = r₃ := by
      by_contra hne23
      exact hdist ⟨h12, hne23, h13⟩
    subst h23
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem rootless_cubic_card_and_sum
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hchar : ringChar F ≠ 2)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    let cub : F → F := fun x ↦ (x - e₁) * (x - e₂) * (x - e₃)
    let aF : ℤ := - ∑ x : F, quadraticChar F (cub x)
    let C_irr : Finset (F × F × F) := Finset.univ.filter (fun c ↦ isRootlessCub c = true)
    let val3 : F × F × F → ℤ := fun c ↦
      quadraticChar F (evalNegCub c e₁ * evalNegCub c e₂ * evalNegCub c e₃)
    3 * C_irr.card = Fintype.card F ^ 3 - Fintype.card F ∧
      3 * (∑ c ∈ C_irr, val3 c) = -aF ^ 3 + (3 * (Fintype.card F : ℤ) + 1) * aF := by
  intro cub aF C_irr val3
  let ℓ := Fintype.card F
  let Q_irr : Finset (F × F) := Finset.univ.filter (fun p ↦ isRootlessQuad p = true)
  let val2 : F × F → ℤ := fun p ↦
    quadraticChar F
      ((e₁ ^ 2 - p.1 * e₁ + p.2) * (e₂ ^ 2 - p.1 * e₂ + p.2) * (e₃ ^ 2 - p.1 * e₃ + p.2))
  obtain ⟨hQ_card, hQ_sum⟩ := rootless_quadratic_card_and_sum hchar h₁₂ h₂₃ h₃₁
  let φ_lq : F × (F × F) → F × F × F := fun rq ↦
    (rq.1 + rq.2.1, rq.1 * rq.2.1 + rq.2.2, rq.1 * rq.2.2)
  let ψ₃ : F × F × F → F × F × F := vietaCub
  let S_lq_src : Finset (F × (F × F)) := Finset.univ ×ˢ Q_irr
  let C_lq : Finset (F × F × F) := S_lq_src.image φ_lq
  let C_sp : Finset (F × F × F) := Finset.univ.image ψ₃
  have heval_lq : ∀ (rq : F × (F × F)) (x : F),
      evalNegCub (φ_lq rq) x = (rq.1 - x) * (x ^ 2 - rq.2.1 * x + rq.2.2) := by
    intro ⟨r, s, p⟩ x; dsimp [evalNegCub, φ_lq]; ring
  have heval_sp : ∀ (r : F × F × F) (x : F),
      evalNegCub (ψ₃ r) x = (r.1 - x) * (r.2.1 - x) * (r.2.2 - x) :=
    evalNegCub_vietaCub
  have hQ_irr_iff : ∀ p : F × F, p ∈ Q_irr ↔ ∀ x : F, x ^ 2 - p.1 * x + p.2 ≠ 0 := by
    intro p; simp [Q_irr, isRootlessQuad]
  have hφ_lq_inj : Set.InjOn φ_lq (S_lq_src : Set (F × (F × F))) := by
    intro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ heq
    have hq₁ : ∀ x : F, x ^ 2 - q₁.1 * x + q₁.2 ≠ 0 :=
      (hQ_irr_iff q₁).mp (Finset.mem_product.mp h₁).2
    have h0 : evalNegCub (φ_lq (r₁, q₁)) r₂ = 0 := by
      rw [heq, heval_lq]; simp
    rw [heval_lq] at h0
    have hr_eq : r₁ = r₂ := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hq₁ r₂))
    subst hr_eq
    rcases Prod.mk.inj heq with ⟨hs, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hsp, _⟩
    have hq1_eq : q₁.1 = q₂.1 := by linear_combination hs
    have hq2_eq : q₁.2 = q₂.2 := by linear_combination hsp - r₁ * hq1_eq
    ext <;> simp [hq1_eq, hq2_eq]
  have hdisj_irr_lq : Disjoint C_irr C_lq := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₂ with ⟨⟨r, q⟩, _, rfl⟩
    have h1 : ∀ x : F, evalNegCub (φ_lq (r, q)) x ≠ 0 := by
      simpa [C_irr, isRootlessCub] using hc₁
    exact h1 r (by rw [heval_lq]; simp)
  have hdisj_irr_sp : Disjoint C_irr C_sp := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₂ with ⟨⟨r₁, r₂, r₃⟩, _, rfl⟩
    have h1 : ∀ x : F, evalNegCub (ψ₃ (r₁, r₂, r₃)) x ≠ 0 := by
      simpa [C_irr, isRootlessCub] using hc₁
    exact h1 r₁ (by rw [heval_sp]; simp)
  have hdisj_lq_sp : Disjoint C_lq C_sp := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨⟨r, q⟩, hsrc, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨⟨r₁, r₂, r₃⟩, _, heq⟩
    have hq : ∀ x : F, x ^ 2 - q.1 * x + q.2 ≠ 0 :=
      (hQ_irr_iff q).mp (Finset.mem_product.mp hsrc).2
    have hpoly : ∀ x : F, (r - x) * (x ^ 2 - q.1 * x + q.2) =
        (r₁ - x) * (r₂ - x) * (r₃ - x) := fun x ↦ by
      rw [← heval_lq (r, q) x, ← heq, heval_sp (r₁, r₂, r₃) x]
    by_cases h1 : r₁ = r
    · by_cases h2 : r₂ = r
      · by_cases h3 : r₃ = r
        · rw [h1, h2, h3] at heq
          rcases Prod.mk.inj heq with ⟨hs, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hsp, _⟩
          dsimp [ψ₃, vietaCub, φ_lq] at hs hsp
          exact hq r (by linear_combination 2 * r * hs - hsp)
        · have h0 := hpoly r₃
          simp only [sub_self, mul_zero] at h0
          exact hq r₃ ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm h3)))
      · have h0 := hpoly r₂
        simp only [sub_self, mul_zero, zero_mul] at h0
        exact hq r₂ ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm h2)))
    · have h0 := hpoly r₁
      simp only [sub_self, zero_mul] at h0
      exact hq r₁ ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm h1)))
  have hcover : (Finset.univ : Finset (F × F × F)) = C_irr ∪ (C_lq ∪ C_sp) := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    by_cases hc : isRootlessCub c = true
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · right
      have hex : ∃ r : F, evalNegCub c r = 0 := by
        have hf : isRootlessCub c = false := Bool.eq_false_iff.mpr hc
        simpa [isRootlessCub, Bool.decide_eq_false] using hf
      obtain ⟨r, hr0⟩ := hex
      let q : F × F := (c.1 - r, c.2.1 - r * (c.1 - r))
      have hceq : φ_lq (r, q) = c := by
        rcases c with ⟨c₁, c₂, c₃⟩
        dsimp [evalNegCub] at hr0
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [φ_lq, q]
        · ring
        · ring
        · linear_combination -hr0
      by_cases hq : isRootlessQuad q = true
      · left
        refine Finset.mem_image.mpr ⟨(r, q), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hceq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      · right
        have hex2 : ∃ r₁ : F, r₁ ^ 2 - q.1 * r₁ + q.2 = 0 := by
          have hf2 : isRootlessQuad q = false := Bool.eq_false_iff.mpr hq
          simpa [isRootlessQuad, Bool.decide_eq_false] using hf2
        obtain ⟨r₁, hr₁⟩ := hex2
        refine Finset.mem_image.mpr ⟨(r, r₁, q.1 - r₁), Finset.mem_univ _, ?_⟩
        rw [← hceq]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [ψ₃, vietaCub, φ_lq]
        · ring
        · linear_combination -hr₁
        · linear_combination -r * hr₁
  -- Cardinality and sum on C_lq
  have hC_lq_two_card : 2 * C_lq.card = ℓ ^ 2 * (ℓ - 1) := by
    rw [Finset.card_image_of_injOn hφ_lq_inj, Finset.card_product, Finset.card_univ]
    change 2 * (ℓ * Q_irr.card) = ℓ ^ 2 * (ℓ - 1)
    calc 2 * (ℓ * Q_irr.card) = ℓ * (2 * Q_irr.card) := by ring
      _ = ℓ * (ℓ * (ℓ - 1)) := by rw [hQ_card]
      _ = ℓ ^ 2 * (ℓ - 1) := by ring
  have hC_lq_two_sum : 2 * (∑ c ∈ C_lq, val3 c) = -aF * ((ℓ : ℤ) + 3 - aF ^ 2) := by
    rw [Finset.sum_image hφ_lq_inj]
    have hval_lq' : ∀ rq : F × (F × F),
        val3 (φ_lq rq) = quadraticChar F (cub rq.1) * val2 rq.2 := by
      intro ⟨r, s, p⟩
      dsimp [val3, val2, cub]
      simp only [heval_lq]
      rw [← map_mul]
      congr 1; ring
    simp_rw [hval_lq']
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hr_sum : (∑ r : F, quadraticChar F (cub r)) = -aF := by dsimp [aF]; ring
    rw [hr_sum]
    linear_combination -aF * hQ_sum
  -- Partition F^3 into T₁ (all 3 equal), T₂ (exactly 2 equal), T₃ (all 3 distinct)
  let T₁ : Finset (F × F × F) :=
    Finset.univ.filter (fun r : F × F × F ↦ r.1 = r.2.1 ∧ r.2.1 = r.2.2)
  let T₃ : Finset (F × F × F) :=
    Finset.univ.filter (fun r : F × F × F ↦ r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2)
  let T₂ : Finset (F × F × F) := Finset.univ \ (T₁ ∪ T₃)
  have hT₁₃_disj : Disjoint T₁ T₃ := by
    rw [Finset.disjoint_left]
    intro r h1 h2; simp [T₁, T₃] at h1 h2; exact h2.1 h1.1
  have hψ₃_val : ∀ r : F × F × F,
      val3 (ψ₃ r) =
        quadraticChar F (cub r.1) * quadraticChar F (cub r.2.1) * quadraticChar F (cub r.2.2) := by
    intro ⟨r₁, r₂, r₃⟩
    dsimp [val3, cub]
    simp only [heval_sp]
    rw [← map_mul, ← map_mul]
    congr 1; ring
  have hfiber_ψ₃ : ∀ r : F × F × F,
      (Finset.univ.filter (fun r' : F × F × F ↦ ψ₃ r' = ψ₃ r)) =
        if r.1 = r.2.1 ∧ r.2.1 = r.2.2 then {(r.1, r.1, r.1)}
        else if r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2 then
          {(r.1, r.2.1, r.2.2), (r.1, r.2.2, r.2.1), (r.2.1, r.1, r.2.2),
           (r.2.1, r.2.2, r.1), (r.2.2, r.1, r.2.1), (r.2.2, r.2.1, r.1)}
        else if r.1 = r.2.1 then {(r.1, r.1, r.2.2), (r.1, r.2.2, r.1), (r.2.2, r.1, r.1)}
        else if r.1 = r.2.2 then {(r.1, r.1, r.2.1), (r.1, r.2.1, r.1), (r.2.1, r.1, r.1)}
        else {(r.2.1, r.2.1, r.1), (r.2.1, r.1, r.2.1), (r.1, r.2.1, r.2.1)} :=
    fiber_vietaCub
  -- Exact fiber sizes 1 on T₁, 3 on T₂, 6 on T₃
  have hfib_card : ∀ r : F × F × F,
      (Finset.univ.filter (fun r' ↦ ψ₃ r' = ψ₃ r)).card =
        if r ∈ T₁ then 1 else if r ∈ T₃ then 6 else 3 := by
    intro r
    rw [hfiber_ψ₃ r]
    have hpair3 : ∀ {u v : F}, u ≠ v →
        ({(u, u, v), (u, v, u), (v, u, u)} : Finset (F × F × F)).card = 3 := by
      intro u v huv
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto),
        Finset.card_pair (by intro h; exact huv (Prod.mk.inj h).1)]
    by_cases h1 : r.1 = r.2.1 ∧ r.2.1 = r.2.2
    · have hm1 : r ∈ T₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [ite_eq_left h1, ite_eq_left hm1, Finset.card_singleton]
    · have hnm1 : r ∉ T₁ := fun hm ↦ h1 (Finset.mem_filter.mp hm).2
      rw [ite_eq_right h1, ite_eq_right hnm1]
      by_cases h3 : r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2
      · have hm3 : r ∈ T₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        rw [ite_eq_left h3, ite_eq_left hm3]
        rcases h3 with ⟨hne12, hne23, hne13⟩
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto),
          Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto),
          Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto),
          Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto),
          Finset.card_pair (by intro h; exact hne12 (Prod.mk.inj (Prod.mk.inj h).2).1)]
      · have hnm3 : r ∉ T₃ := fun hm ↦ h3 (Finset.mem_filter.mp hm).2
        rw [ite_eq_right h3, ite_eq_right hnm3]
        split_ifs with h12 h13
        · exact hpair3 (fun h ↦ h1 ⟨h12, h12.symm.trans h⟩)
        · exact hpair3 (fun h ↦ h12 h)
        · exact hpair3 (fun h ↦ h12 h.symm)
  -- Moreover, each fiber stays inside T₁, T₂, or T₃ respectively!
  have hfib_in_T : ∀ (S : Finset (F × F × F)) (m : ℕ),
      (S = T₁ ∧ m = 1 ∨ S = T₂ ∧ m = 3 ∨ S = T₃ ∧ m = 6) →
      (∀ r ∈ S, Finset.univ.filter (fun r' ↦ ψ₃ r' = ψ₃ r) ⊆ S) ∧
      (∀ p ∈ S.image ψ₃, (S.filter (fun r ↦ ψ₃ r = p)).card = m) := by
    intro S m hSm
    have hsub : ∀ r ∈ S, Finset.univ.filter (fun r' ↦ ψ₃ r' = ψ₃ r) ⊆ S := by
      intro r hr r' hr'
      have heq : ψ₃ r' = ψ₃ r := (Finset.mem_filter.mp hr').2
      have hcard_eq :
          (Finset.univ.filter (fun x ↦ ψ₃ x = ψ₃ r')).card =
            (Finset.univ.filter (fun x ↦ ψ₃ x = ψ₃ r)).card := by
        congr 1; ext x; simp [heq]
      rw [hfib_card r', hfib_card r] at hcard_eq
      rcases hSm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [hr, ↓reduceIte] at hcard_eq
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hcard_eq
        split_ifs at hcard_eq <;> omega
      · have hnot1 : r ∉ T₁ := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ h)
        have hnot3 : r ∉ T₃ := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ h)
        simp only [hnot1, hnot3, ↓reduceIte] at hcard_eq
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu ↦ ?_⟩
        rcases Finset.mem_union.mp hu with h1' | h3'
        · simp only [h1', ↓reduceIte] at hcard_eq; omega
        · by_cases h1'' : r' ∈ T₁
          · simp only [h1'', ↓reduceIte] at hcard_eq; omega
          · simp only [h1'', h3', ↓reduceIte] at hcard_eq; omega
      · have hnot1 : r ∉ T₁ := Finset.disjoint_right.mp hT₁₃_disj hr
        simp only [hnot1, hr, ↓reduceIte] at hcard_eq
        by_cases h1' : r' ∈ T₁
        · simp only [h1', ↓reduceIte] at hcard_eq; omega
        · simp only [h1', ↓reduceIte] at hcard_eq
          by_contra hnot3
          simp only [hnot3, ↓reduceIte] at hcard_eq; omega
    refine ⟨hsub, fun p hp ↦ ?_⟩
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    have hfeq : S.filter (fun r' ↦ ψ₃ r' = ψ₃ r) =
        Finset.univ.filter (fun r' ↦ ψ₃ r' = ψ₃ r) := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub r hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩
    rw [hfeq, hfib_card r]
    rcases hSm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hr]
    · have hnot1 : r ∉ T₁ := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ h)
      have hnot3 : r ∉ T₃ := fun h ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ h)
      simp [hnot1, hnot3]
    · simp [Finset.disjoint_right.mp hT₁₃_disj hr, hr]
  -- Disjointness of ψ₃(T₁), ψ₃(T₂), ψ₃(T₃) and union = C_sp
  let C_sp₁ := T₁.image ψ₃
  let C_sp₂ := T₂.image ψ₃
  let C_sp₃ := T₃.image ψ₃
  have hT_part : (Finset.univ : Finset (F × F × F)) = T₁ ∪ (T₂ ∪ T₃) := by
    ext r
    simp only [T₂, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hC_sp_part : C_sp = C_sp₁ ∪ (C_sp₂ ∪ C_sp₃) := by
    dsimp [C_sp, C_sp₁, C_sp₂, C_sp₃]
    rw [hT_part, Finset.image_union, Finset.image_union]
  have hdisj_img : ∀ {A B : Finset (F × F × F)},
      Disjoint A B → (∀ r ∈ A, Finset.univ.filter (fun r' ↦ ψ₃ r' = ψ₃ r) ⊆ A) →
      Disjoint (A.image ψ₃) (B.image ψ₃) := by
    intro A B hAB hsubA
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨rA, hrA, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨rB, hrB, heq⟩
    have hmA : rB ∈ A := hsubA rA hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    exact Finset.disjoint_left.mp hAB hmA hrB
  have hT₁₂_disj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  have hT₂₃_disj : Disjoint T₂ T₃ := by
    rw [Finset.disjoint_left]; intro r h2 h3; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h3)
  have hsp_disj₁₂ : Disjoint C_sp₁ C_sp₂ :=
    hdisj_img hT₁₂_disj (hfib_in_T T₁ 1 (Or.inl ⟨rfl, rfl⟩)).1
  have hsp_disj₁₃ : Disjoint C_sp₁ C_sp₃ :=
    hdisj_img hT₁₃_disj (hfib_in_T T₁ 1 (Or.inl ⟨rfl, rfl⟩)).1
  have hsp_disj₂₃ : Disjoint C_sp₂ C_sp₃ :=
    hdisj_img hT₂₃_disj (hfib_in_T T₂ 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  -- Cardinalities and val3 sums of T₁, T₂, T₃
  have hT₁_eq : T₁ = Finset.univ.image (fun x : F ↦ (x, x, x)) := by
    ext ⟨a, b, c⟩
    change (a, b, c) ∈ Finset.univ.filter (fun r : F × F × F ↦ r.1 = r.2.1 ∧ r.2.1 = r.2.2) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a, rfl, h1, h1.trans h2⟩,
      by rintro ⟨x, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have hT₁_card : T₁.card = ℓ := by
    rw [hT₁_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hT₁_sum : (∑ r ∈ T₁, val3 (ψ₃ r)) = -aF := by
    rw [hT₁_eq, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hcube_qc : ∀ x : F, val3 (ψ₃ (x, x, x)) = quadraticChar F (cub x) := by
      intro x
      rw [hψ₃_val]
      rcases quadraticChar_sign_cases (cub x) with h0 | h1 | hm1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    simp_rw [hcube_qc]
    dsimp [aF]; ring
  let P_neq : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2)
  let P_diag : Finset (F × F) := Finset.univ.image (fun x : F ↦ (x, x))
  have hP_part : (Finset.univ : Finset (F × F)) = P_neq ∪ P_diag := by
    ext ⟨a, b⟩
    change (a, b) ∈ (Finset.univ : Finset (F × F)) ↔
      (a, b) ∈ Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2) ∪
        Finset.univ.image (fun x : F ↦ (x, x))
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Prod.mk.injEq, true_and, true_iff]
    by_cases h : a = b
    · exact Or.inr ⟨a, rfl, h⟩
    · exact Or.inl h
  have hP_disj : Disjoint P_neq P_diag := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1' h2'
    have hne : a ≠ b := (Finset.mem_filter.mp h1').2
    rcases Finset.mem_image.mp h2' with ⟨x, _, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact hne rfl
  have hP_neq_card : P_neq.card = ℓ * (ℓ - 1) := by
    have htot : (Finset.univ : Finset (F × F)).card = ℓ * ℓ := by simp [ℓ, Fintype.card_prod]
    have hdiag_c : P_diag.card = ℓ := by
      dsimp [P_diag]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
    rw [hP_part, Finset.card_union_of_disjoint hP_disj, hdiag_c] at htot
    have hle : 1 ≤ ℓ := Fintype.card_pos
    zify [hle] at htot ⊢; linarith
  let emb₂₁ : F × F → F × F × F := fun p ↦ (p.1, p.1, p.2)
  let emb₂₂ : F × F → F × F × F := fun p ↦ (p.1, p.2, p.1)
  let emb₂₃ : F × F → F × F × F := fun p ↦ (p.2, p.1, p.1)
  have hinj₂₁ : Function.Injective emb₂₁ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    rfl
  have hinj₂₂ : Function.Injective emb₂₂ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    rfl
  have hinj₂₃ : Function.Injective emb₂₃ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, _⟩
    rfl
  have hT₂_decomp : T₂ = P_neq.image emb₂₁ ∪ (P_neq.image emb₂₂ ∪ P_neq.image emb₂₃) := by
    ext ⟨a, b, c⟩
    change (a, b, c) ∈ Finset.univ \
        (Finset.univ.filter (fun r : F × F × F ↦ r.1 = r.2.1 ∧ r.2.1 = r.2.2) ∪
         Finset.univ.filter (fun r : F × F × F ↦ r.1 ≠ r.2.1 ∧ r.2.1 ≠ r.2.2 ∧ r.1 ≠ r.2.2)) ↔
      (a, b, c) ∈ (Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2)).image emb₂₁ ∪
        ((Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2)).image emb₂₂ ∪
         (Finset.univ.filter (fun p : F × F ↦ p.1 ≠ p.2)).image emb₂₃)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_image, Prod.exists, emb₂₁, emb₂₂, emb₂₃, Prod.mk.injEq]
    constructor
    · intro hnot
      rw [not_or] at hnot
      rcases hnot with ⟨hnot_all, hnot_dist⟩
      by_cases hab : a = b
      · subst hab
        exact Or.inl ⟨a, c, fun h ↦ hnot_all ⟨rfl, h⟩, rfl, rfl, rfl⟩
      · by_cases hbc : b = c
        · subst hbc
          exact Or.inr (Or.inr ⟨b, a, Ne.symm hab, rfl, rfl, rfl⟩)
        · have hac : a = c := by
            by_contra hne
            exact hnot_dist ⟨hab, hbc, hne⟩
          subst hac
          exact Or.inr (Or.inl ⟨a, b, hab, rfl, rfl, rfl⟩)
    · rintro (⟨r, u, hru, rfl, rfl, rfl⟩ | ⟨r, u, hru, rfl, rfl, rfl⟩ | ⟨r, u, hru, rfl, rfl, rfl⟩)
      · exact fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hru h2; exact h1 rfl
      · exact fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, _, h3⟩; exact hru h1; exact h3 rfl
      · exact fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩; exact hru h1.symm; exact h2 rfl
  have hT₂_disj1 :
      Disjoint (P_neq.image emb₂₁) (P_neq.image emb₂₂ ∪ P_neq.image emb₂₃) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨r, u⟩, hru, rfl⟩
    have hne : r ≠ u := (Finset.mem_filter.mp hru).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · rcases Finset.mem_image.mp h2a with ⟨⟨r', u'⟩, _, hEq⟩
      dsimp [emb₂₁, emb₂₂] at hEq
      rcases Prod.mk.inj hEq with ⟨h1', hrest⟩
      rcases Prod.mk.inj hrest with ⟨_, h3'⟩
      exact hne (h1'.symm.trans h3')
    · rcases Finset.mem_image.mp h2b with ⟨⟨r', u'⟩, _, hEq⟩
      dsimp [emb₂₁, emb₂₃] at hEq
      rcases Prod.mk.inj hEq with ⟨_, hrest⟩
      rcases Prod.mk.inj hrest with ⟨h2', h3'⟩
      exact hne (h2'.symm.trans h3')
  have hT₂_disj2 :
      Disjoint (P_neq.image emb₂₂) (P_neq.image emb₂₃) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨r, u⟩, hru, rfl⟩
    have hne : r ≠ u := (Finset.mem_filter.mp hru).2
    rcases Finset.mem_image.mp h2 with ⟨⟨r', u'⟩, _, hEq⟩
    dsimp [emb₂₂, emb₂₃] at hEq
    rcases Prod.mk.inj hEq with ⟨_, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h2', h3'⟩
    exact hne (h3'.symm.trans h2')
  have hT₂_card : T₂.card = 3 * (ℓ * (ℓ - 1)) := by
    rw [hT₂_decomp, Finset.card_union_of_disjoint hT₂_disj1,
      Finset.card_union_of_disjoint hT₂_disj2,
      Finset.card_image_of_injective _ hinj₂₁,
      Finset.card_image_of_injective _ hinj₂₂,
      Finset.card_image_of_injective _ hinj₂₃,
      hP_neq_card]
    ring
  have hP_neq_sum :
      (∑ p ∈ P_neq, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2)) =
        -((ℓ : ℤ) - 4) * aF := by
    have hroots : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]), Finset.card_pair h₂₃]
    have hsq_sum : (∑ r : F, (quadraticChar F (cub r)) ^ 2) = (ℓ : ℤ) - 3 := by
      have hterm : ∀ x : F, (quadraticChar F (cub x)) ^ 2 =
          if x ∈ ({e₁, e₂, e₃} : Finset F) then 0 else 1 := by
        intro x
        split_ifs with hx
        · have h0 : cub x = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> dsimp [cub] <;> ring
          rw [h0, quadraticChar_zero]; norm_num
        · have hne : cub x ≠ 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            dsimp [cub]
            exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx.1) (sub_ne_zero.mpr hx.2.1))
              (sub_ne_zero.mpr hx.2.2)
          exact quadraticChar_sq_one hne
      simp_rw [hterm]
      have hfilt :
          Finset.univ.filter (fun x : F ↦ x ∉ ({e₁, e₂, e₃} : Finset F)) =
            Finset.univ \ {e₁, e₂, e₃} := by
        ext x; simp
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hroots]
      have hle3 : 3 ≤ ℓ := by rw [← hroots]; exact Finset.card_le_univ _
      simp [ℓ, hle3]
    have hall_p :
        (∑ p : F × F, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2)) =
          ((ℓ : ℤ) - 3) * (-aF) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsq_sum]
      have hr : (∑ u : F, quadraticChar F (cub u)) = -aF := by dsimp [aF]; ring
      rw [hr]
    have hdiag_p :
        (∑ p ∈ P_diag, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2)) = -aF := by
      dsimp [P_diag]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      have hc : ∀ x : F, (quadraticChar F (cub x)) ^ 2 * quadraticChar F (cub x) =
          quadraticChar F (cub x) := by
        intro x
        rcases quadraticChar_sign_cases (cub x) with h0 | h1 | hm1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      simp_rw [hc]
      dsimp [aF]; ring
    rw [show (∑ p : F × F, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2)) =
      ∑ p ∈ (Finset.univ : Finset (F × F)), _ from rfl,
      hP_part, Finset.sum_union hP_disj, hdiag_p] at hall_p
    linarith
  have hT₂_sum : (∑ r ∈ T₂, val3 (ψ₃ r)) = 3 * (-((ℓ : ℤ) - 4) * aF) := by
    rw [hT₂_decomp, Finset.sum_union hT₂_disj1, Finset.sum_union hT₂_disj2,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂₁ h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂₂ h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂₃ h)]
    have h1 : (∑ p ∈ P_neq, val3 (ψ₃ (emb₂₁ p))) =
        ∑ p ∈ P_neq, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp [emb₂₁]; rw [hψ₃_val]; ring
    have h2 : (∑ p ∈ P_neq, val3 (ψ₃ (emb₂₂ p))) =
        ∑ p ∈ P_neq, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp [emb₂₂]; rw [hψ₃_val]; ring
    have h3 : (∑ p ∈ P_neq, val3 (ψ₃ (emb₂₃ p))) =
        ∑ p ∈ P_neq, (quadraticChar F (cub p.1)) ^ 2 * quadraticChar F (cub p.2) := by
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp [emb₂₃]; rw [hψ₃_val]; ring
    rw [h1, h2, h3, hP_neq_sum]
    ring
  have hT₃_card : T₃.card = ℓ * (ℓ - 1) * (ℓ - 2) := by
    have htot : (Finset.univ : Finset (F × F × F)).card = ℓ ^ 3 := by
      simp [ℓ, Fintype.card_prod]; ring
    rw [hT_part, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hT₁₂_disj, hT₁₃_disj⟩),
      Finset.card_union_of_disjoint hT₂₃_disj, hT₁_card, hT₂_card] at htot
    have hroots : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]), Finset.card_pair h₂₃]
    have hle2 : 2 ≤ ℓ := by
      have : 3 ≤ ℓ := by rw [← hroots]; exact Finset.card_le_univ _
      omega
    have hle1 : 1 ≤ ℓ := by omega
    zify [hle1, hle2] at htot ⊢
    linarith
  have hT₃_sum : (∑ r ∈ T₃, val3 (ψ₃ r)) = -aF ^ 3 + (3 * (ℓ : ℤ) - 11) * aF := by
    have hall3 : (∑ r : F × F × F, val3 (ψ₃ r)) = -aF ^ 3 := by
      have hr : (∑ u : F, quadraticChar F (cub u)) = -aF := by dsimp [aF]; ring
      have hp2 : (∑ p : F × F, quadraticChar F (cub p.1) * quadraticChar F (cub p.2)) = aF ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hr]
        ring
      simp_rw [hψ₃_val, mul_assoc]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hp2, ← Finset.sum_mul, hr]
      ring
    rw [show (∑ r : F × F × F, val3 (ψ₃ r)) = ∑ r ∈ (Finset.univ : Finset (F × F × F)), _ from rfl,
      hT_part, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hT₁₂_disj, hT₁₃_disj⟩),
      Finset.sum_union hT₂₃_disj, hT₁_sum, hT₂_sum] at hall3
    linear_combination hall3
  -- Deduce 6 * C_sp.card and 6 * sum_{C_sp} val3 from fiber sizes (1, 3, 6)
  have hfib_sum_card : ∀ (S : Finset (F × F × F)) (m : ℕ),
      (∀ p ∈ S.image ψ₃, (S.filter (fun r ↦ ψ₃ r = p)).card = m) →
      m * (S.image ψ₃).card = S.card ∧
        (m : ℤ) * (∑ p ∈ S.image ψ₃, val3 p) = ∑ r ∈ S, val3 (ψ₃ r) := by
    intro S m hm
    have hc := Finset.card_eq_sum_card_image ψ₃ S
    have hc' : (∑ p ∈ S.image ψ₃, (S.filter (fun r ↦ ψ₃ r = p)).card) = m * (S.image ψ₃).card := by
      rw [Finset.sum_congr rfl hm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hs := Finset.sum_fiberwise_of_maps_to (g := ψ₃) (s := S) (t := S.image ψ₃)
      (fun r hr ↦ Finset.mem_image_of_mem ψ₃ hr) (fun r ↦ val3 (ψ₃ r))
    have hs' :
        (∑ p ∈ S.image ψ₃, ∑ r ∈ S with ψ₃ r = p, val3 (ψ₃ r)) =
          (m : ℤ) * (∑ p ∈ S.image ψ₃, val3 p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h1 : (∑ r ∈ S with ψ₃ r = p, val3 (ψ₃ r)) = ∑ _r ∈ S with ψ₃ _r = p, val3 p :=
        Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [h1, Finset.sum_const, hm p hp, nsmul_eq_mul]
    exact ⟨hc'.symm.trans hc.symm, hs'.symm.trans hs⟩
  obtain ⟨hsp1_c, hsp1_s⟩ := hfib_sum_card T₁ 1 (hfib_in_T T₁ 1 (Or.inl ⟨rfl, rfl⟩)).2
  obtain ⟨hsp2_c, hsp2_s⟩ := hfib_sum_card T₂ 3 (hfib_in_T T₂ 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))).2
  obtain ⟨hsp3_c, hsp3_s⟩ := hfib_sum_card T₃ 6 (hfib_in_T T₃ 6 (Or.inr (Or.inr ⟨rfl, rfl⟩))).2
  have hle2 : 2 ≤ ℓ := by
    have hroots : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]), Finset.card_pair h₂₃]
    have : 3 ≤ ℓ := by rw [← hroots]; exact Finset.card_le_univ _
    omega
  have hle1 : 1 ≤ ℓ := by omega
  have hC_sp_six_card : 6 * (C_sp.card : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) + 1) * ((ℓ : ℤ) + 2) := by
    have hsp_c : (C_sp.card : ℤ) = (C_sp₁.card : ℤ) + ((C_sp₂.card : ℤ) + (C_sp₃.card : ℤ)) := by
      have hn : C_sp.card = C_sp₁.card + (C_sp₂.card + C_sp₃.card) := by
        rw [hC_sp_part, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hsp_disj₁₂, hsp_disj₁₃⟩),
          Finset.card_union_of_disjoint hsp_disj₂₃]
      exact_mod_cast hn
    have h1z : (1 : ℤ) * (C_sp₁.card : ℤ) = (ℓ : ℤ) := by
      rw [hT₁_card] at hsp1_c; exact_mod_cast hsp1_c
    have h2z : (3 : ℤ) * (C_sp₂.card : ℤ) = 3 * ((ℓ : ℤ) * ((ℓ : ℤ) - 1)) := by
      rw [hT₂_card] at hsp2_c
      have hz := congrArg (Nat.cast : ℕ → ℤ) hsp2_c
      push_cast [hle1] at hz
      exact hz
    have h3z : (6 : ℤ) * (C_sp₃.card : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) - 1) * ((ℓ : ℤ) - 2) := by
      rw [hT₃_card] at hsp3_c
      have hz := congrArg (Nat.cast : ℕ → ℤ) hsp3_c
      push_cast [hle1, hle2] at hz
      exact hz
    linear_combination 6 * hsp_c + 6 * h1z + 2 * h2z + h3z
  have hC_sp_six_sum : 6 * (∑ c ∈ C_sp, val3 c) = -aF ^ 3 + (7 - 3 * (ℓ : ℤ)) * aF := by
    have hsp_s : (∑ c ∈ C_sp, val3 c) =
        (∑ c ∈ C_sp₁, val3 c) + ((∑ c ∈ C_sp₂, val3 c) + (∑ c ∈ C_sp₃, val3 c)) := by
      rw [hC_sp_part, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hsp_disj₁₂, hsp_disj₁₃⟩),
        Finset.sum_union hsp_disj₂₃]
    rw [hT₁_sum] at hsp1_s
    rw [hT₂_sum] at hsp2_s
    rw [hT₃_sum] at hsp3_s
    push_cast at hsp1_s hsp2_s hsp3_s
    linear_combination 6 * hsp_s + 6 * hsp1_s + 2 * hsp2_s + hsp3_s
  -- Combine C_irr, C_lq, C_sp = Finset.univ
  have htot_card_z : (C_irr.card : ℤ) + ((C_lq.card : ℤ) + (C_sp.card : ℤ)) = (ℓ : ℤ) ^ 3 := by
    have htot_card : (Finset.univ : Finset (F × F × F)).card = ℓ ^ 3 := by
      simp [ℓ, Fintype.card_prod]; ring
    rw [hcover, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_irr_lq, hdisj_irr_sp⟩),
      Finset.card_union_of_disjoint hdisj_lq_sp] at htot_card
    exact_mod_cast htot_card
  have hC_lq_two_card_z : 2 * (C_lq.card : ℤ) = (ℓ : ℤ) ^ 2 * ((ℓ : ℤ) - 1) := by
    have hz := congrArg (Nat.cast : ℕ → ℤ) hC_lq_two_card
    push_cast [hle1] at hz
    exact hz
  have hC_irr_card : 3 * C_irr.card = ℓ ^ 3 - ℓ := by
    have hle_pow : ℓ ≤ ℓ ^ 3 := by
      calc ℓ = ℓ * 1 := (mul_one ℓ).symm
        _ ≤ ℓ * (ℓ * ℓ) := Nat.mul_le_mul_left ℓ (Nat.mul_pos hle1 hle1)
        _ = ℓ ^ 3 := by ring
    have hz2 : 2 * (3 * (C_irr.card : ℤ)) = 2 * ((ℓ : ℤ) ^ 3 - (ℓ : ℤ)) := by
      linear_combination 6 * htot_card_z - 3 * hC_lq_two_card_z - hC_sp_six_card
    have hz : 3 * (C_irr.card : ℤ) = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) :=
      mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hz2
    have hcast : ((3 * C_irr.card : ℕ) : ℤ) = ((ℓ ^ 3 - ℓ : ℕ) : ℤ) := by
      push_cast [hle_pow]; exact hz
    exact Int.ofNat.inj hcast
  have htot_sum : (∑ c : F × F × F, val3 c) = 0 :=
    cubic_vandermonde_sum_eq_zero hchar h₁₂ h₂₃ h₃₁
  rw [show (∑ c : F × F × F, val3 c) = ∑ c ∈ (Finset.univ : Finset (F × F × F)), val3 c from rfl,
    hcover, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_irr_lq, hdisj_irr_sp⟩),
    Finset.sum_union hdisj_lq_sp] at htot_sum
  refine ⟨hC_irr_card, ?_⟩
  have hsum2 :
      2 * (3 * ∑ c ∈ C_irr, val3 c) = 2 * (-aF ^ 3 + (3 * (ℓ : ℤ) + 1) * aF) := by
    linear_combination 6 * htot_sum - 3 * hC_lq_two_sum - hC_sp_six_sum
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hsum2

/-- **Sign-Free Finite-Field Cubic Extension Frobenius Trace Formula (`a_E = a_F³ - 3 ℓ a_F`)**:
Over any finite field `F` of characteristic `≠ 2` (`ℓ = Fintype.card F`) with pairwise distinct
`e₁, e₂, e₃ : F` and any degree-`3` finite field extension `E` (`Fintype.card E = ℓ ^ 3`),
`W_F = splitCubicCurve e₁ e₂ e₃` and `W_E = W_F.baseChange E` satisfy
`a_E = a_F ^ 3 - 3 * (ℓ : ℤ) * a_F`, where `a_F = ℓ + 1 - #W_F(F)` and `a_E = ℓ³ + 1 - #W_E(E)`. -/
theorem splitCubicCurve_cubic_extension_trace
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hchar : ringChar F ≠ 2) (hcardE : Fintype.card E = Fintype.card F ^ 3)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    let ℓ := Fintype.card F
    let W_F := splitCubicCurve e₁ e₂ e₃
    let W_E := W_F.baseChange E
    let aF : ℤ := (ℓ : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ)
    let aE : ℤ := (ℓ : ℤ) ^ 3 + 1 - (Nat.card W_E.toAffine.Point : ℤ)
    aE = aF ^ 3 - 3 * (ℓ : ℤ) * aF := by
  intro ℓ W_F W_E aF aE
  have h2F : (2 : F) ≠ 0 := fun h0 ↦
    hchar (CharP.ringChar_of_prime_eq_zero Nat.prime_two h0)
  have h2E : (2 : E) ≠ 0 := by
    intro h0
    apply h2F
    have hm : algebraMap F E (2 : F) = 0 := by rw [map_ofNat]; exact h0
    exact (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hm
  have hcharE : ringChar E ≠ 2 := fun h ↦
    h2E (by simpa [h] using (CharP.cast_eq_zero E (ringChar E)))
  have : W_F.IsElliptic := splitCubicCurve_isElliptic h2F h₁₂ h₂₃ h₃₁
  have hℓ_odd : ℓ % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hℓ_gt1 : 1 < ℓ := by
    have hroots : ({e₁, e₂, e₃} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₃₁.symm]), Finset.card_pair h₂₃]
    have : 3 ≤ ℓ := by rw [← hroots]; exact Finset.card_le_univ _
    omega
  let cub : F → F := fun x ↦ (x - e₁) * (x - e₂) * (x - e₃)
  let ι : F →+* E := algebraMap F E
  let cubE : E → E := fun α ↦ (α - ι e₁) * (α - ι e₂) * (α - ι e₃)
  have haF_eq : aF = - ∑ x : F, quadraticChar F (cub x) := by
    dsimp [aF]
    rw [trace_frobenius_eq_neg_sum_quadraticChar hchar W_F rfl rfl]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; dsimp [W_F, splitCubicCurve, cub]; ring
  have haE_eq : aE = - ∑ α : E, quadraticChar E (cubE α) := by
    dsimp [aE]
    have hcard_cast : ((ℓ : ℤ) ^ 3) = (Fintype.card E : ℤ) := by
      rw [hcardE]; push_cast; rfl
    rw [hcard_cast, trace_frobenius_eq_neg_sum_quadraticChar hcharE W_E
      (by simp [W_E, W_F, splitCubicCurve, WeierstrassCurve.baseChange])
      (by simp [W_E, W_F, splitCubicCurve, WeierstrassCurve.baseChange])]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    dsimp [W_E, W_F, splitCubicCurve, cubE, ι, WeierstrassCurve.baseChange]
    simp only [WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      map_neg, map_add, map_mul]
    ring
  -- Frobenius σ(α) = α^ℓ on E fixes precisely Set.range ι
  let σ : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have hσ_apply : ∀ α : E, σ α = α ^ ℓ := fun _ ↦ rfl
  have hσ3 : ∀ α : E, σ (σ (σ α)) = α := by
    intro α
    rw [hσ_apply, hσ_apply, hσ_apply, ← pow_mul, ← pow_mul]
    have hpow : ℓ * (ℓ * ℓ) = Fintype.card E := by rw [hcardE]; ring
    rw [hpow]
    exact FiniteField.pow_card α
  let F_img : Finset E := Finset.univ.image ι
  have hF_img_card : F_img.card = ℓ := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
  have hfix_iff : ∀ α : E, σ α = α ↔ α ∈ F_img := by
    let Fix : Finset E := Finset.univ.filter (fun α : E ↦ σ α = α)
    have hsub : F_img ⊆ Fix := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨x, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (FiniteField.frobeniusAlgHom F E) (algebraMap F E x) = algebraMap F E x
      exact AlgHom.commutes _ x
    have hFix_le : Fix.card ≤ ℓ := by
      let P : E[X] := Polynomial.X ^ ℓ - Polynomial.X
      have hP_deg : P.natDegree = ℓ := FiniteField.X_pow_card_sub_X_natDegree_eq E hℓ_gt1
      have hP_ne : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E hℓ_gt1
      have hsub_roots : Fix ⊆ P.roots.toFinset := by
        intro α hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        have h1 : α ^ ℓ = α := (Finset.mem_filter.mp hα).2
        simp [P, h1]
      exact (Finset.card_le_card hsub_roots).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le))
    have hEq : F_img = Fix :=
      Finset.eq_of_subset_of_card_le hsub (hFix_le.trans hF_img_card.symm.le)
    intro α
    rw [hEq]
    simp [Fix]
  have hexp_id : (1 + ℓ + ℓ ^ 2) * (ℓ / 2) = (Fintype.card E) / 2 := by
    rw [hcardE]
    change (1 + ℓ + ℓ ^ 2) * (ℓ / 2) = ℓ ^ 3 / 2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ℓ = 2 * m + 1 := ⟨ℓ / 2, by omega⟩
    rw [hm]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) ^ 3 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1 := by ring
    have h3 : (2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1) / 2 = 4 * m ^ 3 + 6 * m ^ 2 + 3 * m := by
      omega
    rw [h1, h2, h3]
    ring
  -- On F_img, quadraticChar E (cubE (ι x)) = quadraticChar F (cub x)
  have hqc_on_F : ∀ x : F, quadraticChar E (cubE (ι x)) = quadraticChar F (cub x) := by
    intro x
    have hcub_map : cubE (ι x) = ι (cub x) := by
      dsimp [cubE, cub]; simp [map_mul, map_sub]
    rw [hcub_map]
    refine int_sign_eq_of_cast_eq hcharE
      (quadraticChar_sign_cases (ι (cub x))) (quadraticChar_sign_cases (cub x)) ?_
    rw [quadraticChar_eq_pow_of_char_ne_two' hcharE (ι (cub x)),
      ← hexp_id, pow_mul]
    have hnormF : (ι (cub x)) ^ (1 + ℓ + ℓ ^ 2) = ι (cub x ^ 3) := by
      have hfix : (ι (cub x)) ^ ℓ = ι (cub x) :=
        (hfix_iff (ι (cub x))).mpr (Finset.mem_image_of_mem ι (Finset.mem_univ _))
      have hfix2 : (ι (cub x)) ^ (ℓ ^ 2) = ι (cub x) := by
        rw [sq, pow_mul, hfix, hfix]
      rw [pow_add, pow_add, pow_one, hfix, hfix2, ← map_mul, ← map_mul]
      congr 1; ring
    rw [hnormF, ← map_pow, pow_right_comm, ← quadraticChar_eq_pow_of_char_ne_two' hchar (cub x)]
    have hcube_sign : (quadraticChar F (cub x) : F) ^ 3 = (quadraticChar F (cub x) : F) := by
      rcases quadraticChar_sign_cases (cub x) with h0 | h1 | hm1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    rw [hcube_sign, map_intCast]
  -- On E_non = univ \ F_img, map Φ : E_non → C_irr is 3-to-1 and preserves quadraticChar!
  let E_non : Finset E := Finset.univ \ F_img
  have hE_non_card : E_non.card = ℓ ^ 3 - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardE, hF_img_card]
  let C_irr : Finset (F × F × F) := Finset.univ.filter (fun c ↦ isRootlessCub c = true)
  let val3 : F × F × F → ℤ := fun c ↦
    quadraticChar F (evalNegCub c e₁ * evalNegCub c e₂ * evalNegCub c e₃)
  have hliftF : ∀ z : E, σ z = z → ∃ y : F, ι y = z := by
    intro z hz
    rcases Finset.mem_image.mp ((hfix_iff z).mp hz) with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  have hs1_fix : ∀ α : E, σ (α + σ α + σ (σ α)) = α + σ α + σ (σ α) := by
    intro α; simp only [map_add, hσ3]; ring
  have hs2_fix : ∀ α : E,
      σ (α * σ α + α * σ (σ α) + σ α * σ (σ α)) =
        α * σ α + α * σ (σ α) + σ α * σ (σ α) := by
    intro α; simp only [map_add, map_mul, hσ3]; ring
  have hs3_fix : ∀ α : E, σ (α * σ α * σ (σ α)) = α * σ α * σ (σ α) := by
    intro α; simp only [map_mul, hσ3]; ring
  let Φ : E → F × F × F := fun α ↦
    ((hliftF _ (hs1_fix α)).choose,
     (hliftF _ (hs2_fix α)).choose,
     (hliftF _ (hs3_fix α)).choose)
  have hΦ_eval : ∀ (α : E) (x : F),
      ι (evalNegCub (Φ α) x) = (α - ι x) * (σ α - ι x) * (σ (σ α) - ι x) := by
    intro α x
    have h1 : ι (Φ α).1 = α + σ α + σ (σ α) := (hliftF _ (hs1_fix α)).choose_spec
    have h2 : ι (Φ α).2.1 = α * σ α + α * σ (σ α) + σ α * σ (σ α) :=
      (hliftF _ (hs2_fix α)).choose_spec
    have h3 : ι (Φ α).2.2 = α * σ α * σ (σ α) := (hliftF _ (hs3_fix α)).choose_spec
    dsimp [evalNegCub]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, h1, h2, h3]
    ring
  have horbit_non : ∀ α ∈ E_non,
      σ α ∈ E_non ∧ σ (σ α) ∈ E_non ∧ α ≠ σ α ∧ σ α ≠ σ (σ α) ∧ α ≠ σ (σ α) := by
    intro α hα
    have hnot : σ α ≠ α := fun h ↦ (Finset.mem_sdiff.mp hα).2 ((hfix_iff α).mp h)
    have hσ_not : σ (σ α) ≠ σ α := fun h ↦ by
      have := congrArg (fun z ↦ σ (σ z)) h
      simp only [hσ3] at this
      exact hnot this
    have hσ2_not : σ (σ (σ α)) ≠ σ (σ α) := fun h ↦ by
      rw [hσ3] at h
      have := congrArg σ h
      rw [hσ3] at this
      exact hnot this
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (hfix_iff _).mpr hσ_not⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (hfix_iff _).mpr hσ2_not⟩,
      hnot.symm, hσ_not.symm, ?_⟩
    rw [hσ3] at hσ2_not; exact hσ2_not
  have hΦ_maps : ∀ α ∈ E_non, Φ α ∈ C_irr := by
    intro α hα
    obtain ⟨h1, h2, _⟩ := horbit_non α hα
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isRootlessCub, decide_eq_true_eq]
    intro r hr0
    have hE0 : ι (evalNegCub (Φ α) r) = 0 := by rw [hr0, map_zero]
    rw [hΦ_eval] at hE0
    rcases mul_eq_zero.mp hE0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with ha | hb
      · exact (Finset.mem_sdiff.mp hα).2
          (sub_eq_zero.mp ha ▸ Finset.mem_image_of_mem ι (Finset.mem_univ r))
      · exact (Finset.mem_sdiff.mp h1).2
          (sub_eq_zero.mp hb ▸ Finset.mem_image_of_mem ι (Finset.mem_univ r))
    · exact (Finset.mem_sdiff.mp h2).2
        (sub_eq_zero.mp h3 ▸ Finset.mem_image_of_mem ι (Finset.mem_univ r))
  have hΦ_fiber : ∀ α ∈ E_non,
      E_non.filter (fun β ↦ Φ β = Φ α) = {α, σ α, σ (σ α)} := by
    intro α hα
    obtain ⟨h1, h2, _, _, _⟩ := horbit_non α hα
    have hΦ_σ : ∀ z : E, Φ (σ z) = Φ z := by
      intro z
      have hs1 : ι (Φ (σ z)).1 = ι (Φ z).1 := by
        rw [(hliftF _ (hs1_fix (σ z))).choose_spec, (hliftF _ (hs1_fix z)).choose_spec, hσ3]; ring
      have hs2 : ι (Φ (σ z)).2.1 = ι (Φ z).2.1 := by
        rw [(hliftF _ (hs2_fix (σ z))).choose_spec, (hliftF _ (hs2_fix z)).choose_spec, hσ3]; ring
      have hs3 : ι (Φ (σ z)).2.2 = ι (Φ z).2.2 := by
        rw [(hliftF _ (hs3_fix (σ z))).choose_spec, (hliftF _ (hs3_fix z)).choose_spec, hσ3]; ring
      refine Prod.ext (ι.injective hs1) (Prod.ext (ι.injective hs2) (ι.injective hs3))
    ext β
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hEq⟩
      have hroot : (α - β) * (σ α - β) * (σ (σ α) - β) = 0 := by
        have h1' : ι (Φ β).1 = ι (Φ α).1 := by rw [hEq]
        have h2' : ι (Φ β).2.1 = ι (Φ α).2.1 := by rw [hEq]
        have h3' : ι (Φ β).2.2 = ι (Φ α).2.2 := by rw [hEq]
        rw [(hliftF _ (hs1_fix β)).choose_spec, (hliftF _ (hs1_fix α)).choose_spec] at h1'
        rw [(hliftF _ (hs2_fix β)).choose_spec, (hliftF _ (hs2_fix α)).choose_spec] at h2'
        rw [(hliftF _ (hs3_fix β)).choose_spec, (hliftF _ (hs3_fix α)).choose_spec] at h3'
        calc (α - β) * (σ α - β) * (σ (σ α) - β)
            = -β ^ 3 + (α + σ α + σ (σ α)) * β ^ 2 -
                (α * σ α + α * σ (σ α) + σ α * σ (σ α)) * β + α * σ α * σ (σ α) := by ring
          _ = -β ^ 3 + (β + σ β + σ (σ β)) * β ^ 2 -
                (β * σ β + β * σ (σ β) + σ β * σ (σ β)) * β + β * σ β * σ (σ β) := by
              rw [← h1', ← h2', ← h3']
          _ = 0 := by ring
      rcases mul_eq_zero.mp hroot with hab | hc
      · rcases mul_eq_zero.mp hab with ha | hb
        · exact Or.inl (sub_eq_zero.mp ha).symm
        · exact Or.inr (Or.inl (sub_eq_zero.mp hb).symm)
      · exact Or.inr (Or.inr (sub_eq_zero.mp hc).symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hα, rfl⟩
      · exact ⟨h1, hΦ_σ α⟩
      · exact ⟨h2, (hΦ_σ (σ α)).trans (hΦ_σ α)⟩
  have hΦ_fib_card : ∀ c ∈ E_non.image Φ, (E_non.filter (fun β ↦ Φ β = c)).card = 3 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨α, hα, rfl⟩
    obtain ⟨_, _, hne1, hne2, hne3⟩ := horbit_non α hα
    rw [hΦ_fiber α hα, Finset.card_insert_of_notMem (by simp [hne1, hne3]),
      Finset.card_pair hne2]
  obtain ⟨hC_irr_card, hC_irr_sum⟩ := rootless_cubic_card_and_sum hchar h₁₂ h₂₃ h₃₁
  have hΦ_img_eq : E_non.image Φ = C_irr := by
    have hcount := Finset.card_eq_sum_card_image Φ E_non
    have hsum3 : (∑ c ∈ E_non.image Φ, (E_non.filter (fun β ↦ Φ β = c)).card) =
        3 * (E_non.image Φ).card := by
      rw [Finset.sum_congr rfl hΦ_fib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_eq : (E_non.image Φ).card = C_irr.card := by
      have : 3 * (E_non.image Φ).card = 3 * C_irr.card := by
        rw [← hsum3, ← hcount, hE_non_card, hC_irr_card]
      omega
    exact Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hΦ_maps) hcard_eq.symm.le
  have hqc_on_non : ∀ α ∈ E_non, quadraticChar E (cubE α) = val3 (Φ α) := by
    intro α _
    refine int_sign_eq_of_cast_eq hcharE
      (quadraticChar_sign_cases (cubE α)) (quadraticChar_sign_cases _) ?_
    have hprod :
        ι (evalNegCub (Φ α) e₁ * evalNegCub (Φ α) e₂ * evalNegCub (Φ α) e₃) =
          (cubE α) ^ (1 + ℓ + ℓ ^ 2) := by
      have hσ_cub : σ (cubE α) = (cubE α) ^ ℓ := rfl
      have hσ_cub_eval : σ (cubE α) = (σ α - ι e₁) * (σ α - ι e₂) * (σ α - ι e₃) := by
        dsimp [cubE, ι]
        simp only [map_mul, map_sub, AlgHom.commutes]
      have hσ2_cub : σ (σ (cubE α)) = (cubE α) ^ (ℓ ^ 2) := by
        change ((cubE α) ^ ℓ) ^ ℓ = (cubE α) ^ (ℓ ^ 2)
        rw [← pow_mul, sq]
      have hσ2_cub_eval : σ (σ (cubE α)) =
          (σ (σ α) - ι e₁) * (σ (σ α) - ι e₂) * (σ (σ α) - ι e₃) := by
        rw [hσ_cub_eval]
        dsimp [ι]
        simp only [map_mul, map_sub, AlgHom.commutes]
      rw [map_mul, map_mul, hΦ_eval α e₁, hΦ_eval α e₂, hΦ_eval α e₃,
        pow_add, pow_add, pow_one, ← hσ_cub, ← hσ2_cub, hσ2_cub_eval, hσ_cub_eval]
      dsimp [cubE]; ring
    rw [quadraticChar_eq_pow_of_char_ne_two' hcharE (cubE α), ← hexp_id, pow_mul, ← hprod,
      ← map_pow, ← quadraticChar_eq_pow_of_char_ne_two' hchar, map_intCast]
  have hsum_non : (∑ α ∈ E_non, quadraticChar E (cubE α)) = 3 * (∑ c ∈ C_irr, val3 c) := by
    have h1 : (∑ α ∈ E_non, quadraticChar E (cubE α)) = ∑ α ∈ E_non, val3 (Φ α) :=
      Finset.sum_congr rfl hqc_on_non
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (g := Φ) (s := E_non) (t := C_irr)
      hΦ_maps (fun α ↦ val3 (Φ α))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' : c ∈ E_non.image Φ := hΦ_img_eq.symm ▸ hc
    have h2 : (∑ α ∈ E_non with Φ α = c, val3 (Φ α)) = ∑ _α ∈ E_non with Φ _α = c, val3 c :=
      Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]
    rw [h2, Finset.sum_const, hΦ_fib_card c hc', nsmul_eq_mul]
    norm_num
  have hsum_F_img : (∑ α ∈ F_img, quadraticChar E (cubE α)) = -aF := by
    dsimp [F_img]
    rw [Finset.sum_image (fun x _ y _ h ↦ ι.injective h)]
    simp_rw [hqc_on_F]
    rw [haF_eq]; ring
  have hE_part : (Finset.univ : Finset E) = F_img ∪ E_non := by
    ext α; simp [E_non]
  have hE_disj : Disjoint F_img E_non := by
    rw [Finset.disjoint_left]; intro α h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
  have haE_split : -aE = -aF + 3 * (∑ c ∈ C_irr, val3 c) := by
    rw [haE_eq, neg_neg,
      show (∑ α : E, quadraticChar E (cubE α)) = ∑ α ∈ (Finset.univ : Finset E), _ from rfl,
      hE_part, Finset.sum_union hE_disj, hsum_F_img, hsum_non]
  have hC_irr_sum' :
      3 * (∑ c ∈ C_irr, val3 c) =
        -(- ∑ x : F, quadraticChar F (cub x)) ^ 3 +
          (3 * (ℓ : ℤ) + 1) * (- ∑ x : F, quadraticChar F (cub x)) :=
    hC_irr_sum
  rw [← haF_eq] at hC_irr_sum'
  linear_combination -haE_split - hC_irr_sum'

end VandermondeCubicExtensionTrace

/-! ## Section 4: `CyclicCubicField p` Prime Splitting, Euler-Product Artin Factorizations, and Entire Hasse–Weil `L`-Continuations -/

section CyclicCubicPrimeSplittingAndArtinLFactorization

open IsDedekindDomain TruthMines.Core.NumberTheory.Arith

/-! ### 4.1 Entire Hasse–Weil `L`-Continuation of `x024Twist q` Over `ℚ` (`q` Prime, `q % 24 = 5`) -/

/-- Entire weight-`2` `Γ₁(24 q²)` modular `L`-continuation attached to `x024Twist q` over `ℚ`. -/
def x024TwistEntireL (q : ℕ) [hq : Fact q.Prime] : ℂ → ℂ :=
  letI : NeZero (24 * q ^ 2) := ⟨by have := hq.out.pos; positivity⟩
  modularHasseWeilLGamma1 (24 * q ^ 2) (primeTwistCuspForm q (quadTwistChar q))

theorem norm_quadTwistChar_le_one (q : ℕ) [Fact q.Prime] (x : ZMod q) :
    ‖quadTwistChar q x‖ ≤ 1 := by
  rcases quadTwistChar_isQuadratic q x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

theorem norm_cubicTwistChar_le_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (x : ZMod p) :
    ‖cubicTwistChar p hp3 x‖ ≤ 1 ∧ ‖(cubicTwistChar p hp3)⁻¹ x‖ ≤ 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hω_norm : ‖cubicOmega‖ = 1 := by
    have hpow : ‖cubicOmega‖ ^ 3 = 1 := by
      rw [← norm_pow, cubicOmega_cubed, norm_one]
    have hnn : 0 ≤ ‖cubicOmega‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖cubicOmega‖ - 1)]
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero]
  · let u : (ZMod p)ˣ := Units.mk0 x hx
    have h1 : ‖cubicTwistChar p hp3 x‖ = 1 := by
      change ‖cubicTwistChar p hp3 (u : ZMod p)‖ = 1
      rw [cubicTwistChar_unit_apply, norm_pow, hω_norm, one_pow]
    have h2 : ‖(cubicTwistChar p hp3)⁻¹ x‖ = 1 := by
      rw [MulChar.inv_apply_eq_inv', norm_inv, h1, inv_one]
    exact ⟨h1.le, h2.le⟩

/-- **Unconditional Entire Hasse–Weil `L`-Continuation of `x024Twist q` Over `ℚ` (`q % 24 = 5`)**. -/
theorem hasEntireNumberFieldHasseWeilL_x024Twist_rat
    (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    HasEntireNumberFieldHasseWeilL (x024Twist q) (x024TwistEntireL q) := by
  have hq_pos := hq.out.pos
  have : NeZero (24 * q ^ 2) := ⟨by positivity⟩
  have hq2 : q ≠ 2 := by omega
  refine ⟨analyticOnNhd_modularHasseWeilLGamma1 (24 * q ^ 2) _, fun s hs ↦ ?_⟩
  let a : ℕ → ℂ := fun n ↦ quadTwistChar q (n : ZMod q) * (x024Curve.LFunction n : ℂ)
  have han : AnalyticOnNhd ℂ (LSeries a) {z : ℂ | (3 : ℝ) / 2 < z.re} :=
    (lSeriesSummable_and_analyticOnNhd_bounded_twist x024Curve
      (fun n ↦ quadTwistChar q (n : ZMod q))
      (fun n ↦ norm_quadTwistChar_le_one q (n : ZMod q))).1
  have hq_coeff : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 (primeTwistCuspForm q (quadTwistChar q))).coeff n = a n := by
    intro n _
    rw [qExpansion_primeTwistCuspForm_coeff (quadTwistChar_ne_one q hq2) n]
    dsimp [a]
    rw [x024Curve_LFunction_eq_x024An n]
  have hmod := modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
    (24 * q ^ 2) (primeTwistCuspForm q (quadTwistChar q)) a han hq_coeff hs
  change modularHasseWeilLGamma1 (24 * q ^ 2) (primeTwistCuspForm q (quadTwistChar q)) s =
    LSeries ((↑) ∘ (x024Twist q).LFunction) s
  rw [hmod]
  congr 1
  funext n
  dsimp [a, Function.comp_apply]
  rw [x024Twist_LFunction_eq_legendreSym_mul_x024An q hq24 n,
    x024Curve_LFunction_eq_x024An n, Int.cast_mul, quadTwistChar_apply_natCast]

theorem x024TwistEntireL_one (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    x024TwistEntireL q 1 =
      (gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ *
        ∑ b : ZMod q, quadTwistChar q b * ((phiCusp (b.val : ℤ) q hq.out.pos).re : ℂ) := by
  have hq_pos := hq.out.pos
  have : NeZero (24 * q ^ 2) := ⟨by positivity⟩
  have hq4 : q % 4 = 1 := by omega
  unfold x024TwistEntireL
  rw [modularHasseWeilLGamma1_primeTwistCuspForm_one
    (quadTwistChar_neg_one_of_mod_four_eq_one q hq4), quadTwistChar_inv]

/-! ### 4.2 Prime-Splitting Trichotomy in `CyclicCubicField p` (`p` Prime, `p % 3 = 1`) -/

/-- For every Galois number field `K / ℚ`, every rational prime `ℓ`, and every `w ∈ pPlaces K ℓ`,
`(pPlaces K ℓ).card * (w.e * w.f) = Module.finrank ℚ K`. -/
theorem card_pPlaces_mul_ef_eq_finrank
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {w : FinPlace K} (hw : w ∈ pPlaces K ℓ) :
    (pPlaces K ℓ).card * (w.e * w.f) = Module.finrank ℚ K := by
  have hfin_Q : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  obtain ⟨v₀, hv₀⟩ := FinPlace.resPrime_surjective (K := ℚ) ⟨ℓ, hℓ.out⟩
  have hv₀_val : v₀.resPrime.val = ℓ := congrArg Subtype.val hv₀
  have hcomap_iff : ∀ u : FinPlace K, u ∈ pPlaces K ℓ ↔ u.comap (algebraMap ℚ K) = v₀ := by
    intro u
    rw [mem_pPlaces]
    constructor
    · intro hu
      apply FinPlace.resPrime_injective hfin_Q
      rw [FinPlace.resPrime_comap]
      exact Subtype.ext (hu.trans hv₀_val.symm)
    · intro hEq
      have h1 := congrArg (fun z : FinPlace ℚ ↦ z.resPrime.val) hEq
      simpa [FinPlace.resPrime_comap, hv₀_val] using h1
  have hw_comap : w.comap (algebraMap ℚ K) = v₀ := (hcomap_iff w).mp hw
  have hcard_eq : (pPlaces K ℓ).card = Fintype.card (FinPlace.Above (algebraMap ℚ K) v₀) := by
    rw [← Fintype.card_coe (pPlaces K ℓ)]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1, (hcomap_iff u.1).mp u.2⟩
        invFun := fun u ↦ ⟨u.1, (hcomap_iff u.1).mpr u.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hrelDeg : (Place.fin w).relDeg (algebraMap ℚ K) = w.e * w.f := by
    have hdeg := Place.deg_eq (FinPlace.over hw_comap)
    have hv₀_deg : (Place.fin v₀).deg = 1 := FinPlace.deg_one v₀ hfin_Q
    have hw_deg : (Place.fin w).deg = w.e * w.f := rfl
    rw [hv₀_deg, hw_deg, one_mul] at hdeg
    exact hdeg.symm
  rw [hcard_eq, ← hrelDeg]
  exact FinPlace.card_above_mul_relDeg hw_comap

/-- **Complete Prime-Splitting Trichotomy in `CyclicCubicField p` (`p` Prime, `p % 3 = 1`)**:
1. **Inert prime** (`IsInertPrimeInNumberField K_p ℓ`): `pPlaces K_p ℓ = {inertHeightOneSpectrum K_p ℓ hℓ}`
   with `e = 1, f = 3, absNorm = ℓ ^ 3`.
2. **Split unramified prime** (`ℓ ≠ p` and `¬ IsInertPrimeInNumberField K_p ℓ`):
   `(pPlaces K_p ℓ).card = 3`, and every `w ∈ pPlaces K_p ℓ` has `w.e = 1, w.f = 1, w.asIdeal.absNorm = ℓ`.
3. **Ramified conductor prime** (`ℓ = p`): there exists a unique `w_p : FinPlace K_p` such that
   `pPlaces K_p p = {w_p}`, `w_p.e = 3`, `w_p.f = 1`, and `w_p.asIdeal.absNorm = p`. -/
theorem cyclicCubicField_pPlaces_trichotomy
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let K := CyclicCubicField p
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsInertPrimeInNumberField K ℓ),
      let w₀ : FinPlace K := inertHeightOneSpectrum K ℓ hℓ
      pPlaces K ℓ = {w₀} ∧ w₀.e = 1 ∧ w₀.f = 3 ∧ w₀.asIdeal.absNorm = ℓ ^ 3) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ¬ IsInertPrimeInNumberField K ℓ →
      (pPlaces K ℓ).card = 3 ∧
      ∀ w ∈ pPlaces K ℓ, w.e = 1 ∧ w.f = 1 ∧ w.asIdeal.absNorm = ℓ) ∧
    (∃ w_p : FinPlace K,
      pPlaces K p = {w_p} ∧ w_p.e = 3 ∧ w_p.f = 1 ∧ w_p.asIdeal.absNorm = p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hfin_K : Module.finrank ℚ K = 3 := finrank_cyclicCubicField p hp3
  have hunram_e_eq_one : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime), ℓ ≠ p →
      ∀ w ∈ pPlaces K ℓ, w.e = 1 := by
    intro ℓ hℓ hℓp w hw
    have hnd_discr : ¬ (ℓ : ℤ) ∣ NumberField.discr K := by
      rw [discr_cyclicCubicField p hp3]
      intro hd
      have hnat : ℓ ∣ p ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hd)
      exact hℓp ((hp.out.eq_one_or_self_of_dvd ℓ (hℓ.dvd_of_dvd_pow hnat)).resolve_left hℓ.ne_one)
    have hunram : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)}) :=
      (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
        (Nat.prime_iff_prime_int.mp hℓ)).mp hnd_discr
    have hram1 := Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunram
    have hres : w.resPrime.val = ℓ := mem_pPlaces.mp hw
    have hlo : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
      refine ⟨?_⟩
      have h1 := FinPlace.under_int w
      rw [hres] at h1
      exact h1.symm
    have : w.asIdeal.IsPrime := w.isPrime
    exact hram1 w.asIdeal hlo
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ _ hℓ
    let w₀ : FinPlace K := inertHeightOneSpectrum K ℓ hℓ
    have hp_set : pPlaces K ℓ = {w₀} := by
      ext v
      rw [mem_pPlaces, Finset.mem_singleton]
      exact (eq_inertHeightOneSpectrum_iff_resPrime hℓ v).symm
    have hw₀_mem : w₀ ∈ pPlaces K ℓ := by rw [hp_set]; exact Finset.mem_singleton_self w₀
    have hℓp : ℓ ≠ p := inert_ne_conductor_cyclicCubicField p hp3 hℓ
    have he1 : w₀.e = 1 := hunram_e_eq_one hℓ.1 hℓp w₀ hw₀_mem
    have hprod := card_pPlaces_mul_ef_eq_finrank K ℓ hw₀_mem
    rw [hp_set, Finset.card_singleton, he1, one_mul, one_mul, hfin_K] at hprod
    have hnorm : w₀.asIdeal.absNorm = ℓ ^ 3 := by
      rw [FinPlace.absNorm_eq, mem_pPlaces.mp hw₀_mem, hprod]
    exact ⟨hp_set, he1, hprod, hnorm⟩
  · intro ℓ hℓ hℓp hnot_inert
    obtain ⟨w₀, hw₀⟩ := pPlaces_nonempty K ℓ
    have hprod₀ := card_pPlaces_mul_ef_eq_finrank K ℓ hw₀
    have he₀ : w₀.e = 1 := hunram_e_eq_one hℓ.out hℓp w₀ hw₀
    rw [he₀, one_mul, hfin_K] at hprod₀
    have hcard_ne1 : (pPlaces K ℓ).card ≠ 1 := by
      intro hc1
      rw [hc1, one_mul] at hprod₀
      let I : Ideal (𝓞 K) := Ideal.span {(ℓ : 𝓞 K)}
      have hle : I ≤ w₀.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem, FinPlace.prime_mem_iff w₀ ℓ hℓ.out]
        exact mem_pPlaces.mp hw₀
      have hI_ne : I ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
        exact hℓ.out.ne_zero
      have _ : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI_ne
      have _ : Finite (𝓞 K ⧸ w₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₀.ne_bot
      have hcard_I : Nat.card (𝓞 K ⧸ I) = ℓ ^ 3 := by
        change Ideal.absNorm I = ℓ ^ 3
        rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hfin_K]
      have hcard_w₀ : Nat.card (𝓞 K ⧸ w₀.asIdeal) = ℓ ^ 3 := by
        change Ideal.absNorm w₀.asIdeal = ℓ ^ 3
        rw [FinPlace.absNorm_eq, mem_pPlaces.mp hw₀, hprod₀]
      let φ : (𝓞 K ⧸ I) →+* (𝓞 K ⧸ w₀.asIdeal) := Ideal.Quotient.factor hle
      have hφ_surj : Function.Surjective φ := Ideal.Quotient.factor_surjective hle
      let _ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
      let _ : Fintype (𝓞 K ⧸ w₀.asIdeal) := Fintype.ofFinite _
      have hfc_eq : Fintype.card (𝓞 K ⧸ I) = Fintype.card (𝓞 K ⧸ w₀.asIdeal) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_I, hcard_w₀]
      have hφ_inj : Function.Injective φ :=
        (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hfc_eq⟩ |>.1
      have hEq_ideal : I = w₀.asIdeal := by
        refine le_antisymm hle fun x hx ↦ ?_
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply hφ_inj
        rw [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hI_prime : I.IsPrime := by rw [hEq_ideal]; exact w₀.isPrime
      exact hnot_inert ⟨hℓ.out, hI_prime⟩
    have hf₀_pos : 0 < w₀.f := w₀.f_pos
    have hcard3 : (pPlaces K ℓ).card = 3 := by
      have hdvd : (pPlaces K ℓ).card ∣ 3 := ⟨w₀.f, hprod₀.symm⟩
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hcard_ne1
    refine ⟨hcard3, fun w hw ↦ ?_⟩
    have he1 : w.e = 1 := hunram_e_eq_one hℓ.out hℓp w hw
    have hpw := card_pPlaces_mul_ef_eq_finrank K ℓ hw
    rw [hcard3, he1, one_mul, hfin_K] at hpw
    have hf1 : w.f = 1 := by omega
    have hnorm : w.asIdeal.absNorm = ℓ := by
      rw [FinPlace.absNorm_eq, mem_pPlaces.mp hw, hf1, pow_one]
    exact ⟨he1, hf1, hnorm⟩
  · have hdvd_discr : (p : ℤ) ∣ NumberField.discr K := by
      rw [discr_cyclicCubicField p hp3]; exact ⟨(p : ℤ), by ring⟩
    have hnot_unram : ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
      intro hun
      exact ((NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
        (Nat.prime_iff_prime_int.mp hp.out)).mpr hun) hdvd_discr
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hnot_unram
    push Not at hnot_unram
    obtain ⟨P, hP_prime, hP_lo, hP_ram_ne⟩ := hnot_unram
    have hp_mem_P : (p : 𝓞 K) ∈ P := by
      have hp_z : (p : ℤ) ∈ P.under ℤ := by
        rw [← hP_lo.over]
        exact Ideal.mem_span_singleton_self (p : ℤ)
      exact hp_z
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hp_mem_P
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hp_mem_P
    let w_p : FinPlace K := ⟨P, hP_prime, hP_ne_bot⟩
    have hw_p_mem : w_p ∈ pPlaces K p := by
      rw [mem_pPlaces, ← FinPlace.prime_mem_iff w_p p hp.out]
      exact hp_mem_P
    have hprod := card_pPlaces_mul_ef_eq_finrank K p hw_p_mem
    rw [hfin_K] at hprod
    have he_ne1 : w_p.e ≠ 1 := hP_ram_ne
    have he_pos : 0 < w_p.e := w_p.e_pos
    have hf_pos : 0 < w_p.f := w_p.f_pos
    have hcard_pos : 0 < (pPlaces K p).card := Finset.card_pos.mpr ⟨w_p, hw_p_mem⟩
    have he3 : w_p.e = 3 := by
      have hdvd : w_p.e ∣ 3 := ⟨(pPlaces K p).card * w_p.f, by linear_combination -hprod⟩
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left he_ne1
    rw [he3] at hprod
    have hcard1 : (pPlaces K p).card = 1 := by nlinarith
    have hf1 : w_p.f = 1 := by nlinarith
    have hset : pPlaces K p = {w_p} := by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      rw [hu] at hw_p_mem ⊢
      rw [Finset.mem_singleton.mp hw_p_mem]
    have hnorm : w_p.asIdeal.absNorm = p := by
      rw [FinPlace.absNorm_eq, mem_pPlaces.mp hw_p_mem, hf1, pow_one]
    exact ⟨w_p, hset, he3, hf1, hnorm⟩

/-! ### 4.3 Number-Field `WeierstrassCurve.LFunction` Multiplicativity & Prime-Power Extraction -/

/-- Multiplicativity of `W.LFunction` for every Weierstrass curve `W` over any number field `K`. -/
theorem numberField_LFunction_isMultiplicative
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  let v' : FinPlace K := v
  rw [card_residueField_adicCompletionIntegers_eq_absNorm, FinPlace.absNorm_eq v']
  exact v'.resPrime.property.isPrimePow.pow v'.f_pos.ne'

@[simp]
theorem numberField_LFunction_one
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 :=
  (numberField_LFunction_isMultiplicative W).1

theorem numberField_LFunction_mul_of_coprime
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    W.LFunction (m * n) = W.LFunction m * W.LFunction n :=
  (numberField_LFunction_isMultiplicative W).2 hcop

/-- **Number-Field Prime-Power Coefficient Extraction for `WeierstrassCurve.LFunction`**:
For any number field `K`, any `W : WeierstrassCurve K`, any rational prime `ℓ`, and any `k : ℕ`,
`W.LFunction (ℓ ^ k) = (∏ v ∈ pPlaces K ℓ, (W.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K)) (ℓ ^ k)`. -/
theorem numberField_LFunction_prime_pow_eq_prod_pPlaces
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (k : ℕ) :
    W.LFunction (ℓ ^ k) =
      (∏ v ∈ pPlaces K ℓ,
        (W.baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K)) (ℓ ^ k) := by
  classical
  let q_fn : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have _ : Northcott q_fn := northcott_card_residueField_adicCompletionIntegers K
  let ps_fn : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let ef_fn : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (ℓ ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let P_ℓ : Finset (HeightOneSpectrum (𝓞 K)) := pPlaces K ℓ
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S₀ \ P_ℓ
  let S : Finset (HeightOneSpectrum (𝓞 K)) := P_ℓ ∪ T
  have hS_ge : S₀ ≤ S := by
    intro v hv
    by_cases hP : v ∈ P_ℓ
    · exact Finset.mem_union_left _ hP
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hP⟩)
  have hPT_disj : Disjoint P_ℓ T := Finset.disjoint_sdiff
  have hprod_eq : (∏ v ∈ S, ef_fn v) (ℓ ^ k) = W.LFunction (ℓ ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 K)}, v ∉ P_ℓ →
      ∀ {d : ℕ}, d ∣ ℓ ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_not d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · let v' : FinPlace K := v
        have hv_ne : v'.resPrime.val ≠ ℓ := by
          simpa [P_ℓ, mem_pPlaces] using hv_not
        have hqv_eq : q_fn v = v'.resPrime.val ^ v'.f := by
          dsimp [q_fn]
          rw [card_residueField_adicCompletionIntegers_eq_absNorm, FinPlace.absNorm_eq v']
        have hqv_gt1 : 1 < q_fn v := by
          rw [hqv_eq]
          exact one_lt_pow₀ v'.resPrime.property.one_lt v'.f_pos.ne'
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_gt1, Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hr_dvd_q : v'.resPrime.val ∣ q_fn v := by
            rw [hqv_eq]; exact dvd_pow_self _ v'.f_pos.ne'
          have hq_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hr_dvd_ℓ : v'.resPrime.val ∣ ℓ :=
            v'.resPrime.property.dvd_of_dvd_pow (dvd_trans hr_dvd_q (dvd_trans hq_dvd_d hdvd))
          exact hv_ne ((hℓ.out.eq_one_or_self_of_dvd _ hr_dvd_ℓ).resolve_left
            v'.resPrime.property.ne_one)
  have hfin_other : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))), Disjoint P_ℓ U →
      ∀ {d : ℕ}, d ∣ ℓ ^ k → (∏ v ∈ U, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v U hv_notMem ih =>
      intro hdisj d hdvd
      have hv_notP : v ∉ P_ℓ := fun hP ↦
        Finset.disjoint_left.mp hdisj hP (Finset.mem_insert_self v U)
      have hdisj_U : Disjoint P_ℓ U :=
        hdisj.mono_right (Finset.subset_insert v U)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one,
          Finset.sum_singleton, hef_other hv_notP (one_dvd _), ih hdisj_U (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : ab.1 ∣ ℓ ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ ℓ ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_notP ha_dvd, ih hdisj_U hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  rw [← hprod_eq]
  dsimp [S]
  rw [Finset.prod_union hPT_disj, ArithmeticFunction.mul_apply]
  have hpair_mem : (ℓ ^ k, 1) ∈ (ℓ ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one (ℓ ^ k), (pow_pos hℓ.out.pos k).ne'⟩
  rw [Finset.sum_eq_single (ℓ ^ k, 1)]
  · rw [hfin_other T hPT_disj (one_dvd _), ite_eq_left rfl, mul_one]
    rfl
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = ℓ ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ ℓ ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = ℓ ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other T hPT_disj hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exact (hnot hpair_mem).elim


/-! ### 4.4 Unified `PowerSeries ℂ` Local Artin Factorization Over `CyclicCubicField p` -/

/-- Complex-valued `ArithmeticFunction` wrapping `W.LFunction` for a rational curve `W`. -/
def ratLArith (W : WeierstrassCurve ℚ) : ArithmeticFunction ℂ where
  toFun n := (W.LFunction n : ℂ)
  map_zero' := by simp

@[simp]
theorem ratLArith_apply (W : WeierstrassCurve ℚ) (n : ℕ) :
    ratLArith W n = (W.LFunction n : ℂ) := rfl

/-- Complex-valued `ArithmeticFunction` wrapping the `MulChar (ZMod p) ℂ` twist of `W.LFunction`. -/
def twistRatLArith {p : ℕ} (χ : MulChar (ZMod p) ℂ) (W : WeierstrassCurve ℚ) :
    ArithmeticFunction ℂ where
  toFun n := χ (n : ZMod p) * (W.LFunction n : ℂ)
  map_zero' := by simp

@[simp]
theorem twistRatLArith_apply {p : ℕ} (χ : MulChar (ZMod p) ℂ) (W : WeierstrassCurve ℚ) (n : ℕ) :
    twistRatLArith χ W n = χ (n : ZMod p) * (W.LFunction n : ℂ) := rfl

/-- Complex-valued `ArithmeticFunction` wrapping `W.LFunction` over any number field `K`. -/
def nfLArith {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ArithmeticFunction ℂ where
  toFun n := (W.LFunction n : ℂ)
  map_zero' := by simp

@[simp]
theorem nfLArith_apply {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) (n : ℕ) :
    nfLArith W n = (W.LFunction n : ℂ) := rfl

/-- Ring endomorphism `F(X) ↦ F(c X)` on `PowerSeries ℂ` multiplying the `k`-th coefficient by `c ^ k`. -/
def scalePowerSeries (c : ℂ) : PowerSeries ℂ →+* PowerSeries ℂ where
  toFun F := PowerSeries.mk fun k ↦ c ^ k * F.coeff k
  map_zero' := by ext k; simp
  map_one' := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  map_add' F G := by
    ext k
    simp [mul_add]
  map_mul' F G := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    rw [← hsum, pow_add]
    ring

@[simp]
theorem coeff_scalePowerSeries (c : ℂ) (F : PowerSeries ℂ) (k : ℕ) :
    (scalePowerSeries c F).coeff k = c ^ k * F.coeff k := by
  change (PowerSeries.coeff k) (PowerSeries.mk fun j ↦ c ^ j * F.coeff j) = _
  exact PowerSeries.coeff_mk k _

@[simp]
theorem scalePowerSeries_C (c a : ℂ) :
    scalePowerSeries c (PowerSeries.C a) = PowerSeries.C a := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [PowerSeries.coeff_C, hk]

@[simp]
theorem scalePowerSeries_X (c : ℂ) :
    scalePowerSeries c PowerSeries.X = PowerSeries.C c * PowerSeries.X := by
  ext k
  rw [coeff_scalePowerSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [hk]

@[simp]
theorem scalePowerSeries_one_scalar (F : PowerSeries ℂ) :
    scalePowerSeries 1 F = F := by
  ext k
  simp

theorem scalePowerSeries_zero_scalar (F : PowerSeries ℂ) :
    scalePowerSeries 0 F = PowerSeries.C (F.coeff 0) := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · simp [PowerSeries.coeff_C, hk, zero_pow hk]

/-- Ring endomorphism `F(X) ↦ F(X³)` on `PowerSeries ℂ` placing `F.coeff m` at degree `3 * m` and `0` elsewhere. -/
def expandThreePowerSeries : PowerSeries ℂ →+* PowerSeries ℂ where
  toFun F := PowerSeries.mk fun k ↦ if 3 ∣ k then F.coeff (k / 3) else 0
  map_zero' := by ext k; simp
  map_one' := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [PowerSeries.coeff_mk]
      by_cases hd : 3 ∣ k
      · obtain ⟨m, rfl⟩ := hd
        have hm : m ≠ 0 := fun h0 ↦ hk (by simp [h0])
        rw [ite_eq_left (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by decide : 0 < 3)]
        simp [PowerSeries.coeff_one, hk, hm]
      · simp [PowerSeries.coeff_one, hk, hd]
  map_add' F G := by
    ext k
    simp only [map_add, PowerSeries.coeff_mk]
    by_cases hd : 3 ∣ k
    · simp [hd]
    · simp [hd]
  map_mul' F G := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hd : 3 ∣ k
    · obtain ⟨m, rfl⟩ := hd
      rw [ite_eq_left (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by decide : 0 < 3)]
      let emb : ℕ × ℕ → ℕ × ℕ := fun ij ↦ (3 * ij.1, 3 * ij.2)
      have hinj : Set.InjOn emb ↑(Finset.antidiagonal m) := by
        intro ij₁ _ ij₂ _ hEq
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact Prod.ext (by omega) (by omega)
      have hsub : (Finset.antidiagonal m).image emb ⊆ Finset.antidiagonal (3 * m) := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨ij, hij, rfl⟩
        rw [Finset.mem_antidiagonal] at hij ⊢
        dsimp [emb]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        dsimp [emb]
        rw [ite_eq_left (dvd_mul_right 3 ij.1), ite_eq_left (dvd_mul_right 3 ij.2),
          Nat.mul_div_cancel_left ij.1 (by decide : 0 < 3),
          Nat.mul_div_cancel_left ij.2 (by decide : 0 < 3)]
      · intro ab hab hnot
        by_cases hd1 : 3 ∣ ab.1
        · by_cases hd2 : 3 ∣ ab.2
          · exfalso
            apply hnot
            obtain ⟨i, hi⟩ := hd1
            obtain ⟨j, hj⟩ := hd2
            refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
            · rw [Finset.mem_antidiagonal]
              have hsum := Finset.mem_antidiagonal.mp hab
              omega
            · exact Prod.ext hi.symm hj.symm
          · simp [hd2]
        · simp [hd1]
    · rw [ite_eq_right hd]
      symm
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      by_cases hd1 : 3 ∣ ab.1
      · have hnd2 : ¬ (3 ∣ ab.2) := fun hd2 ↦ hd (hsum ▸ dvd_add hd1 hd2)
        simp [hnd2]
      · simp [hd1]

@[simp]
theorem coeff_expandThreePowerSeries (F : PowerSeries ℂ) (k : ℕ) :
    (expandThreePowerSeries F).coeff k = if 3 ∣ k then F.coeff (k / 3) else 0 := by
  change (PowerSeries.coeff k) (PowerSeries.mk fun j ↦ if 3 ∣ j then F.coeff (j / 3) else 0) = _
  exact PowerSeries.coeff_mk k _

@[simp]
theorem expandThreePowerSeries_C (a : ℂ) :
    expandThreePowerSeries (PowerSeries.C a) = PowerSeries.C a := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · rw [coeff_expandThreePowerSeries]
    by_cases hd : 3 ∣ k
    · obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := fun h0 ↦ hk (by simp [h0])
      rw [ite_eq_left (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by decide : 0 < 3)]
      simp [PowerSeries.coeff_C, hk, hm]
    · simp [PowerSeries.coeff_C, hk, hd]

@[simp]
theorem expandThreePowerSeries_X :
    expandThreePowerSeries PowerSeries.X = PowerSeries.X ^ 3 := by
  ext k
  rw [coeff_expandThreePowerSeries, PowerSeries.coeff_X_pow]
  by_cases hk3 : k = 3
  · subst hk3; simp
  · rw [ite_eq_right hk3]
    by_cases hd : 3 ∣ k
    · obtain ⟨m, rfl⟩ := hd
      have hm1 : m ≠ 1 := fun h1 ↦ hk3 (by simp [h1])
      rw [ite_eq_left (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by decide : 0 < 3),
        PowerSeries.coeff_X, ite_eq_right hm1]
    · exact ite_eq_right hd

/-- **Inert Cubic Artin Local-Factor Ring Identity in `PowerSeries ℂ`**:
Whenever `u + v = -1` and `u * v = 1`,
`(1 - a X + b X²)(1 - a u X + b u² X²)(1 - a v X + b v² X²) = 1 - (a³ - 3 b a) X³ + b³ X⁶`. -/
theorem cubic_artin_powerSeries_identity {a b u v : ℂ}
    (hu_add : u + v = -1) (huv : u * v = 1) :
    (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) *
      scalePowerSeries u
        (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) *
      scalePowerSeries v
        (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) =
      1 - PowerSeries.C (a ^ 3 - 3 * b * a) * PowerSeries.X ^ 3 +
        PowerSeries.C (b ^ 3) * PowerSeries.X ^ 6 := by
  simp only [map_add, map_sub, map_one, map_mul, map_pow, scalePowerSeries_C, scalePowerSeries_X]
  have hexp :
      (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) *
        (1 - PowerSeries.C a * (PowerSeries.C u * PowerSeries.X) +
          PowerSeries.C b * (PowerSeries.C u * PowerSeries.X) ^ 2) *
        (1 - PowerSeries.C a * (PowerSeries.C v * PowerSeries.X) +
          PowerSeries.C b * (PowerSeries.C v * PowerSeries.X) ^ 2) =
      1 + PowerSeries.C (-a * (1 + u + v)) * PowerSeries.X +
        PowerSeries.C (a ^ 2 * (u + v + u * v) + b * (1 + u ^ 2 + v ^ 2)) * PowerSeries.X ^ 2 +
        PowerSeries.C (-a ^ 3 * (u * v) - a * b * (u + v + u ^ 2 + v ^ 2 + u ^ 2 * v + u * v ^ 2)) *
          PowerSeries.X ^ 3 +
        PowerSeries.C (a ^ 2 * b * (u * v + u * v ^ 2 + u ^ 2 * v) +
          b ^ 2 * (u ^ 2 + v ^ 2 + u ^ 2 * v ^ 2)) * PowerSeries.X ^ 4 +
        PowerSeries.C (-a * b ^ 2 * (u ^ 2 * v + u * v ^ 2 + u ^ 2 * v ^ 2)) * PowerSeries.X ^ 5 +
        PowerSeries.C (b ^ 3 * (u ^ 2 * v ^ 2)) * PowerSeries.X ^ 6 := by
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one]
    ring
  have hc1 : -a * (1 + u + v) = 0 := by
    linear_combination -a * hu_add
  have hc2 : a ^ 2 * (u + v + u * v) + b * (1 + u ^ 2 + v ^ 2) = 0 := by
    linear_combination (a ^ 2 + b * (u + v - 1)) * hu_add + (a ^ 2 - 2 * b) * huv
  have hc3 : -a ^ 3 * (u * v) - a * b * (u + v + u ^ 2 + v ^ 2 + u ^ 2 * v + u * v ^ 2) =
      -(a ^ 3 - 3 * b * a) := by
    linear_combination -a * b * (u + v + 1) * hu_add + (-a ^ 3 - a * b * (u + v - 2)) * huv
  have hc4 : a ^ 2 * b * (u * v + u * v ^ 2 + u ^ 2 * v) +
      b ^ 2 * (u ^ 2 + v ^ 2 + u ^ 2 * v ^ 2) = 0 := by
    linear_combination (a ^ 2 * b * (u * v) + b ^ 2 * (u + v - 1)) * hu_add +
      (b ^ 2 * (u * v - 1)) * huv
  have hc5 : -a * b ^ 2 * (u ^ 2 * v + u * v ^ 2 + u ^ 2 * v ^ 2) = 0 := by
    linear_combination -a * b ^ 2 * (u * v) * hu_add - a * b ^ 2 * (u * v) * huv
  have hc6 : b ^ 3 * (u ^ 2 * v ^ 2) = b ^ 3 := by
    linear_combination b ^ 3 * (u * v + 1) * huv
  rw [hexp, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [map_zero, map_neg, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- Right-inverse uniqueness in `PowerSeries ℂ`: if `S₁ * P = 1` and `S₂ * P = 1`, then `S₁ = S₂`. -/
theorem powerSeries_eq_of_mul_eq_one {S₁ S₂ P : PowerSeries ℂ}
    (h₁ : S₁ * P = 1) (h₂ : S₂ * P = 1) :
    S₁ = S₂ := by
  have hcomm : S₂ * P = P * S₂ := mul_comm S₂ P
  calc S₁ = S₁ * 1 := (mul_one S₁).symm
    _ = S₁ * (P * S₂) := by rw [← hcomm, h₂]
    _ = (S₁ * P) * S₂ := (mul_assoc S₁ P S₂).symm
    _ = 1 * S₂ := by rw [h₁]
    _ = S₂ := one_mul S₂

/-- Prime-power Dirichlet convolution matches power-series multiplication at every prime `ℓ`. -/
theorem arithmeticFunction_mul_prime_pow_eq_coeff_mul
    {ℓ : ℕ} (hℓ : ℓ.Prime) {f g : ArithmeticFunction ℂ} {F G : PowerSeries ℂ}
    (hf : ∀ j : ℕ, f (ℓ ^ j) = F.coeff j)
    (hg : ∀ j : ℕ, g (ℓ ^ j) = G.coeff j) (k : ℕ) :
    (f * g) (ℓ ^ k) = (F * G).coeff k := by
  rw [ArithmeticFunction.mul_apply, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ → ℕ × ℕ := fun ij ↦ (ℓ ^ ij.1, ℓ ^ ij.2)
  have hinj : Set.InjOn emb ↑(Finset.antidiagonal k) := by
    intro ij₁ _ ij₂ _ hEq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    exact Prod.ext (Nat.pow_right_injective hℓ.one_lt h1) (Nat.pow_right_injective hℓ.one_lt h2)
  have himg : (Finset.antidiagonal k).image emb = (ℓ ^ k).divisorsAntidiagonal := by
    ext ab
    simp only [Finset.mem_image, Finset.mem_antidiagonal, Nat.mem_divisorsAntidiagonal, emb]
    constructor
    · rintro ⟨⟨i, j⟩, rfl, rfl⟩
      exact ⟨(pow_add ℓ i j).symm, (pow_pos hℓ.pos (i + j)).ne'⟩
    · rintro ⟨hmul, _⟩
      have ha_dvd : ab.1 ∣ ℓ ^ k := ⟨ab.2, hmul.symm⟩
      have hb_dvd : ab.2 ∣ ℓ ^ k := ⟨ab.1, by rw [mul_comm, hmul]⟩
      obtain ⟨i, _, ha_eq⟩ := (Nat.dvd_prime_pow hℓ).mp ha_dvd
      obtain ⟨j, _, hb_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hb_dvd
      have hij : i + j = k := by
        apply Nat.pow_right_injective hℓ.one_lt
        dsimp only
        rw [pow_add, ← ha_eq, ← hb_eq, hmul]
      exact ⟨(i, j), hij, Prod.ext ha_eq.symm hb_eq.symm⟩
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  dsimp [emb]
  rw [hf ij.1, hg ij.2]

/-- Prime-power evaluation of `ArithmeticFunction.ofPowerSeries ℓ ps` and
`ArithmeticFunction.ofPowerSeries (ℓ ^ 3) ps` in `PowerSeries ℂ`. -/
theorem ofPowerSeries_prime_and_cube_coeff {ℓ : ℕ} (hℓ : ℓ.Prime) (ps : PowerSeries ℤ) (k : ℕ) :
    ((ArithmeticFunction.ofPowerSeries ℓ ps (ℓ ^ k) : ℤ) : ℂ) =
      (ps.map (Int.castRingHom ℂ)).coeff k ∧
    ((ArithmeticFunction.ofPowerSeries (ℓ ^ 3) ps (ℓ ^ k) : ℤ) : ℂ) =
      (expandThreePowerSeries (ps.map (Int.castRingHom ℂ))).coeff k := by
  constructor
  · rw [ArithmeticFunction.ofPowerSeries_apply_pow hℓ.one_lt, PowerSeries.coeff_map]
    rfl
  · rw [coeff_expandThreePowerSeries]
    by_cases hd : 3 ∣ k
    · obtain ⟨m, rfl⟩ := hd
      rw [ite_eq_left (dvd_mul_right 3 m), Nat.mul_div_cancel_left m (by decide : 0 < 3),
        pow_mul, ArithmeticFunction.ofPowerSeries_apply_pow (one_lt_pow₀ hℓ.one_lt (by decide)),
        PowerSeries.coeff_map]
      rfl
    · rw [ite_eq_right hd,
        ArithmeticFunction.ofPowerSeries_apply (one_lt_pow₀ hℓ.one_lt (by decide)),
        Function.extend_apply', Pi.zero_apply, Int.cast_zero]
      rintro ⟨m, hm⟩
      rw [← pow_mul] at hm
      exact hd ⟨m, (Nat.pow_right_injective hℓ.one_lt hm).symm⟩

/-- For every `v ∈ pPlaces K ℓ` (`ℓ` prime), the completion residue field
`IsLocalRing.ResidueField (v.adicCompletionIntegers K)` has prime characteristic `ℓ`. -/
theorem charP_residueField_adicCompletionIntegers
    {K : Type*} [Field K] [NumberField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ pPlaces K ℓ) :
    CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) ℓ := by
  let R_v := v.adicCompletionIntegers K
  let κ := IsLocalRing.ResidueField R_v
  have hres : (FinPlace.resPrime v).val = ℓ := mem_pPlaces.mp hv
  have hunder : Ideal.comap (algebraMap ℤ (𝓞 K)) v.asIdeal = Ideal.span {(ℓ : ℤ)} := by
    have h1 := FinPlace.under_int v
    rwa [hres] at h1
  have hℓ_mem : (ℓ : 𝓞 K) ∈ v.asIdeal := by
    have hmemZ : (ℓ : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) v.asIdeal := by
      rw [hunder]
      exact Ideal.mem_span_singleton_self (ℓ : ℤ)
    simpa using hmemZ
  have hℓ_zero : (ℓ : κ) = 0 := by
    have hmk : Ideal.Quotient.mk v.asIdeal (ℓ : 𝓞 K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hℓ_mem
    have heq := adicCompletionResidueFieldEquiv_mk (𝓞 K) K v (ℓ : 𝓞 K)
    rw [hmk, map_zero] at heq
    have hcast : IsLocalRing.residue R_v (algebraMap (𝓞 K) R_v (ℓ : 𝓞 K)) = (ℓ : κ) := by
      simp
    rw [← hcast]
    exact heq.symm
  let c := ringChar κ
  have hc_dvd : c ∣ ℓ := (ringChar.spec κ ℓ).mp hℓ_zero
  have hc_ne1 : c ≠ 1 := by
    intro h1
    have h10 : ((1 : ℕ) : κ) = 0 := (ringChar.spec κ 1).mpr (h1 ▸ dvd_rfl)
    rw [Nat.cast_one] at h10
    exact one_ne_zero h10
  have hc_eq : c = ℓ := (hℓ.out.eq_one_or_self_of_dvd c hc_dvd).resolve_left hc_ne1
  exact hc_eq ▸ ringChar.charP κ

/-- At any place `v ∈ pPlaces K ℓ` (`ℓ` prime), the `v.adicCompletionIntegers K`-DVR valuation of
`(z : v.adicCompletion K)` (`z : ℤ`) is `< 1` iff `(ℓ : ℤ) ∣ z`, and `= 1` iff `¬ ((ℓ : ℤ) ∣ z)`. -/
theorem adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff
    {K : Type*} [Field K] [NumberField K] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ pPlaces K ℓ) (z : ℤ) :
    let R_v := v.adicCompletionIntegers K
    let K_v := v.adicCompletion K
    (((IsDiscreteValuationRing.maximalIdeal R_v).valuation K_v) (z : K_v) < 1 ↔
      (ℓ : ℤ) ∣ z) ∧
    (((IsDiscreteValuationRing.maximalIdeal R_v).valuation K_v) (z : K_v) = 1 ↔
      ¬ ((ℓ : ℤ) ∣ z)) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let κ := IsLocalRing.ResidueField R_v
  have _ : CharP κ ℓ := charP_residueField_adicCompletionIntegers hv
  let val := (IsDiscreteValuationRing.maximalIdeal R_v).valuation K_v
  have halg : (z : K_v) = algebraMap R_v K_v (z : R_v) := by simp
  have hlt : val (z : K_v) < 1 ↔ (ℓ : ℤ) ∣ z := by
    rw [halg,
      HeightOneSpectrum.valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R_v) (z : R_v)]
    change (z : R_v) ∈ IsLocalRing.maximalIdeal R_v ↔ (ℓ : ℤ) ∣ z
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hcast : IsLocalRing.residue R_v (z : R_v) = (z : κ) := map_intCast _ z
    rw [hcast, CharP.intCast_eq_zero_iff κ ℓ z]
  have hle : val (z : K_v) ≤ 1 := by
    rw [halg]
    exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal R_v) (z : R_v)
  refine ⟨hlt, ?_⟩
  rw [← hlt]
  exact ⟨fun heq hlt' ↦ hlt'.ne heq, fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩

/-- Integral model and residue reduction of `((W_int.baseChange ℚ).baseChange K).baseChange (v.adicCompletion K)`
for any `R_v`-minimal integer curve `W_int : WeierstrassCurve ℤ`. -/
theorem adicCompletion_integralModel_and_reduction_of_intCurve
    {K : Type*} [Field K] [NumberField K] (W_int : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (𝓞 K))
    [WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (((W_int.baseChange ℚ).baseChange K).baseChange (v.adicCompletion K))] :
    let R_v := v.adicCompletionIntegers K
    let K_v := v.adicCompletion K
    let W_v := ((W_int.baseChange ℚ).baseChange K).baseChange K_v
    W_v.integralModel R_v = W_int.baseChange R_v ∧
    W_v.reduction R_v = W_int.baseChange (IsLocalRing.ResidueField R_v) := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let W_v := ((W_int.baseChange ℚ).baseChange K).baseChange K_v
  have hIM : W_v.integralModel R_v = W_int.baseChange R_v := by
    have hinj := IsFractionRing.injective R_v K_v
    have h1 := WeierstrassCurve.integralModel_a₁_eq R_v W_v
    have h2 := WeierstrassCurve.integralModel_a₂_eq R_v W_v
    have h3 := WeierstrassCurve.integralModel_a₃_eq R_v W_v
    have h4 := WeierstrassCurve.integralModel_a₄_eq R_v W_v
    have h6 := WeierstrassCurve.integralModel_a₆_eq R_v W_v
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · apply hinj; simpa [W_v, WeierstrassCurve.baseChange] using h1
    · apply hinj; simpa [W_v, WeierstrassCurve.baseChange] using h2
    · apply hinj; simpa [W_v, WeierstrassCurve.baseChange] using h3
    · apply hinj; simpa [W_v, WeierstrassCurve.baseChange] using h4
    · apply hinj; simpa [W_v, WeierstrassCurve.baseChange] using h6
  have hred : W_v.reduction R_v = W_int.baseChange (IsLocalRing.ResidueField R_v) := by
    unfold WeierstrassCurve.reduction WeierstrassCurve.baseChange
    rw [hIM, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have hhom : (IsLocalRing.residue R_v).comp (algebraMap ℤ R_v) =
        algebraMap ℤ (IsLocalRing.ResidueField R_v) := Subsingleton.elim _ _
    rw [hhom]
  exact ⟨hIM, hred⟩

/-- **Degree-`1` Place `localPolynomial` Identification (`Nat.card κ = ℓ`)**:
Whenever `v ∈ pPlaces K ℓ` has residue degree `1` (`v.asIdeal.absNorm = ℓ`) and `W_int : WeierstrassCurve ℤ`
(`W_ℚ := W_int.baseChange ℚ`, `[W_ℚ.IsElliptic]`) is minimal both over `ℤ_[ℓ]` and over
`v.adicCompletionIntegers K`, the two local Euler polynomials coincide identically:
`(((W_ℚ.baseChange K).baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) =
  (W_ℚ.baseChange ℚ_[ℓ]).localPolynomial ℤ_[ℓ]`. -/
theorem localPolynomial_adicCompletion_eq_padic_of_absNorm_eq
    {K : Type*} [Field K] [NumberField K] (W_int : WeierstrassCurve ℤ)
    [(W_int.baseChange ℚ).IsElliptic]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ pPlaces K ℓ) (hnorm : v.asIdeal.absNorm = ℓ)
    [hmin_v : WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
      (((W_int.baseChange ℚ).baseChange K).baseChange (v.adicCompletion K))]
    [hmin_ℓ : WeierstrassCurve.IsMinimal ℤ_[ℓ] ((W_int.baseChange ℚ).baseChange ℚ_[ℓ])] :
    (((W_int.baseChange ℚ).baseChange K).baseChange (v.adicCompletion K)).localPolynomial
        (v.adicCompletionIntegers K) =
      ((W_int.baseChange ℚ).baseChange ℚ_[ℓ]).localPolynomial ℤ_[ℓ] := by
  let R_v := v.adicCompletionIntegers K
  let K_v := v.adicCompletion K
  let κ := IsLocalRing.ResidueField R_v
  let W_ℚ := W_int.baseChange ℚ
  let W_v := (W_ℚ.baseChange K).baseChange K_v
  let W_ℓ := W_ℚ.baseChange ℚ_[ℓ]
  have _ : CharP κ ℓ := charP_residueField_adicCompletionIntegers hv
  have _ : Finite κ := instFiniteResidueFieldAdicCompletionIntegers v
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Nat.card κ = ℓ := by
    rw [card_residueField_adicCompletionIntegers_eq_absNorm v, hnorm]
  have hfintype_κ : Fintype.card κ = ℓ := by
    rw [← Nat.card_eq_fintype_card, hcard_κ]
  let φ_κ : ZMod ℓ →+* κ := ZMod.castHom dvd_rfl κ
  have hbij_κ : Function.Bijective φ_κ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨φ_κ.injective, by rw [ZMod.card ℓ, hfintype_κ]⟩
  let e_κ : ZMod ℓ ≃+* κ := RingEquiv.ofBijective φ_κ hbij_κ
  have hΔ_v_eq : W_v.Δ = (W_int.Δ : K_v) := by
    dsimp [W_v, W_ℚ]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_ℓ_eq : W_ℓ.Δ = (W_int.Δ : ℚ_[ℓ]) := by
    dsimp [W_ℓ, W_ℚ]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_v_eq : W_v.c₄ = (W_int.c₄ : K_v) := by
    dsimp [W_v, W_ℚ]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hc₄_ℓ_eq : W_ℓ.c₄ = (W_int.c₄ : ℚ_[ℓ]) := by
    dsimp [W_ℓ, W_ℚ]
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_v_ne : W_v.Δ ≠ 0 := by
    dsimp [W_v]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap K K_v)).mpr
      ((map_ne_zero (algebraMap ℚ K)).mpr W_ℚ.Δ'.ne_zero)
  have hΔ_ℓ_ne : W_ℓ.Δ ≠ 0 := by
    dsimp [W_ℓ]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[ℓ])).mpr W_ℚ.Δ'.ne_zero
  obtain ⟨hIM_v, hred_v⟩ := adicCompletion_integralModel_and_reduction_of_intCurve W_int v
  obtain ⟨hIM_ℓ, _, hcard_pt_ℓ⟩ := padic_integralModel_and_reduction_of_intCurve W_int ℓ
  change W_v.integralModel R_v = W_int.baseChange R_v at hIM_v
  change W_ℓ.integralModel ℤ_[ℓ] = W_int.baseChange ℤ_[ℓ] at hIM_ℓ
  have hmap_eκ : (W_int.baseChange (ZMod ℓ)).map e_κ.toRingHom = W_int.baseChange κ := by
    unfold WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hcard_pt_v : Nat.card (W_v.reduction R_v).toAffine.Point =
      Nat.card (W_int.baseChange (ZMod ℓ)).toAffine.Point := by
    rw [hred_v, ← hmap_eκ]
    exact (Nat.card_congr
      (weierstrassPointEquivOfRingEquiv e_κ (W_int.baseChange (ZMod ℓ)))).symm
  have hgood_iff : W_v.HasGoodReduction R_v ↔ W_ℓ.HasGoodReduction ℤ_[ℓ] := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff]
    refine ⟨fun ⟨_, hv1⟩ ↦ ⟨hmin_ℓ, ?_⟩, fun ⟨_, hℓ1⟩ ↦ ⟨hmin_v, ?_⟩⟩
    · rw [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.Δ).2] at hv1
      rwa [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).2]
    · rw [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).2] at hℓ1
      rwa [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.Δ).2]
  have hmult_iff : W_v.HasMultiplicativeReduction R_v ↔ W_ℓ.HasMultiplicativeReduction ℤ_[ℓ] := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff]
    refine ⟨fun ⟨_, hvΔ, hvc₄⟩ ↦ ⟨hmin_ℓ, ?_, ?_⟩, fun ⟨_, hℓΔ, hℓc₄⟩ ↦ ⟨hmin_v, ?_, ?_⟩⟩
    · rw [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.Δ).1] at hvΔ
      rwa [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).1]
    · rw [hc₄_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.c₄).2] at hvc₄
      rwa [hc₄_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.c₄).2]
    · rw [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).1] at hℓΔ
      rwa [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.Δ).1]
    · rw [hc₄_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.c₄).2] at hℓc₄
      rwa [hc₄_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hv W_int.c₄).2]
  have hsplit_iff :
      W_v.HasSplitMultiplicativeReduction R_v ↔ W_ℓ.HasSplitMultiplicativeReduction ℤ_[ℓ] := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
      WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    simp only [hIM_v, hIM_ℓ]
    let nodeZ : ℤ[X] :=
      C W_int.c₄ * X ^ 2 + C (W_int.a₁ * W_int.c₄) * X -
        C (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)
    have hpoly_v :
        Polynomial.map (algebraMap R_v κ)
          (C (W_int.baseChange R_v).c₄ * X ^ 2 +
            C ((W_int.baseChange R_v).a₁ * (W_int.baseChange R_v).c₄) * X -
            C (54 * (W_int.baseChange R_v).b₆ -
              3 * (W_int.baseChange R_v).b₂ * (W_int.baseChange R_v).b₄ +
              (W_int.baseChange R_v).a₂ * (W_int.baseChange R_v).c₄)) =
        Polynomial.map e_κ.toRingHom (Polynomial.map (Int.castRingHom (ZMod ℓ)) nodeZ) := by
      have hhom : (algebraMap R_v κ).comp (algebraMap ℤ R_v) =
          e_κ.toRingHom.comp (Int.castRingHom (ZMod ℓ)) := Subsingleton.elim _ _
      dsimp [nodeZ]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂,
        Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]
      have h1 : (algebraMap R_v κ) ((algebraMap ℤ R_v) W_int.c₄) =
          e_κ.toRingHom ((Int.castRingHom (ZMod ℓ)) W_int.c₄) :=
        RingHom.congr_fun hhom W_int.c₄
      have h2 : (algebraMap R_v κ) ((algebraMap ℤ R_v) W_int.a₁ * (algebraMap ℤ R_v) W_int.c₄) =
          e_κ.toRingHom ((Int.castRingHom (ZMod ℓ)) (W_int.a₁ * W_int.c₄)) := by
        rw [← map_mul]; exact RingHom.congr_fun hhom _
      have h3 : (algebraMap R_v κ)
          (54 * (algebraMap ℤ R_v) W_int.b₆ -
            3 * (algebraMap ℤ R_v) W_int.b₂ * (algebraMap ℤ R_v) W_int.b₄ +
            (algebraMap ℤ R_v) W_int.a₂ * (algebraMap ℤ R_v) W_int.c₄) =
          e_κ.toRingHom ((Int.castRingHom (ZMod ℓ))
            (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄)) := by
        have hsub : 54 * (algebraMap ℤ R_v) W_int.b₆ -
            3 * (algebraMap ℤ R_v) W_int.b₂ * (algebraMap ℤ R_v) W_int.b₄ +
            (algebraMap ℤ R_v) W_int.a₂ * (algebraMap ℤ R_v) W_int.c₄ =
          (algebraMap ℤ R_v) (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
          simp only [map_sub, map_add, map_mul, map_ofNat]
        rw [hsub]; exact RingHom.congr_fun hhom _
      rw [h1, h2, h3]; rfl
    have hpoly_ℓ :
        Polynomial.map (PadicInt.residueField (p := ℓ)).toRingHom
          (Polynomial.map (algebraMap ℤ_[ℓ] (IsLocalRing.ResidueField ℤ_[ℓ]))
            (C (W_int.baseChange ℤ_[ℓ]).c₄ * X ^ 2 +
              C ((W_int.baseChange ℤ_[ℓ]).a₁ * (W_int.baseChange ℤ_[ℓ]).c₄) * X -
              C (54 * (W_int.baseChange ℤ_[ℓ]).b₆ -
                3 * (W_int.baseChange ℤ_[ℓ]).b₂ * (W_int.baseChange ℤ_[ℓ]).b₄ +
                (W_int.baseChange ℤ_[ℓ]).a₂ * (W_int.baseChange ℤ_[ℓ]).c₄))) =
        Polynomial.map (Int.castRingHom (ZMod ℓ)) nodeZ := by
      have hhom : ((PadicInt.residueField (p := ℓ)).toRingHom.comp
          ((algebraMap ℤ_[ℓ] (IsLocalRing.ResidueField ℤ_[ℓ])).comp (algebraMap ℤ ℤ_[ℓ]))) =
          Int.castRingHom (ZMod ℓ) := Subsingleton.elim _ _
      dsimp [nodeZ]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, RingEquiv.coe_toRingHom]
      have h1 : (PadicInt.residueField (p := ℓ))
          (IsLocalRing.residue ℤ_[ℓ] ((algebraMap ℤ ℤ_[ℓ]) W_int.c₄)) =
          Int.castRingHom (ZMod ℓ) W_int.c₄ :=
        RingHom.congr_fun hhom W_int.c₄
      have h2 : (PadicInt.residueField (p := ℓ))
          (IsLocalRing.residue ℤ_[ℓ]
            ((algebraMap ℤ ℤ_[ℓ]) W_int.a₁ * (algebraMap ℤ ℤ_[ℓ]) W_int.c₄)) =
          Int.castRingHom (ZMod ℓ) (W_int.a₁ * W_int.c₄) := by
        have hm : (algebraMap ℤ ℤ_[ℓ]) W_int.a₁ * (algebraMap ℤ ℤ_[ℓ]) W_int.c₄ =
            (algebraMap ℤ ℤ_[ℓ]) (W_int.a₁ * W_int.c₄) := (map_mul _ _ _).symm
        rw [hm]; exact RingHom.congr_fun hhom _
      have h3 : (PadicInt.residueField (p := ℓ))
          (IsLocalRing.residue ℤ_[ℓ]
            (54 * (algebraMap ℤ ℤ_[ℓ]) W_int.b₆ -
              3 * (algebraMap ℤ ℤ_[ℓ]) W_int.b₂ * (algebraMap ℤ ℤ_[ℓ]) W_int.b₄ +
              (algebraMap ℤ ℤ_[ℓ]) W_int.a₂ * (algebraMap ℤ ℤ_[ℓ]) W_int.c₄)) =
          Int.castRingHom (ZMod ℓ)
            (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
        have hsub : 54 * (algebraMap ℤ ℤ_[ℓ]) W_int.b₆ -
            3 * (algebraMap ℤ ℤ_[ℓ]) W_int.b₂ * (algebraMap ℤ ℤ_[ℓ]) W_int.b₄ +
            (algebraMap ℤ ℤ_[ℓ]) W_int.a₂ * (algebraMap ℤ ℤ_[ℓ]) W_int.c₄ =
          (algebraMap ℤ ℤ_[ℓ]) (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
          simp only [map_sub, map_add, map_mul, map_ofNat]
        rw [hsub]; exact RingHom.congr_fun hhom _
      rw [h1, h2, h3]
    constructor
    · rintro ⟨hm_v, hsp⟩
      refine ⟨hmult_iff.mp hm_v, ?_⟩
      rw [hpoly_v] at hsp
      have hsp_zmod : (Polynomial.map (Int.castRingHom (ZMod ℓ)) nodeZ).Splits := by
        have h1 := hsp.map e_κ.symm.toRingHom
        rw [Polynomial.map_map] at h1
        have hcomp : e_κ.symm.toRingHom.comp e_κ.toRingHom =
            RingHom.id (ZMod ℓ) := by ext x; simp
        rwa [hcomp, Polynomial.map_id] at h1
      rw [← hpoly_ℓ] at hsp_zmod
      have h2 := hsp_zmod.map (PadicInt.residueField (p := ℓ)).symm.toRingHom
      rw [Polynomial.map_map] at h2
      have hcomp2 : (PadicInt.residueField (p := ℓ)).symm.toRingHom.comp
          (PadicInt.residueField (p := ℓ)).toRingHom =
          RingHom.id (IsLocalRing.ResidueField ℤ_[ℓ]) := by
        ext x; simp
      rwa [hcomp2, Polynomial.map_id] at h2
    · rintro ⟨hm_ℓ, hsp⟩
      refine ⟨hmult_iff.mpr hm_ℓ, ?_⟩
      have hsp_zmod : (Polynomial.map (Int.castRingHom (ZMod ℓ)) nodeZ).Splits := by
        rw [← hpoly_ℓ]
        exact hsp.map (PadicInt.residueField (p := ℓ)).toRingHom
      rw [hpoly_v]
      exact hsp_zmod.map e_κ.toRingHom
  rw [dvr_localPolynomial_eq_of_isMinimal R_v W_v hΔ_v_ne,
    dvr_localPolynomial_eq_of_isMinimal ℤ_[ℓ] W_ℓ hΔ_ℓ_ne]
  dsimp only
  rw [hcard_κ, card_padicInt_residueField ℓ, hcard_pt_v, hcard_pt_ℓ]
  by_cases hg₂ : W_ℓ.HasGoodReduction ℤ_[ℓ]
  · rw [ite_eq_left (hgood_iff.mpr hg₂), ite_eq_left hg₂]
  · rw [ite_eq_right (fun hg₁ ↦ hg₂ (hgood_iff.mp hg₁)), ite_eq_right hg₂]
    by_cases hs₂ : W_ℓ.HasSplitMultiplicativeReduction ℤ_[ℓ]
    · rw [ite_eq_left (hsplit_iff.mpr hs₂), ite_eq_left hs₂]
    · rw [ite_eq_right (fun hs₁ ↦ hs₂ (hsplit_iff.mp hs₁)), ite_eq_right hs₂]
      by_cases hm₂ : W_ℓ.HasMultiplicativeReduction ℤ_[ℓ]
      · rw [ite_eq_left (hmult_iff.mpr hm₂), ite_eq_left hm₂]
      · rw [ite_eq_right (fun hm₁ ↦ hm₂ (hmult_iff.mp hm₁)), ite_eq_right hm₂]

/-- In any finite field `F` of cardinality `27` and characteristic `3`, `-1` is not a square
(`∀ x : F, x ^ 2 + 1 ≠ 0`). -/
theorem not_exists_sq_add_one_eq_zero_of_card_eq_27
    {F : Type*} [Field F] [Fintype F] [CharP F 3] (hcard : Fintype.card F = 27) :
    ¬ ∃ x : F, x ^ 2 + 1 = 0 := by
  rintro ⟨x, hx⟩
  have hx2 : x ^ 2 = -1 := by linear_combination hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have h26 : x ^ 26 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one x hx0
    rwa [hcard] at h
  have h26' : x ^ 26 = -1 := by
    calc x ^ 26 = (x ^ 2) ^ 13 := by ring
      _ = (-1 : F) ^ 13 := by rw [hx2]
      _ = -1 := by norm_num
  have h2_zero : (2 : F) = 0 := by
    linear_combination h26' - h26
  have h3_zero : (3 : F) = 0 := by
    simpa using (CharP.cast_eq_zero F 3)
  have h1_zero : (1 : F) = 0 := by
    linear_combination h3_zero - h2_zero
  exact one_ne_zero h1_zero

/-- Explicit `localPolynomial` evaluation at inert `ℓ = 3` (`absNorm = 27`) for
`cubicCurveOver (-2 * d) d (2 * d)` (`¬ (3 ∣ d)`), matching `ℤ_[3]` (`1 + X` when `d ≡ 1 mod 3`,
`1 - X` when `d ≡ 2 mod 3`). -/
theorem inertThree_localPolynomial_splitCubic_eq
    {K : Type} [Field K] [NumberField K]
    (h3_in : IsInertPrimeInNumberField K 3)
    (hnorm3 : (inertHeightOneSpectrum K 3 h3_in).asIdeal.absNorm = 27)
    (d : ℤ) (hd3 : ¬ ((3 : ℤ) ∣ d))
    [(cubicCurveOver (-2 * d) d (2 * d) |>.baseChange ℚ).IsElliptic]
    [hmin_v : WeierstrassCurve.IsMinimal
      ((inertHeightOneSpectrum K 3 h3_in).adicCompletionIntegers K)
      ((((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange K).baseChange
        ((inertHeightOneSpectrum K 3 h3_in).adicCompletion K))]
    [hmin_3 : WeierstrassCurve.IsMinimal ℤ_[3]
      (((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange ℚ_[3])] :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let w₀ := inertHeightOneSpectrum K 3 h3_in
    let W_ℚ := (cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ
    ∃ s : ℤ, s ^ 3 = s ∧
      (((W_ℚ.baseChange K).baseChange (w₀.adicCompletion K)).localPolynomial
        (w₀.adicCompletionIntegers K)) = 1 - C s * X + C (0 : ℤ) * X ^ 2 ∧
      (W_ℚ.baseChange ℚ_[3]).localPolynomial ℤ_[3] = 1 - C s * X + C (0 : ℤ) * X ^ 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let w₀ := inertHeightOneSpectrum K 3 h3_in
  let R_v := w₀.adicCompletionIntegers K
  let K_v := w₀.adicCompletion K
  let κ := IsLocalRing.ResidueField R_v
  let W_int := cubicCurveOver (-2 * d) d (2 * d)
  let W_ℚ := W_int.baseChange ℚ
  let W_v := (W_ℚ.baseChange K).baseChange K_v
  let W_3 := W_ℚ.baseChange ℚ_[3]
  have hw₀_mem : (w₀ : FinPlace K) ∈ pPlaces K 3 := by
    rw [mem_pPlaces]; exact resPrime_inertHeightOneSpectrum 3 h3_in
  have _ : CharP κ 3 := charP_residueField_adicCompletionIntegers hw₀_mem
  have _ : Finite κ := instFiniteResidueFieldAdicCompletionIntegers w₀
  let _ : Fintype κ := Fintype.ofFinite κ
  have hfintype_κ : Fintype.card κ = 27 := by
    rw [← Nat.card_eq_fintype_card, card_residueField_adicCompletionIntegers_eq_absNorm w₀, hnorm3]
  have hW_Δ : W_int.Δ = 2304 * d ^ 6 := by
    dsimp [W_int]
    simp only [cubicCurveOver, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hW_c₄ : W_int.c₄ = 208 * d ^ 2 := by
    dsimp [W_int]
    simp only [cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hW_node :
      54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄ = 560 * d ^ 3 := by
    dsimp [W_int]
    simp only [cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hΔ_v_eq : W_v.Δ = (W_int.Δ : K_v) := by
    dsimp [W_v, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hΔ_3_eq : W_3.Δ = (W_int.Δ : ℚ_[3]) := by
    dsimp [W_3, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hc₄_v_eq : W_v.c₄ = (W_int.c₄ : K_v) := by
    dsimp [W_v, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hc₄_3_eq : W_3.c₄ = (W_int.c₄ : ℚ_[3]) := by
    dsimp [W_3, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
  have hΔ_v_ne : W_v.Δ ≠ 0 := by
    dsimp [W_v]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap K K_v)).mpr
      ((map_ne_zero (algebraMap ℚ K)).mpr W_ℚ.Δ'.ne_zero)
  have hΔ_3_ne : W_3.Δ ≠ 0 := by
    dsimp [W_3]
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero (algebraMap ℚ ℚ_[3])).mpr W_ℚ.Δ'.ne_zero
  have hdvd_Δ : ((3 : ℕ) : ℤ) ∣ W_int.Δ := by
    rw [hW_Δ]; exact dvd_mul_of_dvd_left (by decide) _
  have hd_z3_ne : (d : ZMod 3) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hnd_c₄ : ¬ (((3 : ℕ) : ℤ) ∣ W_int.c₄) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hW_c₄]
    push_cast
    have h208 : (208 : ZMod 3) = 1 := by decide
    rw [h208, one_mul]
    exact pow_ne_zero 2 hd_z3_ne
  have hng_v : ¬ W_v.HasGoodReduction R_v := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    rintro ⟨_, hv1⟩
    rw [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.Δ).2] at hv1
    exact hv1 hdvd_Δ
  have hm_v : W_v.HasMultiplicativeReduction R_v := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
    refine ⟨hmin_v, ?_, ?_⟩
    · rwa [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.Δ).1]
    · rwa [hc₄_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.c₄).2]
  have hng_3 : ¬ W_3.HasGoodReduction ℤ_[3] := by
    rw [WeierstrassCurve.hasGoodReduction_iff]
    rintro ⟨_, hℓ1⟩
    rw [hΔ_3_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff 3 W_int.Δ).2] at hℓ1
    exact hℓ1 hdvd_Δ
  have hm_3 : W_3.HasMultiplicativeReduction ℤ_[3] := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
    refine ⟨hmin_3, ?_, ?_⟩
    · rwa [hΔ_3_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff 3 W_int.Δ).1]
    · rwa [hc₄_3_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff 3 W_int.c₄).2]
  obtain ⟨hIM_v, _⟩ := adicCompletion_integralModel_and_reduction_of_intCurve W_int w₀
  obtain ⟨hIM_3, _, _⟩ := padic_integralModel_and_reduction_of_intCurve W_int 3
  change W_v.integralModel R_v = W_int.baseChange R_v at hIM_v
  change W_3.integralModel ℤ_[3] = W_int.baseChange ℤ_[3] at hIM_3
  let φ_κ : ZMod 3 →+* κ := ZMod.castHom dvd_rfl κ
  let c₄_z3 : ZMod 3 := ((208 * d ^ (2 : ℕ) : ℤ) : ZMod 3)
  let c₆_z3 : ZMod 3 := ((560 * d ^ (3 : ℕ) : ℤ) : ZMod 3)
  have hnode_v :
      Polynomial.map (algebraMap R_v κ)
        (C (W_int.baseChange R_v).c₄ * X ^ 2 +
          C ((W_int.baseChange R_v).a₁ * (W_int.baseChange R_v).c₄) * X -
          C (54 * (W_int.baseChange R_v).b₆ -
            3 * (W_int.baseChange R_v).b₂ * (W_int.baseChange R_v).b₄ +
            (W_int.baseChange R_v).a₂ * (W_int.baseChange R_v).c₄)) =
      C (φ_κ c₄_z3) * X ^ 2 + C (0 : κ) * X - C (φ_κ c₆_z3) := by
    have hhom : (algebraMap R_v κ).comp (algebraMap ℤ R_v) =
        φ_κ.comp (Int.castRingHom (ZMod 3)) := Subsingleton.elim _ _
    have ha₁0 : W_int.a₁ = 0 := rfl
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    have h1 : algebraMap R_v κ (algebraMap ℤ R_v W_int.c₄) = φ_κ c₄_z3 := by
      rw [hW_c₄]
      exact RingHom.congr_fun hhom (208 * d ^ (2 : ℕ))
    have h2 : algebraMap R_v κ (algebraMap ℤ R_v W_int.a₁ * algebraMap ℤ R_v W_int.c₄) = 0 := by
      rw [ha₁0]; simp
    have h3 : algebraMap R_v κ
        (54 * algebraMap ℤ R_v W_int.b₆ -
          3 * algebraMap ℤ R_v W_int.b₂ * algebraMap ℤ R_v W_int.b₄ +
          algebraMap ℤ R_v W_int.a₂ * algebraMap ℤ R_v W_int.c₄) =
        φ_κ c₆_z3 := by
      have hsub :
          54 * algebraMap ℤ R_v W_int.b₆ -
            3 * algebraMap ℤ R_v W_int.b₂ * algebraMap ℤ R_v W_int.b₄ +
            algebraMap ℤ R_v W_int.a₂ * algebraMap ℤ R_v W_int.c₄ =
          algebraMap ℤ R_v (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
        simp only [map_sub, map_add, map_mul, map_ofNat]
      rw [hsub, hW_node]
      exact RingHom.congr_fun hhom (560 * d ^ (3 : ℕ))
    rw [h1, h2, h3]
  have hnode_3 :
      Polynomial.map (PadicInt.residueField (p := 3)).toRingHom
        (Polynomial.map (algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3]))
          (C (W_int.baseChange ℤ_[3]).c₄ * X ^ 2 +
            C ((W_int.baseChange ℤ_[3]).a₁ * (W_int.baseChange ℤ_[3]).c₄) * X -
            C (54 * (W_int.baseChange ℤ_[3]).b₆ -
              3 * (W_int.baseChange ℤ_[3]).b₂ * (W_int.baseChange ℤ_[3]).b₄ +
              (W_int.baseChange ℤ_[3]).a₂ * (W_int.baseChange ℤ_[3]).c₄))) =
      C c₄_z3 * X ^ 2 + C (0 : ZMod 3) * X - C c₆_z3 := by
    have hhom : ((PadicInt.residueField (p := 3)).toRingHom.comp
        ((algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3])).comp (algebraMap ℤ ℤ_[3]))) =
        Int.castRingHom (ZMod 3) := Subsingleton.elim _ _
    have ha₁0 : W_int.a₁ = 0 := rfl
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    have h1 : (PadicInt.residueField (p := 3)).toRingHom
        (algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3]) (algebraMap ℤ ℤ_[3] W_int.c₄)) =
        c₄_z3 := by
      rw [hW_c₄]
      exact RingHom.congr_fun hhom (208 * d ^ (2 : ℕ))
    have h2 : (PadicInt.residueField (p := 3)).toRingHom
        (algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3])
          (algebraMap ℤ ℤ_[3] W_int.a₁ * algebraMap ℤ ℤ_[3] W_int.c₄)) = 0 := by
      rw [ha₁0]; simp
    have h3 : (PadicInt.residueField (p := 3)).toRingHom
        (algebraMap ℤ_[3] (IsLocalRing.ResidueField ℤ_[3])
          (54 * algebraMap ℤ ℤ_[3] W_int.b₆ -
            3 * algebraMap ℤ ℤ_[3] W_int.b₂ * algebraMap ℤ ℤ_[3] W_int.b₄ +
            algebraMap ℤ ℤ_[3] W_int.a₂ * algebraMap ℤ ℤ_[3] W_int.c₄)) =
        c₆_z3 := by
      have hsub :
          54 * algebraMap ℤ ℤ_[3] W_int.b₆ -
            3 * algebraMap ℤ ℤ_[3] W_int.b₂ * algebraMap ℤ ℤ_[3] W_int.b₄ +
            algebraMap ℤ ℤ_[3] W_int.a₂ * algebraMap ℤ ℤ_[3] W_int.c₄ =
          algebraMap ℤ ℤ_[3]
            (54 * W_int.b₆ - 3 * W_int.b₂ * W_int.b₄ + W_int.a₂ * W_int.c₄) := by
        simp only [map_sub, map_add, map_mul, map_ofNat]
      rw [hsub, hW_node]
      exact RingHom.congr_fun hhom (560 * d ^ (3 : ℕ))
    rw [h1, h2, h3]
  have h208_z3 : (208 : ZMod 3) = 1 := by decide
  have h560_z3 : (560 : ZMod 3) = -1 := by decide
  have h2_sq_z3 : (2 : ZMod 3) ^ (2 : ℕ) = 1 := by decide
  have h2_cb_z3 : (2 : ZMod 3) ^ (3 : ℕ) = -1 := by decide
  have hd_cases : (d : ZMod 3) = 1 ∨ (d : ZMod 3) = 2 := by
    have hval_lt : (d : ZMod 3).val < 3 := (d : ZMod 3).val_lt
    have hne0 : (d : ZMod 3).val ≠ 0 := fun h0 ↦
      hd_z3_ne ((ZMod.val_eq_zero (d : ZMod 3)).mp h0)
    have h12 : (d : ZMod 3).val = 1 ∨ (d : ZMod 3).val = 2 := by omega
    rcases h12 with h1 | h2
    · left; rw [← ZMod.natCast_zmod_val (d : ZMod 3), h1]; rfl
    · right; rw [← ZMod.natCast_zmod_val (d : ZMod 3), h2]; rfl
  rcases hd_cases with hd1 | hd2_mod3
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · have hc4 : c₄_z3 = 1 := by
        dsimp [c₄_z3]; push_cast; rw [hd1, h208_z3]; ring
      have hc6 : c₆_z3 = -1 := by
        dsimp [c₆_z3]; push_cast; rw [hd1, h560_z3]; ring
      have hns_v : ¬ W_v.HasSplitMultiplicativeReduction R_v := by
        rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
        simp only [hIM_v]
        rw [hnode_v, hc4, hc6, RingHom.map_one φ_κ, RingHom.map_neg φ_κ, RingHom.map_one φ_κ]
        rintro ⟨_, hsp⟩
        rw [quadratic_splits_iff_exists_root (one_ne_zero (α := κ))] at hsp
        obtain ⟨x, hx⟩ := hsp
        exact not_exists_sq_add_one_eq_zero_of_card_eq_27 hfintype_κ ⟨x, by linear_combination hx⟩
      rw [dvr_localPolynomial_eq_of_isMinimal R_v W_v hΔ_v_ne]
      dsimp only
      rw [ite_eq_right hng_v, ite_eq_right hns_v, ite_eq_left hm_v]
      simp
    · have hc4 : c₄_z3 = 1 := by
        dsimp [c₄_z3]; push_cast; rw [hd1, h208_z3]; ring
      have hc6 : c₆_z3 = -1 := by
        dsimp [c₆_z3]; push_cast; rw [hd1, h560_z3]; ring
      have hns_3 : ¬ W_3.HasSplitMultiplicativeReduction ℤ_[3] := by
        rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
        simp only [hIM_3]
        rintro ⟨_, hsp⟩
        have hsp' := hsp.map (PadicInt.residueField (p := 3)).toRingHom
        rw [hnode_3, hc4, hc6,
          quadratic_splits_iff_exists_root (by decide : (1 : ZMod 3) ≠ 0)] at hsp'
        rcases hsp' with ⟨x, hx⟩
        have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by
          have hlt := x.val_lt
          have h012 : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
          rcases h012 with h0 | h1 | h2
          · left; rw [← ZMod.natCast_zmod_val x, h0]; rfl
          · right; left; rw [← ZMod.natCast_zmod_val x, h1]; rfl
          · right; right; rw [← ZMod.natCast_zmod_val x, h2]; rfl
        rcases hcases with rfl | rfl | rfl
        · exact (by decide : ¬ ((1 : ZMod 3) * 0 ^ 2 + 0 * 0 - (-1) = 0)) hx
        · exact (by decide : ¬ ((1 : ZMod 3) * 1 ^ 2 + 0 * 1 - (-1) = 0)) hx
        · exact (by decide : ¬ ((1 : ZMod 3) * 2 ^ 2 + 0 * 2 - (-1) = 0)) hx
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[3] W_3 hΔ_3_ne]
      dsimp only
      rw [ite_eq_right hng_3, ite_eq_right hns_3, ite_eq_left hm_3]
      simp
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have hc4 : c₄_z3 = 1 := by
        dsimp [c₄_z3]; push_cast; rw [hd2_mod3, h208_z3, h2_sq_z3]; ring
      have hc6 : c₆_z3 = 1 := by
        dsimp [c₆_z3]; push_cast; rw [hd2_mod3, h560_z3, h2_cb_z3]; ring
      have hs_v : W_v.HasSplitMultiplicativeReduction R_v := by
        rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
        simp only [hIM_v]
        rw [hnode_v, hc4, hc6, RingHom.map_one φ_κ]
        refine ⟨hm_v, ?_⟩
        rw [quadratic_splits_iff_exists_root (one_ne_zero (α := κ))]
        exact ⟨1, by ring⟩
      rw [dvr_localPolynomial_eq_of_isMinimal R_v W_v hΔ_v_ne]
      dsimp only
      rw [ite_eq_right hng_v, ite_eq_left hs_v]
      simp
    · have hc4 : c₄_z3 = 1 := by
        dsimp [c₄_z3]; push_cast; rw [hd2_mod3, h208_z3, h2_sq_z3]; ring
      have hc6 : c₆_z3 = 1 := by
        dsimp [c₆_z3]; push_cast; rw [hd2_mod3, h560_z3, h2_cb_z3]; ring
      have hs_3 : W_3.HasSplitMultiplicativeReduction ℤ_[3] := by
        rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
        simp only [hIM_3]
        refine ⟨hm_3, ?_⟩
        have hsp_z3 : (C c₄_z3 * X ^ 2 + C (0 : ZMod 3) * X - C c₆_z3).Splits := by
          rw [hc4, hc6, quadratic_splits_iff_exists_root (by decide : (1 : ZMod 3) ≠ 0)]
          exact ⟨1, by ring⟩
        rw [← hnode_3] at hsp_z3
        simpa [Polynomial.map_map] using
          hsp_z3.map (PadicInt.residueField (p := 3)).symm.toRingHom
      rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[3] W_3 hΔ_3_ne]
      dsimp only
      rw [ite_eq_right hng_3, ite_eq_left hs_3]
      simp

/-- **Inert-Place `PowerSeries ℂ` Local Artin Polynomial Identity for `cubicCurveOver (-2 d) d (2 d)`**. -/
theorem inertPlace_localPolynomial_artin_powerSeries_eq
    {K : Type} [Field K] [NumberField K]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ_in : IsInertPrimeInNumberField K ℓ)
    (hnorm3 : (inertHeightOneSpectrum K ℓ hℓ_in).asIdeal.absNorm = ℓ ^ 3)
    (d : ℤ) (hd3 : ¬ ((3 : ℤ) ∣ d))
    [(cubicCurveOver (-2 * d) d (2 * d) |>.baseChange ℚ).IsElliptic]
    (hmin_K : ∀ v : HeightOneSpectrum (𝓞 K),
      WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
        ((((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange K).baseChange
          (v.adicCompletion K)))
    (hmin_Q : ∀ (r : ℕ) [Fact r.Prime],
      WeierstrassCurve.IsMinimal ℤ_[r]
        (((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange ℚ_[r]))
    {u v : ℂ} (hu_add : u + v = -1) (huv : u * v = 1) :
    let w₀ := inertHeightOneSpectrum K ℓ hℓ_in
    let W_int := cubicCurveOver (-2 * d) d (2 * d)
    let W_ℚ := W_int.baseChange ℚ
    let P_v : PowerSeries ℂ :=
      ((((W_ℚ.baseChange K).baseChange (w₀.adicCompletion K)).localPolynomial
        (w₀.adicCompletionIntegers K) : PowerSeries ℤ)).map (Int.castRingHom ℂ)
    let P_ℚ : PowerSeries ℂ :=
      (((W_ℚ.baseChange ℚ_[ℓ]).localPolynomial ℤ_[ℓ] : PowerSeries ℤ)).map (Int.castRingHom ℂ)
    expandThreePowerSeries P_v =
      P_ℚ * scalePowerSeries u P_ℚ * scalePowerSeries v P_ℚ := by
  have hcast_poly : ∀ (a b : ℤ),
      (((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ).map (Int.castRingHom ℂ)) =
        1 - PowerSeries.C (a : ℂ) * PowerSeries.X +
          PowerSeries.C (b : ℂ) * PowerSeries.X ^ 2 := by
    intro a b
    push_cast
    simp only [map_add, map_sub, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X]
    rfl
  by_cases hℓ3 : ℓ = 3
  · subst hℓ3
    let _ := hmin_K (inertHeightOneSpectrum K 3 hℓ_in)
    let _ := hmin_Q 3
    obtain ⟨s, hs_cube, hPv, hP3⟩ := inertThree_localPolynomial_splitCubic_eq hℓ_in
      (by simpa using hnorm3) d hd3
    dsimp only
    rw [hPv, hP3, hcast_poly s 0, cubic_artin_powerSeries_identity hu_add huv]
    have hsC : (s : ℂ) ^ 3 - 3 * ((0 : ℤ) : ℂ) * (s : ℂ) = (s : ℂ) := by
      have hc := congrArg (Int.cast : ℤ → ℂ) hs_cube
      push_cast at hc ⊢
      linear_combination hc
    rw [hsC]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, map_zero,
      expandThreePowerSeries_C, expandThreePowerSeries_X, Int.cast_zero]
    ring
  · let w₀ := inertHeightOneSpectrum K ℓ hℓ_in
    let _ := hmin_K w₀
    let _ := hmin_Q ℓ
    let R_v := w₀.adicCompletionIntegers K
    let K_v := w₀.adicCompletion K
    let κ := IsLocalRing.ResidueField R_v
    let W_int := cubicCurveOver (-2 * d) d (2 * d)
    let W_ℚ := W_int.baseChange ℚ
    let W_v := (W_ℚ.baseChange K).baseChange K_v
    let W_ℓ := W_ℚ.baseChange ℚ_[ℓ]
    have hw₀_mem : (w₀ : FinPlace K) ∈ pPlaces K ℓ := by
      rw [mem_pPlaces]; exact resPrime_inertHeightOneSpectrum ℓ hℓ_in
    have _ : CharP κ ℓ := charP_residueField_adicCompletionIntegers hw₀_mem
    have _ : Finite κ := instFiniteResidueFieldAdicCompletionIntegers w₀
    let _ : Fintype κ := Fintype.ofFinite κ
    have hcard_κ : Nat.card κ = ℓ ^ 3 := by
      rw [card_residueField_adicCompletionIntegers_eq_absNorm w₀, hnorm3]
    have hfintype_κ : Fintype.card κ = ℓ ^ 3 := by
      rw [← Nat.card_eq_fintype_card, hcard_κ]
    have hW_Δ : W_int.Δ = 2304 * d ^ 6 := by
      dsimp [W_int]
      simp only [cubicCurveOver, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hW_c₄ : W_int.c₄ = 208 * d ^ 2 := by
      dsimp [W_int]
      simp only [cubicCurveOver, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hΔ_v_eq : W_v.Δ = (W_int.Δ : K_v) := by
      dsimp [W_v, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have hΔ_ℓ_eq : W_ℓ.Δ = (W_int.Δ : ℚ_[ℓ]) := by
      dsimp [W_ℓ, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have hc₄_v_eq : W_v.c₄ = (W_int.c₄ : K_v) := by
      dsimp [W_v, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    have hc₄_ℓ_eq : W_ℓ.c₄ = (W_int.c₄ : ℚ_[ℓ]) := by
      dsimp [W_ℓ, W_ℚ]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    have hΔ_v_ne : W_v.Δ ≠ 0 := by
      dsimp [W_v]
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
      exact (map_ne_zero (algebraMap K K_v)).mpr
        ((map_ne_zero (algebraMap ℚ K)).mpr W_ℚ.Δ'.ne_zero)
    have hΔ_ℓ_ne : W_ℓ.Δ ≠ 0 := by
      dsimp [W_ℓ]
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (map_ne_zero (algebraMap ℚ ℚ_[ℓ])).mpr W_ℚ.Δ'.ne_zero
    have hadd_eval : ℓ = 2 ∨ ((ℓ : ℤ) ∣ d) →
        expandThreePowerSeries
          (((W_v.localPolynomial R_v : PowerSeries ℤ)).map (Int.castRingHom ℂ)) =
        (((W_ℓ.localPolynomial ℤ_[ℓ] : PowerSeries ℤ)).map (Int.castRingHom ℂ)) *
          scalePowerSeries u
            (((W_ℓ.localPolynomial ℤ_[ℓ] : PowerSeries ℤ)).map (Int.castRingHom ℂ)) *
          scalePowerSeries v
            (((W_ℓ.localPolynomial ℤ_[ℓ] : PowerSeries ℤ)).map (Int.castRingHom ℂ)) := by
      intro hadd
      have hdvd_Δ : (ℓ : ℤ) ∣ W_int.Δ := by
        rw [hW_Δ]
        rcases hadd with rfl | hdℓ
        · exact dvd_mul_of_dvd_left (by decide) _
        · exact dvd_mul_of_dvd_right (dvd_pow hdℓ (by decide)) _
      have hdvd_c₄ : (ℓ : ℤ) ∣ W_int.c₄ := by
        rw [hW_c₄]
        rcases hadd with rfl | hdℓ
        · exact dvd_mul_of_dvd_left (by decide) _
        · exact dvd_mul_of_dvd_right (dvd_pow hdℓ (by decide)) _
      have hng_v : ¬ W_v.HasGoodReduction R_v := by
        rw [WeierstrassCurve.hasGoodReduction_iff]
        rintro ⟨_, hv1⟩
        rw [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.Δ).2] at hv1
        exact hv1 hdvd_Δ
      have hnm_v : ¬ W_v.HasMultiplicativeReduction R_v := by
        rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
        rintro ⟨_, _, hvc₄⟩
        rw [hc₄_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.c₄).2] at hvc₄
        exact hvc₄ hdvd_c₄
      have hns_v : ¬ W_v.HasSplitMultiplicativeReduction R_v := fun hs ↦ hnm_v hs.1
      have hng_ℓ : ¬ W_ℓ.HasGoodReduction ℤ_[ℓ] := by
        rw [WeierstrassCurve.hasGoodReduction_iff]
        rintro ⟨_, hℓ1⟩
        rw [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).2] at hℓ1
        exact hℓ1 hdvd_Δ
      have hnm_ℓ : ¬ W_ℓ.HasMultiplicativeReduction ℤ_[ℓ] := by
        rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
        rintro ⟨_, _, hℓc₄⟩
        rw [hc₄_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.c₄).2] at hℓc₄
        exact hℓc₄ hdvd_c₄
      have hns_ℓ : ¬ W_ℓ.HasSplitMultiplicativeReduction ℤ_[ℓ] := fun hs ↦ hnm_ℓ hs.1
      have hPv : W_v.localPolynomial R_v = 1 := by
        rw [dvr_localPolynomial_eq_of_isMinimal R_v W_v hΔ_v_ne]
        dsimp only
        rw [ite_eq_right hng_v, ite_eq_right hns_v, ite_eq_right hnm_v]
      have hPℓ : W_ℓ.localPolynomial ℤ_[ℓ] = 1 := by
        rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[ℓ] W_ℓ hΔ_ℓ_ne]
        dsimp only
        rw [ite_eq_right hng_ℓ, ite_eq_right hns_ℓ, ite_eq_right hnm_ℓ]
      rw [hPv, hPℓ]
      simp [map_one]
    by_cases hℓ2 : ℓ = 2
    · exact hadd_eval (Or.inl hℓ2)
    · by_cases hdℓ : (ℓ : ℤ) ∣ d
      · exact hadd_eval (Or.inr hdℓ)
      · -- Good inert prime `ℓ ∉ {2, 3}`, `ℓ ∤ d`
        have hnd_Δ : ¬ ((ℓ : ℤ) ∣ W_int.Δ) := by
          rw [hW_Δ]
          intro hdvd
          have hpr_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
          rcases hpr_int.dvd_or_dvd hdvd with h2304 | hd6
          · have hnat : ℓ ∣ 2304 := Int.natCast_dvd_natCast.mp h2304
            have hfac : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
            rw [hfac] at hnat
            rcases hℓ.out.dvd_mul.mp hnat with h2 | h3
            · exact hℓ2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two ℓ
                (hℓ.out.dvd_of_dvd_pow h2)).resolve_left hℓ.out.ne_one)
            · exact hℓ3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three ℓ
                (hℓ.out.dvd_of_dvd_pow h3)).resolve_left hℓ.out.ne_one)
          · exact hdℓ (hpr_int.dvd_of_dvd_pow hd6)
        have hg_v : W_v.HasGoodReduction R_v := by
          rw [WeierstrassCurve.hasGoodReduction_iff]
          refine ⟨hmin_K w₀, ?_⟩
          rwa [hΔ_v_eq, (adicCompletion_dvrValuation_intCast_lt_and_eq_one_iff hw₀_mem W_int.Δ).2]
        have hg_ℓ : W_ℓ.HasGoodReduction ℤ_[ℓ] := by
          rw [WeierstrassCurve.hasGoodReduction_iff]
          refine ⟨hmin_Q ℓ, ?_⟩
          rwa [hΔ_ℓ_eq, (padic_dvrValuation_intCast_lt_and_eq_one_iff ℓ W_int.Δ).2]
        obtain ⟨_, hred_v⟩ := adicCompletion_integralModel_and_reduction_of_intCurve W_int w₀
        obtain ⟨_, _, hcard_pt_ℓ⟩ := padic_integralModel_and_reduction_of_intCurve W_int ℓ
        let _ : Algebra (ZMod ℓ) κ := (ZMod.castHom dvd_rfl κ).toAlgebra
        let _ : DecidableEq κ := Classical.decEq κ
        have hchar_F : ringChar (ZMod ℓ) ≠ 2 := by
          rw [ZMod.ringChar_zmod_n]; exact hℓ2
        have hcard_E : Fintype.card κ = Fintype.card (ZMod ℓ) ^ 3 := by
          rw [ZMod.card ℓ, hfintype_κ]
        have h2_ne : (2 : ZMod ℓ) ≠ 0 := by
          change ((2 : ℕ) : ZMod ℓ) ≠ 0
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact hℓ2 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two ℓ hd).resolve_left hℓ.out.ne_one)
        have h3_ne : (3 : ZMod ℓ) ≠ 0 := by
          change ((3 : ℕ) : ZMod ℓ) ≠ 0
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact hℓ3 ((Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three ℓ hd).resolve_left hℓ.out.ne_one)
        have hd_zℓ_ne : (d : ZMod ℓ) ≠ 0 := by
          rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        let e₁ : ZMod ℓ := -2 * (d : ZMod ℓ)
        let e₂ : ZMod ℓ := (d : ZMod ℓ)
        let e₃ : ZMod ℓ := 2 * (d : ZMod ℓ)
        have h₁₂ : e₁ ≠ e₂ := by
          intro h
          have h0 : (3 : ZMod ℓ) * (d : ZMod ℓ) = 0 := by
            dsimp [e₁, e₂] at h; linear_combination -h
          exact mul_ne_zero h3_ne hd_zℓ_ne h0
        have h₂₃ : e₂ ≠ e₃ := by
          intro h
          apply hd_zℓ_ne
          dsimp [e₂, e₃] at h
          linear_combination -h
        have h₃₁ : e₃ ≠ e₁ := by
          intro h
          have h0 : (2 : ZMod ℓ) * ((2 : ZMod ℓ) * (d : ZMod ℓ)) = 0 := by
            dsimp [e₁, e₃] at h; linear_combination h
          exact mul_ne_zero h2_ne (mul_ne_zero h2_ne hd_zℓ_ne) h0
        have hWF_eq : W_int.baseChange (ZMod ℓ) = splitCubicCurve e₁ e₂ e₃ := by
          dsimp [W_int, e₁, e₂, e₃]
          refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
            simp [cubicCurveOver, splitCubicCurve, WeierstrassCurve.baseChange]
        have hWE_eq : W_int.baseChange κ = (splitCubicCurve e₁ e₂ e₃).baseChange κ := by
          rw [← hWF_eq]
          unfold WeierstrassCurve.baseChange
          rw [WeierstrassCurve.map_map]
          have hhom : (algebraMap (ZMod ℓ) κ).comp (algebraMap ℤ (ZMod ℓ)) =
              algebraMap ℤ κ := Subsingleton.elim _ _
          rw [hhom]
        have htrace := splitCubicCurve_cubic_extension_trace
          (F := ZMod ℓ) (E := κ) hchar_F hcard_E h₁₂ h₂₃ h₃₁
        dsimp only at htrace
        rw [ZMod.card ℓ] at htrace
        let a_ℓ : ℤ := (ℓ : ℤ) + 1 - (Nat.card (W_int.baseChange (ZMod ℓ)).toAffine.Point : ℤ)
        let a_v : ℤ := ((ℓ ^ 3 : ℕ) : ℤ) + 1 - (Nat.card (W_int.baseChange κ).toAffine.Point : ℤ)
        have ha_trace : a_v = a_ℓ ^ 3 - 3 * (ℓ : ℤ) * a_ℓ := by
          dsimp [a_v, a_ℓ]
          rw [hWF_eq, hWE_eq]
          exact htrace
        have hPv : W_v.localPolynomial R_v =
            1 - C a_v * X + C ((ℓ ^ 3 : ℕ) : ℤ) * X ^ 2 := by
          rw [dvr_localPolynomial_eq_of_isMinimal R_v W_v hΔ_v_ne]
          dsimp only
          rw [ite_eq_left hg_v, hcard_κ, hred_v]
        have hPℓ : W_ℓ.localPolynomial ℤ_[ℓ] =
            1 - C a_ℓ * X + C (ℓ : ℤ) * X ^ 2 := by
          rw [dvr_localPolynomial_eq_of_isMinimal ℤ_[ℓ] W_ℓ hΔ_ℓ_ne]
          dsimp only
          rw [ite_eq_left hg_ℓ, card_padicInt_residueField ℓ, hcard_pt_ℓ]
        dsimp only
        rw [hPv, hPℓ, hcast_poly a_v (ℓ ^ 3 : ℕ), hcast_poly a_ℓ ℓ,
          cubic_artin_powerSeries_identity hu_add huv, ha_trace]
        push_cast
        simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat,
          expandThreePowerSeries_C, expandThreePowerSeries_X]
        ring

/-- **Unified Prime-Power Artin `LFunction` Factorization Over `CyclicCubicField p`**. -/
theorem cyclicCubic_splitCubicModel_prime_pow_artin
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (d : ℤ) (hd3 : ¬ ((3 : ℤ) ∣ d))
    [(cubicCurveOver (-2 * d) d (2 * d) |>.baseChange ℚ).IsElliptic]
    (hmin_K :
      letI : NeZero p := ⟨hp.out.ne_zero⟩
      ∀ v : HeightOneSpectrum (𝓞 (CyclicCubicField p)),
        WeierstrassCurve.IsMinimal (v.adicCompletionIntegers (CyclicCubicField p))
          ((((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange
            (CyclicCubicField p)).baseChange (v.adicCompletion (CyclicCubicField p))))
    (hmin_Q : ∀ (r : ℕ) [Fact r.Prime],
      WeierstrassCurve.IsMinimal ℤ_[r]
        (((cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ).baseChange ℚ_[r]))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (k : ℕ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let W_ℚ := (cubicCurveOver (-2 * d) d (2 * d)).baseChange ℚ
    let χ := cubicTwistChar p hp3
    nfLArith (W_ℚ.baseChange (CyclicCubicField p)) (ℓ ^ k) =
      (ratLArith W_ℚ * twistRatLArith χ W_ℚ * twistRatLArith χ⁻¹ W_ℚ) (ℓ ^ k) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let W_int := cubicCurveOver (-2 * d) d (2 * d)
  let W_ℚ := W_int.baseChange ℚ
  let W_K := W_ℚ.baseChange K
  let χ := cubicTwistChar p hp3
  let _ := hmin_Q ℓ
  let S_ℚ : PowerSeries ℂ :=
    ((W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ]).map (Int.castRingHom ℂ)
  let P_ℚ : PowerSeries ℂ :=
    (((W_ℚ.baseChange ℚ_[ℓ]).localPolynomial ℤ_[ℓ] : PowerSeries ℤ)).map (Int.castRingHom ℂ)
  have hSP_ℚ : S_ℚ * P_ℚ = 1 := by
    have hZ : (W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ] *
        ((W_ℚ.baseChange ℚ_[ℓ]).localPolynomial ℤ_[ℓ] : PowerSeries ℤ) = 1 :=
      PowerSeries.invOfUnit_mul _ 1
        (by simpa using dvr_constantCoeff_localPolynomial ℤ_[ℓ] (W_ℚ.baseChange ℚ_[ℓ]))
    simpa [S_ℚ, P_ℚ, map_mul, map_one] using congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZ
  have hS_ℚ_0 : S_ℚ.coeff 0 = 1 := by
    simp [S_ℚ, PowerSeries.coeff_zero_eq_constantCoeff,
      dvr_constantCoeff_localPowerSeries ℤ_[ℓ] (W_ℚ.baseChange ℚ_[ℓ])]
  let u : ℂ := χ (ℓ : ZMod p)
  let v : ℂ := χ⁻¹ (ℓ : ZMod p)
  have hf₀_pow : ∀ j : ℕ, ratLArith W_ℚ (ℓ ^ j) = S_ℚ.coeff j := by
    intro j
    rw [ratLArith_apply, ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W_ℚ ℓ j]
    simp [S_ℚ]
  have hf₁_pow : ∀ j : ℕ, twistRatLArith χ W_ℚ (ℓ ^ j) = (scalePowerSeries u S_ℚ).coeff j := by
    intro j
    rw [twistRatLArith_apply, coeff_scalePowerSeries, ← ratLArith_apply, hf₀_pow j,
      Nat.cast_pow, map_pow]
  have hf₂_pow : ∀ j : ℕ, twistRatLArith χ⁻¹ W_ℚ (ℓ ^ j) = (scalePowerSeries v S_ℚ).coeff j := by
    intro j
    rw [twistRatLArith_apply, coeff_scalePowerSeries, ← ratLArith_apply, hf₀_pow j,
      Nat.cast_pow, map_pow]
  have hArtin_coeff :
      (ratLArith W_ℚ * twistRatLArith χ W_ℚ * twistRatLArith χ⁻¹ W_ℚ) (ℓ ^ k) =
        (S_ℚ * scalePowerSeries u S_ℚ * scalePowerSeries v S_ℚ).coeff k := by
    have h01 : ∀ j : ℕ,
        (ratLArith W_ℚ * twistRatLArith χ W_ℚ) (ℓ ^ j) = (S_ℚ * scalePowerSeries u S_ℚ).coeff j :=
      arithmeticFunction_mul_prime_pow_eq_coeff_mul hℓ.out hf₀_pow hf₁_pow
    exact arithmeticFunction_mul_prime_pow_eq_coeff_mul hℓ.out h01 hf₂_pow k
  have hSP_Artin :
      (S_ℚ * scalePowerSeries u S_ℚ * scalePowerSeries v S_ℚ) *
        (P_ℚ * scalePowerSeries u P_ℚ * scalePowerSeries v P_ℚ) = 1 := by
    have hu_inv : scalePowerSeries u S_ℚ * scalePowerSeries u P_ℚ = 1 := by
      rw [← map_mul, hSP_ℚ, map_one]
    have hv_inv : scalePowerSeries v S_ℚ * scalePowerSeries v P_ℚ = 1 := by
      rw [← map_mul, hSP_ℚ, map_one]
    calc (S_ℚ * scalePowerSeries u S_ℚ * scalePowerSeries v S_ℚ) *
            (P_ℚ * scalePowerSeries u P_ℚ * scalePowerSeries v P_ℚ)
        = (S_ℚ * P_ℚ) * (scalePowerSeries u S_ℚ * scalePowerSeries u P_ℚ) *
            (scalePowerSeries v S_ℚ * scalePowerSeries v P_ℚ) := by ring
      _ = 1 * 1 * 1 := by rw [hSP_ℚ, hu_inv, hv_inv]
      _ = 1 := by ring
  obtain ⟨hInert, hSplit, hRam⟩ := cyclicCubicField_pPlaces_trichotomy p hp3
  dsimp only
  rw [nfLArith_apply, numberField_LFunction_prime_pow_eq_prod_pPlaces W_K ℓ k, hArtin_coeff]
  by_cases hℓp : ℓ = p
  · subst hℓp
    obtain ⟨w_p, hw_set, _, _, hw_norm⟩ := hRam
    have hw_mem : w_p ∈ pPlaces K ℓ := by rw [hw_set]; exact Finset.mem_singleton_self w_p
    let _ := hmin_K w_p
    have hpoly_eq := localPolynomial_adicCompletion_eq_padic_of_absNorm_eq W_int hw_mem hw_norm
    have hps_eq : (W_K.baseChange (w_p.adicCompletion K)).localPowerSeries
        (w_p.adicCompletionIntegers K) = (W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ] := by
      unfold WeierstrassCurve.localPowerSeries
      rw [hpoly_eq]
    rw [hw_set, Finset.prod_singleton]
    unfold WeierstrassCurve.localEulerFactor
    rw [card_residueField_adicCompletionIntegers_eq_absNorm w_p, hw_norm, hps_eq,
      (ofPowerSeries_prime_and_cube_coeff hℓ.out _ k).1]
    have hu0 : u = 0 := by
      dsimp [u]; rw [ZMod.natCast_self, MulChar.map_zero]
    have hv0 : v = 0 := by
      dsimp [v]; rw [ZMod.natCast_self, MulChar.map_zero]
    rw [hu0, hv0, scalePowerSeries_zero_scalar, hS_ℚ_0, map_one, mul_one, mul_one]
  · by_cases hℓ_in : IsInertPrimeInNumberField K ℓ
    · obtain ⟨hw_set, _, _, hw_norm3⟩ := hInert ℓ hℓ_in
      let w₀ := inertHeightOneSpectrum K ℓ hℓ_in
      obtain ⟨hu_add, huv⟩ := (cubicTwistChar_prime_dichotomy p hp3 hℓ.out hℓp).2 hℓ_in
      have hP_eq :
          expandThreePowerSeries
            ((((W_K.baseChange (w₀.adicCompletion K)).localPolynomial
              (w₀.adicCompletionIntegers K) : PowerSeries ℤ)).map (Int.castRingHom ℂ)) =
            P_ℚ * scalePowerSeries u P_ℚ * scalePowerSeries v P_ℚ :=
        inertPlace_localPolynomial_artin_powerSeries_eq hℓ_in hw_norm3 d hd3 hmin_K hmin_Q hu_add huv
      let S_w : PowerSeries ℂ :=
        expandThreePowerSeries
          (((W_K.baseChange (w₀.adicCompletion K)).localPowerSeries
            (w₀.adicCompletionIntegers K)).map (Int.castRingHom ℂ))
      have hSP_w : S_w * (P_ℚ * scalePowerSeries u P_ℚ * scalePowerSeries v P_ℚ) = 1 := by
        rw [← hP_eq]
        dsimp [S_w]
        rw [← map_mul]
        have hZ : (W_K.baseChange (w₀.adicCompletion K)).localPowerSeries
            (w₀.adicCompletionIntegers K) *
            (((W_K.baseChange (w₀.adicCompletion K)).localPolynomial
              (w₀.adicCompletionIntegers K) : PowerSeries ℤ)) = 1 :=
          PowerSeries.invOfUnit_mul _ 1 (by
            simpa using dvr_constantCoeff_localPolynomial
              (w₀.adicCompletionIntegers K) (W_K.baseChange (w₀.adicCompletion K)))
        have hC := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZ
        rw [map_mul, map_one] at hC
        rw [hC, map_one]
      have hS_eq := powerSeries_eq_of_mul_eq_one hSP_w hSP_Artin
      rw [hw_set, Finset.prod_singleton]
      unfold WeierstrassCurve.localEulerFactor
      change (((ArithmeticFunction.ofPowerSeries
          (Nat.card (IsLocalRing.ResidueField (w₀.adicCompletionIntegers K)))
          ((W_K.baseChange (w₀.adicCompletion K)).localPowerSeries
            (w₀.adicCompletionIntegers K))) (ℓ ^ k) : ℤ) : ℂ) = _
      rw [card_residueField_adicCompletionIntegers_eq_absNorm w₀, hw_norm3,
        (ofPowerSeries_prime_and_cube_coeff hℓ.out _ k).2]
      exact congrArg (fun F : PowerSeries ℂ ↦ F.coeff k) hS_eq
    · obtain ⟨hcard3, hw_props⟩ := hSplit ℓ hℓp hℓ_in
      obtain ⟨hu1, hv1⟩ := (cubicTwistChar_prime_dichotomy p hp3 hℓ.out hℓp).1 hℓ_in
      change u = 1 at hu1
      change v = 1 at hv1
      rw [hu1, hv1, scalePowerSeries_one_scalar]
      have hef_eq : ∀ w ∈ pPlaces K ℓ,
          (W_K.baseChange (w.adicCompletion K)).localEulerFactor
            (w.adicCompletionIntegers K) =
          ArithmeticFunction.ofPowerSeries ℓ
            ((W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ]) := by
        intro w hw
        obtain ⟨_, _, hnorm_w⟩ := hw_props w hw
        let _ := hmin_K w
        have hpoly_w := localPolynomial_adicCompletion_eq_padic_of_absNorm_eq W_int hw hnorm_w
        have hps_w : (W_K.baseChange (w.adicCompletion K)).localPowerSeries
            (w.adicCompletionIntegers K) = (W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ] := by
          unfold WeierstrassCurve.localPowerSeries
          rw [hpoly_w]
        unfold WeierstrassCurve.localEulerFactor
        rw [card_residueField_adicCompletionIntegers_eq_absNorm w, hnorm_w, hps_w]
      rw [Finset.prod_congr rfl hef_eq, Finset.prod_const, hcard3]
      let gZ : ArithmeticFunction ℤ :=
        ArithmeticFunction.ofPowerSeries ℓ ((W_ℚ.baseChange ℚ_[ℓ]).localPowerSeries ℤ_[ℓ])
      let mapZC : ArithmeticFunction ℤ → ArithmeticFunction ℂ :=
        fun h ↦ { toFun := fun n ↦ (h n : ℂ), map_zero' := by simp }
      have hmap_apply : ∀ (h : ArithmeticFunction ℤ) (n : ℕ), mapZC h n = (h n : ℂ) :=
        fun _ _ ↦ rfl
      have hmap_mul : ∀ (a b : ArithmeticFunction ℤ), mapZC (a * b) = mapZC a * mapZC b := by
        intro a b
        ext n
        simp [hmap_apply, ArithmeticFunction.mul_apply]
      have hgC_pow : ∀ j : ℕ, mapZC gZ (ℓ ^ j) = S_ℚ.coeff j := fun j ↦
        (ofPowerSeries_prime_and_cube_coeff hℓ.out _ j).1
      have hcube_cast : (((gZ ^ 3) (ℓ ^ k) : ℤ) : ℂ) =
          ((mapZC gZ * mapZC gZ * mapZC gZ) (ℓ ^ k)) := by
        rw [← hmap_apply (gZ ^ 3), pow_three', hmap_mul, hmap_mul]
      rw [hcube_cast]
      have hg2 : ∀ j : ℕ, (mapZC gZ * mapZC gZ) (ℓ ^ j) = (S_ℚ * S_ℚ).coeff j :=
        arithmeticFunction_mul_prime_pow_eq_coeff_mul hℓ.out hgC_pow hgC_pow
      exact arithmeticFunction_mul_prime_pow_eq_coeff_mul hℓ.out hg2 hgC_pow k

/-! ### 4.5 Global `LFunction` & `LSeries` Artin Factorizations, Entire Continuation, and `s = 1` Period-Sum Formulas -/

theorem isMultiplicative_ratLArith (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative (ratLArith W) := by
  refine ⟨?_, ?_⟩
  · rw [ratLArith_apply, ratLFunction_one, Int.cast_one]
  · intro m n hcop
    rw [ratLArith_apply, ratLArith_apply, ratLArith_apply,
      ratLFunction_mul_of_coprime W hcop, Int.cast_mul]

theorem isMultiplicative_twistRatLArith
    {p : ℕ} (χ : MulChar (ZMod p) ℂ) (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative (twistRatLArith χ W) := by
  refine ⟨?_, ?_⟩
  · rw [twistRatLArith_apply, Nat.cast_one, map_one, ratLFunction_one, Int.cast_one, mul_one]
  · intro m n hcop
    rw [twistRatLArith_apply, twistRatLArith_apply, twistRatLArith_apply,
      Nat.cast_mul, map_mul, ratLFunction_mul_of_coprime W hcop, Int.cast_mul]
    ring

theorem isMultiplicative_nfLArith
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    ArithmeticFunction.IsMultiplicative (nfLArith W) := by
  refine ⟨?_, ?_⟩
  · rw [nfLArith_apply, numberField_LFunction_one, Int.cast_one]
  · intro m n hcop
    rw [nfLArith_apply, nfLArith_apply, nfLArith_apply,
      numberField_LFunction_mul_of_coprime W hcop, Int.cast_mul]

/-- Two multiplicative `ArithmeticFunction ℂ`s agreeing on all prime powers `ℓ ^ k` are equal everywhere. -/
theorem arithmeticFunction_eq_of_isMultiplicative_of_prime_pow
    {F G : ArithmeticFunction ℂ}
    (hF : ArithmeticFunction.IsMultiplicative F)
    (hG : ArithmeticFunction.IsMultiplicative G)
    (hpp : ∀ (ℓ : ℕ), ℓ.Prime → ∀ k : ℕ, F (ℓ ^ k) = G (ℓ ^ k)) :
    ∀ n : ℕ, F n = G n := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow ℓ k hℓ => exact hpp ℓ hℓ k
  | coprime a b _ _ hcop iha ihb =>
    rw [hF.2 hcop, hG.2 hcop, iha, ihb]

/-- **Global `LFunction` Dirichlet-Convolution Artin Factorization for `x024Curve.baseChange (CyclicCubicField p)`**. -/
theorem x024Curve_cyclicCubic_LFunction_eq_artin_convolution
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (n : ℕ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let χ := cubicTwistChar p hp3
    nfLArith (x024Curve.baseChange (CyclicCubicField p)) n =
      (ratLArith x024Curve * twistRatLArith χ x024Curve * twistRatLArith χ⁻¹ x024Curve) n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcurv : (cubicCurveOver (-2 * (1 : ℤ)) (1 : ℤ) (2 * (1 : ℤ))).baseChange ℚ = x024Curve := by
    have h1 : cubicCurveOver (-2 * (1 : ℤ)) (1 : ℤ) (2 * (1 : ℤ)) = x024AlgCurveInt := rfl
    rw [h1, x024AlgCurveInt_baseChange_rat]
  have _ : ((cubicCurveOver (-2 * (1 : ℤ)) (1 : ℤ) (2 * (1 : ℤ))).baseChange ℚ).IsElliptic := by
    rw [hcurv]; infer_instance
  have hmin_K := isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic p hp3
  let χ := cubicTwistChar p hp3
  refine arithmeticFunction_eq_of_isMultiplicative_of_prime_pow
    (isMultiplicative_nfLArith (x024Curve.baseChange (CyclicCubicField p)))
    (((isMultiplicative_ratLArith x024Curve).mul
      (isMultiplicative_twistRatLArith χ x024Curve)).mul
      (isMultiplicative_twistRatLArith χ⁻¹ x024Curve))
    (fun ℓ hℓ k ↦ ?_) n
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hpp := cyclicCubic_splitCubicModel_prime_pow_artin p hp3 (1 : ℤ) (by decide)
    (fun v ↦ by rw [hcurv]; exact hmin_K.2 v)
    (fun r _ ↦ by rw [hcurv]; exact x024AlgCurve_isGlobalMinimalModel.2 r) ℓ k
  dsimp only at hpp
  rwa [hcurv] at hpp

/-- **Global `LFunction` Dirichlet-Convolution Artin Factorization for `(x024Twist q).baseChange (CyclicCubicField p)`**. -/
theorem x024Twist_cyclicCubic_LFunction_eq_artin_convolution
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) (n : ℕ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let χ := cubicTwistChar p hp3
    nfLArith ((x024Twist q).baseChange (CyclicCubicField p)) n =
      (ratLArith (x024Twist q) * twistRatLArith χ (x024Twist q) *
        twistRatLArith χ⁻¹ (x024Twist q)) n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hcurv :
      (cubicCurveOver (-2 * (q : ℤ)) (q : ℤ) (2 * (q : ℤ))).baseChange ℚ = x024Twist q :=
    x024AlgTwistInt_baseChange_rat q
  have _ : ((cubicCurveOver (-2 * (q : ℤ)) (q : ℤ) (2 * (q : ℤ))).baseChange ℚ).IsElliptic := by
    rw [hcurv]; infer_instance
  have hmin_K := isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24
  let χ := cubicTwistChar p hp3
  refine arithmeticFunction_eq_of_isMultiplicative_of_prime_pow
    (isMultiplicative_nfLArith ((x024Twist q).baseChange (CyclicCubicField p)))
    (((isMultiplicative_ratLArith (x024Twist q)).mul
      (isMultiplicative_twistRatLArith χ (x024Twist q))).mul
      (isMultiplicative_twistRatLArith χ⁻¹ (x024Twist q)))
    (fun ℓ hℓ k ↦ ?_) n
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hqd3 : ¬ ((3 : ℤ) ∣ (q : ℤ)) := fun hd ↦
    hq3 ((hq.out.eq_one_or_self_of_dvd 3 (Int.natCast_dvd_natCast.mp hd)).resolve_left (by decide)).symm
  have hpp := cyclicCubic_splitCubicModel_prime_pow_artin p hp3 (q : ℤ) hqd3
    (fun v ↦ by rw [hcurv]; exact hmin_K.2 v)
    (fun r _ ↦ by rw [hcurv]; exact (x024Twist_isGlobalMinimalModel q hq2 hq3).2 r) ℓ k
  dsimp only at hpp
  rwa [hcurv] at hpp

/-- Entire Hasse–Weil `L`-continuation attached to `x024Curve.baseChange (CyclicCubicField p)`. -/
def x024CyclicCubicEntireL (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) : ℂ → ℂ :=
  letI : NeZero (24 * p ^ 2) := ⟨by have := hp.out.pos; positivity⟩
  fun s ↦
    modularHasseWeilL 24 x024CuspForm s *
      modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p (cubicTwistChar p hp3)) s *
      modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p (cubicTwistChar p hp3)⁻¹) s

/-- **Unconditional Entire Hasse–Weil `L`-Continuation of `x024Curve.baseChange (CyclicCubicField p)`**. -/
theorem hasEntireNumberFieldHasseWeilL_x024Curve_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    HasEntireNumberFieldHasseWeilL
      (x024Curve.baseChange (CyclicCubicField p)) (x024CyclicCubicEntireL p hp3) := by
  have hp_pos := hp.out.pos
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (24 * p ^ 2) := ⟨by positivity⟩
  let χ := cubicTwistChar p hp3
  have hχ_ne : χ ≠ 1 := cubicTwistChar_ne_one p hp3
  have hχ_inv_ne : χ⁻¹ ≠ 1 := fun h ↦ hχ_ne (by rw [← inv_inv χ, h, inv_one])
  refine ⟨?_, fun s hs ↦ ?_⟩
  · unfold x024CyclicCubicEntireL
    exact ((analyticOnNhd_modularHasseWeilL 24 x024CuspForm).mul
      (analyticOnNhd_modularHasseWeilLGamma1 (24 * p ^ 2) _)).mul
      (analyticOnNhd_modularHasseWeilLGamma1 (24 * p ^ 2) _)
  · have hsum₀ : LSeriesSummable (fun n ↦ ratLArith x024Curve n) s := by
      have h0 := (lSeriesSummable_and_analyticOnNhd_bounded_twist x024Curve
        (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)).2 s hs
      simpa using h0
    obtain ⟨han₁, hsum₁_fn⟩ := lSeriesSummable_and_analyticOnNhd_bounded_twist x024Curve
      (fun n ↦ χ (n : ZMod p)) (fun n ↦ (norm_cubicTwistChar_le_one p hp3 (n : ZMod p)).1)
    obtain ⟨han₂, hsum₂_fn⟩ := lSeriesSummable_and_analyticOnNhd_bounded_twist x024Curve
      (fun n ↦ χ⁻¹ (n : ZMod p)) (fun n ↦ (norm_cubicTwistChar_le_one p hp3 (n : ZMod p)).2)
    have hsum₁ : LSeriesSummable (fun n ↦ twistRatLArith χ x024Curve n) s := hsum₁_fn s hs
    have hsum₂ : LSeriesSummable (fun n ↦ twistRatLArith χ⁻¹ x024Curve n) s := hsum₂_fn s hs
    have hL₀ : modularHasseWeilL 24 x024CuspForm s = LSeries (fun n ↦ ratLArith x024Curve n) s :=
      hasEntireNumberFieldHasseWeilL_x024Curve.2 s hs
    have hL₁ : modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p χ) s =
        LSeries (fun n ↦ twistRatLArith χ x024Curve n) s :=
      modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
        (24 * p ^ 2) (primeTwistCuspForm p χ) (fun n ↦ twistRatLArith χ x024Curve n) han₁
        (fun n _ ↦ by
          rw [qExpansion_primeTwistCuspForm_coeff hχ_ne n, twistRatLArith_apply,
            x024Curve_LFunction_eq_x024An n]) hs
    have hL₂ : modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p χ⁻¹) s =
        LSeries (fun n ↦ twistRatLArith χ⁻¹ x024Curve n) s :=
      modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
        (24 * p ^ 2) (primeTwistCuspForm p χ⁻¹) (fun n ↦ twistRatLArith χ⁻¹ x024Curve n) han₂
        (fun n _ ↦ by
          rw [qExpansion_primeTwistCuspForm_coeff hχ_inv_ne n, twistRatLArith_apply,
            x024Curve_LFunction_eq_x024An n]) hs
    have hsum₀₁ : LSeriesSummable (fun n ↦ (ratLArith x024Curve * twistRatLArith χ x024Curve) n) s :=
      ArithmeticFunction.LSeriesSummable_mul hsum₀ hsum₁
    unfold x024CyclicCubicEntireL
    rw [hL₀, hL₁, hL₂, ← ArithmeticFunction.LSeries_mul' hsum₀ hsum₁,
      ← ArithmeticFunction.LSeries_mul' hsum₀₁ hsum₂]
    unfold WeierstrassCurve.LSeries
    congr 1
    funext n
    exact (x024Curve_cyclicCubic_LFunction_eq_artin_convolution p hp3 n).symm

/-- **Exact `s = 1` Product Period-Sum Formula for `x024CyclicCubicEntireL p hp3`**. -/
theorem eight_mul_x024CyclicCubicEntireL_one
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    let S_p : ℂ :=
      ∑ b : ZMod p, (cubicTwistChar p hp3)⁻¹ b *
        ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ)
    (8 : ℂ) * x024CyclicCubicEntireL p hp3 1 =
      ((realPeriod x024Curve : ℂ) / (p : ℂ)) * S_p * star S_p := by
  have hp_pos := hp.out.pos
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (24 * p ^ 2) := ⟨by positivity⟩
  let χ := cubicTwistChar p hp3
  have heven : χ (-1 : ZMod p) = 1 := cubicTwistChar_neg_one p hp3
  have heven_inv : χ⁻¹ (-1 : ZMod p) = 1 := by
    rw [MulChar.inv_apply_eq_inv', heven, inv_one]
  let S_p : ℂ :=
    ∑ b : ZMod p, χ⁻¹ b * ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ)
  have hstar_S :
      (∑ b : ZMod p, (χ⁻¹)⁻¹ b * ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ)) = star S_p := by
    change (∑ b : ZMod p, (χ⁻¹)⁻¹ b * ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ)) =
      (starRingEnd ℂ) S_p
    dsimp [S_p]
    rw [inv_inv, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal]
    change χ b * ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ) =
      star (χ⁻¹ b) * ((phiCusp (b.val : ℤ) p hp.out.pos).re : ℂ)
    rw [MulChar.inv_apply_eq_inv', star_inv₀, star_cubicTwistChar_apply,
      MulChar.inv_apply_eq_inv', inv_inv]
  have hL0 : (8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 = (realPeriod x024Curve : ℂ) := by
    rw [eight_mul_modularHasseWeilL_x024CuspForm_one, realWeierstrassPeriod_map_rat_eq_realPeriod]
  have hL1 := modularHasseWeilLGamma1_primeTwistCuspForm_one (r := p) heven
  have hL2 := modularHasseWeilLGamma1_primeTwistCuspForm_one (r := p) heven_inv
  have hgs_prod := gaussSum_cubicTwistChar_mul_inv p hp3
  obtain ⟨hgs1, hgs2⟩ := gaussSum_cubicTwistChar_ne_zero p hp3
  dsimp only
  calc (8 : ℂ) * x024CyclicCubicEntireL p hp3 1
      = ((8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1) *
          modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p χ) 1 *
          modularHasseWeilLGamma1 (24 * p ^ 2) (primeTwistCuspForm p χ⁻¹) 1 := by
            unfold x024CyclicCubicEntireL; ring
    _ = (realPeriod x024Curve : ℂ) *
          ((gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ * S_p) *
          ((gaussSum (χ⁻¹)⁻¹ ZMod.stdAddChar)⁻¹ * star S_p) := by
            rw [hL0, hL1, hL2, hstar_S]
    _ = ((realPeriod x024Curve : ℂ) /
          (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar)) * S_p * star S_p := by
            rw [inv_inv]
            field_simp [hgs1, hgs2]
    _ = ((realPeriod x024Curve : ℂ) / (p : ℂ)) * S_p * star S_p := by
            rw [hgs_prod]

/-- Entire Hasse–Weil `L`-continuation attached to `(x024Twist q).baseChange (CyclicCubicField p)`. -/
def x024TwistCyclicCubicEntireL (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) : ℂ → ℂ :=
  letI : NeZero (24 * (p * q) ^ 2) := ⟨by
    have := hp.out.pos; have := hq.out.pos; positivity⟩
  fun s ↦
    x024TwistEntireL q s *
      modularHasseWeilLGamma1 (24 * (p * q) ^ 2)
        (sexticTwistCuspForm p q (cubicTwistChar p hp3)) s *
      modularHasseWeilLGamma1 (24 * (p * q) ^ 2)
        (sexticTwistCuspForm p q (cubicTwistChar p hp3)⁻¹) s

/-- **Unconditional Entire Hasse–Weil `L`-Continuation of `(x024Twist q).baseChange (CyclicCubicField p)`**. -/
theorem hasEntireNumberFieldHasseWeilL_x024Twist_cyclicCubic
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    HasEntireNumberFieldHasseWeilL
      ((x024Twist q).baseChange (CyclicCubicField p))
      (x024TwistCyclicCubicEntireL p q hp3) := by
  have hp_pos := hp.out.pos
  have hq_pos := hq.out.pos
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (24 * q ^ 2) := ⟨by positivity⟩
  have : NeZero (24 * (p * q) ^ 2) := ⟨by positivity⟩
  have hq4 : q % 4 = 1 := by omega
  let χ := cubicTwistChar p hp3
  have hχ_ne : χ ≠ 1 := cubicTwistChar_ne_one p hp3
  have hχ_inv_ne : χ⁻¹ ≠ 1 := fun h ↦ hχ_ne (by rw [← inv_inv χ, h, inv_one])
  refine ⟨?_, fun s hs ↦ ?_⟩
  · unfold x024TwistCyclicCubicEntireL
    exact ((hasEntireNumberFieldHasseWeilL_x024Twist_rat q hq24).1.mul
      (analyticOnNhd_modularHasseWeilLGamma1 (24 * (p * q) ^ 2) _)).mul
      (analyticOnNhd_modularHasseWeilLGamma1 (24 * (p * q) ^ 2) _)
  · have hsum₀ : LSeriesSummable (fun n ↦ ratLArith (x024Twist q) n) s := by
      have h0 := (lSeriesSummable_and_analyticOnNhd_bounded_twist (x024Twist q)
        (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)).2 s hs
      simpa using h0
    obtain ⟨han₁, hsum₁_fn⟩ := lSeriesSummable_and_analyticOnNhd_bounded_twist (x024Twist q)
      (fun n ↦ χ (n : ZMod p)) (fun n ↦ (norm_cubicTwistChar_le_one p hp3 (n : ZMod p)).1)
    obtain ⟨han₂, hsum₂_fn⟩ := lSeriesSummable_and_analyticOnNhd_bounded_twist (x024Twist q)
      (fun n ↦ χ⁻¹ (n : ZMod p)) (fun n ↦ (norm_cubicTwistChar_le_one p hp3 (n : ZMod p)).2)
    have hsum₁ : LSeriesSummable (fun n ↦ twistRatLArith χ (x024Twist q) n) s := hsum₁_fn s hs
    have hsum₂ : LSeriesSummable (fun n ↦ twistRatLArith χ⁻¹ (x024Twist q) n) s := hsum₂_fn s hs
    have hL₀ : x024TwistEntireL q s = LSeries (fun n ↦ ratLArith (x024Twist q) n) s :=
      (hasEntireNumberFieldHasseWeilL_x024Twist_rat q hq24).2 s hs
    have hL₁ : modularHasseWeilLGamma1 (24 * (p * q) ^ 2) (sexticTwistCuspForm p q χ) s =
        LSeries (fun n ↦ twistRatLArith χ (x024Twist q) n) s :=
      modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
        (24 * (p * q) ^ 2) (sexticTwistCuspForm p q χ)
        (fun n ↦ twistRatLArith χ (x024Twist q) n) han₁
        (fun n _ ↦ by
          rw [qExpansion_sexticTwistCuspForm_coeff p q hq4 hχ_ne n, twistRatLArith_apply,
            x024Twist_LFunction_eq_legendreSym_mul_x024An q hq24 n, Int.cast_mul,
            quadTwistChar_apply_natCast]
          ring) hs
    have hL₂ : modularHasseWeilLGamma1 (24 * (p * q) ^ 2) (sexticTwistCuspForm p q χ⁻¹) s =
        LSeries (fun n ↦ twistRatLArith χ⁻¹ (x024Twist q) n) s :=
      modularHasseWeilLGamma1_eq_LSeries_of_three_div_two_lt_re
        (24 * (p * q) ^ 2) (sexticTwistCuspForm p q χ⁻¹)
        (fun n ↦ twistRatLArith χ⁻¹ (x024Twist q) n) han₂
        (fun n _ ↦ by
          rw [qExpansion_sexticTwistCuspForm_coeff p q hq4 hχ_inv_ne n, twistRatLArith_apply,
            x024Twist_LFunction_eq_legendreSym_mul_x024An q hq24 n, Int.cast_mul,
            quadTwistChar_apply_natCast]
          ring) hs
    have hsum₀₁ :
        LSeriesSummable (fun n ↦ (ratLArith (x024Twist q) * twistRatLArith χ (x024Twist q)) n) s :=
      ArithmeticFunction.LSeriesSummable_mul hsum₀ hsum₁
    unfold x024TwistCyclicCubicEntireL
    rw [hL₀, hL₁, hL₂, ← ArithmeticFunction.LSeries_mul' hsum₀ hsum₁,
      ← ArithmeticFunction.LSeries_mul' hsum₀₁ hsum₂]
    unfold WeierstrassCurve.LSeries
    congr 1
    funext n
    exact (x024Twist_cyclicCubic_LFunction_eq_artin_convolution p q hp3 hqp hq24 n).symm

/-- **Exact `s = 1` Product Period-Sum Formula for `x024TwistCyclicCubicEntireL p q hp3`**. -/
theorem x024TwistCyclicCubicEntireL_one
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hq24 : q % 24 = 5) :
    let S_pq : ℂ :=
      ∑ a : ZMod p, ∑ b : ZMod q,
        ((cubicTwistChar p hp3)⁻¹ a * quadTwistChar q b) *
          ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ))
            (p * q) (Nat.mul_pos hp.out.pos hq.out.pos)).re : ℂ)
    x024TwistCyclicCubicEntireL p q hp3 1 =
      x024TwistEntireL q 1 * (((p : ℂ) * (q : ℂ))⁻¹ * S_pq * star S_pq) := by
  have hp_pos := hp.out.pos
  have hq_pos := hq.out.pos
  have hpq_pos : 0 < p * q := Nat.mul_pos hp_pos hq_pos
  have : NeZero (24 * (p * q) ^ 2) := ⟨by positivity⟩
  have hq4 : q % 4 = 1 := by omega
  let χ := cubicTwistChar p hp3
  have heven : χ (-1 : ZMod p) = 1 := cubicTwistChar_neg_one p hp3
  have heven_inv : χ⁻¹ (-1 : ZMod p) = 1 := by
    rw [MulChar.inv_apply_eq_inv', heven, inv_one]
  let S_pq : ℂ :=
    ∑ a : ZMod p, ∑ b : ZMod q,
      (χ⁻¹ a * quadTwistChar q b) *
        ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)
  have hstar_quad : ∀ b : ZMod q, star (quadTwistChar q b) = quadTwistChar q b := by
    intro b
    rcases quadTwistChar_isQuadratic q b with h0 | h1 | hm1
    · simp [h0]
    · simp [h1]
    · simp [hm1]
  have hstar_S :
      (∑ a : ZMod p, ∑ b : ZMod q,
        ((χ⁻¹)⁻¹ a * quadTwistChar q b) *
          ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)) =
        star S_pq := by
    change (∑ a : ZMod p, ∑ b : ZMod q,
        ((χ⁻¹)⁻¹ a * quadTwistChar q b) *
          ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)) =
      (starRingEnd ℂ) S_pq
    dsimp [S_pq]
    rw [inv_inv, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_ofReal]
    change (χ a * quadTwistChar q b) *
        ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ) =
      (star (χ⁻¹ a) * star (quadTwistChar q b)) *
        ((phiCusp ((a.val : ℤ) * (q : ℤ) + (b.val : ℤ) * (p : ℤ)) (p * q) hpq_pos).re : ℂ)
    rw [hstar_quad b, MulChar.inv_apply_eq_inv', star_inv₀, star_cubicTwistChar_apply,
      MulChar.inv_apply_eq_inv', inv_inv]
  have hL1 := modularHasseWeilLGamma1_sexticTwistCuspForm_one p q hq4 heven
  have hL2 := modularHasseWeilLGamma1_sexticTwistCuspForm_one p q hq4 heven_inv
  have hgs_p := gaussSum_cubicTwistChar_mul_inv p hp3
  have hgs_q := gaussSum_quadTwistChar_sq q hq4
  dsimp only
  unfold x024TwistCyclicCubicEntireL
  rw [hL1, hL2, hstar_S, inv_inv]
  have hdenom :
      (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ *
        (gaussSum χ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ =
      ((p : ℂ) * (q : ℂ))⁻¹ := by
    rw [← mul_inv]
    congr 1
    calc (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar) *
            (gaussSum χ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)
        = (gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar) *
            gaussSum (quadTwistChar q) ZMod.stdAddChar ^ 2 := by ring
      _ = (p : ℂ) * (q : ℂ) := by rw [hgs_p, hgs_q]
  calc x024TwistEntireL q 1 *
          ((gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ * S_pq) *
          ((gaussSum χ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ * star S_pq)
      = x024TwistEntireL q 1 *
          (((gaussSum χ⁻¹ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹ *
            (gaussSum χ ZMod.stdAddChar * gaussSum (quadTwistChar q) ZMod.stdAddChar)⁻¹) *
            S_pq * star S_pq) := by ring
    _ = x024TwistEntireL q 1 * (((p : ℂ) * (q : ℂ))⁻¹ * S_pq * star S_pq) := by
          rw [hdenom]

end CyclicCubicPrimeSplittingAndArtinLFactorization

end TruthMines.CyclicCubicTwoPartBsd

end
