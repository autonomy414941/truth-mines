module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalReduction

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ##### 6B.2c-2. Azimuthal Fourier Modes and Stage-by-Stage `shiftPhi4` / `avgPhi` Commutation -/

def azimCoeff (m : ℤ) (f : ℝ → ℝ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)

private lemma azimCoeff_odd_eq_zero_of_add_pi {m : ℤ} (hm : Odd m) {f : ℝ → ℝ}
    (hcont : Continuous f) (hpi : ∀ φ : ℝ, f (φ + Real.pi) = f φ) :
    azimCoeff m f = 0 := by
  unfold azimCoeff
  have hint : ∀ a b : ℝ,
      IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ))
        volume a b := fun a b =>
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hcont)).intervalIntegrable a b
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) =
      (∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) +
      (∫ φ in Real.pi..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi)
      (hint Real.pi (2 * Real.pi))).symm
  rw [hsplit]
  have h2pi : (2 : ℝ) * Real.pi = Real.pi + Real.pi := by ring
  have h0pi : (0 : ℝ) + Real.pi = Real.pi := by ring
  have hshift : (∫ φ in Real.pi..(2 * Real.pi),
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) =
      ∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (m : ℂ) * ((φ + Real.pi : ℝ) : ℂ)) *
          (f (φ + Real.pi) : ℂ) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ))
      Real.pi (a := 0) (b := Real.pi)
    rw [h0pi, ← h2pi] at hc
    exact hc.symm
  rw [hshift]
  rcases hm with ⟨k, rfl⟩
  have hexp_odd : ∀ φ : ℝ,
      Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ)) := by
    intro φ
    have h1 : -Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ) =
        -Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ) +
          (((-k : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) -
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h1, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I (-k), mul_one,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hneg : (∫ φ in (0 : ℝ)..Real.pi,
      Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ)) *
        (f (φ + Real.pi) : ℂ)) =
      -(∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ)) * (f φ : ℂ)) := by
    simp_rw [hexp_odd, hpi, neg_mul]
    exact intervalIntegral.integral_neg
  rw [hneg, add_neg_cancel]

private lemma eq_zero_of_forall_azimCoeff_eq_zero {f : ℝ → ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∀ m : ℤ, azimCoeff m f = 0) :
    ∀ φ : ℝ, f φ = 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let fc : ℝ → ℂ := fun φ => (f φ : ℂ)
  have hfc_cont : Continuous fc := Complex.continuous_ofReal.comp hcont
  have hfc_per : Function.Periodic fc (2 * Real.pi) := fun x => by
    dsimp [fc]; rw [hper x]
  let F_fn : AddCircle (2 * Real.pi) → ℂ := hfc_per.lift
  have hF_cont : Continuous F_fn := continuous_coinduced_dom.mpr hfc_cont
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨F_fn, hF_cont⟩
  have hcoeff : ∀ m : ℤ, fourierCoeff (⇑F) m = 0 := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral (⇑F) m 0, zero_add]
    have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (T := 2 * Real.pi) (-m)) (x : AddCircle (2 * Real.pi)) • F (x : AddCircle (2 * Real.pi))) =
        azimCoeff m f := by
      unfold azimCoeff
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [fourier_coe_apply, smul_eq_mul]
      change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (φ : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ)) * (f φ : ℂ) =
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)
      congr 1; congr 1
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hint_eq, hzero m, smul_zero]
  let FL2 := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ F
  have hsum := hasSum_fourier_series_L2 FL2
  have hcoe_ae : (FL2 : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] ⇑F :=
    ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F
  have hcoeff_L2 : ∀ m : ℤ, fourierCoeff (FL2 : AddCircle (2 * Real.pi) → ℂ) m = 0 := by
    intro m; rw [fourierCoeff_congr_ae hcoe_ae]; exact hcoeff m
  have hterm : (fun i : ℤ => fourierCoeff (↑↑FL2) i • fourierLp (T := 2 * Real.pi) 2 i) =
      fun _ => 0 := by
    ext i; simp [hcoeff_L2 i]
  rw [hterm] at hsum
  have hFL2_zero : FL2 = 0 := hsum.unique hasSum_zero
  have hae_zero : (⇑F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
    refine hcoe_ae.symm.trans ?_
    rw [hFL2_zero]
    exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
  have hF_zero : (⇑F : AddCircle (2 * Real.pi) → ℂ) = 0 :=
    (hF_cont.ae_eq_iff_eq (μ := AddCircle.haarAddCircle) continuous_zero).mp hae_zero
  intro φ
  have hval := congrFun hF_zero (φ : AddCircle (2 * Real.pi))
  change (f φ : ℂ) = 0 at hval
  exact Complex.ofReal_eq_zero.mp hval

lemma eq_zero_of_forall_even_azimCoeff_eq_zero {f : ℝ → ℝ}
    (hcont : Continuous f) (hpi : ∀ φ : ℝ, f (φ + Real.pi) = f φ)
    (heven : ∀ k : ℤ, azimCoeff (2 * k) f = 0) :
    ∀ φ : ℝ, f φ = 0 := by
  have hper : Function.Periodic f (2 * Real.pi) := fun φ => by
    have h1 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [h1, hpi, hpi]
  refine eq_zero_of_forall_azimCoeff_eq_zero hcont hper fun m => ?_
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | hodd
  · rw [← two_mul]; exact heven k
  · exact azimCoeff_odd_eq_zero_of_add_pi hodd hcont hpi

lemma avgPhi_cos_sin_eq_azimCoeff (m : ℤ) {f : ℝ → ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) (φ : ℝ) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * τ) * f (φ - τ)) =
      (azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))).re ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * τ) * f (φ - τ)) =
      (azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))).im := by
  let g : ℝ → ℂ := fun ψ =>
    Complex.exp (Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ))) * (f ψ : ℂ)
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp hcont)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ => by
    dsimp [g]
    rw [hper ψ]
    congr 1
    have h1 : Complex.I * (m : ℂ) * ((φ : ℂ) - ((ψ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ)) +
          (((-m : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
  -- Change variable `τ ↦ φ - τ` on `[0, 2π]`:
  have hcomp_sub :
      (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)) =
        ∫ ψ in (φ - 2 * Real.pi)..φ, g ψ := by
    have hc := intervalIntegral.integral_comp_sub_left g φ (a := 0) (b := 2 * Real.pi)
    rwa [sub_zero] at hc
  have hper_int :
      (∫ ψ in (φ - 2 * Real.pi)..φ, g ψ) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
    have h1 := hg_per.intervalIntegral_add_eq (φ - 2 * Real.pi) 0
    have ha : φ - 2 * Real.pi + 2 * Real.pi = φ := by ring
    have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rwa [ha, hb] at h1
  have hg_int_eq : (∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ) =
      azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    unfold azimCoeff
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    dsimp [g]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ))) =
        Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hconv : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)) =
      azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) :=
    (hcomp_sub.trans hper_int).trans hg_int_eq
  have hgt_cont : Continuous (fun τ : ℝ => g (φ - τ)) :=
    hg_cont.comp (continuous_const.sub continuous_id)
  have hgt_int : IntervalIntegrable (fun τ : ℝ => g (φ - τ)) volume 0 (2 * Real.pi) :=
    hgt_cont.intervalIntegrable 0 (2 * Real.pi)
  have hre_int : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)).re =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), (g (φ - τ)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hgt_int).symm
  have him_int : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)).im =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), (g (φ - τ)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hgt_int).symm
  have hgt_eval : ∀ τ : ℝ,
      (g (φ - τ)).re = Real.cos ((m : ℝ) * τ) * f (φ - τ) ∧
      (g (φ - τ)).im = Real.sin ((m : ℝ) * τ) * f (φ - τ) := by
    intro τ
    dsimp [g]
    let θ : ℝ := (m : ℝ) * τ
    have hsub : Complex.I * (m : ℂ) * ((φ : ℂ) - ((φ - τ : ℝ) : ℂ)) =
        (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
    rw [hsub]
    constructor
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, ?_⟩
  · rw [← hconv, hre_int]
    exact intervalIntegral.integral_congr fun τ _ => (hgt_eval τ).1.symm
  · rw [← hconv, him_int]
    exact intervalIntegral.integral_congr fun τ _ => (hgt_eval τ).2.symm


/-! #### Azimuthal Translation `shiftPhi4` and Unconditional Linearized-Stage Equivariance -/

def shiftPhi4 (τ : ℝ) (w : Vec4) : Vec4 :=
  w - τ • basisVec4 3

@[simp] lemma shiftPhi4_zero_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 0 = w 0 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] lemma shiftPhi4_one_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 1 = w 1 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] lemma shiftPhi4_two_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 2 = w 2 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] lemma shiftPhi4_three_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 3 = w 3 - τ := by
  simp [shiftPhi4, basisVec4_apply]

lemma projH4_shiftPhi4 (τ : ℝ) (w : Vec4) :
    projH4 (shiftPhi4 τ w) = shiftPhi4 τ (projH4 w) := by
  ext i; fin_cases i <;> simp [projH4, projH4CLM, shiftPhi4, basisVec4_apply]

lemma kerrExpWeight_shiftPhi4 (b α τ : ℝ) (w : Vec4) :
    kerrExpWeight b α (shiftPhi4 τ w) = kerrExpWeight b α w := by
  simp [kerrExpWeight]

lemma pderiv4_shiftPhi4 (τ : ℝ) (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) :
    pderiv4 μ (fun w => f (shiftPhi4 τ w)) x = pderiv4 μ f (shiftPhi4 τ x) := by
  unfold pderiv4 shiftPhi4
  have hfn : (fun w : Vec4 => f (w - τ • basisVec4 3)) =
      fun w : Vec4 => f (w + (-(τ • basisVec4 3))) := by
    ext w; simp [sub_eq_add_neg]
  rw [hfn, fderiv_comp_add_right, sub_eq_add_neg]

def shiftPhiJet4 (τ : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := fun w => J.Ω₀ (shiftPhi4 τ w)
  g22  := fun w => J.g22 (shiftPhi4 τ w)
  g23  := fun w => J.g23 (shiftPhi4 τ w)
  g33  := fun w => J.g33 (shiftPhi4 τ w)
  b12  := fun w => J.b12 (shiftPhi4 τ w)
  b13  := fun w => J.b13 (shiftPhi4 τ w)
  k22  := fun w => J.k22 (shiftPhi4 τ w)
  k23  := fun w => J.k23 (shiftPhi4 τ w)
  k33  := fun w => J.k33 (shiftPhi4 τ w)
  w1   := fun w => J.w1 (shiftPhi4 τ w)
  b22  := fun w => J.b22 (shiftPhi4 τ w)
  b23  := fun w => J.b23 (shiftPhi4 τ w)
  h22  := fun w => J.h22 (shiftPhi4 τ w)
  h23  := fun w => J.h23 (shiftPhi4 τ w)
  h33  := fun w => J.h33 (shiftPhi4 τ w)
  w2   := fun w => J.w2 (shiftPhi4 τ w)
  b32  := fun w => J.b32 (shiftPhi4 τ w)
  b33  := fun w => J.b33 (shiftPhi4 τ w)
  tau3 := fun w => J.tau3 (shiftPhi4 τ w)

lemma shiftPhiJet4_toStages (τ : ℝ) (J : DoubleNullJetData4) :
    (shiftPhiJet4 τ J).toStage0 = shiftPhiJet4 τ J.toStage0 ∧
    (shiftPhiJet4 τ J).toStage1 = shiftPhiJet4 τ J.toStage1 ∧
    (shiftPhiJet4 τ J).toStage2 = shiftPhiJet4 τ J.toStage2 ∧
    (shiftPhiJet4 τ J).toStage3 = shiftPhiJet4 τ J.toStage3 ∧
    (shiftPhiJet4 τ J).toStage4 = shiftPhiJet4 τ J.toStage4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma jetDoubleNullMetric4_shiftPhi4 (τ : ℝ) (J : DoubleNullJetData4) (w : Vec4) :
    jetDoubleNullMetric4 (shiftPhiJet4 τ J) w = jetDoubleNullMetric4 J (shiftPhi4 τ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, shiftPhiJet4, projH4_shiftPhi4]

lemma linJetMetric4_shiftPhi4 (τ : ℝ) (J₀ δJ : DoubleNullJetData4) (w : Vec4) :
    linJetMetric4 (shiftPhiJet4 τ J₀) (shiftPhiJet4 τ δJ) w =
      linJetMetric4 J₀ δJ (shiftPhi4 τ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linJetMetric4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, shiftPhiJet4, projH4_shiftPhi4]

lemma ricci4_and_linRicci4_shiftPhi4 (τ : ℝ) (g₀ g₁ : Sym2Field4) :
    let sg₀ : Sym2Field4 := fun w => g₀ (shiftPhi4 τ w)
    let sg₁ : Sym2Field4 := fun w => g₁ (shiftPhi4 τ w)
    (∀ w : Vec4, ∀ μ ν : Fin 4, ricci4 sg₀ w μ ν = ricci4 g₀ (shiftPhi4 τ w) μ ν) ∧
    (∀ w : Vec4, ∀ μ ν : Fin 4, linRicci4 sg₀ sg₁ w μ ν = linRicci4 g₀ g₁ (shiftPhi4 τ w) μ ν) ∧
    (∀ w : Vec4, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 sg₀ sg₁ u μ ν) w =
        pderiv4 α (fun u => linRicci4 g₀ g₁ u μ ν) (shiftPhi4 τ w)) := by
  intro sg₀ sg₁
  have hB : ∀ (g : Sym2Field4) (w : Vec4) (ρ μ ν : Fin 4),
      christoffelB4 (fun u => g (shiftPhi4 τ u)) w ρ μ ν =
        christoffelB4 g (shiftPhi4 τ w) ρ μ ν := by
    intro g w ρ μ ν
    unfold christoffelB4
    rw [pderiv4_shiftPhi4 τ μ (fun y => g y ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => g y μ ρ) w,
        pderiv4_shiftPhi4 τ ρ (fun y => g y μ ν) w]
  have hGam : ∀ (w : Vec4) (σ μ ν : Fin 4),
      christoffel4 sg₀ w σ μ ν = christoffel4 g₀ (shiftPhi4 τ w) σ μ ν := by
    intro w σ μ ν
    rw [christoffel4_eq_sum_christoffelB4, christoffel4_eq_sum_christoffelB4]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB g₀ w ρ μ ν]
  have hRiem : ∀ (w : Vec4) (σ ρ μ ν : Fin 4),
      riemann4 sg₀ w σ ρ μ ν = riemann4 g₀ (shiftPhi4 τ w) σ ρ μ ν := by
    intro w σ ρ μ ν
    unfold riemann4
    have h1 : (fun z => christoffel4 sg₀ z σ ν ρ) =
        fun z => christoffel4 g₀ (shiftPhi4 τ z) σ ν ρ := funext fun z => hGam z σ ν ρ
    have h2 : (fun z => christoffel4 sg₀ z σ μ ρ) =
        fun z => christoffel4 g₀ (shiftPhi4 τ z) σ μ ρ := funext fun z => hGam z σ μ ρ
    rw [h1, h2,
        pderiv4_shiftPhi4 τ μ (fun y => christoffel4 g₀ y σ ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => christoffel4 g₀ y σ μ ρ) w]
    simp_rw [hGam]
  have hRic : ∀ (w : Vec4) (μ ν : Fin 4),
      ricci4 sg₀ w μ ν = ricci4 g₀ (shiftPhi4 τ w) μ ν := by
    intro w μ ν; unfold ricci4; exact Finset.sum_congr rfl fun σ _ => hRiem w σ μ σ ν
  have hlinInv : ∀ (w : Vec4) (σ ρ : Fin 4),
      linInv4 sg₀ sg₁ w σ ρ = linInv4 g₀ g₁ (shiftPhi4 τ w) σ ρ := fun _ _ _ => rfl
  have hlinGam : ∀ (w : Vec4) (σ μ ν : Fin 4),
      linChristoffel4 sg₀ sg₁ w σ μ ν = linChristoffel4 g₀ g₁ (shiftPhi4 τ w) σ μ ν := by
    intro w σ μ ν
    unfold linChristoffel4
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB g₁ w ρ μ ν, hB g₀ w ρ μ ν, hlinInv w σ ρ]
  have hlinRiem : ∀ (w : Vec4) (σ ρ μ ν : Fin 4),
      linRiemann4 sg₀ sg₁ w σ ρ μ ν = linRiemann4 g₀ g₁ (shiftPhi4 τ w) σ ρ μ ν := by
    intro w σ ρ μ ν
    unfold linRiemann4
    have h1 : (fun z => linChristoffel4 sg₀ sg₁ z σ ν ρ) =
        fun z => linChristoffel4 g₀ g₁ (shiftPhi4 τ z) σ ν ρ := funext fun z => hlinGam z σ ν ρ
    have h2 : (fun z => linChristoffel4 sg₀ sg₁ z σ μ ρ) =
        fun z => linChristoffel4 g₀ g₁ (shiftPhi4 τ z) σ μ ρ := funext fun z => hlinGam z σ μ ρ
    rw [h1, h2,
        pderiv4_shiftPhi4 τ μ (fun y => linChristoffel4 g₀ g₁ y σ ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => linChristoffel4 g₀ g₁ y σ μ ρ) w]
    simp_rw [hlinGam, hGam]
  have hlinRic : ∀ (w : Vec4) (μ ν : Fin 4),
      linRicci4 sg₀ sg₁ w μ ν = linRicci4 g₀ g₁ (shiftPhi4 τ w) μ ν := by
    intro w μ ν; unfold linRicci4; exact Finset.sum_congr rfl fun σ _ => hlinRiem w σ μ σ ν
  refine ⟨hRic, hlinRic, fun w α μ ν => ?_⟩
  have hfn : (fun u => linRicci4 sg₀ sg₁ u μ ν) =
      fun u => linRicci4 g₀ g₁ (shiftPhi4 τ u) μ ν := funext fun u => hlinRic u μ ν
  rw [hfn, pderiv4_shiftPhi4 τ α (fun y => linRicci4 g₀ g₁ y μ ν) w]

/-! #### Azimuthal Averaging `avgPhi` and Parametric Differentiation Under the Integral Sign -/

def avgPhi (η : ℝ → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), η τ * F τ w

abbrev ParamSmoothOnCyl (U : Set Vec4) (F : ℝ → Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => F q.1.1 q.2) (Set.univ ×ˢ U)

lemma ParamSmoothOnCyl.mono {U V : Set Vec4} (hsub : U ⊆ V) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl V F) : ParamSmoothOnCyl U F :=
  ContDiffOn.mono hF fun _ hq => ⟨trivial, hsub hq.2⟩

lemma paramSmooth_const_tau {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ smoothOrder f U) : ParamSmoothOnCyl U (fun _ => f) :=
  hf.comp contDiff_snd.contDiffOn fun _ hq => hq.2

lemma ParamSmoothOnCyl.const_val (U : Set Vec4) (c : ℝ) :
    ParamSmoothOnCyl U (fun _ _ => c) :=
  contDiffOn_const

lemma ParamSmoothOnCyl.add {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w + G τ w) :=
  ContDiffOn.add hF hG

lemma ParamSmoothOnCyl.sub {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w - G τ w) :=
  ContDiffOn.sub hF hG

lemma ParamSmoothOnCyl.neg {U : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) :
    ParamSmoothOnCyl U (fun τ w => -F τ w) :=
  ContDiffOn.neg hF

lemma ParamSmoothOnCyl.mul {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w * G τ w) :=
  ContDiffOn.mul hF hG

lemma ParamSmoothOnCyl.div_const {U : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (c : ℝ) :
    ParamSmoothOnCyl U (fun τ w => F τ w / c) :=
  ContDiffOn.div_const hF c

lemma ParamSmoothOnCyl.div_bg {U : Set Vec4} {F : ℝ → Vec4 → ℝ} {g : Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hg : ContDiffOn ℝ smoothOrder g U)
    (hne : ∀ w ∈ U, g w ≠ 0) :
    ParamSmoothOnCyl U (fun τ w => F τ w / g w) :=
  ContDiffOn.div hF (paramSmooth_const_tau hg) fun _ hq => hne _ hq.2

lemma ParamSmoothOnCyl.comp_projH4 {U V : Set Vec4} (hmaps : MapsTo projH4 U V)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl V F) :
    ParamSmoothOnCyl U (fun τ w => F τ (projH4 w)) := by
  have hp_cd : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, projH4 q.2)) :=
    contDiff_fst.prodMk (projH4CLM.contDiff.comp contDiff_snd)
  exact hF.comp hp_cd.contDiffOn fun _ (hq : _ ∈ Set.univ ×ˢ U) => ⟨trivial, hmaps hq.2⟩

lemma paramSmooth_pderiv4 {U : Set Vec4} (hU : IsOpen U) (μ : Fin 4)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) :
    ParamSmoothOnCyl U (fun τ => pderiv4 μ (F τ)) :=
  contDiffOn_uncurry_pderiv4 μ (isOpen_univ.prod hU) hF

lemma paramSmooth_integrable {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) {x : Vec4} (hx : x ∈ U) :
    IntervalIntegrable (fun τ => η τ * F τ x) volume 0 (2 * Real.pi) := by
  have hemb : Continuous (fun τ : ℝ => (((τ, (0 : ℝ)) : Pt2), x)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hcont_F : Continuous (fun τ : ℝ => F τ x) :=
    hF.continuousOn.comp_continuous hemb fun _ => ⟨trivial, hx⟩
  exact (hη.mul hcont_F).intervalIntegrable 0 (2 * Real.pi)

lemma avgPhi_add {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F G : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G)
    {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => F τ w + G τ w) x = avgPhi η F x + avgPhi η G x := by
  unfold avgPhi
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (paramSmooth_integrable hη hF hx) (paramSmooth_integrable hη hG hx)

lemma avgPhi_sub {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F G : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G)
    {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => F τ w - G τ w) x = avgPhi η F x - avgPhi η G x := by
  unfold avgPhi
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (paramSmooth_integrable hη hF hx) (paramSmooth_integrable hη hG hx)

lemma avgPhi_neg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (x : Vec4) :
    avgPhi η (fun τ w => -F τ w) x = -avgPhi η F x := by
  unfold avgPhi
  simp_rw [mul_neg]
  exact intervalIntegral.integral_neg

lemma avgPhi_const_mul {η : ℝ → ℝ} (c : ℝ) (F : ℝ → Vec4 → ℝ) (x : Vec4) :
    avgPhi η (fun τ w => c * F τ w) x = c * avgPhi η F x := by
  unfold avgPhi
  have hfn : (fun τ : ℝ => η τ * (c * F τ x)) = fun τ => c * (η τ * F τ x) := by
    ext τ; ring
  rw [hfn, intervalIntegral.integral_const_mul]

lemma avgPhi_mul_const {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : ℝ) (x : Vec4) :
    avgPhi η (fun τ w => F τ w * c) x = avgPhi η F x * c := by
  unfold avgPhi
  have hfn : (fun τ : ℝ => η τ * (F τ x * c)) = fun τ => (η τ * F τ x) * c := by
    ext τ; ring
  rw [hfn, intervalIntegral.integral_mul_const]

lemma avgPhi_div_const {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : ℝ) (x : Vec4) :
    avgPhi η (fun τ w => F τ w / c) x = avgPhi η F x / c := by
  simp_rw [div_eq_mul_inv, avgPhi_mul_const]

lemma avgPhi_finset_sum {ι : Type*} (s : Finset ι) {U : Set Vec4}
    {η : ℝ → ℝ} (hη : Continuous η) {F : ι → ℝ → Vec4 → ℝ}
    (hF : ∀ i ∈ s, ParamSmoothOnCyl U (F i)) {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => ∑ i ∈ s, F i τ w) x = ∑ i ∈ s, avgPhi η (F i) x := by
  unfold avgPhi
  simp_rw [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => paramSmooth_integrable hη (hF i hi) hx

lemma pderiv4_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (μ : Fin 4) {x : Vec4} (hx : x ∈ U) :
    pderiv4 μ (avgPhi η F) x = avgPhi η (fun τ => pderiv4 μ (F τ)) x := by
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  set s : Set Vec4 := Metric.closedBall x ε
  have hs_nhds : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x hε_pos
  have hs_conv : Convex ℝ s := convex_closedBall x ε
  have hs_comp : IsCompact s := isCompact_closedBall x ε
  let f_p : Pt2 × Vec4 → ℝ := fun q => F q.1.1 q.2
  have hF' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
  have hW_open : IsOpen ((Set.univ : Set Pt2) ×ˢ U) := isOpen_univ.prod hU
  have htop : smoothOrder = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  have hdf_cont : ContinuousOn (fderiv ℝ f_p) (Set.univ ×ˢ U) := by
    intro q hq
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) f_p q := by
      have hf' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
      exact hf'.contDiffAt (hW_open.mem_nhds hq)
    exact (hca.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
  let ptTau : ℝ → Pt2 := fun τ => (τ, (0 : ℝ))
  have hptTau_cont : Continuous ptTau := continuous_id.prodMk continuous_const
  let I_box : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have hI_comp : IsCompact I_box := isCompact_Icc
  let K : Set (Pt2 × Vec4) := (ptTau '' I_box) ×ˢ s
  have hK_comp : IsCompact K := (hI_comp.image hptTau_cont).prod hs_comp
  have hK_sub : K ⊆ Set.univ ×ˢ U := fun _ hq => ⟨trivial, hball_sub hq.2⟩
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn (hdf_cont.mono hK_sub)
  obtain ⟨M_η, hM_η⟩ := hI_comp.exists_bound_of_continuousOn hη.continuousOn
  let inP : Vec4 →L[ℝ] Pt2 × Vec4 := (0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)
  have hinP_norm : ‖inP‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [inP, Prod.norm_def]
  let G : Vec4 → ℝ → ℝ := fun w τ => η τ * F τ w
  let G' : ℝ → Vec4 →L[ℝ] ℝ := fun τ => η τ • (fderiv ℝ f_p (ptTau τ, x)).comp inP
  have huIoc_sub : Set.uIoc (0 : ℝ) (2 * Real.pi) ⊆ I_box := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact Set.Ioc_subset_Icc_self
  have h_hasFDeriv : ∀ τ : ℝ, ∀ y ∈ s,
      HasFDerivAt (fun w => G w τ) (η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP) y := by
    intro τ y hy
    have hmem_y : (ptTau τ, y) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hball_sub hy⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, y) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_y)).differentiableAt (by simp)
    have hemb_y : HasFDerivAt (fun w : Vec4 => (ptTau τ, w)) inP y :=
      (hasFDerivAt_const (ptTau τ) y).prodMk (hasFDerivAt_id y)
    exact (hd.hasFDerivAt.comp y hemb_y).const_smul (η τ)
  let B : ℝ := max 0 M_η * max 0 M_f
  have hB_nonneg : 0 ≤ B := mul_nonneg (le_max_left 0 M_η) (le_max_left 0 M_f)
  have h_lip : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      LipschitzOnWith (Real.nnabs B) (fun w => G w τ) s := by
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hτ_I : τ ∈ I_box := huIoc_sub hτ
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (h_hasFDeriv τ y hy).differentiableAt) (fun y hy => ?_) hs_conv
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hB_nonneg,
      (h_hasFDeriv τ y hy).fderiv]
    have h1 : ‖η τ‖ ≤ max 0 M_η := (hM_η τ hτ_I).trans (le_max_right 0 M_η)
    have h2 : ‖fderiv ℝ f_p (ptTau τ, y)‖ ≤ max 0 M_f :=
      (hM_f (ptTau τ, y) ⟨⟨τ, hτ_I, rfl⟩, hy⟩).trans (le_max_right 0 M_f)
    calc ‖η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP‖
        = ‖η τ‖ * ‖(fderiv ℝ f_p (ptTau τ, y)).comp inP‖ := norm_smul _ _
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * ‖inP‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinP_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖η τ‖ * ‖fderiv ℝ f_p (ptTau τ, y)‖ := by ring
      _ ≤ max 0 M_η * max 0 M_f :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_max_left 0 M_η)
  have hG_meas : ∀ᶠ y : Vec4 in 𝓝 x,
      AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (paramSmooth_integrable hη hF hy).aestronglyMeasurable
  have hG'_cont : Continuous G' := by
    have hdf_x : Continuous (fun τ : ℝ => fderiv ℝ f_p (ptTau τ, x)) :=
      hdf_cont.comp_continuous (hptTau_cont.prodMk continuous_const) fun _ => ⟨trivial, hx⟩
    have hcomp_clm : Continuous (fun L : (Pt2 × Vec4) →L[ℝ] ℝ => L.comp inP) :=
      (ContinuousLinearMap.compL ℝ Vec4 (Pt2 × Vec4) ℝ).flip inP |>.continuous
    exact hη.smul (hcomp_clm.comp hdf_x)
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    hs_nhds hG_meas (paramSmooth_integrable hη hF hx)
    hG'_cont.aestronglyMeasurable h_lip intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ => h_hasFDeriv τ x (Metric.mem_closedBall_self hε_pos.le))
  change (fderiv ℝ (fun w => ∫ τ in (0 : ℝ)..(2 * Real.pi), G w τ) x) (basisVec4 μ) = _
  rw [hmain.2.fderiv]
  let ev_μ : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)
  have hcomm := ev_μ.intervalIntegral_comp_comm hmain.1
  change ev_μ (∫ τ in (0 : ℝ)..(2 * Real.pi), G' τ) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hx_mem : x ∈ s := Metric.mem_closedBall_self hε_pos.le
  have hfx := (h_hasFDeriv τ x hx_mem).fderiv
  have hd_F : DifferentiableAt ℝ (F τ) x := by
    have hmem_x : (ptTau τ, x) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hx⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, x) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_x)).differentiableAt (by simp)
    exact hd.comp x ((differentiableAt_const (ptTau τ)).prodMk differentiableAt_id)
  change (G' τ) (basisVec4 μ) = η τ * pderiv4 μ (F τ) x
  dsimp only [G']
  rw [← hfx]
  exact pderiv4_const_mul hd_F (η τ) μ


lemma avgPhi_zero (η : ℝ → ℝ) (x : Vec4) :
    avgPhi η (fun _ _ => (0 : ℝ)) x = 0 := by
  simp [avgPhi]

lemma linRicci4_eqOn_of_eqOn {W : Set Vec4} (hW : IsOpen W)
    (g₀ : Sym2Field4) {g₁ g₂ : Sym2Field4} (heq : ∀ w ∈ W, g₁ w = g₂ w) :
    (∀ w ∈ W, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν) ∧
    (∀ w ∈ W, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 g₀ g₁ u μ ν) w =
        pderiv4 α (fun u => linRicci4 g₀ g₂ u μ ν) w) := by
  have hB : ∀ w ∈ W, ∀ ρ μ ν : Fin 4, christoffelB4 g₁ w ρ μ ν = christoffelB4 g₂ w ρ μ ν := by
    intro w hw ρ μ ν
    have hev : ∀ a d : Fin 4, (fun u => g₁ u a d) =ᶠ[𝓝 w] (fun u => g₂ u a d) := fun a d => by
      filter_upwards [hW.mem_nhds hw] with u hu using congrFun (congrFun (heq u hu) a) d
    unfold christoffelB4
    rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
        pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
        pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]
  have hlinInv : ∀ w ∈ W, ∀ σ ρ : Fin 4, linInv4 g₀ g₁ w σ ρ = linInv4 g₀ g₂ w σ ρ := by
    intro w hw σ ρ; unfold linInv4; rw [heq w hw]
  have hlinGam : ∀ w ∈ W, ∀ σ μ ν : Fin 4,
      linChristoffel4 g₀ g₁ w σ μ ν = linChristoffel4 g₀ g₂ w σ μ ν := by
    intro w hw σ μ ν
    unfold linChristoffel4
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB w hw ρ μ ν, hlinInv w hw σ ρ]
  have hlinRiem : ∀ w ∈ W, ∀ σ ρ μ ν : Fin 4,
      linRiemann4 g₀ g₁ w σ ρ μ ν = linRiemann4 g₀ g₂ w σ ρ μ ν := by
    intro w hw σ ρ μ ν
    have hev1 : (fun z => linChristoffel4 g₀ g₁ z σ ν ρ) =ᶠ[𝓝 w]
        (fun z => linChristoffel4 g₀ g₂ z σ ν ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam u hu σ ν ρ
    have hev2 : (fun z => linChristoffel4 g₀ g₁ z σ μ ρ) =ᶠ[𝓝 w]
        (fun z => linChristoffel4 g₀ g₂ z σ μ ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam u hu σ μ ρ
    unfold linRiemann4
    rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_eq_of_eventuallyEq hev2 ν]
    congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hlinGam w hw σ μ lam, hlinGam w hw lam ν ρ, hlinGam w hw σ ν lam, hlinGam w hw lam μ ρ]
  have hlinRic : ∀ w ∈ W, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν := by
    intro w hw μ ν; unfold linRicci4; exact Finset.sum_congr rfl fun σ _ => hlinRiem w hw σ μ σ ν
  refine ⟨hlinRic, fun w hw α μ ν => ?_⟩
  have hev : (fun u => linRicci4 g₀ g₁ u μ ν) =ᶠ[𝓝 w] (fun u => linRicci4 g₀ g₂ u μ ν) := by
    filter_upwards [hW.mem_nhds hw] with u hu using hlinRic u hu μ ν
  exact pderiv4_eq_of_eventuallyEq hev α

private lemma contDiffOn_inv_entry4_smooth {W : Set Vec4}
    {g₀ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => g₀ w a d) W)
    (hdet₀ : ∀ w ∈ W, (g₀ w).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) W := by
  have heq : (fun w : Vec4 => (g₀ w)⁻¹ i j) =
      fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
    ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w a d) W) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) W := by
    intro M hM
    have hdet_eq : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four]
    rw [hdet_eq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hupd : ∀ a d : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => (g₀ w).updateRow j (Pi.single i 1) a d) W := by
    intro a d
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne haj]; exact hg₀ a d
  exact ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ hupd)

lemma linRicci4_avgPhi_eqOn {W : Set Vec4} (hW : IsOpen W)
    {η : ℝ → ℝ} (hη : Continuous η)
    {g₀ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => g₀ w a d) W)
    (hdet₀ : ∀ w ∈ W, (g₀ w).det ≠ 0)
    {G : ℝ → Sym2Field4}
    (hG : ∀ a d : Fin 4, ParamSmoothOnCyl W (fun τ w => G τ w a d)) :
    let G_avg : Sym2Field4 := fun w a d => avgPhi η (fun τ u => G τ u a d) w
    (∀ μ ν : Fin 4, ParamSmoothOnCyl W (fun τ w => linRicci4 g₀ (G τ) w μ ν)) ∧
    (∀ α μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => pderiv4 α (fun u => linRicci4 g₀ (G τ) u μ ν) w)) ∧
    (∀ w ∈ W, ∀ μ ν : Fin 4,
      linRicci4 g₀ G_avg w μ ν = avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) w) ∧
    (∀ w ∈ W, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 g₀ G_avg u μ ν) w =
        avgPhi η (fun τ u => pderiv4 α (fun y => linRicci4 g₀ (G τ) y μ ν) u) w) := by
  intro G_avg
  have hprod_open : IsOpen ((Set.univ : Set Pt2) ×ˢ W) := isOpen_univ.prod hW
  obtain ⟨hRic_sm, hpRic_sm⟩ := contDiffOn_uncurry_linRicci4
    (W := (Set.univ : Set Pt2) ×ˢ W) hprod_open
    (g₀ := g₀) (g₁ := fun p : Pt2 => G p.1)
    (fun a d => (hg₀ a d).comp contDiff_snd.contDiffOn fun _ hq => hq.2)
    (fun _ hq => hdet₀ _ hq.2) hG
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) W :=
    contDiffOn_inv_entry4_smooth hg₀ hdet₀
  have hB₀_cd : ∀ ρ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ μ ν) W := by
    intro ρ μ ν
    have hp : ∀ α a d : Fin 4, ContDiffOn ℝ smoothOrder (pderiv4 α (fun u => g₀ u a d)) W := by
      intro α a d
      have h1 := paramSmooth_pderiv4 hW α (paramSmooth_const_tau (hg₀ a d))
      exact h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ (hw : _ ∈ W) => (⟨trivial, hw⟩ : (((0 : ℝ), (0 : ℝ)), _) ∈ Set.univ ×ˢ W)
    exact ((hp μ ν ρ).add (hp ν μ ρ)).sub (hp ρ μ ν)
  have hGam₀_cd : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ μ ν) W := fun σ μ ν =>
    contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀_cd ρ μ ν))
  have hB₁_sm : ∀ ρ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => christoffelB4 (G τ) w ρ μ ν) := fun ρ μ ν =>
    ((paramSmooth_pderiv4 hW μ (hG ν ρ)).add (paramSmooth_pderiv4 hW ν (hG μ ρ))).sub (paramSmooth_pderiv4 hW ρ (hG μ ν))
  have hB₁_eq : ∀ w ∈ W, ∀ ρ μ ν : Fin 4,
      christoffelB4 G_avg w ρ μ ν = avgPhi η (fun τ u => christoffelB4 (G τ) u ρ μ ν) w := by
    intro w hw ρ μ ν
    unfold christoffelB4
    change pderiv4 μ (avgPhi η (fun τ u => G τ u ν ρ)) w +
        pderiv4 ν (avgPhi η (fun τ u => G τ u μ ρ)) w -
        pderiv4 ρ (avgPhi η (fun τ u => G τ u μ ν)) w = _
    rw [pderiv4_avgPhi_eqOn hW hη (hG ν ρ) μ hw,
        pderiv4_avgPhi_eqOn hW hη (hG μ ρ) ν hw,
        pderiv4_avgPhi_eqOn hW hη (hG μ ν) ρ hw,
        ← avgPhi_add hη (paramSmooth_pderiv4 hW μ (hG ν ρ)) (paramSmooth_pderiv4 hW ν (hG μ ρ)) hw,
        ← avgPhi_sub hη ((paramSmooth_pderiv4 hW μ (hG ν ρ)).add (paramSmooth_pderiv4 hW ν (hG μ ρ)))
          (paramSmooth_pderiv4 hW ρ (hG μ ν)) hw]
  have hlinInv_sm : ∀ σ ρ : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linInv4 g₀ (G τ) w σ ρ) := by
    intro σ ρ
    have hexp : (fun τ w => linInv4 g₀ (G τ) w σ ρ) =
        fun τ w => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ w)⁻¹ σ i * G τ w i k) * (g₀ w)⁻¹ k ρ := by
      ext τ w; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact ContDiffOn.neg (ContDiffOn.sum fun k _ =>
      ContDiffOn.mul
        (ContDiffOn.sum fun i _ =>
          ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k))
        (paramSmooth_const_tau (hinv₀ k ρ)))
  have hlinInv_eq : ∀ w ∈ W, ∀ σ ρ : Fin 4,
      linInv4 g₀ G_avg w σ ρ = avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ) w := by
    intro w hw σ ρ
    have hexp1 : linInv4 g₀ G_avg w σ ρ =
        -∑ k : Fin 4, (∑ i : Fin 4, (g₀ w)⁻¹ σ i * G_avg w i k) * (g₀ w)⁻¹ k ρ := by
      simp [linInv4, Matrix.mul_apply]
    have hexp2 : (fun τ u => linInv4 g₀ (G τ) u σ ρ) =
        fun τ u => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ u)⁻¹ k ρ := by
      ext τ u; simp [linInv4, Matrix.mul_apply]
    rw [hexp1, hexp2, avgPhi_neg, avgPhi_finset_sum Finset.univ hη
      (fun k _ => ContDiffOn.mul
        (ContDiffOn.sum fun i _ =>
          ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k))
        (paramSmooth_const_tau (hinv₀ k ρ))) hw]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hinner_sm : ∀ i : Fin 4, ParamSmoothOnCyl W (fun τ u => (g₀ u)⁻¹ σ i * G τ u i k) :=
      fun i => ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k)
    have hmul_w : avgPhi η (fun τ u => (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ u)⁻¹ k ρ) w =
        avgPhi η (fun τ u => (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ w)⁻¹ k ρ) w := rfl
    rw [hmul_w, avgPhi_mul_const, avgPhi_finset_sum Finset.univ hη (fun i _ => hinner_sm i) hw]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hc_w : avgPhi η (fun τ u => (g₀ u)⁻¹ σ i * G τ u i k) w =
        avgPhi η (fun τ u => (g₀ w)⁻¹ σ i * G τ u i k) w := rfl
    rw [hc_w, avgPhi_const_mul]
  have hlinGam_sm : ∀ σ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linChristoffel4 g₀ (G τ) w σ μ ν) := fun σ μ ν =>
    ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun ρ _ =>
      ContDiffOn.add
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν))))
  have hlinGam_eq : ∀ w ∈ W, ∀ σ μ ν : Fin 4,
      linChristoffel4 g₀ G_avg w σ μ ν =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ ν) w := by
    intro w hw σ μ ν
    unfold linChristoffel4
    rw [avgPhi_const_mul, avgPhi_finset_sum Finset.univ hη
      (fun ρ _ => ContDiffOn.add
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν)))) hw]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [avgPhi_add hη
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν))) hw,
      hB₁_eq w hw ρ μ ν, hlinInv_eq w hw σ ρ]
    have h1 : avgPhi η (fun τ u => (g₀ u)⁻¹ σ ρ * christoffelB4 (G τ) u ρ μ ν) w =
        avgPhi η (fun τ u => (g₀ w)⁻¹ σ ρ * christoffelB4 (G τ) u ρ μ ν) w := rfl
    have h2 : avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ * christoffelB4 g₀ u ρ μ ν) w =
        avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ * christoffelB4 g₀ w ρ μ ν) w := rfl
    rw [h1, h2, avgPhi_const_mul, avgPhi_mul_const]
  have hlinRiem_sm : ∀ σ ρ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linRiemann4 g₀ (G τ) w σ ρ μ ν) := fun σ ρ μ ν => by
    unfold linRiemann4
    exact ContDiffOn.add
      (ContDiffOn.sub (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)))
      (ContDiffOn.sum fun lam _ =>
        ContDiffOn.sub
          (ContDiffOn.sub
            (ContDiffOn.add
              (ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ)))
              (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)))
            (ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))))
          (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ)))
  have hlinRiem_eq : ∀ w ∈ W, ∀ σ ρ μ ν : Fin 4,
      linRiemann4 g₀ G_avg w σ ρ μ ν =
        avgPhi η (fun τ u => linRiemann4 g₀ (G τ) u σ ρ μ ν) w := by
    intro w hw σ ρ μ ν
    have hev1 : (fun z => linChristoffel4 g₀ G_avg z σ ν ρ) =ᶠ[𝓝 w]
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam_eq u hu σ ν ρ
    have hev2 : (fun z => linChristoffel4 g₀ G_avg z σ μ ρ) =ᶠ[𝓝 w]
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam_eq u hu σ μ ρ
    unfold linRiemann4
    rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_avgPhi_eqOn hW hη (hlinGam_sm σ ν ρ) μ hw,
        pderiv4_eq_of_eventuallyEq hev2 ν, pderiv4_avgPhi_eqOn hW hη (hlinGam_sm σ μ ρ) ν hw]
    have hsum_sm : ∀ lam : Fin 4, ParamSmoothOnCyl W (fun τ u =>
        linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ u lam ν ρ +
          christoffel4 g₀ u σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ -
        linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ u lam μ ρ -
        christoffel4 g₀ u σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) := fun lam =>
      ContDiffOn.sub
        (ContDiffOn.sub
          (ContDiffOn.add
            (ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ)))
            (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)))
          (ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))))
        (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ))
    rw [avgPhi_add hη
        (ContDiffOn.sub (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)))
        (ContDiffOn.sum fun lam _ => hsum_sm lam) hw,
      avgPhi_sub hη (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)) hw,
      avgPhi_finset_sum Finset.univ hη (fun lam _ => hsum_sm lam) hw]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    have s1 := ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ))
    have s2 := ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)
    have s3 := ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))
    have s4 := ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ)
    rw [avgPhi_sub hη (ContDiffOn.sub (ContDiffOn.add s1 s2) s3) s4 hw,
        avgPhi_sub hη (ContDiffOn.add s1 s2) s3 hw,
        avgPhi_add hη s1 s2 hw,
        hlinGam_eq w hw σ μ lam, hlinGam_eq w hw lam ν ρ,
        hlinGam_eq w hw σ ν lam, hlinGam_eq w hw lam μ ρ]
    have e1 : avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ u lam ν ρ) w =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ w lam ν ρ) w := rfl
    have e2 : avgPhi η (fun τ u => christoffel4 g₀ u σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ) w =
        avgPhi η (fun τ u => christoffel4 g₀ w σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ) w := rfl
    have e3 : avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ u lam μ ρ) w =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ w lam μ ρ) w := rfl
    have e4 : avgPhi η (fun τ u => christoffel4 g₀ u σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) w =
        avgPhi η (fun τ u => christoffel4 g₀ w σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) w := rfl
    rw [e1, e2, e3, e4, avgPhi_mul_const, avgPhi_const_mul, avgPhi_mul_const, avgPhi_const_mul]
  have hlinRic_eq : ∀ w ∈ W, ∀ μ ν : Fin 4,
      linRicci4 g₀ G_avg w μ ν = avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) w := by
    intro w hw μ ν
    unfold linRicci4
    rw [avgPhi_finset_sum Finset.univ hη (fun σ _ => hlinRiem_sm σ μ σ ν) hw]
    exact Finset.sum_congr rfl fun σ _ => hlinRiem_eq w hw σ μ σ ν
  refine ⟨hRic_sm, hpRic_sm, hlinRic_eq, fun w hw α μ ν => ?_⟩
  have hev : (fun u => linRicci4 g₀ G_avg u μ ν) =ᶠ[𝓝 w]
      avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) := by
    filter_upwards [hW.mem_nhds hw] with u hu using hlinRic_eq u hu μ ν
  rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_avgPhi_eqOn hW hη (hRic_sm μ ν) α hw]


private lemma fderiv_eq_sum_pderiv4 (f : Vec4 → ℝ) (x : Vec4) :
    fderiv ℝ f x = ∑ μ : Fin 4, pderiv4 μ f x • coordCLM4 μ := by
  ext v
  have hv : v = ∑ μ : Fin 4, v μ • basisVec4 μ := by
    ext i; simp [Finset.sum_apply, basisVec4_apply]
  conv_lhs => rw [hv]
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, _root_.smul_apply, coordCLM4_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

private lemma differentiableAt_avgPhi_of_open {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) {x : Vec4} (hx : x ∈ U) :
    DifferentiableAt ℝ (avgPhi η F) x := by
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  set s : Set Vec4 := Metric.closedBall x ε
  have hs_nhds : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x hε_pos
  have hs_conv : Convex ℝ s := convex_closedBall x ε
  have hs_comp : IsCompact s := isCompact_closedBall x ε
  let f_p : Pt2 × Vec4 → ℝ := fun q => F q.1.1 q.2
  have hF' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
  have hW_open : IsOpen ((Set.univ : Set Pt2) ×ˢ U) := isOpen_univ.prod hU
  have hdf_cont : ContinuousOn (fderiv ℝ f_p) (Set.univ ×ˢ U) := fun q hq =>
    ((hF'.contDiffAt (hW_open.mem_nhds hq)).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
  let ptTau : ℝ → Pt2 := fun τ => (τ, (0 : ℝ))
  have hptTau_cont : Continuous ptTau := continuous_id.prodMk continuous_const
  let I_box : Set ℝ := Set.Icc 0 (2 * Real.pi)
  let K : Set (Pt2 × Vec4) := (ptTau '' I_box) ×ˢ s
  obtain ⟨M_f, hM_f⟩ := ((isCompact_Icc.image hptTau_cont).prod hs_comp).exists_bound_of_continuousOn
    (hdf_cont.mono fun _ hq => ⟨trivial, hball_sub hq.2⟩)
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
  let inP : Vec4 →L[ℝ] Pt2 × Vec4 := (0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)
  have hinP_norm : ‖inP‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [inP, Prod.norm_def]
  let G : Vec4 → ℝ → ℝ := fun w τ => η τ * F τ w
  let G' : ℝ → Vec4 →L[ℝ] ℝ := fun τ => η τ • (fderiv ℝ f_p (ptTau τ, x)).comp inP
  have huIoc_sub : Set.uIoc (0 : ℝ) (2 * Real.pi) ⊆ I_box := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; exact Set.Ioc_subset_Icc_self
  have h_hasFDeriv : ∀ τ : ℝ, ∀ y ∈ s,
      HasFDerivAt (fun w => G w τ) (η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP) y := by
    intro τ y hy
    have hmem_y : (ptTau τ, y) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hball_sub hy⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, y) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_y)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp y ((hasFDerivAt_const (ptTau τ) y).prodMk (hasFDerivAt_id y))).const_smul (η τ)
  let B : ℝ := max 0 M_η * max 0 M_f
  have hB_nonneg : 0 ≤ B := mul_nonneg (le_max_left 0 M_η) (le_max_left 0 M_f)
  have h_lip : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      LipschitzOnWith (Real.nnabs B) (fun w => G w τ) s := by
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hτ_I : τ ∈ I_box := huIoc_sub hτ
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (h_hasFDeriv τ y hy).differentiableAt) (fun y hy => ?_) hs_conv
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hB_nonneg,
      (h_hasFDeriv τ y hy).fderiv]
    calc ‖η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP‖
        = ‖η τ‖ * ‖(fderiv ℝ f_p (ptTau τ, y)).comp inP‖ := norm_smul _ _
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * ‖inP‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinP_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖η τ‖ * ‖fderiv ℝ f_p (ptTau τ, y)‖ := by ring
      _ ≤ max 0 M_η * max 0 M_f :=
          mul_le_mul ((hM_η τ hτ_I).trans (le_max_right 0 M_η))
            ((hM_f (ptTau τ, y) ⟨⟨τ, hτ_I, rfl⟩, hy⟩).trans (le_max_right 0 M_f))
            (norm_nonneg _) (le_max_left 0 M_η)
  have hG_meas : ∀ᶠ y : Vec4 in 𝓝 x,
      AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    filter_upwards [hU.mem_nhds hx] with y hy using (paramSmooth_integrable hη hF hy).aestronglyMeasurable
  have hG'_cont : Continuous G' :=
    hη.smul (((ContinuousLinearMap.compL ℝ Vec4 (Pt2 × Vec4) ℝ).flip inP |>.continuous).comp
      (hdf_cont.comp_continuous (hptTau_cont.prodMk continuous_const) fun _ => ⟨trivial, hx⟩))
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    hs_nhds hG_meas (paramSmooth_integrable hη hF hx)
    hG'_cont.aestronglyMeasurable h_lip intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ => h_hasFDeriv τ x (Metric.mem_closedBall_self hε_pos.le))).2.differentiableAt

lemma contDiffOn_avgPhi {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) :
    ContDiffOn ℝ smoothOrder (avgPhi η F) U := by
  have hnat : ∀ (n : ℕ) {G : ℝ → Vec4 → ℝ}, ParamSmoothOnCyl U G →
      ContDiffOn ℝ (n : WithTop ℕ∞) (avgPhi η G) U := by
    intro n
    induction n with
    | zero =>
      intro G hG
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (differentiableAt_avgPhi_of_open hU hη hG hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro G hG
      rw [Nat.cast_succ]
      refine contDiffOn_succ_of_fderivWithin
        (fun x hx => (differentiableAt_avgPhi_of_open hU hη hG hx).differentiableWithinAt)
        (fun h => absurd h WithTop.coe_ne_top) ?_
      have heq : Set.EqOn (fderivWithin ℝ (avgPhi η G) U)
          (fun x => ∑ μ : Fin 4, avgPhi η (fun τ => pderiv4 μ (G τ)) x • coordCLM4 μ) U := by
        intro x hx
        rw [fderivWithin_of_isOpen hU hx, fderiv_eq_sum_pderiv4 (avgPhi η G) x]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_avgPhi_eqOn hU hη hG μ hx]
      refine (ContDiffOn.sum fun μ _ => ?_).congr heq
      exact (ih (paramSmooth_pderiv4 hU μ hG)).smul contDiffOn_const
  exact contDiffOn_smooth_of_forall_nat fun n => by simpa using hnat n hF


/-! #### 19-Field Jet Averaging `avgPhiJet4` and Basis Expansion of `linJetMetric4` -/

def avgPhiJet4 (η : ℝ → ℝ) (δJ : ℝ → DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := avgPhi η fun τ => (δJ τ).Ω₀
  g22  := avgPhi η fun τ => (δJ τ).g22
  g23  := avgPhi η fun τ => (δJ τ).g23
  g33  := avgPhi η fun τ => (δJ τ).g33
  b12  := avgPhi η fun τ => (δJ τ).b12
  b13  := avgPhi η fun τ => (δJ τ).b13
  k22  := avgPhi η fun τ => (δJ τ).k22
  k23  := avgPhi η fun τ => (δJ τ).k23
  k33  := avgPhi η fun τ => (δJ τ).k33
  w1   := avgPhi η fun τ => (δJ τ).w1
  b22  := avgPhi η fun τ => (δJ τ).b22
  b23  := avgPhi η fun τ => (δJ τ).b23
  h22  := avgPhi η fun τ => (δJ τ).h22
  h23  := avgPhi η fun τ => (δJ τ).h23
  h33  := avgPhi η fun τ => (δJ τ).h33
  w2   := avgPhi η fun τ => (δJ τ).w2
  b32  := avgPhi η fun τ => (δJ τ).b32
  b33  := avgPhi η fun τ => (δJ τ).b33
  tau3 := avgPhi η fun τ => (δJ τ).tau3

def jetFieldAt (k : Fin 19) (J : DoubleNullJetData4) : Vec4 → ℝ :=
  match k with
  | ⟨0, _⟩  => J.Ω₀
  | ⟨1, _⟩  => J.g22
  | ⟨2, _⟩  => J.g23
  | ⟨3, _⟩  => J.g33
  | ⟨4, _⟩  => J.b12
  | ⟨5, _⟩  => J.b13
  | ⟨6, _⟩  => J.k22
  | ⟨7, _⟩  => J.k23
  | ⟨8, _⟩  => J.k33
  | ⟨9, _⟩  => J.w1
  | ⟨10, _⟩ => J.b22
  | ⟨11, _⟩ => J.b23
  | ⟨12, _⟩ => J.h22
  | ⟨13, _⟩ => J.h23
  | ⟨14, _⟩ => J.h33
  | ⟨15, _⟩ => J.w2
  | ⟨16, _⟩ => J.b32
  | ⟨17, _⟩ => J.b33
  | ⟨18, _⟩ => J.tau3
  | ⟨_ + 19, h⟩ => absurd h (by omega)

def constJetOfVec (v : Fin 19 → ℝ) : DoubleNullJetData4 where
  Ω₀   := fun _ => v 0
  g22  := fun _ => v 1
  g23  := fun _ => v 2
  g33  := fun _ => v 3
  b12  := fun _ => v 4
  b13  := fun _ => v 5
  k22  := fun _ => v 6
  k23  := fun _ => v 7
  k33  := fun _ => v 8
  w1   := fun _ => v 9
  b22  := fun _ => v 10
  b23  := fun _ => v 11
  h22  := fun _ => v 12
  h23  := fun _ => v 13
  h33  := fun _ => v 14
  w2   := fun _ => v 15
  b32  := fun _ => v 16
  b33  := fun _ => v 17
  tau3 := fun _ => v 18

private lemma jetFieldAt_avgPhiJet4 (η : ℝ → ℝ) (δJ : ℝ → DoubleNullJetData4) (k : Fin 19) :
    jetFieldAt k (avgPhiJet4 η δJ) = avgPhi η (fun τ => jetFieldAt k (δJ τ)) :=
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private lemma constJetOfVec_zero : constJetOfVec 0 = zeroJetData4 := rfl

private lemma constJetOfVec_add (u v : Fin 19 → ℝ) :
    constJetOfVec (u + v) = addJetData4 (constJetOfVec u) (constJetOfVec v) := rfl

private lemma constJetOfVec_smul (c : ℝ) (v : Fin 19 → ℝ) :
    constJetOfVec (c • v) = smulJetData4 c (constJetOfVec v) := rfl

lemma linJetMetric4_basis_sum (J₀ δJ : DoubleNullJetData4) (z : Vec4) (a d : Fin 4) :
    linJetMetric4 J₀ δJ z a d =
      ∑ k : Fin 19,
        jetFieldAt k δJ (projH4 z) *
          linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) z a d := by
  let v : Fin 19 → ℝ := fun k => jetFieldAt k δJ (projH4 z)
  have hfreeze : linJetMetric4 J₀ δJ z = linJetMetric4 J₀ (constJetOfVec v) z := by
    dsimp only [linJetMetric4, constJetOfVec, v, jetFieldAt, jetBeta2, jetBeta3]
  rw [congrFun (congrFun hfreeze a) d]
  let L : (Fin 19 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => linJetMetric4 J₀ (constJetOfVec u) z a d
      map_add' := fun u₁ u₂ => by
        rw [constJetOfVec_add, linJetMetric4_add]; rfl
      map_smul' := fun c u => by
        rw [constJetOfVec_smul, linJetMetric4_smul]; simp }
  have hv : v = ∑ k : Fin 19, v k • Pi.single k (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change L v = ∑ k : Fin 19, v k * L (Pi.single k 1)
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

abbrev JetSmoothOnCyl (U : Set Vec4) (J : DoubleNullJetData4) : Prop :=
  ∀ k : Fin 19, ContDiffOn ℝ smoothOrder (jetFieldAt k J) U

abbrev JetParamSmoothOnCyl (U : Set Vec4) (δJ : ℝ → DoubleNullJetData4) : Prop :=
  ∀ k : Fin 19, ParamSmoothOnCyl U (fun τ => jetFieldAt k (δJ τ))

private lemma contDiffOn_jetDoubleNullMetric4_cyl {U : Set Vec4}
    (hmaps : MapsTo projH4 U U) {J : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) U := by
  have hp : ∀ k : Fin 19, ContDiffOn ℝ smoothOrder (fun w => jetFieldAt k J (projH4 w)) U :=
    fun k => (hJ k).comp contDiff_projH4.contDiffOn hmaps
  have hu : ContDiffOn ℝ smoothOrder (fun w : Vec4 => w 0) U := (coordCLM4 0).contDiff.contDiffOn
  have hΩ : ContDiffOn ℝ smoothOrder (jetOmega4 J) U :=
    (hp 0).mul (((hu.mul (hp 9)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 15))).exp)
  have hβ2 : ContDiffOn ℝ smoothOrder (jetBeta2 J) U :=
    ((hu.mul (hp 4)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 10))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp 16))
  have hβ3 : ContDiffOn ℝ smoothOrder (jetBeta3 J) U :=
    ((hu.mul (hp 5)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 11))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp 17))
  have hγ22 : ContDiffOn ℝ smoothOrder (jetGamma22 J) U :=
    (((hp 1).add (hu.mul (hp 6))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 12))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 1))
  have hγ23 : ContDiffOn ℝ smoothOrder (jetGamma23 J) U :=
    (((hp 2).add (hu.mul (hp 7))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 13))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 2))
  have hγ33 : ContDiffOn ℝ smoothOrder (jetGamma33 J) U :=
    (((hp 3).add (hu.mul (hp 8))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 14))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 3))
  exact contDiffOn_doubleNullMetric4 hΩ hβ2 hβ3 hγ22 hγ23 hγ33 a d

private lemma contDiffOn_linJetMetric4_cyl {U : Set Vec4}
    (hmaps : MapsTo projH4 U U)
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOnCyl U J₀) (hδJ : JetSmoothOnCyl U δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => linJetMetric4 J₀ δJ w a d) U := by
  have hp0 : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f U →
      ContDiffOn ℝ smoothOrder (fun w => f (projH4 w)) U :=
    fun hf => hf.comp contDiff_projH4.contDiffOn hmaps
  have hu : ContDiffOn ℝ smoothOrder (fun w : Vec4 => w 0) U := (coordCLM4 0).contDiff.contDiffOn
  have hc_h : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 2 : ℝ)) U := contDiffOn_const
  have hc_6 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 6 : ℝ)) U := contDiffOn_const
  have hc_t : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 12 : ℝ)) U := contDiffOn_const
  have hc_m4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-4 : ℝ)) U := contDiffOn_const
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) U := contDiffOn_const
  have hew : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) U :=
    ((hu.mul (hp0 (hJ₀ 9))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 15)))).exp
  have hΩ : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => J₀.Ω₀ (projH4 w) *
        Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) U :=
    (hp0 (hJ₀ 0)).mul hew
  have hdΩ : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => δJ.Ω₀ (projH4 w) *
        Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w)) +
        (J₀.Ω₀ (projH4 w) *
          Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) *
          (w 0 * δJ.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.w2 (projH4 w))) U :=
    ((hp0 (hδJ 0)).mul hew).add
      (hΩ.mul ((hu.mul (hp0 (hδJ 9))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 15)))))
  have hdom := (hc_m4.mul hΩ).mul hdΩ
  have hb2 : ContDiffOn ℝ smoothOrder (jetBeta2 J₀) U :=
    ((hu.mul (hp0 (hJ₀ 4))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 10)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hJ₀ 16)))
  have hb3 : ContDiffOn ℝ smoothOrder (jetBeta3 J₀) U :=
    ((hu.mul (hp0 (hJ₀ 5))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 11)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hJ₀ 17)))
  have hdb2 : ContDiffOn ℝ smoothOrder (jetBeta2 δJ) U :=
    ((hu.mul (hp0 (hδJ 4))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 10)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hδJ 16)))
  have hdb3 : ContDiffOn ℝ smoothOrder (jetBeta3 δJ) U :=
    ((hu.mul (hp0 (hδJ 5))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 11)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hδJ 17)))
  have hg22 : ContDiffOn ℝ smoothOrder (jetGamma22 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 2 2
  have hg23 : ContDiffOn ℝ smoothOrder (jetGamma23 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 2 3
  have hg33 : ContDiffOn ℝ smoothOrder (jetGamma33 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 3 3
  have hdg22 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g22 (projH4 w) + w 0 * δJ.k22 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h22 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g22 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g22 (projH4 w))) U :=
    (((hp0 (hδJ 1)).add (hu.mul (hp0 (hδJ 6)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 12)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 1))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 1)))))
  have hdg23 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g23 (projH4 w) + w 0 * δJ.k23 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h23 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g23 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g23 (projH4 w))) U :=
    (((hp0 (hδJ 2)).add (hu.mul (hp0 (hδJ 7)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 13)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 2))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 2)))))
  have hdg33 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g33 (projH4 w) + w 0 * δJ.k33 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h33 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g33 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g33 (projH4 w))) U :=
    (((hp0 (hδJ 3)).add (hu.mul (hp0 (hδJ 8)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 14)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 3))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 3)))))
  have hds2 := ((((hdg22.mul hb2).add (hg22.mul hdb2)).add (hdg23.mul hb3)).add (hg23.mul hdb3)).neg
  have hds3 := ((((hdg23.mul hb2).add (hg23.mul hdb2)).add (hdg33.mul hb3)).add (hg33.mul hdb3)).neg
  have hdg11 := ((((((hdg22.mul (hb2.pow 2)).add (((hc2.mul hg22).mul hb2).mul hdb2)).add
    (((hc2.mul hdg23).mul hb2).mul hb3)).add
    (((hc2.mul hg23).mul hdb2).mul hb3)).add
    (((hc2.mul hg23).mul hb2).mul hdb3)).add
    (hdg33.mul (hb3.pow 2))).add (((hc2.mul hg33).mul hb3).mul hdb3)
  fin_cases a <;> fin_cases d <;>
    simp only [linJetMetric4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact contDiffOn_const
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hdg22
    | exact hdg23
    | exact hdg33

private lemma jetSmoothOnCyl_constJetOfVec (U : Set Vec4) (v : Fin 19 → ℝ) :
    JetSmoothOnCyl U (constJetOfVec v) := fun k =>
  match k with
  | ⟨0, _⟩ => contDiffOn_const
  | ⟨1, _⟩ => contDiffOn_const
  | ⟨2, _⟩ => contDiffOn_const
  | ⟨3, _⟩ => contDiffOn_const
  | ⟨4, _⟩ => contDiffOn_const
  | ⟨5, _⟩ => contDiffOn_const
  | ⟨6, _⟩ => contDiffOn_const
  | ⟨7, _⟩ => contDiffOn_const
  | ⟨8, _⟩ => contDiffOn_const
  | ⟨9, _⟩ => contDiffOn_const
  | ⟨10, _⟩ => contDiffOn_const
  | ⟨11, _⟩ => contDiffOn_const
  | ⟨12, _⟩ => contDiffOn_const
  | ⟨13, _⟩ => contDiffOn_const
  | ⟨14, _⟩ => contDiffOn_const
  | ⟨15, _⟩ => contDiffOn_const
  | ⟨16, _⟩ => contDiffOn_const
  | ⟨17, _⟩ => contDiffOn_const
  | ⟨18, _⟩ => contDiffOn_const
  | ⟨_ + 19, h⟩ => absurd h (by omega)

lemma linJetMetric4_avgPhi_eqOn {U : Set Vec4}
    (hmaps : MapsTo projH4 U U) {η : ℝ → ℝ} (hη : Continuous η)
    {J₀ : DoubleNullJetData4} (hJ₀ : JetSmoothOnCyl U J₀)
    {δJ : ℝ → DoubleNullJetData4} (hδJ : JetParamSmoothOnCyl U δJ) :
    (∀ a d : Fin 4, ParamSmoothOnCyl U (fun τ w => linJetMetric4 J₀ (δJ τ) w a d)) ∧
    (∀ w ∈ U, ∀ a d : Fin 4,
      linJetMetric4 J₀ (avgPhiJet4 η δJ) w a d =
        avgPhi η (fun τ u => linJetMetric4 J₀ (δJ τ) u a d) w) := by
  have hterm_sm : ∀ (a d : Fin 4) (k : Fin 19),
      ParamSmoothOnCyl U (fun τ w =>
        jetFieldAt k (δJ τ) (projH4 w) *
          linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) w a d) :=
    fun a d k => ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (hδJ k))
      (paramSmooth_const_tau
        (contDiffOn_linJetMetric4_cyl hmaps hJ₀ (jetSmoothOnCyl_constJetOfVec U _) a d))
  refine ⟨fun a d => ?_, fun w hw a d => ?_⟩
  · have hfn : (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1.1) q.2 a d) =
        fun q : Pt2 × Vec4 => ∑ k : Fin 19,
          jetFieldAt k (δJ q.1.1) (projH4 q.2) *
            linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) q.2 a d := by
      ext q; exact linJetMetric4_basis_sum J₀ (δJ q.1.1) q.2 a d
    change ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1.1) q.2 a d) _
    rw [hfn]
    exact ContDiffOn.sum fun k _ => hterm_sm a d k
  · rw [linJetMetric4_basis_sum J₀ (avgPhiJet4 η δJ) w a d]
    have hfn : (fun τ u => linJetMetric4 J₀ (δJ τ) u a d) =
        fun τ u => ∑ k : Fin 19,
          jetFieldAt k (δJ τ) (projH4 u) *
            linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) u a d := by
      ext τ u; exact linJetMetric4_basis_sum J₀ (δJ τ) u a d
    rw [hfn, avgPhi_finset_sum Finset.univ hη (fun k _ => hterm_sm a d k) hw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jetFieldAt_avgPhiJet4]
    have hhelper : ∀ (f : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ),
        avgPhi η f (projH4 w) * c w = avgPhi η (fun τ u => f τ (projH4 u) * c u) w := by
      intro f c
      have hc : avgPhi η (fun τ u => f τ (projH4 u) * c u) w =
          avgPhi η (fun τ u => f τ (projH4 u) * c w) w := rfl
      rw [hc, avgPhi_mul_const]; rfl
    exact hhelper (fun τ => jetFieldAt k (δJ τ))
      (fun u => linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) u a d)

/-! #### Open Cylindrical Lorentzian Domain `cylDom4` and Stage-by-Stage `shiftPhi4` / `avgPhi` Commutation -/

def cylDom4 (U : Set Vec4) (J : DoubleNullJetData4) : Set Vec4 :=
  {w ∈ U | 0 < jetGamma22 J w ∧ 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2}

lemma cylDom4_props {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {J : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J)
    (hΩ : ∀ w ∈ U, 0 < J.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let W := cylDom4 U J
    W ⊆ U ∧
    IsOpen W ∧
    MapsTo projH4 U W ∧
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) W) ∧
    (∀ w ∈ W, (jetDoubleNullMetric4 J w).det ≠ 0) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) (projH4 w) μ ν) U) := by
  intro W
  have hsub : W ⊆ U := fun _ hw => hw.1
  have hc22 : ContinuousOn (jetGamma22 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 2 2).continuousOn
  have hc23 : ContinuousOn (jetGamma23 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 2 3).continuousOn
  have hc33 : ContinuousOn (jetGamma33 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 3 3).continuousOn
  have hW_open : IsOpen W := by
    have h1 : IsOpen {w ∈ U | 0 < jetGamma22 J w} :=
      hc22.isOpen_inter_preimage hU isOpen_Ioi
    have h2 : IsOpen {w ∈ U | 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2} :=
      ((hc22.mul hc33).sub (hc23.pow 2)).isOpen_inter_preimage hU isOpen_Ioi
    have heq : W = {w ∈ U | 0 < jetGamma22 J w} ∩
        {w ∈ U | 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2} := by
      ext w; simp only [W, cylDom4, Set.mem_inter_iff, Set.mem_ofPred]; tauto
    rw [heq]; exact h1.inter h2
  have hmaps_W : MapsTo projH4 U W := by
    intro w hw
    have hp : projH4 w ∈ U := hmaps hw
    have hp0 : (projH4 w) 0 = 0 := projH4_zero w
    have hpp : projH4 (projH4 w) = projH4 w := projH4_eq_self hp0
    refine ⟨hp, ?_, ?_⟩ <;>
      simp [jetGamma22, jetGamma23, jetGamma33, hp0, hpp, hg22 _ hp, hdet0 _ hp]
  have hM_cd : ∀ a d : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) W :=
    fun a d => (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ a d).mono hsub
  have hdet_ne : ∀ w ∈ W, (jetDoubleNullMetric4 J w).det ≠ 0 := by
    intro w hw
    have hΩ_pos : 0 < jetOmega4 J w :=
      mul_pos (hΩ (projH4 w) (hmaps hw.1)) (Real.exp_pos _)
    have hinv := inv_doubleNullMetric4
      (Ω := jetOmega4 J) (β2 := jetBeta2 J) (β3 := jetBeta3 J)
      (γ22 := jetGamma22 J) (γ23 := jetGamma23 J) (γ33 := jetGamma33 J)
      (z := w) (ne_of_gt hΩ_pos) (ne_of_gt hw.2.2)
    change (jetDoubleNullMetric4 J w)⁻¹ = _ at hinv
    intro hdet
    have h0 : (jetDoubleNullMetric4 J w)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (fun hu => (isUnit_iff_ne_zero.mp hu) hdet)
    rw [h0] at hinv
    have h01 := congr_fun (congr_fun hinv 0) 1
    simp only [Matrix.zero_apply, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01
    have hpos : 0 < 1 / (2 * jetOmega4 J w ^ 2) := by positivity
    linarith
  have hRic_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) (projH4 w) μ ν) U := by
    have hinv_cd : ∀ i j : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => (jetDoubleNullMetric4 J w)⁻¹ i j) W :=
      contDiffOn_inv_entry4_smooth hM_cd hdet_ne
    have hp_W : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W → ∀ α : Fin 4,
        ContDiffOn ℝ smoothOrder (pderiv4 α f) W := by
      intro f hf α
      have h1 := paramSmooth_pderiv4 hW_open α (paramSmooth_const_tau hf)
      exact h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ (hw : _ ∈ W) => (⟨trivial, hw⟩ : (((0 : ℝ), (0 : ℝ)), _) ∈ Set.univ ×ˢ W)
    have hB_cd : ∀ ρ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => christoffelB4 (jetDoubleNullMetric4 J) w ρ μ ν) W :=
      fun ρ μ ν =>
        (((hp_W (hM_cd ν ρ) μ).add (hp_W (hM_cd μ ρ) ν)).sub (hp_W (hM_cd μ ν) ρ))
    have hGam_cd : ∀ σ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => christoffel4 (jetDoubleNullMetric4 J) w σ μ ν) W :=
      fun σ μ ν =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv_cd σ ρ).mul (hB_cd ρ μ ν))
    have hRiem_cd : ∀ σ ρ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => riemann4 (jetDoubleNullMetric4 J) w σ ρ μ ν) W :=
      fun σ ρ μ ν =>
        ((hp_W (hGam_cd σ ν ρ) μ).sub (hp_W (hGam_cd σ μ ρ) ν)).add
          (ContDiffOn.sum fun lam _ =>
            (((hGam_cd σ μ lam).mul (hGam_cd lam ν ρ)).sub
              ((hGam_cd σ ν lam).mul (hGam_cd lam μ ρ))))
    intro μ ν
    have hRic_W : ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) W :=
      ContDiffOn.sum fun σ _ => hRiem_cd σ μ σ ν
    exact hRic_W.comp contDiff_projH4.contDiffOn hmaps_W
  exact ⟨hsub, hW_open, hmaps_W, hM_cd, hdet_ne, hRic_cd⟩

lemma jetSmoothOnCyl_toStages {U : Set Vec4} {J : DoubleNullJetData4}
    (hJ : JetSmoothOnCyl U J) :
    JetSmoothOnCyl U J.toStage0 ∧
    JetSmoothOnCyl U J.toStage1 ∧
    JetSmoothOnCyl U J.toStage2 ∧
    JetSmoothOnCyl U J.toStage3 ∧
    JetSmoothOnCyl U J.toStage4 := by
  have st : ∀ J' : DoubleNullJetData4,
      ContDiffOn ℝ smoothOrder J'.Ω₀ U →
      ContDiffOn ℝ smoothOrder J'.g22 U →
      ContDiffOn ℝ smoothOrder J'.g23 U →
      ContDiffOn ℝ smoothOrder J'.g33 U →
      ContDiffOn ℝ smoothOrder J'.b12 U →
      ContDiffOn ℝ smoothOrder J'.b13 U →
      ContDiffOn ℝ smoothOrder J'.k22 U →
      ContDiffOn ℝ smoothOrder J'.k23 U →
      ContDiffOn ℝ smoothOrder J'.k33 U →
      ContDiffOn ℝ smoothOrder J'.w1 U →
      ContDiffOn ℝ smoothOrder J'.b22 U →
      ContDiffOn ℝ smoothOrder J'.b23 U →
      ContDiffOn ℝ smoothOrder J'.h22 U →
      ContDiffOn ℝ smoothOrder J'.h23 U →
      ContDiffOn ℝ smoothOrder J'.h33 U →
      ContDiffOn ℝ smoothOrder J'.w2 U →
      ContDiffOn ℝ smoothOrder J'.b32 U →
      ContDiffOn ℝ smoothOrder J'.b33 U →
      ContDiffOn ℝ smoothOrder J'.tau3 U →
      JetSmoothOnCyl U J' :=
    fun _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 k =>
      match k with
      | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
      | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
      | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
      | ⟨15, _⟩ => c15 | ⟨16, _⟩ => c16 | ⟨17, _⟩ => c17 | ⟨18, _⟩ => c18
      | ⟨_ + 19, h⟩ => absurd h (by omega)
  have h0 := hJ 0; have h1 := hJ 1; have h2 := hJ 2; have h3 := hJ 3
  have h4 := hJ 4; have h5 := hJ 5; have h6 := hJ 6; have h7 := hJ 7
  have h8 := hJ 8; have h9 := hJ 9; have h10 := hJ 10; have h11 := hJ 11
  exact ⟨st J.toStage0 h0 h1 h2 h3 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage1 h0 h1 h2 h3 h4 h5 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const,
    st J.toStage2 h0 h1 h2 h3 h4 h5 h6 h7 h8 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage3 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage4 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const⟩


private lemma linStage2MatEntry_linear (g22 g23 g33 dg22 dg23 dg33 : ℝ) (i j : Fin 3) :
    linStage2MatEntry g22 g23 g33 dg22 dg23 dg33 i j =
      dg22 * linStage2MatEntry g22 g23 g33 1 0 0 i j +
      dg23 * linStage2MatEntry g22 g23 g33 0 1 0 i j +
      dg33 * linStage2MatEntry g22 g23 g33 0 0 1 i j := by
  fin_cases i <;> fin_cases j <;> simp only [linStage2MatEntry] <;> ring

lemma linStage2Mat4_shiftPhi4 (τ : ℝ) {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ∀ w, g22 (shiftPhi4 τ w) = g22 w)
    (hg23 : ∀ w, g23 (shiftPhi4 τ w) = g23 w)
    (hg33 : ∀ w, g33 (shiftPhi4 τ w) = g33 w)
    (δg22 δg23 δg33 : Vec4 → ℝ) (i j : Fin 3) (z : Vec4) :
    linStage2Mat4 g22 g23 g33
      (fun w => δg22 (shiftPhi4 τ w))
      (fun w => δg23 (shiftPhi4 τ w))
      (fun w => δg33 (shiftPhi4 τ w)) i j z =
      linStage2Mat4 g22 g23 g33 δg22 δg23 δg33 i j (shiftPhi4 τ z) := by
  unfold linStage2Mat4
  dsimp only
  rw [projH4_shiftPhi4, hg22 (projH4 z), hg23 (projH4 z), hg33 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg22 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg23 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg33 (projH4 z)]

lemma linStage2Mat4_eqOn_of_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    (g22 g23 g33 : Vec4 → ℝ) {a22 a23 a33 b22 b23 b33 : Vec4 → ℝ}
    (h22 : Set.EqOn a22 b22 U) (h23 : Set.EqOn a23 b23 U) (h33 : Set.EqOn a33 b33 U)
    (i j : Fin 3) {z : Vec4} (hz : z ∈ U) :
    linStage2Mat4 g22 g23 g33 a22 a23 a33 i j z =
      linStage2Mat4 g22 g23 g33 b22 b23 b33 i j z := by
  have hp : projH4 z ∈ U := hmaps hz
  have e22 : a22 =ᶠ[𝓝 (projH4 z)] b22 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h22
  have e23 : a23 =ᶠ[𝓝 (projH4 z)] b23 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h23
  have e33 : a33 =ᶠ[𝓝 (projH4 z)] b33 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h33
  unfold linStage2Mat4; dsimp only
  rw [pderiv4_eq_of_eventuallyEq e22 1, pderiv4_eq_of_eventuallyEq e23 1,
      pderiv4_eq_of_eventuallyEq e33 1]

lemma linStage2Mat4_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ContDiffOn ℝ smoothOrder g22 U)
    (hg23 : ContDiffOn ℝ smoothOrder g23 U)
    (hg33 : ContDiffOn ℝ smoothOrder g33 U)
    (hΔ : ∀ w ∈ U, g22 w * g33 w - (g23 w) ^ 2 ≠ 0)
    {G22 G23 G33 : ℝ → Vec4 → ℝ}
    (hG22 : ParamSmoothOnCyl U G22)
    (hG23 : ParamSmoothOnCyl U G23)
    (hG33 : ParamSmoothOnCyl U G33)
    (i j : Fin 3) :
    ParamSmoothOnCyl U (fun τ w => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j w) ∧
    ∀ w ∈ U,
      linStage2Mat4 g22 g23 g33 (avgPhi η G22) (avgPhi η G23) (avgPhi η G33) i j w =
        avgPhi η (fun τ u => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j u) w := by
  have hentry_cd : ∀ c1 c2 c3 : ℝ,
      ContDiffOn ℝ smoothOrder
        (fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) c1 c2 c3 i j) U := by
    intro c1 c2 c3
    have p22 := hg22.comp contDiff_projH4.contDiffOn hmaps
    have p23 := hg23.comp contDiff_projH4.contDiffOn hmaps
    have p33 := hg33.comp contDiff_projH4.contDiffOn hmaps
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) U := contDiffOn_const
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) U := contDiffOn_const
    have hcm2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-2 : ℝ)) U := contDiffOn_const
    have hcm4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-4 : ℝ)) U := contDiffOn_const
    have hcc1 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c1) U := contDiffOn_const
    have hcc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c2) U := contDiffOn_const
    have hcc3 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c3) U := contDiffOn_const
    have pden : ContDiffOn ℝ smoothOrder
        (fun w => 4 * (g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2)) U :=
      hc4.mul ((p22.mul p33).sub (p23.pow 2))
    have hden_ne : ∀ w ∈ U, 4 * (g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2) ≠ 0 :=
      fun w hw => mul_ne_zero (by norm_num) (hΔ _ (hmaps hw))
    fin_cases i <;> fin_cases j <;> dsimp only [linStage2MatEntry, Fin.isValue]
    · exact ((((p22.mul hcc3).add ((hc2.mul p23).mul hcc2)).sub
        ((hc2.mul p33).mul hcc1)).neg).div pden hden_ne
    · exact (((((hcm4.mul p22).mul hcc2).add
        ((hc2.mul p23).mul hcc1))).neg).div pden hden_ne
    · exact ((p22.mul hcc1).neg).div pden hden_ne
    · exact ((((hc2.mul p23).mul hcc3).sub
        (p33.mul hcc2)).neg).div pden hden_ne
    · exact (((p22.neg.mul hcc3).sub (p33.mul hcc1)).neg).div pden hden_ne
    · exact (((p22.neg.mul hcc2).add
        ((hc2.mul p23).mul hcc1)).neg).div pden hden_ne
    · exact ((p33.mul hcc3).neg).div pden hden_ne
    · exact ((((hc2.mul p23).mul hcc3).sub
        ((hc4.mul p33).mul hcc2)).neg).div pden hden_ne
    · exact (((((hcm2.mul p22).mul hcc3).add
        ((hc2.mul p23).mul hcc2)).add
        (p33.mul hcc1)).neg).div pden hden_ne
  let e1 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 1 0 0 i j
  let e2 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 0 1 0 i j
  let e3 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 0 0 1 i j
  have s1 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G22 τ) (projH4 w) * e1 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG22))
      (paramSmooth_const_tau (hentry_cd 1 0 0))
  have s2 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G23 τ) (projH4 w) * e2 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG23))
      (paramSmooth_const_tau (hentry_cd 0 1 0))
  have s3 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G33 τ) (projH4 w) * e3 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG33))
      (paramSmooth_const_tau (hentry_cd 0 0 1))
  have hdecomp : ∀ (a22 a23 a33 : Vec4 → ℝ) (w : Vec4),
      linStage2Mat4 g22 g23 g33 a22 a23 a33 i j w =
        pderiv4 1 a22 (projH4 w) * e1 w +
        pderiv4 1 a23 (projH4 w) * e2 w +
        pderiv4 1 a33 (projH4 w) * e3 w := fun a22 a23 a33 w =>
    linStage2MatEntry_linear _ _ _ _ _ _ i j
  refine ⟨?_, fun w hw => ?_⟩
  · have hfn : (fun q : Pt2 × Vec4 => linStage2Mat4 g22 g23 g33 (G22 q.1.1) (G23 q.1.1) (G33 q.1.1) i j q.2) =
        fun q : Pt2 × Vec4 =>
          pderiv4 1 (G22 q.1.1) (projH4 q.2) * e1 q.2 +
          pderiv4 1 (G23 q.1.1) (projH4 q.2) * e2 q.2 +
          pderiv4 1 (G33 q.1.1) (projH4 q.2) * e3 q.2 := by
      ext q; exact hdecomp _ _ _ q.2
    change ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linStage2Mat4 g22 g23 g33 (G22 q.1.1) (G23 q.1.1) (G33 q.1.1) i j q.2) _
    rw [hfn]
    exact (s1.add s2).add s3
  · have hp : projH4 w ∈ U := hmaps hw
    rw [hdecomp]
    have hfn : (fun τ u => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j u) =
        fun τ u =>
          pderiv4 1 (G22 τ) (projH4 u) * e1 u +
          pderiv4 1 (G23 τ) (projH4 u) * e2 u +
          pderiv4 1 (G33 τ) (projH4 u) * e3 u := by
      ext τ u; exact hdecomp _ _ _ u
    rw [hfn, avgPhi_add hη (s1.add s2) s3 hw, avgPhi_add hη s1 s2 hw,
        pderiv4_avgPhi_eqOn hU hη hG22 1 hp,
        pderiv4_avgPhi_eqOn hU hη hG23 1 hp,
        pderiv4_avgPhi_eqOn hU hη hG33 1 hp]
    have hmul : ∀ (f : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ),
        avgPhi η f (projH4 w) * c w = avgPhi η (fun τ u => f τ (projH4 u) * c u) w := by
      intro f c
      have hc : avgPhi η (fun τ u => f τ (projH4 u) * c u) w =
          avgPhi η (fun τ u => f τ (projH4 u) * c w) w := rfl
      rw [hc, avgPhi_mul_const]; rfl
    rw [hmul (fun τ => pderiv4 1 (G22 τ)) e1,
        hmul (fun τ => pderiv4 1 (G23 τ)) e2,
        hmul (fun τ => pderiv4 1 (G33 τ)) e3]

end TruthMines.SubextremalKerrHorizonGluing
