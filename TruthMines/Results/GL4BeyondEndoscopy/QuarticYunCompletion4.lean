-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.DedekindRelativeTate4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticFieldSignature4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunEntirity4

/-! # Entire symmetric completion of the actual quartic Yun series -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set NumberField InfinitePlace Polynomial
open scoped Classical Topology Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

attribute [local instance] Thesis.assemblyStepLTheory

private theorem gammaReal_analytic4 (s : ℂ) (hs : 0<s.re) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have ha := Complex.differentiable_Gammaℝ_inv.analyticAt s
  have he := ha.inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  change AnalyticAt ℂ (fun t : ℂ => (Complex.Gammaℝ t)⁻¹⁻¹) s at he
  simpa only [inv_inv] using he

private theorem natCpowLinear_analytic4 (d : ℕ) (hd : d≠0) (s k : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => (d:ℂ)^(k*t)) s := by
  have h : Differentiable ℂ (fun t : ℂ => (d:ℂ)^(k*t)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hd)]
    fun_prop
  exact h.analyticAt s

private theorem quarticGamma_analytic4 (r : ℕ) (s : ℂ) (hs : 0<s.re) :
    AnalyticAt ℂ (quarticYunGamma r) s := by
  have h₁ := gammaReal_analytic4 s hs
  have h₂ := gammaReal_analytic4 (s+1) (by simp; linarith)
  have hb : AnalyticAt ℂ (fun z : ℂ => z+1) s :=
    (analyticAt_id : AnalyticAt ℂ id s).add analyticAt_const
  have hc : AnalyticAt ℂ (fun z : ℂ => Complex.Gammaℝ (z+1)) s :=
    h₂.comp (f := fun z : ℂ => z+1) (x := s) hb
  exact (h₁.pow _).mul (hc.pow _)

section Quartic
variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "p" => (Polynomial.map (algebraMap ℤ ℚ) P)
local notation "E₀" => monogenicRationalAlgebra4 P
variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
local notation "r" => quarticRealSignatureR2 (fun i => (a i:ℝ)) (c:ℝ)
local notation "d" => Int.natAbs (NumberField.discr E₀)
local notation "I" => globalYunIndex4 P (quarticMonic4 a c)
local notation "C" => globalYunConductorCorrection4 P (quarticMonic4 a c)

private theorem quarticGammaRelative4 (s : ℂ) :
    tateStandardGamma4 E₀ s =
      (Real.pi:ℂ)^r * tateStandardGamma4 ℚ s * quarticYunGamma r s := by
  let n := nrComplexPlaces E₀
  let m := nrRealPlaces E₀
  have h := InfinitePlace.card_add_two_mul_card_eq_rank E₀
  rw [quarticFieldDegree4 a c] at h
  change m+2*n=4 at h
  have he : m+n=1+(3-n) := by omega
  rw [quarticRealSignatureR2_eq_nrComplexPlaces4 a c,tateStandardGamma4_signature,
    tateStandardGamma4_rat,quarticYunGamma,←Complex.Gammaℝ_mul_Gammaℝ_add_one,mul_pow,mul_pow]
  change Complex.Gammaℝ s^m * ((Real.pi:ℂ)^n *
    (Complex.Gammaℝ s^n * Complex.Gammaℝ (s+1)^n)) = _
  rw [←mul_assoc, mul_comm (Complex.Gammaℝ s^m) ((Real.pi:ℂ)^n),
    mul_assoc,←mul_assoc (Complex.Gammaℝ s^m),←pow_add,he,pow_add,pow_one]
  ring

/-- The relative maximal-order completion on its ordinary
archimedean half-plane. -/
private def relativeCompleted4 (L : ℂ → ℂ) (s : ℂ) : ℂ :=
    (d:ℂ)^(s/2)*quarticYunGamma r s*L s

private theorem relativeCompleted4_analytic (L : ℂ → ℂ) (hL : Differentiable ℂ L) (s : ℂ)
    (hs : 0<s.re) : AnalyticAt ℂ (relativeCompleted4 a c L) s := by
  have hd : d≠0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E₀)
  have hD := natCpowLinear_analytic4 d hd s (1/2)
  have hD' : AnalyticAt ℂ (fun t : ℂ => (d:ℂ)^(t/2)) s := by
    convert hD using 1
    ext t
    congr 1
    ring
  exact (hD'.mul (quarticGamma_analytic4 r s hs)).mul (hL.analyticAt s)

private theorem relativeCompleted4_cross (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEq : ∀ s : ℂ, 1<s.re → L s=dedekindZeta E₀ s/riemannZeta s)
    (s : ℂ) (hs : 0<s.re) (hs1 : s≠1) :
    tateCompletedDedekind4 E₀ s =
      (Real.pi:ℂ)^r * relativeCompleted4 a c L s * tateCompletedDedekind4 ℚ s := by
  unfold tateCompletedDedekind4 relativeCompleted4
  rw [Z_standard_eq_gamma_mul_L4 E₀ hs,Z_standard_eq_gamma_mul_L4 ℚ hs,
    quarticGammaRelative4 a c,NumberField.discr_rat,Int.natAbs_one,Nat.cast_one,Complex.one_cpow,one_mul,
    ←relativeDedekind4_cross_eq E₀ L hL hEq s hs1]
  ring

private theorem relativeCompleted4_reflect (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEq : ∀ s : ℂ, 1<s.re → L s=dedekindZeta E₀ s/riemannZeta s)
    (s : ℂ) (hs0 : 0<s.re) (hs1 : s.re<1) :
    relativeCompleted4 a c L s=relativeCompleted4 a c L (1-s) := by
  let f := relativeCompleted4 a c L
  have hA := relativeCompleted4_analytic a c L hL s hs0
  have hB := relativeCompleted4_analytic a c L hL (1-s) (by simp; linarith)
  have hB' : AnalyticAt ℂ (fun z : ℂ => f (1-z)) s :=
    hB.comp (analyticAt_const.sub analyticAt_id)
  have hloc : f =ᶠ[𝓝[≠] s] (fun z => f (1-z)) := by
    have hl : ∀ᶠ z in 𝓝[≠] s, 0<z.re :=
      eventually_nhdsWithin_of_eventually_nhds
        (Complex.continuous_re.continuousAt.eventually_const_lt hs0)
    have hu : ∀ᶠ z in 𝓝[≠] s, z.re<1 :=
      eventually_nhdsWithin_of_eventually_nhds
        (Complex.continuous_re.continuousAt.eventually_lt_const hs1)
    filter_upwards [hl,hu,trivialRatL_eventually_ne_zero4 s] with z hz0 hz1 hzQ
    have hz0' : z≠0 := by intro h; rw [h] at hz0; simp at hz0
    have hz1' : z≠1 := by intro h; rw [h] at hz1; simp at hz1
    have h1z : 0<(1-z).re := by simp; linarith
    have h1z' : 1-z≠1 := by intro h; apply hz0'; linear_combination -h
    have he := tateCompletedDedekind4_reflect E₀ z hz0' hz1'
    rw [relativeCompleted4_cross a c L hL hEq z hz0 hz1',
      relativeCompleted4_cross a c L hL hEq (1-z) h1z h1z',
      ←tateCompletedDedekind4_reflect ℚ z hz0' hz1'] at he
    have hQ : tateCompletedDedekind4 ℚ z≠0 := by
      rw [tateCompletedDedekind4,Z_standard_eq_gamma_mul_L4 ℚ hz0,
        tateStandardGamma4_rat,NumberField.discr_rat,Int.natAbs_one,Nat.cast_one,Complex.one_cpow,one_mul]
      exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz0) hzQ
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (mul_right_cancel₀ hQ he)
  exact mero_eval hA.meromorphicNFAt hB'.meromorphicNFAt hloc

private theorem completedQuarticYunL_factor4 (L : ℂ → ℂ) (s : ℂ) :
    completedQuarticYunL a c (fun z => C z*L z) s =
      (I:ℂ)^s*C s*relativeCompleted4 a c L s := by
  have hD : |quarticDiscPoly (fun i => (a i:ℝ)) (c:ℝ)| =
      (I:ℝ)^2*(d:ℝ) := by
    rw [quarticFieldDiscriminant4_real a c,abs_mul,abs_of_nonneg (sq_nonneg _),
      ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  unfold completedQuarticYunL relativeCompleted4
  rw [hD,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (Nat.cast_nonneg d),
    Complex.ofReal_pow,Complex.ofReal_natCast,←Complex.natCast_cpow_natCast_mul]
  push_cast
  rw [show (2:ℂ)*(s/2)=s by ring]
  ring

private theorem yunCompletion_positive_analytic4 (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (s : ℂ) (hs : 0<s.re) :
    AnalyticAt ℂ (completedQuarticYunL a c (fun z => C z*L z)) s := by
  have he : completedQuarticYunL a c (fun z => C z*L z) =
      fun z => (I:ℂ)^z*C z*relativeCompleted4 a c L z :=
    funext (completedQuarticYunL_factor4 a c L)
  rw [he]
  have hC := (globalYunConductorCorrection4_differentiable P (quarticMonic4 a c)).analyticAt s
  have hI := natCpowLinear_analytic4 I (globalYunIndex4_pos P (quarticMonic4 a c)).ne' s 1
  have hI' : AnalyticAt ℂ (fun z : ℂ => (I:ℂ)^z) s := by simpa only [one_mul] using hI
  exact (hI'.mul hC).mul (relativeCompleted4_analytic a c L hL s hs)

private theorem yunCompletion_strip_reflect4 (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hEq : ∀ s : ℂ, 1<s.re → L s=dedekindZeta E₀ s/riemannZeta s)
    (s : ℂ) (hs0 : 0<s.re) (hs1 : s.re<1) :
    completedQuarticYunL a c (fun z => C z*L z) s =
      completedQuarticYunL a c (fun z => C z*L z) (1-s) := by
  rw [completedQuarticYunL_factor4,completedQuarticYunL_factor4,
    globalYunConductorCorrection4_functional P (quarticMonic4 a c) s,
    relativeCompleted4_reflect a c L hL hEq s hs0 hs1,←mul_assoc ((I:ℂ)^s),
    ←Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (globalYunIndex4_pos P (quarticMonic4 a c)).ne')]
  rw [show s+(1-2*s)=1-s by ring]

private theorem patchEntireReflection4 (f : ℂ → ℂ)
    (ha : ∀ s : ℂ, 0<s.re → AnalyticAt ℂ f s)
    (he : ∀ s : ℂ, 0<s.re → s.re<1 → f s=f (1-s)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 0<s.re → F s=f s) ∧ (∀ s : ℂ, F s=F (1-s)) := by
  let F : ℂ → ℂ := fun s => if 0<s.re then f s else f (1-s)
  refine ⟨F,fun s => ?_,fun s hs => ite_eq_left hs,fun s => ?_⟩
  · by_cases hs : 0<s.re
    · have hloc : F =ᶠ[𝓝 s] f := by
        filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hs] with z hz
        exact ite_eq_left hz
      exact (ha s hs).differentiableAt.congr_of_eventuallyEq hloc
    · have hs' : s.re<1 := by linarith
      have ht : 0<(1-s).re := by simp; linarith
      have hloc : F =ᶠ[𝓝 s] (fun z => f (1-z)) := by
        filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const hs'] with z hz
        dsimp [F]
        split_ifs with hp
        · exact he z hp hz
        · rfl
      exact ((ha (1-s) ht).comp (analyticAt_const.sub analyticAt_id)).differentiableAt.congr_of_eventuallyEq hloc
  · by_cases hs : 0<s.re
    · by_cases ht : 0<(1-s).re
      · change (if 0<s.re then f s else f (1-s))=(if 0<(1-s).re then f (1-s) else f (1-(1-s)))
        rw [ite_eq_left hs,ite_eq_left ht]
        exact he s hs (by simp at ht; linarith)
      · simp only [F,ite_eq_left hs,ite_eq_right ht,sub_sub_cancel]
    · have ht : 0<(1-s).re := by simp; linarith
      simp only [F,ite_eq_right hs,ite_eq_left ht]

/-- The entire genuine reduced quartic ideal series has an entire
completion obeying the exact frozen functional equation. -/
theorem quarticYunEntireCompletion4 :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∀ s : ℂ, 0<s.re → Λ s=completedQuarticYunL a c L s) ∧
        (∀ s : ℂ, Λ s=Λ (1-s))) ∧
      (∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ => (quarticReducedCoeffZ a c (m+1):ℂ) /
        ((m+1:ℕ):ℂ)^s) (L s)) := by
  obtain ⟨L,hL,hEq⟩ := quarticRelativeZeta4 E₀ (quarticFieldDegree4 a c)
  refine ⟨fun z => C z*L z,(globalYunConductorCorrection4_differentiable P (quarticMonic4 a c)).mul hL,
    patchEntireReflection4 _ (yunCompletion_positive_analytic4 a c L hL)
      (yunCompletion_strip_reflect4 a c L hL hEq),?_⟩
  intro s hs
  change HasSum _ (C s*L s)
  rw [hEq s hs]
  exact quarticYunReduced4_hasSum a c hs

end Quartic
end TruthMines.Results.GL4BeyondEndoscopy
