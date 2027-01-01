-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticArtinDivisibility
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaStripBounds
public import TruthMines.Core.NumberTheory.Arith.Thesis.Continuation

/-! # Explicit horizontal-sequence bounds for genuine Hecke L-functions

For the Gaussian AFE contour it suffices to use horizontal heights at
which exp(it) = -1. A genuine positive idèle of module e and trivial
character makes both centered Tate Mellin denominators uniformly
bounded below, including the entire line Re(s)=1.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set Filter MeasureTheory
open scoped Classical Topology BigOperators
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Thesis

namespace TruthMines.Results.GL4BeyondEndoscopy
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE (exists_gamma_strip_exp_bounds)

section TateBound
variable (K : Type) [Field K] [NumberField K]
open Idele Tate

/-- Heights with phase -1 avoid the artificial finite-difference poles. -/
def quarticHorizontalPhase4 (s : ℂ) : Prop := Complex.exp ((s.im:ℂ)*Complex.I) = -1

private theorem exp_neg_of_horizontal4 (s : ℂ) (h : quarticHorizontalPhase4 s) :
    Complex.exp (-s)=-(Real.exp (-s.re):ℂ) := by
  have he : Complex.exp s = -(Real.exp s.re:ℂ) := by
    rw [←Complex.re_add_im s,Complex.exp_add,←Complex.ofReal_exp,h,mul_neg_one]
    simp
  rw [Complex.exp_neg,he,inv_neg,←Complex.ofReal_inv,←Real.exp_neg]

private theorem horizontalPhase4_sub_one (s : ℂ) (h : quarticHorizontalPhase4 s) :
    quarticHorizontalPhase4 (s-1) := by
  unfold quarticHorizontalPhase4 at *
  rwa [Complex.sub_im,Complex.one_im,sub_zero]

private theorem zetaTwist_radialInverse4 (ψ : Hecke K) (a : Idele K)
    (ha : moduleCharacter a=Real.exp 1) (hψ : ψ a=1) (s : ℂ) :
    ψ.zetaTwist s a⁻¹=Complex.exp (-s) := by
  rw [Hecke.zetaTwist_apply,map_inv,hψ,inv_one,map_inv,ha]
  rw [←Real.exp_neg,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
  norm_num

private theorem delta_horizontal4 (ψ : Hecke K) (a : Idele K)
    (ha : moduleCharacter a=Real.exp 1) (hψ : ψ a=1) (s : ℂ)
    (h : quarticHorizontalPhase4 s) :
    delta ψ a s = ((1+Real.exp (-s.re):ℝ):ℂ) := by
  rw [delta,zetaTwist_radialInverse4 K ψ a ha hψ,exp_neg_of_horizontal4 s h]
  push_cast
  ring

/-- Uniform bound for the actual centered Tate integral on a positive
horizontal sequence; the test and the idèle are kept fixed. -/
theorem exists_Z_horizontal_bound4 (ψ : Hecke K) (a b : ℝ) (_hab : a≤b) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, a≤s.re → s.re≤b → quarticHorizontalPhase4 s →
      ‖Z ψ.standard ψ s‖≤C := by
  obtain ⟨u,hu,hψu⟩ := Tate.exists_exp ψ 1
  have hu' : moduleCharacter u≠1 := by rw [hu]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  let f := thetaStar ψ.standard
  let g := thetaStar (Thesis.hat ψ.standard)
  have hp : ZetaPair f g := ψ.test_standard.zetaPair
  obtain ⟨x,y,hpair⟩ := hp.pair
  let fc := centered f u
  let gc := centered g u⁻¹
  have hpc : Pair fc gc 0 0 := hpair.centered u
  have hfc : Regular fc := hp.left.centered u
  have hgc : Regular gc := hp.right.centered u⁻¹
  have hI (s : ℂ) := hpc.center_integrable ψ hfc hgc s
  let C := (∫ t, ‖twist fc ψ (a:ℂ) t‖ ∂classSlice K)+(∫ t, ‖twist fc ψ (b:ℂ) t‖ ∂classSlice K)+1
  have hCa : 0≤∫ t, ‖twist fc ψ (a:ℂ) t‖ ∂classSlice K := integral_nonneg fun _=>norm_nonneg _
  have hCb : 0≤∫ t, ‖twist fc ψ (b:ℂ) t‖ ∂classSlice K := integral_nonneg fun _=>norm_nonneg _
  refine ⟨C,by dsimp [C]; linarith,fun s hs₁ hs₂ hs=>?_⟩
  have hN (t : Idele K) : ‖twist fc ψ s t‖ ≤
      ‖twist fc ψ (a:ℂ) t‖+‖twist fc ψ (b:ℂ) t‖ := by
    simp only [twist,norm_mul,Hecke.norm_zetaTwist,Complex.ofReal_re,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (moduleCharacter t) with h|h
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (moduleCharacter_pos t).le _)
        (Real.rpow_le_rpow_of_exponent_le h hs₂)
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (moduleCharacter_pos t) h hs₁)
        (Real.rpow_nonneg (moduleCharacter_pos t).le _)
  have hnum : ‖zeta fc ψ s‖≤C := by
    unfold zeta
    refine (norm_integral_le_integral_norm _).trans ?_
    have h := integral_mono (hI s).norm ((hI (a:ℂ)).norm.add (hI (b:ℂ)).norm) hN
    simp only [Pi.add_apply] at h
    rw [integral_add (hI (a:ℂ)).norm (hI (b:ℂ)).norm] at h
    exact h.trans (by dsimp [C]; linarith)
  have hd1 := delta_horizontal4 K ψ u hu hψu s hs
  have hd2 := delta_horizontal4 K ψ u hu hψu (s-1) (horizontalPhase4_sub_one s hs)
  have hden : 1≤‖denom ψ u s‖ := by
    rw [denom,hd1,hd2,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.exp_pos (-s.re),Real.exp_pos (-(s-1).re)]
  have hd0 : denom ψ u s≠0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hden))
  have hraw : Z ψ.standard ψ s=raw f ψ u s := by
    exact mero_eval (Z_nf ψ.standard ψ (mem_univ s))
      ((hp.center_analytic ψ u s).div (denom_analytic ..) hd0).meromorphicNFAt
      (hp.completed_eq_raw ψ hu' s)
  rw [hraw,raw,Pi.div_apply,norm_div]
  exact (div_le_self (norm_nonneg _) hden).trans hnum

end TateBound

/-- Exponential reciprocal Γ_R bound on every positive strip; the
polynomial part of the established Gamma bound is absorbed by exp. -/
theorem exists_invGammaR_strip_bound4 (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, a≤s.re → s.re≤b →
      ‖(Complex.Gammaℝ s)⁻¹‖≤C*Real.exp (M*|s.im|) := by
  obtain ⟨C₁,C₂,M,hC₁,hC₂,hM,hΓ⟩ := exists_gamma_strip_exp_bounds
    (a := a/2) (b := b/2) (by linarith) (by linarith)
  let B := Real.pi^(b/2)*C₁⁻¹
  let N := M+Real.pi/2
  refine ⟨B,N,by dsimp [B]; positivity,by dsimp [N]; positivity,fun s hs₁ hs₂=>?_⟩
  have ht : 0≤|s.im|/2 := by positivity
  have hlow := (hΓ (s/2) (by simp; linarith) (by simp; linarith)).1
  have him : |(s/2).im|=|s.im|/2 := by simp [abs_div]
  rw [him] at hlow
  have hL : 0<C₁*(1+|s.im|/2)^(-M)*Real.exp (-(Real.pi/2)*(|s.im|/2)) := by positivity
  have hInv := (inv_le_inv₀ (lt_of_lt_of_le hL hlow) hL).mpr hlow
  have hLog := Real.log_le_sub_one_of_pos (by positivity : 0<1+|s.im|/2)
  have hExp : (1+|s.im|/2)^M ≤ Real.exp (M*(|s.im|/2)) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hLog hM]
  have hInv' : ‖Complex.Gamma (s/2)‖⁻¹≤C₁⁻¹*Real.exp (N*|s.im|) := by
    apply hInv.trans
    rw [mul_inv,mul_inv,Real.rpow_neg (by positivity),inv_inv,←Real.exp_neg]
    calc
      _ = C₁⁻¹*((1+|s.im|/2)^M*Real.exp ((Real.pi/2)*(|s.im|/2))) := by ring_nf
      _ ≤ C₁⁻¹*(Real.exp (M*(|s.im|/2))*Real.exp ((Real.pi/2)*(|s.im|/2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)) (inv_nonneg.mpr hC₁.le)
      _ ≤ _ := by
        rw [←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hC₁.le)
        apply Real.exp_le_exp.mpr
        dsimp [N]
        nlinarith [abs_nonneg s.im,Real.pi_pos]
  rw [Complex.Gammaℝ_def,norm_inv,norm_mul,mul_inv,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    ←Real.rpow_neg Real.pi_pos.le]
  have he : -(-s/2).re=s.re/2 := by simp; ring
  rw [he]
  have hp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) (show s.re/2≤b/2 by linarith)
  exact (mul_le_mul hp hInv' (inv_nonneg.mpr (norm_nonneg _)) (Real.rpow_nonneg Real.pi_pos.le _)).trans_eq (by dsimp [B]; ring)

/-- Bound the genuine product of all reciprocal archimedean factors. -/
theorem exists_heckeInvArch_strip_bound4 {K : Type} [Field K] [NumberField K]
    (ψ : Hecke K) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, a≤s.re → s.re≤b →
      ‖ψ.invArch s‖≤C*Real.exp (M*|s.im|) := by
  obtain ⟨C,M,hC,hM,h⟩ := exists_invGammaR_strip_bound4 a (b+1) ha (by linarith)
  let D := max C (Real.pi⁻¹*C^2)
  let n := Fintype.card (InfinitePlace K)
  have hD : 0<D := hC.trans_le (le_max_left _ _)
  refine ⟨D^n,2*M*(n:ℝ),by positivity,by positivity,fun s hs₁ hs₂=>?_⟩
  have h₀ := h s hs₁ (by linarith)
  have h₁ := h (s+1) (by simp; linarith) (by simp; linarith)
  simp only [Complex.add_im,Complex.one_im,add_zero] at h₁
  have hE : Real.exp (M*|s.im|)≤Real.exp (2*M*|s.im|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im])
  have hfactor (w : InfinitePlace K) : ‖(ψ.gammaFactor w s)⁻¹‖≤D*Real.exp (2*M*|s.im|) := by
    unfold Hecke.gammaFactor
    split
    · rcases ψ.parityBit_small w with hpar|hpar
      · simpa [hpar] using h₀.trans (mul_le_mul (le_max_left _ _) hE (Real.exp_nonneg _) hD.le)
      · simpa [hpar] using h₁.trans (mul_le_mul (le_max_left _ _) hE (Real.exp_nonneg _) hD.le)
    · rw [←Complex.Gammaℝ_mul_Gammaℝ_add_one,mul_inv,mul_inv,norm_mul,norm_mul,norm_inv,
        Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
      calc
        _ ≤ Real.pi⁻¹*((C*Real.exp (M*|s.im|))*(C*Real.exp (M*|s.im|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h₀ h₁ (norm_nonneg _) (by positivity)) (by positivity)
        _ = (Real.pi⁻¹*C^2)*(Real.exp (M*|s.im|)*Real.exp (M*|s.im|)) := by ring
        _ = (Real.pi⁻¹*C^2)*Real.exp (2*M*|s.im|) := by rw [←Real.exp_add]; congr 2; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  unfold Hecke.invArch
  rw [norm_prod]
  calc
    _ ≤ ∏ _ : InfinitePlace K,D*Real.exp (2*M*|s.im|) :=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun w _=>hfactor w)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,mul_pow,←Real.exp_nat_mul]
      congr 1
      congr 1
      ring

/-- Actual finite-order Hecke series on the chosen horizontal sequence. -/
theorem exists_heckeL_horizontal_bound4 {K : Type} [Field K] [NumberField K]
    (ψ : Hecke K) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, a≤s.re → s.re≤b → quarticHorizontalPhase4 s →
      ‖ψ.L ∅ s‖≤C*Real.exp (M*|s.im|) := by
  obtain ⟨C₀,hC₀,h₀⟩ := exists_Z_horizontal_bound4 K ψ a b hab
  obtain ⟨C₁,M,hC₁,hM,h₁⟩ := exists_heckeInvArch_strip_bound4 ψ a b ha hab
  refine ⟨C₁*C₀,M,by positivity,hM,fun s hs₁ hs₂ hs=>?_⟩
  rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne (ha.trans_le hs₁)),norm_mul]
  exact (mul_le_mul (h₁ s hs₁ hs₂) (h₀ s hs₁ hs₂ hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end TruthMines.Results.GL4BeyondEndoscopy
