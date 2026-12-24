module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.SiegelRegion
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.PoleFreeLogDerivativeBound
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.SmoothedPerron
import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The classical Siegel–Walfisz theorem

This proof uses the classical Dirichlet zero-free region, Siegel's
ineffective bound, and a finite-height smoothed Perron rectangle. The
exponential decay rate is absolute; only the prefactor depends on the
conductor-range exponent.

Reference: A. Strömbergsson, *Analytic Number Theory*,
[Theorem 16.4](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=239).
The existing formal theorem `siegel_walfisz` in
PrimeProgressions/BombieriVinogradov already implies the result below
(by choosing, for example, its exponent constant to be one). No numerical
improvement is claimed. That proof rests on the established critical-line
theorem on main. Neither its module nor the critical-line module is
imported here; this independent classical proof uses the finite-height
Perron estimate and the genuine classical Siegel zero-free region.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology Set Finset Metric DirichletCharacter
open scoped Classical

private theorem sw_large_parameter_bounds {A u q α c : ℝ}
    (hA : 0 ≤ A) (hu : 1 ≤ u) (hq : 1 ≤ q) (hqmax : q ≤ (u^2)^A)
    (hα : 0 < α) (hc : 0 < c) (huA : (4*A)^2 ≤ u) (huc : (4*α/c)^2 ≤ u) :
    Real.log q ≤ u ∧ 2*α/u ≤ c*q^(-(1/(4*(A+1)):ℝ)) := by
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqu := Real.sq_sqrt hu0.le
  have hAroot : 4*A ≤ Real.sqrt u := Real.le_sqrt_of_sq_le huA
  have hlogu : Real.log u ≤ 2*Real.sqrt u := by
    have hh := Real.log_le_sub_one_of_pos hsq
    have he : Real.log u = 2*Real.log (Real.sqrt u) := by
      rw [←hsqu,Real.log_pow]
      norm_num
    rw [he]
    linarith
  constructor
  · calc Real.log q ≤ Real.log ((u^2)^A) := Real.log_le_log hq0 hqmax
      _ = (2*A)*Real.log u := by rw [Real.log_rpow (by positivity),Real.log_pow]; push_cast; ring
      _ ≤ (2*A)*(2*Real.sqrt u) := mul_le_mul_of_nonneg_left hlogu (by positivity)
      _ = (4*A)*Real.sqrt u := by ring
      _ ≤ Real.sqrt u*Real.sqrt u := mul_le_mul_of_nonneg_right hAroot hsq.le
      _ = _ := by nlinarith only [hsqu]
  · let e := 1/(4*(A+1))
    have he : 0 < e := by dsimp [e]; positivity
    have hexp : 2*A*e ≤ 1/2 := by
      have hh : 2*A*e = A/(2*(A+1)) := by dsimp [e]; field_simp; ring
      rw [hh]
      exact (div_le_iff₀ (by positivity : 0<2*(A+1))).mpr (by linarith)
    have hpow : q^e ≤ Real.sqrt u := calc
      _ ≤ ((u^2)^A)^e := Real.rpow_le_rpow hq0.le hqmax he.le
      _ = u^(2*A*e) := by
        rw [show u^2=u^(2:ℝ) from (Real.rpow_natCast u 2).symm,
          ←Real.rpow_mul hu0.le,←Real.rpow_mul hu0.le]
      _ ≤ u^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hu hexp
      _ = _ := (Real.sqrt_eq_rpow u).symm
    have hinv : (Real.sqrt u)⁻¹ ≤ q^(-e) := by
      rw [Real.rpow_neg hq0.le]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq0 e) hpow
    have hcroot : 4*α/c ≤ Real.sqrt u := Real.le_sqrt_of_sq_le huc
    have hcroot' : 4*α ≤ c*Real.sqrt u := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp hcroot
    have hcross : 4*α/u ≤ c/Real.sqrt u := by
      apply (div_le_div_iff₀ hu0 hsq).2
      calc _ ≤ c*Real.sqrt u*Real.sqrt u := mul_le_mul_of_nonneg_right hcroot' hsq.le
        _ = c*(Real.sqrt u)^2 := by ring
        _ = _ := by rw [hsqu]
    calc 2*α/u ≤ 4*α/u := div_le_div_of_nonneg_right (by linarith) hu0.le
      _ ≤ c/Real.sqrt u := hcross
      _ = c*(Real.sqrt u)⁻¹ := div_eq_mul_inv _ _
      _ ≤ c*q^(-e) := mul_le_mul_of_nonneg_left hinv hc.le

private theorem sw_rectangle_nonzero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {d c e α u : ℝ} (hα : 0 < α) (hαd : α ≤ d/64)
    (hu : 1 ≤ u) (hlogq : Real.log q ≤ u)
    (hgap : 2*α/u ≤ c*(q:ℝ)^(-e))
    (hzero : ∀ w : ℂ, 1-min (d/Real.log ((q:ℝ)*(|w.im|+2))) (c*(q:ℝ)^(-e)) ≤ w.re →
      poleFreeLFunction χ w ≠ 0)
    {s : ℂ} (hsre : 1-2*α/u ≤ s.re) (hsim : |s.im| ≤ Real.exp (8*u)+2) :
    poleFreeLFunction χ s ≠ 0 := by
  have hu0 : 0 < u := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hT1 : 1 ≤ Real.exp (8*u) := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hL : 0 < Real.log ((q:ℝ)*(|s.im|+2)) := Real.log_pos (by
    calc (1:ℝ) < |s.im|+2 := by linarith [abs_nonneg s.im]
      _ ≤ (q:ℝ)*(|s.im|+2) := le_mul_of_one_le_left (by positivity) hq)
  have hlogt : Real.log (|s.im|+2) ≤ 12*u := by
    calc _ ≤ Real.log (5*Real.exp (8*u)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 5+8*u := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(5:ℝ))]
  have hlog : Real.log ((q:ℝ)*(|s.im|+2)) ≤ 13*u := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have hband : 2*α/u ≤ d/Real.log ((q:ℝ)*(|s.im|+2)) := by
    apply (div_le_div_iff₀ hu0 hL).mpr
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤2*α by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 26*α≤d by linarith) hu0.le]
  exact hzero s (by
    have hm := le_min hband hgap
    linarith)

private noncomputable def swPerronConstant (α : ℝ) : ℝ :=
  144*Real.exp 1*(720/α^2) + 72*8*60*14*Real.exp 1 + 64*Real.exp 1*(720/α^2)

set_option maxHeartbeats 800000 in
private theorem sw_twist_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x u α d c e : ℝ} (hx : 2 ≤ x) (hu : 1 ≤ u) (hu2 : u^2=Real.log x)
    (hα : 0 < α) (hα8 : α ≤ 1/8) (hαd : α ≤ d/64)
    (hlogq : Real.log q ≤ u) (hgap : 2*α/u ≤ c*(q:ℝ)^(-e))
    (hzero : ∀ s : ℂ, 1-min (d/Real.log ((q:ℝ)*(|s.im|+2))) (c*(q:ℝ)^(-e)) ≤ s.re →
      poleFreeLFunction χ s ≠ 0) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) -
      (if χ=1 then (x:ℂ) else 0)‖ ≤
      (swPerronConstant α+5)*x*u^5*Real.exp (-α*u/4) := by
  let δ := α/u
  let σ := 1-δ
  let b := 1+1/u^2
  let η := 1/u^2
  let T := Real.exp (8*u)
  let h := x*Real.exp (-α*u/4)
  let M := (720/α^2)*u^3
  let D : ℂ → ℂ := fun s => -logDeriv (poleFreeLFunction χ) s
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ8 : δ ≤ 1/8 := (div_le_iff₀ hu0).mpr (by linarith [hu,hα8])
  have hσ : 1/2 ≤ σ := by dsimp [σ]; linarith
  have hσ1 : σ ≤ 1 := by dsimp [σ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by positivity : 0<u^2)).mpr (one_le_pow₀ hu)
  have hb1 : 1 < b := by change 1 < 1+η; linarith
  have hb2 : b ≤ 2 := by change 1+η ≤ 2; linarith
  have hσb : σ ≤ b := by linarith
  have hT : 1 ≤ T := by dsimp [T]; rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hT0 : 0 < T := by linarith
  have hE : 0 < Real.exp (-α*u/4) := Real.exp_pos _
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh1 : 1 ≤ h := by
    have hex : h = Real.exp (u^2-α*u/4) := by
      dsimp [h]
      rw [sub_eq_add_neg,Real.exp_add,hu2,Real.exp_log hx0]
      congr 2
      ring
    rw [hex]
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ u*(u-α/4) := mul_nonneg hu0.le (by linarith)
    nlinarith only [hpos]
  have hhx : h ≤ x := by
    dsimp [h]
    apply mul_le_of_le_one_right hx0.le
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hα.le hu0.le])
  have hRectNZ (s : ℂ) (hsre : 1-2*δ≤s.re) (hsim : |s.im|≤T+2) :
      poleFreeLFunction χ s ≠ 0 :=
    sw_rectangle_nonzero χ hα hαd hu hlogq hgap hzero (s := s) (by simpa only [δ, mul_div_assoc] using hsre) hsim
  have hDAt (s : ℂ) (hs : poleFreeLFunction χ s ≠ 0) : DifferentiableAt ℂ D s := by
    have hf := differentiable_poleFreeLFunction χ
    have hder : DifferentiableOn ℂ (deriv (poleFreeLFunction χ)) univ :=
      hf.differentiableOn.deriv isOpen_univ
    exact (((hder s (mem_univ _)).differentiableAt (isOpen_univ.mem_nhds (mem_univ _))).div
      (hf s) hs).neg
  have hDright : DifferentiableOn ℂ D {s | b≤s.re ∧ s.re≤2} := by
    intro s hs
    exact (hDAt s (poleFreeLFunction_ne_zero_of_one_le_re χ (by linarith [hs.1]))).differentiableWithinAt
  have hDrect : DifferentiableOn ℂ D {s | σ≤s.re ∧ s.re≤b ∧ |s.im|≤T} := by
    intro s hs
    exact (hDAt s (hRectNZ s (by dsimp [σ] at hs; linarith [hs.1])
      (by linarith [hs.2.2]))).differentiableWithinAt
  have hcenter_dist (s : ℂ) (hs : s.re ≤ 2) :
      ‖s-(2+s.im*I)‖ = 2-s.re := by
    have h : s-(2+s.im*I) = ((s.re-2:ℝ):ℂ) := by apply Complex.ext <;> simp
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  have hRight (s : ℂ) (hsb : b≤s.re) (hs2 : s.re≤2) :
      ‖D s‖ ≤ (60*u^4)*(1+Real.log q+Real.log (|s.im|+2)) := by
    have hdisk (w : ℂ) (hw : w ∈ ball (2+s.im*I) 1) :
        poleFreeLFunction χ w ≠ 0 := by
      have hh := (Complex.abs_re_le_norm (w-(2+s.im*I))).trans_lt (mem_ball_iff_norm.mp hw)
      have he : (2+s.im*I:ℂ).re = 2 := by simp
      rw [Complex.sub_re,he,abs_lt] at hh
      exact poleFreeLFunction_ne_zero_of_one_le_re χ (by linarith)
    have hd := norm_logDeriv_poleFreeLFunction_le_of_disc_nonzero χ
      (R := 1) (δ := η) (by norm_num) hη hdisk (by rw [hcenter_dist s hs2]; change 1+η≤s.re at hsb; linarith)
    calc ‖D s‖ = ‖logDeriv (poleFreeLFunction χ) s‖ := norm_neg _
      _ ≤ _ := hd
      _ = _ := by dsimp [η]; field_simp
  have hRect (s : ℂ) (hsσ : σ≤s.re) (hsb : s.re≤b) (hsT : |s.im|≤T) : ‖D s‖≤M := by
    have hR : 1+2*δ ≤ 3/2 := by linarith
    have hdisk (w : ℂ) (hw : w ∈ ball (2+s.im*I) (1+2*δ)) :
        poleFreeLFunction χ w ≠ 0 := by
      have hn := mem_ball_iff_norm.mp hw
      have he : (2+s.im*I:ℂ).re = 2 := by simp
      have hei : (2+s.im*I:ℂ).im = s.im := by simp
      have hre := (Complex.abs_re_le_norm (w-(2+s.im*I))).trans_lt hn
      rw [Complex.sub_re,he,abs_lt] at hre
      have him := (Complex.abs_im_le_norm (w-(2+s.im*I))).trans_lt hn
      rw [Complex.sub_im,hei] at him
      have htri : |w.im|≤|w.im-s.im|+|s.im| := by
        simpa only [sub_add_cancel] using abs_add_le (w.im-s.im) s.im
      exact hRectNZ w (by linarith [hre.1]) (by linarith)
    have hd := norm_logDeriv_poleFreeLFunction_le_of_disc_nonzero χ
      (R := 1+2*δ) hR hδ hdisk (by
        rw [hcenter_dist s (hsb.trans hb2)]
        change 1-δ≤s.re at hsσ
        linarith)
    have hlt : Real.log (|s.im|+2) ≤ 10*u := by
      calc _ ≤ Real.log (3*T) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 3+8*u := by dsimp [T]; rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
    calc ‖D s‖ = ‖logDeriv (poleFreeLFunction χ) s‖ := norm_neg _
      _ ≤ _ := hd
      _ ≤ 60*(12*u)/δ^2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = M := by dsimp [δ,M]; field_simp; ring
  let a : ℕ → ℂ := fun n => χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
  let ε : ℂ := if χ=1 then 1 else 0
  have ha0 : a 0=0 := by simp [a]
  have hasum : LSeriesSummable a 2 := LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  have hmain := norm_tsum_smoothed_sub_le_finite (a := a) (D := D) (ε := ε)
    ha0 hasum (fun s hs => lseries_twist_eq χ (by linarith))
    (show 1≤x by linarith) hh1 hhx hσ hσb hb2 hT hη hη1
    (show 0≤60*u^4 by positivity) (show 0≤1+Real.log q by positivity)
    (show 0≤M by dsimp [M]; positivity) hDright hDrect hRight hRect
  -- Convert the finite contour estimate to the desired uniform error.
  have hxσ : x^σ=x*Real.exp (-α*u) := by
    rw [Real.rpow_def_of_pos hx0,show Real.log x*σ=Real.log x+(-α*u) by
      dsimp [σ,δ]; rw [←hu2]; field_simp; ring,
      Real.exp_add,Real.exp_log hx0]
  have hpowL : (2*x)^σ ≤ 2*x*Real.exp (-α*u) := by
    rw [Real.mul_rpow (by norm_num) hx0.le,hxσ]
    have hh : (2:ℝ)^σ ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hσ1
    calc _ ≤ 2*(x*Real.exp (-α*u)) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hxη : x^η = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx0,←hu2]
    dsimp [η]
    field_simp
  have hpowη : (4*x)^η ≤ 4*Real.exp 1 := by
    rw [Real.mul_rpow (by norm_num) hx0.le,hxη]
    exact mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hη1) (by positivity)
  have hxb : x^(b+1)=x^2*Real.exp 1 := by
    rw [show b+1=2+η by dsimp [b,η]; ring,Real.rpow_add hx0,hxη]
    norm_num
  have hpowR : (2*x)^(b+1) ≤ 8*x^2*Real.exp 1 := by
    rw [Real.mul_rpow (by norm_num) hx0.le,hxb]
    have hh : (2:ℝ)^(b+1) ≤ 8 := by
      calc _ ≤ (2:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  have hTquarter : T^(-1/4:ℝ)=Real.exp (-2*u) := by
    dsimp [T]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  have hTsq : (T^2)⁻¹=Real.exp (-16*u) := by
    dsimp [T]
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    push_cast
    ring
  let E := Real.exp (-α*u/4)
  let KL := 144*Real.exp 1*(720/α^2)
  let KR := 72*8*60*14*Real.exp 1
  let KH := 64*Real.exp 1*(720/α^2)
  have hLmain : 18*h*(2*x)^σ*(4*x)^η*M/η ≤ h*(KL*x*u^5*E) := by
    calc _ ≤ 18*h*(2*x*Real.exp (-α*u))*(4*Real.exp 1)*M/η := by gcongr
      _ = h*(KL*x*u^5*Real.exp (-α*u)) := by dsimp [KL,M,η]; field_simp; ring
      _ ≤ _ := by
        have he : Real.exp (-α*u) ≤ E := by
          dsimp [E]
          exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα.le hu0.le])
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hh0.le
  have hRmain : 72*(2*x)^(b+1)*(60*u^4)*(1+Real.log q+12)*T^(-1/4:ℝ) ≤ h*(KR*x*u^5*E) := by
    rw [hTquarter]
    calc _ ≤ 72*(8*x^2*Real.exp 1)*(60*u^4)*(14*u)*Real.exp (-2*u) := by
          gcongr
          linarith
      _ = KR*x^2*u^5*Real.exp (-2*u) := by dsimp [KR]; ring
      _ ≤ KR*x^2*u^5*Real.exp (-α*u/2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (show 0≤4-α by linarith) hu0.le])) (by positivity)
      _ = _ := by dsimp [h,E]; rw [show -α*u/2= -α*u/4+(-α*u/4) by ring,Real.exp_add]; ring
  have hHmain : 4*M*(2*x)^(b+1)*(b-σ)/T^2 ≤ h*(KH*x*u^5*E) := by
    rw [div_eq_mul_inv,hTsq]
    calc _ ≤ 4*M*(8*x^2*Real.exp 1)*2*Real.exp (-16*u) := by
          gcongr
          linarith
      _ = KH*x^2*u^3*Real.exp (-16*u) := by dsimp [KH,M]; ring
      _ ≤ KH*x^2*u^5*Real.exp (-α*u/2) := by
          have hpow : u^3 ≤ u^5 := pow_le_pow_right₀ hu (by norm_num)
          have hexp : Real.exp (-16*u) ≤ Real.exp (-α*u/2) :=
            Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤32-α by linarith) hu0.le])
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hexp
            (Real.exp_nonneg _) (by positivity)
      _ = _ := by dsimp [h,E]; rw [show -α*u/2= -α*u/4+(-α*u/4) by ring,Real.exp_add]; ring
  have hmain' := hmain.trans ((add_le_add (add_le_add hLmain hRmain) hHmain).trans_eq
    (show h*(KL*x*u^5*E)+h*(KR*x*u^5*E)+h*(KH*x*u^5*E) =
      h*(swPerronConstant α*x*u^5*E) by dsimp [KL,KR,KH,swPerronConstant]; ring))
  have hfinal := norm_character_sum_sub_le_of_smoothed_bound χ (by linarith : 1≤x) hh1 hmain'
  have hlogxh : Real.log (x+h) ≤ 2*u^2 := by
    calc _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2+u^2 := by rw [Real.log_mul (by norm_num) hx0.ne',←hu2]
      _ ≤ _ := by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)),mul_nonneg (by linarith : 0≤u-1) hu0.le]
  have hrem : (h+1)*Real.log (x+h)+h ≤ 5*x*u^5*E := by
    calc _ ≤ (2*h)*(2*u^2)+h :=
          add_le_add (mul_le_mul (by linarith) hlogxh (Real.log_nonneg (by linarith)) (by positivity)) (le_refl h)
      _ = h*(4*u^2+1) := by ring
      _ ≤ h*(5*u^5) := by
        apply mul_le_mul_of_nonneg_left _ hh0.le
        nlinarith [pow_le_pow_right₀ hu (by norm_num : (2:ℕ)≤5),one_le_pow₀ (n:=5) hu]
      _ = _ := by dsimp [h,E]; ring
  calc _ ≤ swPerronConstant α*x*u^5*E + (h+1)*Real.log (x+h)+h := hfinal
    _ ≤ swPerronConstant α*x*u^5*E + 5*x*u^5*E := by
      simpa only [add_assoc] using (add_le_add (le_refl (swPerronConstant α*x*u^5*E)) hrem)
    _ = _ := by ring

/-- A numerical bound of the shape required by the final step of the
classical Siegel–Walfisz theorem, independent of the critical-line proof. -/
theorem classical_siegel_walfisz_character_sum :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (x : ℝ), 2 ≤ x → (q:ℝ)≤Real.log x^A →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n*(ArithmeticFunction.vonMangoldt n:ℂ) -
          (if χ=1 then (x:ℂ) else 0)‖ ≤ C*x*Real.exp (-κ*Real.sqrt (Real.log x)) := by
  obtain ⟨d,hd,hregion⟩ := dirichlet_siegel_poleFree_zero_free
  let α := min (1/8) (d/64)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα8 : α≤1/8 := min_le_left _ _
  have hαd : α≤d/64 := min_le_right _ _
  refine ⟨α/8,by positivity,?_⟩
  intro A hA
  let e := 1/(4*(A+1))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨c,hc,hzero⟩ := hregion e he
  let U := max 1 (max ((4*A)^2) ((4*α/c)^2))
  let K := (swPerronConstant α+5)*(120*(8/α)^5)
  let Ksmall := (U^2+1)*Real.exp (α*U/8)
  have hU : 1≤U := le_max_left _ _
  have hK : 0<K := by dsimp [K,swPerronConstant]; positivity
  have hKs : 0<Ksmall := by dsimp [Ksmall]; positivity
  refine ⟨K+Ksmall,by positivity,?_⟩
  intro q _ χ x hx hq
  have hx0 : 0<x := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  let u := Real.sqrt (Real.log x)
  have hu0 : 0<u := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hu2 : u^2=Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith))
  by_cases hularge : U≤u
  · have hu : 1≤u := hU.trans hularge
    have huA : (4*A)^2≤u := (le_max_left _ _).trans ((le_max_right _ _).trans hularge)
    have huc : (4*α/c)^2≤u := (le_max_right _ _).trans ((le_max_right _ _).trans hularge)
    obtain ⟨hlogq,hgap⟩ := sw_large_parameter_bounds hA hu hq1 (by rwa [hu2]) hα hc huA huc
    have hbig := sw_twist_large χ hx hu hu2 hα hα8 hαd hlogq hgap (hzero q χ)
    have hpoly : u^5 ≤ (120*(8/α)^5)*Real.exp (α*u/8) := by
      have hh := Real.pow_div_factorial_le_exp (x := α*u/8) (by positivity) 5
      have hfac : (Nat.factorial 5:ℝ)=120 := by norm_num [Nat.factorial]
      rw [hfac] at hh
      apply (le_of_mul_le_mul_left _ (show 0 < α^5/8^5/120 by positivity))
      calc _ = (α*u/8)^5/120 := by ring
        _ ≤ _ := hh
        _ = _ := by field_simp
    have hnonneg : 0 ≤ (swPerronConstant α+5)*x := by dsimp [swPerronConstant]; positivity
    calc _ ≤ (swPerronConstant α+5)*x*u^5*Real.exp (-α*u/4) := hbig
      _ ≤ (swPerronConstant α+5)*x*((120*(8/α)^5)*Real.exp (α*u/8))*Real.exp (-α*u/4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hnonneg) (Real.exp_nonneg _)
      _ = K*x*Real.exp (-(α/8)*u) := by
        dsimp [K]
        rw [show -(α/8)*u=α*u/8+(-α*u/4) by ring,Real.exp_add]
        ring
      _ ≤ _ := by
        change K*x*Real.exp (-(α/8)*u) ≤ (K+Ksmall)*x*Real.exp (-(α/8)*u)
        gcongr
        linarith
  · have hu : u≤U := le_of_not_ge hularge
    have hlog : Real.log x≤U^2 := by rw [←hu2]; exact pow_le_pow_left₀ hu0.le hu 2
    have hsum : ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n*(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤ x*Real.log x := by
      have hsum1 : ‖∑ n ∈ Ioc 0 ⌊x⌋₊, χ n*(ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤
          ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := by
        refine norm_sum_le_of_le _ ?_
        intro n hn
        have hn0 : 0<n := (mem_Ioc.mp hn).1
        have hnx : (n:ℝ)≤x := (Nat.le_floor_iff hx0.le).mp (mem_Ioc.mp hn).2
        rw [norm_mul,norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn0) hnx))
      have hsum2 : (∑ _n ∈ Ioc 0 ⌊x⌋₊,Real.log x) = (⌊x⌋₊:ℝ)*Real.log x := by
        simp [Nat.card_Ioc]
      rw [hsum2] at hsum1
      exact hsum1.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (Real.log_nonneg (by linarith)))
    have hmain : ‖(if χ=1 then (x:ℂ) else 0)‖ ≤ x := by
      split_ifs <;> simp [Complex.norm_real,Real.norm_of_nonneg hx0.le,hx0.le]
    calc _ ≤ x*Real.log x+x := (norm_sub_le _ _).trans (add_le_add hsum hmain)
      _ ≤ (U^2+1)*x := by nlinarith [mul_le_mul_of_nonneg_left hlog hx0.le]
      _ = Ksmall*x*Real.exp (-(α/8)*U) := by
        dsimp [Ksmall]
        rw [show -(α/8)*U= -(α*U/8) by ring,Real.exp_neg]
        field_simp
      _ ≤ Ksmall*x*Real.exp (-(α/8)*u) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (show 0≤α/8 by positivity) (sub_nonneg.mpr hu)])) (by positivity)
      _ ≤ _ := by
        change Ksmall*x*Real.exp (-(α/8)*u) ≤ (K+Ksmall)*x*Real.exp (-(α/8)*u)
        gcongr
        linarith

/-- The classical Siegel–Walfisz theorem for the Chebyshev prime sum in
a unit residue class. One absolute exponential decay rate works for every
nonnegative conductor-range exponent; the positive prefactor may depend
on that exponent and is ineffective. -/
theorem classical_siegel_walfisz :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
        ∀ x : ℝ, 2 ≤ x → (q:ℝ)≤Real.log x^A →
          |∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n - x/q.totient| ≤
            C*x*Real.exp (-κ*Real.sqrt (Real.log x)) := by
  obtain ⟨κ,hκ,h⟩ := classical_siegel_walfisz_character_sum
  refine ⟨κ,hκ,?_⟩
  intro A hA
  obtain ⟨C,hC,hb⟩ := h A hA
  refine ⟨C,hC,?_⟩
  intro q _ a ha x hx hq
  exact abs_sum_residueClass_sub_le_of_character_bound ha (fun χ => hb q χ x hx hq)

end TruthMines.Core.NumberTheory.Analytic
