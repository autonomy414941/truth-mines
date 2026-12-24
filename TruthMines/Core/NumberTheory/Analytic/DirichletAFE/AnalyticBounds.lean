module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Completion
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContours
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform estimates for the analytic conductor

All constants in the gamma-factor ratio depend only on the fixed strip.
The Gaussian test function absorbs the remaining exponential and polynomial
growth in the ordinate.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.DirichletAFE

open Complex DirichletCharacter MeasureTheory

/-- Differentiability of the native gamma factor on its positive half-plane. -/
theorem differentiableAt_gammaFactor {q:ℕ} (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:0<s.re) :
    DifferentiableAt ℂ (gammaFactor χ) s := by
  have hR (z:ℂ) (hz:0<z.re) : DifferentiableAt ℂ Gammaℝ z := by
    unfold Gammaℝ
    apply DifferentiableAt.mul
    · exact (by fun_prop : DifferentiableAt ℂ (fun z:ℂ=>-z/2) z).const_cpow
        (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    · have hnp (m:ℕ) : z/2≠-(m:ℂ) := by
        intro hm
        have h := congrArg Complex.re hm
        simp [div_ofNat_re] at h
        linarith [Nat.cast_nonneg (α:=ℝ) m]
      exact (differentiableAt_Gamma (z/2) hnp).comp z
        (by fun_prop : DifferentiableAt ℂ (fun t:ℂ=>t/2) z)
  rcases χ.even_or_odd with h|h
  · simpa only [funext h.gammaFactor_def] using hR s hs
  · rw [show gammaFactor χ=fun z=>Gammaℝ (z+1) from funext h.gammaFactor_def]
    exact (hR (s+1) (by simp; linarith)).comp s
      (by fun_prop : DifferentiableAt ℂ (fun z:ℂ=>z+1) s)

private theorem halfHeight_rpow_bound {x p R:ℝ} (hx:0≤x) (hR:0≤R) (hp:|p|≤R) :
    (1+x/2)^p≤(2:ℝ)^R*(1+x)^p := by
  have h2 : (1:ℝ)≤2 := by norm_num
  have h2R : 1≤(2:ℝ)^R := Real.one_le_rpow h2 hR
  by_cases h : 0≤p
  · calc _ ≤ (1+x)^p := Real.rpow_le_rpow (by positivity) (by linarith) h
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h2R
  · have he : (1+x/2)^p≤((1+x)/2)^p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (le_of_not_ge h)
    rw [Real.div_rpow (by positivity) (by positivity)] at he
    -- The reciprocal power of 2 is bounded by 2^R.
    calc _ ≤ (1+x)^p/(2:ℝ)^p := he
         _ = (1+x)^p*(2:ℝ)^(-p) := by rw [Real.rpow_neg (by norm_num),div_eq_mul_inv]
         _ ≤ (1+x)^p*(2:ℝ)^R :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2 (by linarith [(abs_le.mp hp).1]))
             (by positivity)
         _ = _ := by ring

private theorem gammaR_ratio {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ A B:ℝ,0<A ∧ 0<B ∧ ∀ z z':ℂ,a≤z.re→z.re≤b→a≤z'.re→z'.re≤b→
      ‖Gammaℝ z'/Gammaℝ z‖≤A*Real.exp (B*|z'.im-z.im|)*(1+|z.im|)^((z'.re-z.re)/2) := by
  obtain ⟨C,hC,hg⟩:=gamma_ratio_vertical_strip (a:=a/2) (b:=b/2) (by linarith) (by linarith)
  let R:ℝ:=(b-a)/2
  let A:ℝ:=Real.pi^R*(2:ℝ)^R*Real.exp (C*R)
  refine ⟨A,C,by dsimp [A]; positivity,hC,?_⟩
  intro z z' hz hzb hz' hz'b
  let p:ℝ:=(z'.re-z.re)/2
  have hR:0≤R := by dsimp [R]; linarith
  have hp : |p|≤R := abs_le.mpr (by dsimp [p,R]; constructor <;> linarith)
  have hΓ:=hg (z.re/2) (z'.re/2) (z.im/2) ((z'.im-z.im)/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h0 : (↑(z.re/2):ℂ)+↑(z.im/2)*I=z/2 := by
    apply Complex.ext <;> simp [div_ofNat_re,div_ofNat_im]
  have h1 : (↑(z'.re/2):ℂ)+↑(z.im/2+(z'.im-z.im)/2)*I=z'/2 := by
    apply Complex.ext
    · simp [div_ofNat_re]
    · simp [div_ofNat_im]; ring
  rw [h0,h1,show z'.re/2-z.re/2=p by unfold p; ring] at hΓ
  simp only [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hΓ
  have he : Real.exp (C*(|p|+|z'.im-z.im|/2))≤
      Real.exp (C*R)*Real.exp (C*|z'.im-z.im|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hp hC.le,mul_nonneg hC.le (abs_nonneg (z'.im-z.im))]
  have hpow := halfHeight_rpow_bound (x:=|z.im|) (p:=p) (R:=R) (abs_nonneg _) hR hp
  have hπ : Real.pi^(-p)≤Real.pi^R :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith [ (abs_le.mp hp).1 ])
  rw [Gammaℝ_def,Gammaℝ_def,mul_div_mul_comm,← cpow_sub _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),
    norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-z'/2- -z/2:ℂ).re= -p by simp [p,sub_re,div_ofNat_re]; ring]
  change _ ≤ A*Real.exp (C*|z'.im-z.im|)*(1+|z.im|)^p
  calc _ ≤ Real.pi^R*(Real.exp (C*(|p|+|z'.im-z.im|/2))*(1+|z.im|/2)^p) :=
        mul_le_mul hπ hΓ (norm_nonneg _) (by positivity)
    _ ≤ Real.pi^R*((Real.exp (C*R)*Real.exp (C*|z'.im-z.im|))*((2:ℝ)^R*(1+|z.im|)^p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hpow (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold A; ring

/-- Uniform vertical ratio for both parities of every native Dirichlet character. -/
theorem gammaFactor_ratio {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ A B:ℝ,0<A ∧ 0<B ∧ ∀ {q:ℕ} (χ:DirichletCharacter ℂ q) (z z':ℂ),
      a≤z.re→z.re≤b→a≤z'.re→z'.re≤b→
      ‖gammaFactor χ z'/gammaFactor χ z‖≤A*Real.exp (B*|z'.im-z.im|)*(1+|z.im|)^((z'.re-z.re)/2) := by
  obtain ⟨A,B,hA,hB,h⟩:=gammaR_ratio (a:=a) (b:=b+1) ha (by linarith)
  refine ⟨A,B,hA,hB,?_⟩
  intro q χ z z' hz hzb hz' hz'b
  rcases χ.even_or_odd with he|ho
  · simpa only [he.gammaFactor_def] using h z z' hz (by linarith) hz' (by linarith)
  · rw [ho.gammaFactor_def,ho.gammaFactor_def]
    have he := h (z+1) (z'+1) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)
    simpa using he

/-- Euclidean norm bounded by the sum of coordinate magnitudes. -/
theorem norm_le_abs_re_add_abs_im (z:ℂ) : ‖z‖≤|z.re|+|z.im| := by
  calc ‖z‖ = ‖(z.re:ℂ)+(z.im:ℂ)*I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re:ℂ)‖+‖(z.im:ℂ)*I‖ := norm_add_le _ _
    _ = _ := by simp [Complex.norm_real,Real.norm_eq_abs]

/-- Uniform bound for the even pole-cancelling Gaussian test function on a
closed strip, independent of the imaginary part of the central parameter. -/
theorem norm_testKernel_le {δ R:ℝ} (hδ:0<δ) (hR:0≤R) {s w:ℂ} (k:ℕ)
    (hs:δ≤s.re) (hs':s.re≤1-δ) (hw:|w.re|≤R) :
    ‖testKernel s k w‖≤Real.exp (R^2-w.im^2)*
      (1+(R+1)^2/δ^2)^(2*k)*(1+|w.im|)^(4*k) := by
  let M:ℝ:=1+(R+1)^2/δ^2
  let T:ℝ:=1+|w.im|
  have hN : ‖w‖≤(R+1)*T := by
    have h := norm_le_abs_re_add_abs_im w
    dsimp [T]
    nlinarith [mul_nonneg hR (abs_nonneg w.im)]
  have hfactor (z:ℂ) (hz:δ≤‖z‖) : ‖1-w^2/z^2‖≤M*T^2 := by
    calc
      ‖1-w^2/z^2‖ ≤ 1+‖w‖^2/‖z‖^2 := by
        have h := norm_sub_le (1:ℂ) (w^2/z^2)
        rw [norm_one,norm_div,norm_pow,norm_pow] at h
        exact h
      _ ≤ 1+((R+1)*T)^2/δ^2 := by
        gcongr
      _ ≤ M*T^2 := by
        dsimp [M,T]
        have hh : 1≤(1+|w.im|)^2 := by nlinarith [sq_nonneg |w.im|,abs_nonneg w.im]
        calc _ = 1+((R+1)^2/δ^2)*(1+|w.im|)^2 := by ring
          _ ≤ _ := by nlinarith only [hh]
  have hs0 : δ≤‖s‖ := hs.trans (re_le_norm s)
  have hs1 : δ≤‖1-s‖ := (by simp; linarith : δ≤(1-s).re).trans (re_le_norm _)
  have hexp : ‖exp (w^2)‖≤Real.exp (R^2-w.im^2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [pow_two,mul_re]
    have h := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
    nlinarith
  have hpoly : (‖1-w^2/s^2‖*‖1-w^2/(1-s)^2‖)^k≤(M*T^2)^(2*k) := by
    calc _ ≤ ((M*T^2)*(M*T^2))^k :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul (hfactor s hs0) (hfactor (1-s) hs1)
            (norm_nonneg _) (by positivity)) _
      _ = _ := by rw [← pow_two,← pow_mul]
  rw [testKernel,norm_mul,norm_pow,norm_mul]
  calc _ ≤ Real.exp (R^2-w.im^2)*(M*T^2)^(2*k) :=
      mul_le_mul hexp hpoly (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,← pow_mul,show 2*(2*k)=4*k by omega]
      dsimp [M,T]
      ring

/-- Gaussian decay absorbs any fixed polynomial and linear exponential growth.
The estimate is valid for every ordinate, not only asymptotically. -/
theorem gaussian_polynomial_decay (B:ℝ) (n:ℕ) :
    ∃ D:ℝ,0<D ∧ ∀ t:ℝ,Real.exp (-t^2+B*|t|)*(1+|t|)^n≤D/(1+|t|)^2 := by
  let D:ℝ:=((n+2).factorial:ℝ)*Real.exp ((B+1)^2/4+1)
  refine ⟨D,by dsimp [D]; positivity,fun t=>?_⟩
  have hfact:0<((n+2).factorial:ℝ) := by positivity
  have hp := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp
    (x:=1+|t|) (by positivity) (n+2))
  have he : -t^2+B*|t|+(1+|t|)≤(B+1)^2/4+1 := by
    nlinarith [sq_nonneg (|t|-(B+1)/2),sq_abs t]
  apply (le_div_iff₀ (by positivity : 0<(1+|t|)^2)).mpr
  calc _ = Real.exp (-t^2+B*|t|)*(1+|t|)^(n+2) := by rw [pow_add,mul_assoc]
    _ ≤ Real.exp (-t^2+B*|t|)*(Real.exp (1+|t|)*((n+2).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = ((n+2).factorial:ℝ)*Real.exp (-t^2+B*|t|+(1+|t|)) := by rw [Real.exp_add (-t^2+B*|t|) (1+|t|)]; ring
    _ ≤ D := by unfold D; gcongr

end TruthMines.Core.NumberTheory.Analytic.DirichletAFE
