module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.SiegelCoefficients
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.SiegelTaylor
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroFreeRegion
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.Analysis.Complex.Liouville

/-! # Siegel's ineffective lower bound for primitive quadratic Dirichlet L-functions

A genuine exceptional zero, if one exists, is fixed once for the entire
family of primitive real characters. Positivity for the four-function
Dirichlet product and a small-power bound for its auxiliary character
give the usual ineffective constant. If no such zero exists, positivity
for the two-function product suffices. No zero hypothesis is imposed. On main, the formally established
`dedekindZeta_criticalLine` theorem in `ExtendedRiemannHypothesis.Main`
already yields a stronger zero-free region through PrimeProgressions.
The point here is an independent classical proof, with neither module
in its dependency closure.

Reference: classical Siegel theorem as in [Strömbergsson](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=232),
*Analytic Number Theory* (lecture notes based on Davenport), §16.
The closest prior formalization is `quadratic_siegel` in
openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
The proof below works directly with Core's native characters and bounds.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology Set Metric DirichletCharacter
open scoped Classical ContDiff

private theorem siegel_disk_L_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ closedBall (2:ℂ) (3/2:ℝ)) :
    ‖χ.LFunction s‖ ≤ 150*(q:ℝ) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hre : 1/2 ≤ s.re := by
    have hr := (Complex.abs_re_le_norm (s-2)).trans (mem_closedBall_iff_norm.mp hs)
    simp only [sub_re,re_ofNat,abs_le] at hr
    linarith
  have hnorm : ‖s‖ ≤ 7/2 := by
    have ht := norm_le_norm_add_norm_sub' s (2:ℂ)
    rw [norm_ofNat] at ht
    linarith [mem_closedBall_iff_norm.mp hs]
  have h := norm_poleFreeLFunction_le_of_re χ (s := s) (A := 6*(q:ℝ))
    (by linarith) (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hre)])
  rw [poleFreeLFunction,ite_eq_right hχ] at h
  calc _ ≤ 6*(q:ℝ)*(‖s‖+1)^2 := h
    _ ≤ 6*(q:ℝ)*(7/2+1)^2 := by gcongr
    _ ≤ _ := by nlinarith

open scoped ComplexOrder in
private theorem siegel_scaled_residue {P : ℂ → ℂ} {a : ℕ → ℂ} {q C β ε : ℝ}
    (hq : 1 ≤ q) (hC : 0 < C)
    (hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re})
    (hb : ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖P s‖ ≤ C*q^2)
    (hβ : 3/4 ≤ β) (hβ1 : β < 1) (hβε : 60*(1-β) ≤ ε)
    (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1) (haC : LSeries.abscissaOfAbsConv a ≤ 1)
    (haP : ∀ s : ℂ, 1 < s.re → LSeries a s = riemannZeta s*P s)
    (hv : (riemannZeta β*P β).re ≤ 0) (hr : (P 1).im = 0) :
    (((1-β)/(2*(2-β)))*(12*(320*C+1))^(-ε))*q^(-ε) ≤ (P 1).re := by
  let A := 320*C+1
  let Q := 12*A*q
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hQq : q ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hq)]
  have hQA : 12*A ≤ Q := by dsimp [Q]; nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ A by linarith)]
  have hQ : 2 ≤ Q := by linarith
  have hB : 320*(C*q^2) ≤ A*Q^4 := by
    calc _ = (320*C)*q^2 := by ring
      _ ≤ A*q^2 := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (sq_nonneg _)
      _ ≤ A*Q^2 := by gcongr
      _ ≤ A*Q^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ Q) (by norm_num)) (by linarith)
  have h := siegel_zeta_product_residue_lower hP (by positivity) hb (by linarith : 0 ≤ A)
    hQ hQA hB hβ hβ1 hβε ha ha1 haC haP hv hr
  dsimp [Q,A] at h
  rw [Real.mul_rpow (by positivity : 0 ≤ 12*(320*C+1)) (by linarith : 0 ≤ q),←mul_assoc] at h
  exact h

open scoped ComplexOrder in
private theorem siegel_one_case {β ε : ℝ} (hβ : 3/4 ≤ β) (hβ1 : β < 1)
    (hβε : 60*(1-β) ≤ ε) (hzeta : (riemannZeta β).re < 0)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hquad : χ.IsQuadratic)
    (hz : ∀ x ∈ Icc β 1, χ.LFunction x ≠ 0) :
    (((1-β)/(2*(2-β)))*(12*(320*150+1))^(-ε))*(q:ℝ)^(-ε) ≤ (χ.LFunction 1).re := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hpos := siegel_quadratic_LFunction_re_pos_of_no_root hχ hquad.sq_eq_one hβ1.le hz
  have hval : (riemannZeta β*χ.LFunction β).re ≤ 0 := by
    rw [Complex.mul_re,siegel_quadratic_LFunction_im hχ hquad.sq_eq_one β,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hzeta.le hpos.le
  exact siegel_scaled_residue hq (by norm_num : (0:ℝ)<150)
    (differentiable_LFunction hχ).differentiableOn
    (fun s hs => (siegel_disk_L_bound hχ hs).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ (q:ℝ) by positivity)]))
    hβ hβ1 hβε (DirichletCharacter.zetaMul_nonneg hquad.sq_eq_one)
    (by rw [χ.isMultiplicative_zetaMul.map_one])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => siegel_LSeries_zetaMul_eq χ hs) hval
    (siegel_quadratic_LFunction_im hχ hquad.sq_eq_one 1)

local instance {q r : ℕ} [NeZero q] [NeZero r] : NeZero (q.lcm r) :=
  ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne r)⟩

open scoped ComplexOrder in
private theorem siegel_four_case {β ε : ℝ} (hβ : 3/4 ≤ β) (hβ1 : β < 1)
    (hβε : 60*(1-β) ≤ ε)
    {q r : ℕ} [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hqχ : χ.IsQuadratic) (hqψ : ψ.IsQuadratic) (hprod : χ.mul ψ ≠ 1)
    (hz : ψ.LFunction β = 0) :
    (((1-β)/(2*(2-β)))*(12*(320*(150^3*(r:ℝ)^2)+1))^(-ε))*(q:ℝ)^(-ε) ≤
      (χ.LFunction 1).re*(ψ.LFunction 1).re*((χ.mul ψ).LFunction 1).re := by
  let P : ℂ → ℂ := fun s => χ.LFunction s*ψ.LFunction s*(χ.mul ψ).LFunction s
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hlcm : ((q.lcm r:ℕ):ℝ) ≤ (q:ℝ)*r := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q) (NeZero.pos r)) (Nat.lcm_dvd_mul q r)
  have hpq := siegel_quadratic_native_mul hqχ hqψ
  have hrealχ : (χ.LFunction 1).im = 0 := by
    simpa only [Complex.ofReal_one] using siegel_quadratic_LFunction_im hχ hqχ.sq_eq_one 1
  have hrealψ : (ψ.LFunction 1).im = 0 := by
    simpa only [Complex.ofReal_one] using siegel_quadratic_LFunction_im hψ hqψ.sq_eq_one 1
  have hrealp : ((χ.mul ψ).LFunction 1).im = 0 := by
    simpa only [Complex.ofReal_one] using siegel_quadratic_LFunction_im hprod hpq.sq_eq_one 1
  have hb : ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖P s‖ ≤ (150^3*(r:ℝ)^2)*(q:ℝ)^2 := by
    intro s hs
    dsimp [P]
    rw [norm_mul,norm_mul]
    calc _ ≤ (150*(q:ℝ))*(150*(r:ℝ))*(150*((q.lcm r:ℕ):ℝ)) := by
          gcongr
          exacts [siegel_disk_L_bound hχ hs,siegel_disk_L_bound hψ hs,siegel_disk_L_bound hprod hs]
      _ ≤ (150*(q:ℝ))*(150*(r:ℝ))*(150*((q:ℝ)*r)) := by gcongr
      _ = _ := by ring
  have h := siegel_scaled_residue hq (by positivity : 0 < 150^3*(r:ℝ)^2)
    ((differentiable_LFunction hχ).mul (differentiable_LFunction hψ) |>.mul
      (differentiable_LFunction hprod)).differentiableOn
    hb hβ hβ1 hβε (siegelBiquadraticCoefficients_nonneg hqχ.sq_eq_one hqψ.sq_eq_one)
    (by rw [(siegelBiquadraticCoefficients_multiplicative χ ψ).map_one])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => siegelBiquadraticCoefficients_summable χ ψ hs))
    (fun s hs => siegel_LSeries_biquadratic_eq χ ψ hs)
    (by simp [hz]) (by simp [Complex.mul_im,Complex.mul_re,hrealχ,hrealψ,hrealp])
  simpa [Complex.mul_re,Complex.mul_im,hrealχ,hrealψ,hrealp] using h

private theorem siegel_L_one_lower_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic →
      c*(q:ℝ)^(-ε) ≤ (χ.LFunction 1).re := by
  obtain ⟨d,hd,hzeta⟩ := exists_riemannZeta_re_negative_left_one
  let η := ε/2
  let δ := min (η/60) (min (d/2) (1/8))
  let β₀ := 1-δ
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ8 : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδe : δ ≤ η/60 := min_le_left _ _
  have hβ₀ : 3/4 ≤ β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀ < 1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ, ∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive ∧ ψ ≠ 1 ∧ ψ.IsQuadratic ∧
      ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ ψ.LFunction β = 0
  · obtain ⟨r,ψ,hprimψ,hψ,hquadψ,β,hβ₀β,hβ1,hz⟩ := hex
    let M := r+1
    let U := ((1-β)/(2*(2-β)))*(12*(320*(150^3*(M:ℝ)^2)+1))^(-η)
    let K := (ψ.LFunction 1).re*(2/η)*(2*(M:ℝ))^η
    have hM : (0:ℝ) < M := by dsimp [M]; positivity
    have hU : 0 < U := by
      have h1 : 0 < 1-β := by linarith
      have h2 : 0 < 2-β := by linarith
      dsimp [U]; positivity
    have hψpos := siegel_quadratic_LFunction_re_pos_one hψ hquadψ.sq_eq_one
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨min (U/K) (ψ.LFunction 1).re, by positivity,?_⟩
    intro q _ χ hprimχ hχ hquadχ
    have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq0 : (0:ℝ) < q := by linarith
    have hqpow : (q:ℝ)^(-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
    by_cases hp : χ.mul ψ = 1
    · obtain ⟨heq,hh⟩ := (primitive_quadratic_mul_eq_one_iff χ ψ hprimχ hprimψ hquadχ hquadψ).mp hp
      have hc : (χ.LFunction 1).re = (ψ.LFunction 1).re := by
        subst q
        rw [eq_of_heq hh]
      rw [hc]
      calc _ ≤ (ψ.LFunction 1).re*(q:ℝ)^(-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ _ := mul_le_of_le_one_right hψpos.le hqpow
    · have hres : U*(q:ℝ)^(-η) ≤
          (χ.LFunction 1).re*(ψ.LFunction 1).re*((χ.mul ψ).LFunction 1).re :=
        siegel_four_case (hβ₀.trans hβ₀β) hβ1 (by dsimp [β₀] at hβ₀β; linarith)
          hχ hψ hquadχ hquadψ hp hz
      have hχpos := siegel_quadratic_LFunction_re_pos_one hχ hquadχ.sq_eq_one
      have hlcm : ((q.lcm M:ℕ):ℝ) ≤ (q:ℝ)*M := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q) (by dsimp [M]; omega)) (Nat.lcm_dvd_mul q M)
      have hprod : ((χ.mul ψ).LFunction 1).re ≤ (2/η)*(2*(M:ℝ))^η*(q:ℝ)^η := by
        have hb := norm_LFunction_nonprincipal_small_power (χ.mul ψ) hp hη hη1
          (s := 1) (by rw [Complex.one_re]; linarith)
        calc _ ≤ ‖(χ.mul ψ).LFunction 1‖ := Complex.re_le_norm _
          _ ≤ (2/η)*(2*((q.lcm M:ℕ):ℝ))^η := by simpa using hb
          _ ≤ (2/η)*((2*(M:ℝ))*(q:ℝ))^η := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
              (by nlinarith only [hlcm]) hη.le) (by positivity)
          _ = _ := by rw [Real.mul_rpow (by positivity) hq0.le]; ring
      have hres' : U*(q:ℝ)^(-η) ≤ (χ.LFunction 1).re*(K*(q:ℝ)^η) :=
        hres.trans (by
          have hh := mul_le_mul_of_nonneg_left hprod (mul_nonneg hχpos.le hψpos.le)
          dsimp [K]
          convert hh using 1; ring)
      have hmain : (U/K)*(q:ℝ)^(-ε) ≤ (χ.LFunction 1).re := by
        apply le_of_mul_le_mul_right _ (show 0 < K*(q:ℝ)^η by positivity)
        calc _ = U*((q:ℝ)^(-ε)*(q:ℝ)^η) := by field_simp
          _ = U*(q:ℝ)^(-η) := by rw [←Real.rpow_add hq0,show -ε+η = -η by dsimp [η]; ring]
          _ ≤ _ := hres'
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hmain
  · let c := ((1-β₀)/(2*(2-β₀)))*(12*(320*150+1))^(-ε)
    have hc : 0 < c := by
      have h1 : 0 < 1-β₀ := by linarith
      have h2 : 0 < 2-β₀ := by linarith
      dsimp [c]; positivity
    refine ⟨c,hc,?_⟩
    intro q _ χ hprimχ hχ hquadχ
    have hz : ∀ x ∈ Icc β₀ 1, χ.LFunction x ≠ 0 := by
      intro x hx hzero
      have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by
        intro h; subst x; exact LFunction_apply_one_ne_zero hχ (by simpa using hzero))
      cases q with
      | zero => exact NeZero.ne 0 rfl
      | succ q => exact hex ⟨q,χ,hprimχ,hχ,hquadχ,x,hx.1,hx1,hzero⟩
    exact siegel_one_case hβ₀ hβ₀1 (by dsimp [β₀,η] at *; linarith)
      (hzeta β₀ (by dsimp [β₀]; linarith) hβ₀1) hχ hquadχ hz

/-- Siegel's classical ineffective lower bound, for every positive conductor
and every nonprincipal primitive quadratic character. The constant is
uniform over characters and depends only on the exponent. -/
theorem dirichlet_siegel_L_one_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic →
      c*(q:ℝ)^(-ε) ≤ (χ.LFunction 1).re := by
  obtain ⟨c,hc,h⟩ := siegel_L_one_lower_small (ε := min ε 1) (by positivity) (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro q _ χ hp hn hquad
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (by have := min_le_left ε (1:ℝ); linarith)) hc.le).trans
    (h q χ hp hn hquad)


private theorem siegel_deriv_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {z : ℂ} (hz : z ∈ closedBall (1:ℂ) (η/4)) :
    ‖deriv χ.LFunction z‖ ≤ (16/η^2)*2^η*(q:ℝ)^η := by
  have hnorm : ∀ s ∈ sphere z (η/4), ‖χ.LFunction s‖ ≤ 2*(2/η)*(2*(q:ℝ))^η := by
    intro s hs
    have hdist : ‖s-1‖ ≤ η/2 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub s z 1
      rw [mem_sphere_iff_norm.mp hs] at hh
      linarith [mem_closedBall_iff_norm.mp hz]
    have hre : 1-η/2 ≤ s.re := by
      have hh := (Complex.abs_re_le_norm (s-1)).trans hdist
      simp only [Complex.sub_re,Complex.one_re,abs_le] at hh
      linarith
    have hs2 : ‖s‖ ≤ 2 := by
      have hh := norm_le_norm_add_norm_sub' s (1:ℂ)
      rw [norm_one] at hh
      linarith
    calc _ ≤ ‖s‖*(2/η)*(2*(q:ℝ))^η := norm_LFunction_nonprincipal_small_power χ hχ hη hη1 hre
      _ ≤ _ := by gcongr
  have hd := norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < η/4) (differentiable_LFunction hχ).diffContOnCl hnorm
  calc _ ≤ (2*(2/η)*(2*(q:ℝ))^η)/(η/4) := hd
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg q)]; field_simp; ring

/-- The classical ineffective Siegel bound in its real exceptional-zero form.
Every actual real zero in (0,1) of a nonprincipal primitive quadratic
Dirichlet L-function is at least c(epsilon) q^(-epsilon) away from one.
No exceptional-zero exclusion, effectiveness, or RH assumption is asserted. -/
theorem dirichlet_siegel_real_zero_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic →
      ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 →
        c*(q:ℝ)^(-ε) ≤ 1-β := by
  let η := min (ε/2) 1
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : 2*η ≤ ε := by dsimp [η]; linarith [min_le_left (ε/2) (1:ℝ)]
  obtain ⟨a,ha,hL⟩ := dirichlet_siegel_L_one_lower η hη
  let K : ℝ := (16/η^2)*2^η
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (η/4) (a/K), by positivity,?_⟩
  intro q _ χ hprim hχ hquad β hβ hβ1 hz
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ) < q := by linarith
  have hqpow : (q:ℝ)^(-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
  by_cases hfar : β ≤ 1-η/4
  · calc _ ≤ (η/4)*(q:ℝ)^(-ε) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ η/4 := mul_le_of_le_one_right (by positivity) hqpow
      _ ≤ 1-β := by linarith
  · have hbmem : (β:ℂ) ∈ closedBall (1:ℂ) (η/4) := by
      rw [mem_closedBall_iff_norm,←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-1<0)]
      linarith
    have h1mem : (1:ℂ) ∈ closedBall (1:ℂ) (η/4) := mem_closedBall_self (by positivity)
    have hh := (convex_closedBall (1:ℂ) (η/4)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => differentiable_LFunction hχ s)
      (fun s hs => siegel_deriv_bound hχ hη hη1 hs) hbmem h1mem
    rw [hz,sub_zero] at hh
    have hnorm : ‖(1:ℂ)-(β:ℂ)‖ = 1-β := by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by linarith : 0<1-β)]
    rw [hnorm] at hh
    have hlow := (hL q χ hprim hχ hquad).trans (Complex.re_le_norm _)
    have h : a*(q:ℝ)^(-η) ≤ (1-β)*(K*(q:ℝ)^η) := by
      dsimp [K]
      exact hlow.trans (by convert hh using 1; ring)
    have hgap : (a/K)*(q:ℝ)^(-(2*η)) ≤ 1-β := by
      apply le_of_mul_le_mul_right _ (show 0 < K*(q:ℝ)^η by positivity)
      calc _ = a*((q:ℝ)^(-(2*η))*(q:ℝ)^η) := by field_simp
        _ = a*(q:ℝ)^(-η) := by rw [←Real.rpow_add hq0,show -(2*η)+η = -η by ring]
        _ ≤ _ := h
    calc _ ≤ (a/K)*(q:ℝ)^(-ε) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (a/K)*(q:ℝ)^(-(2*η)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity)
      _ ≤ _ := hgap

end TruthMines.Core.NumberTheory.Analytic
