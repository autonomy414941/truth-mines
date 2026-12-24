module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.MollifiedRiesz

/-!
# Shifting the mollified Riesz integral to the left of a zero

The numerator is holomorphic throughout the strip; its value at zero
vanishes because the center is an actual zero of the L-function.
The Riesz denominator supplies polynomial decay of sufficient order
for the horizontal integrals and for truncation of the left line.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Set Filter
open DirichletAFE
open scoped Nat

/-- The numerator of the contour integrand after removing the Mellin
factor at zero. -/
noncomputable def mollifiedRieszNumerator {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (X:ℕ) (Y:ℝ) (ρ w:ℂ) : ℂ :=
  (Y:ℂ)^w*poleCorrectedShift χ ρ w*moebiusMollifier χ X (ρ+w)*rieszNumerator 20 w

/-- The fixed constant bounding the rational smoothing numerator. -/
noncomputable def inghamRieszConstant : ℝ := (20 !:ℝ)*8^20

theorem inghamRieszConstant_pos : 0 < inghamRieszConstant := by
  unfold inghamRieszConstant
  positivity

theorem norm_mollifiedRieszNumerator_le {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (X:ℕ) {Y D:ℝ} (hY:0<Y) (hD:1≤D) {ρ w:ℂ} (hd:‖mollifierPoleCorrection χ ρ‖≤D)
    (h1:-3/4≤w.re) (h2:w.re≤2) (h3:1/4≤(ρ+w).re) :
    ‖mollifiedRieszNumerator χ X Y ρ w‖ ≤
      Y^w.re*(D*(4*(2*(q:ℝ)+1))*(‖ρ‖+4)^2*(X:ℝ)*inghamRieszConstant)/(1+|w.im|)^18 := by
  have ha : |w.re|≤2 := abs_le.mpr ⟨by linarith,h2⟩
  have hw : ‖w‖≤2+|w.im| := (norm_le_abs_re_add_abs_im w).trans (by linarith)
  have hρ : ‖ρ+w‖+1≤(‖ρ‖+4)*(1+|w.im|) := by
    have h:=norm_add_le ρ w
    have hn := norm_nonneg ρ
    have hv := abs_nonneg w.im
    nlinarith
  have hL := norm_poleCorrectedShift_le χ hD hd h3
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤‖ρ+w‖+1) hρ 2)
    (by positivity : 0≤D*(4*(2*(q:ℝ)+1))))
  have hM := norm_moebiusMollifier_le χ X (s:=ρ+w) (by linarith)
  have hK := norm_rieszNumerator_le 20 h1
  rw [mollifiedRieszNumerator,norm_mul,norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hY]
  calc
    _ ≤ Y^w.re*(D*(4*(2*(q:ℝ)+1))*((‖ρ‖+4)*(1+|w.im|))^2)*X*
        (inghamRieszConstant/(1+|w.im|)^20) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hL' (by positivity)) hM
        (norm_nonneg _) (by positivity)) hK (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The right Riesz integral at a nontrivial zero is its left integral;
there is no residue at zero. The pole at s=1 was removed explicitly. -/
theorem shift_mollifiedRiesz {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {X:ℕ} {Y D:ℝ} (hY:1≤Y) (hD:1≤D) {ρ:ℂ} (hρ:ρ.re<1)
    (hzero:LFunction χ ρ=0) (hd:‖mollifierPoleCorrection χ ρ‖≤D)
    {α:ℝ} (hα:1/4≤α) (hαβ:α<ρ.re) :
    Integrable (fun v:ℝ=>mollifiedRieszNumerator χ X Y ρ
      ((α-ρ.re:ℝ)+(v:ℂ)*I)/((α-ρ.re:ℝ)+(v:ℂ)*I)) ∧
    verticalIntegral (fun w=>(Y:ℂ)^w*poleCorrectedShift χ ρ w*moebiusMollifier χ X (ρ+w)*
      rieszMellinKernel 20 w) 2 =
      verticalIntegral (fun w=>mollifiedRieszNumerator χ X Y ρ w/w) (α-ρ.re) := by
  let c := α-ρ.re
  have hc : -3/4≤c := by dsimp [c]; linarith
  have hc0 : c<0 := by dsimp [c]; linarith
  have hY0:0<Y := by linarith
  let F := mollifiedRieszNumerator χ X Y ρ
  have hF : DifferentiableOn ℂ F {w:ℂ|c≤w.re ∧ w.re≤2} := by
    unfold F mollifiedRieszNumerator
    have hY' : (Y:ℂ)≠0 := ofReal_ne_zero.mpr hY0.ne'
    have hYd : Differentiable ℂ (fun w:ℂ=>(Y:ℂ)^w) := by
      simp_rw [cpow_def_of_ne_zero hY']; fun_prop
    have hMd : Differentiable ℂ (fun w:ℂ=>moebiusMollifier χ X (ρ+w)) :=
      (differentiable_moebiusMollifier χ X).comp ((differentiable_const ρ).add differentiable_id)
    exact ((hYd.differentiableOn.mul (differentiable_poleCorrectedShift χ ρ).differentiableOn).mul
      hMd.differentiableOn).mul ((differentiableOn_rieszNumerator 20).mono
        (fun w hw=> by change -1<w.re; have := hw.1; linarith))
  let C := Y^2*(D*(4*(2*(q:ℝ)+1))*(‖ρ‖+4)^2*X*inghamRieszConstant)
  have hC:0≤C := by unfold C; positivity [inghamRieszConstant_pos]
  have hb (w:ℂ) (h1:c≤w.re) (h2:w.re≤2) : ‖F w‖≤C/(1+|w.im|)^2 := by
    have h3 : 1/4≤(ρ+w).re := by
      simp only [add_re]; dsimp [c] at h1; linarith
    have hh := norm_mollifiedRieszNumerator_le χ X hY0 hD hd (hc.trans h1) h2 h3
    calc
      _ ≤ _ := hh
      _ ≤ _ := by
        unfold C
        have hpow : Y^w.re≤Y^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hY h2
        rw [Real.rpow_two] at hpow
        have hA : 0≤D*(4*(2*(q:ℝ)+1))*(‖ρ‖+4)^2*X*inghamRieszConstant := by positivity [inghamRieszConstant_pos]
        refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hA) (by positivity)) ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith [abs_nonneg w.im]) (by norm_num : 2≤(18:ℕ)))
  have hρ' : ρ≠1 := by intro h; subst ρ; norm_num at hρ
  have hF0 : F 0=0 := by
    unfold F mollifiedRieszNumerator
    rw [poleCorrectedShift_eq χ hρ' (by simpa using hρ')]
    simp [hzero]
  obtain ⟨hleft,_,he⟩:=vertical_shift_single_pole (F:=F) (a:=c) (b:=2) (by linarith)
    hc0 two_pos hC hF hb
  rw [hF0,add_zero] at he
  refine ⟨hleft,?_⟩
  convert he using 2
  funext w
  rw [rieszMellinKernel_eq]
  unfold F mollifiedRieszNumerator
  ring

end TruthMines.Core.NumberTheory.Analytic
