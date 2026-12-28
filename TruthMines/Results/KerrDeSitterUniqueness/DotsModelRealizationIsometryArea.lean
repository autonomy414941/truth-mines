/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Genuine equivariant exterior isometries and horizon areas.

There is no rescaling of the angular coordinate. The model map
preserves both t and φ and uses the actual invertible isothermal
coordinate changes. The boundary areas follow by integrating the
signed polar speed, with the smooth axis factors already verified. -/

@[expose] public noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem polar_integral_rate {l a : ℝ} (C : PolarClock l a) (hl : 0≤l) :
    (∫ y in (0:ℝ)..π,deriv (Polar.u C) y) = -2 := by
  have hs := Polar.u_smooth C hl
  rw [intervalIntegral.integral_deriv_eq_sub (fun y _=>hs.differentiable (by simp) y)
      ((hs.continuous_deriv (by simp)).intervalIntegrable _ _),
    Polar.u_pi,Polar.u_zero]
  norm_num

namespace Kerr
variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)
variable (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric P C D) q α β =
    P.Λ*(modelMetric P C D) q α β)

def equivariantIsometry : IsEquivariantlyIsometricToKerrDeSitter4 (realized P C D hEin) P where
  s := 1
  B := 0
  s_pos := by norm_num
  Υ := separatedMap (Radial.r P C) (Polar.u D)
  Υ_inv := separatedMap (Radial.inverse P C) (Polar.inverse D)
  Υ_smooth := by
    intro i q hq
    exact (separatedMap_smoothAt (Radial.r_smooth P C).contDiffAt
      (Polar.u_smooth D (div_nonneg P.Λ_pos.le (by norm_num))).contDiffAt i).contDiffWithinAt
  Υ_inv_smooth := by
    intro i q hq
    exact (separatedMap_smoothAt (Radial.inverse_smoothAt P C ⟨hq.1,hq.2.1⟩)
      (Polar.inverse_smoothAt D (div_nonneg P.Λ_pos.le (by norm_num)) hq.2.2) i).contDiffWithinAt
  Υ_maps := by
    intro q hq
    exact ⟨(Radial.r_interior P C hq.1).1,(Radial.r_interior P C hq.1).2,
      Polar.interior D (q 3) hq.2⟩
  Υ_inv_maps := by
    intro q hq
    exact ⟨Radial.inverse_maps P C ⟨hq.1,hq.2.1⟩,Polar.inverse_maps D hq.2.2⟩
  Υ_left_inv := by
    intro q hq
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact Radial.inverse_left P C hq.1
    · exact Polar.inverse_left D (q 3) hq.2
  Υ_right_inv := by
    intro q hq
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact Radial.inverse_right P C ⟨hq.1,hq.2.1⟩
    · exact Polar.inverse_right D hq.2.2
  axial_equivariant := by
    intro θ q _
    funext i
    fin_cases i <;> rfl
  stationary_equivariant := by
    intro τ q _
    funext i
    fin_cases i <;> simp [separatedMap,timeShift4,axialShift4]
  metric_pullback_eq := fun q hq=>pullback_model P C D q hq

theorem area_integrand (x y : ℝ) (hΔ : Δr P C (x,y)=0) :
    sin y*v₀ P C D (x,y)*exp (a P C D (x,y)) =
      -(R P C (x,0)/xi P)*deriv (Polar.u D) y := by
  rw [V_eq P C D (x,y),exp_a]
  have eA : A P C D (x,y)=(R P C (x,y))^2*Δu P D (x,y) := by
    rw [A,hΔ,mul_zero,sub_zero]
  rw [eA,sqrt_mul (sq_nonneg _),sqrt_sq (R_pos P C (x,y)).le,(Polar.u_rate D y).deriv]
  change _ = -(R P C (x,0)/xi P)*(- (clockScale D*Polar.signedSin D y*sqrt (Δu P D (x,y))))
  field_simp [(xi_pos P).ne',(sqrt_pos.mpr (sig_pos P C D (x,y))).ne']
  rw [show R P C (x,y)=R P C (x,0) from rfl]
  ring

theorem area_at (x : ℝ) (hΔ : ∀ y, Δr P C (x,y)=0) :
    2*π*∫ y in (0:ℝ)..π,sin y*v₀ P C D (x,y)*exp (a P C D (x,y)) =
      4*π*R P C (x,0)/xi P := by
  simp_rw [area_integrand P C D x _ (hΔ _)]
  rw [intervalIntegral.integral_const_mul,polar_integral_rate D (div_nonneg P.Λ_pos.le (by norm_num))]
  ring

theorem area_left : (realized P C D hEin).horizonAreaLeft=P.blackHoleArea := by
  change 2*π*∫ y in (0:ℝ)..π,sin y*v₀ P C D (0,y)*exp (a P C D (0,y)) = _
  rw [area_at P C D 0 (fun y=>by
    unfold Δr r; rw [Radial.r_zero]; exact P.root_b)]
  unfold R r
  rw [Radial.r_zero]
  rfl

theorem area_right : (realized P C D hEin).horizonAreaRight=P.cosmologicalArea := by
  change 2*π*∫ y in (0:ℝ)..π,sin y*v₀ P C D (π,y)*exp (a P C D (π,y)) = _
  rw [area_at P C D π (fun y=>by
    unfold Δr r; rw [Radial.r_pi]; exact P.root_c)]
  unfold R r
  rw [Radial.r_pi]
  rfl
end Kerr

namespace Nariai
variable (Q : KerrNariaiParams) (C : AngleClock Q)
variable (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric Q C) q α β =
    Q.Λ*(modelMetric Q C) q α β)

def equivariantIsometry : IsEquivariantlyIsometricToKerrNariai4 (realized Q C hEin) Q where
  s := 1
  B := 0
  s_pos := by norm_num
  Υ := separatedMap id (Polar.u C)
  Υ_inv := separatedMap id (Polar.inverse C)
  Υ_smooth := by
    intro i q _
    exact (separatedMap_smoothAt contDiffAt_id
      (Polar.u_smooth C (polConst_pos Q).le).contDiffAt i).contDiffWithinAt
  Υ_inv_smooth := by
    intro i q hq
    exact (separatedMap_smoothAt contDiffAt_id
      (Polar.inverse_smoothAt C (polConst_pos Q).le hq.2) i).contDiffWithinAt
  Υ_maps := by
    intro q hq
    exact ⟨hq.1,Polar.interior C (q 3) hq.2⟩
  Υ_inv_maps := by
    intro q hq
    exact ⟨hq.1,Polar.inverse_maps C hq.2⟩
  Υ_left_inv := by
    intro q hq
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact Polar.inverse_left C (q 3) hq.2
  Υ_right_inv := by
    intro q hq
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact Polar.inverse_right C hq.2
  axial_equivariant := by
    intro θ q _
    funext i
    fin_cases i <;> rfl
  stationary_equivariant := by
    intro τ q _
    funext i
    fin_cases i <;> simp [separatedMap,timeShift4,axialShift4]
  metric_pullback_eq := fun q hq=>pullback_model Q C q hq

theorem area_integrand (x y : ℝ) :
    sin y*v₀ Q C (x,y)*exp (a Q C (x,y)) =
      -(R Q/xi Q)*deriv (Polar.u C) y := by
  rw [V_eq Q C (x,y),show a Q C (x,y)=aP Q C y from rfl,exp_aP,(Polar.u_rate C y).deriv]
  change _ = -(R Q/xi Q)*(-(clockScale C*Polar.signedSin C y*sqrt (Δu Q C y)))
  field_simp [(xi_pos Q).ne',(sqrt_pos.mpr (sig_pos Q C y)).ne']

theorem area_at (x : ℝ) :
    2*π*∫ y in (0:ℝ)..π,sin y*v₀ Q C (x,y)*exp (a Q C (x,y)) = Q.horizonArea := by
  simp_rw [area_integrand Q C x]
  rw [intervalIntegral.integral_const_mul,polar_integral_rate C (polConst_pos Q).le,xi_eq]
  unfold R radiusSq KerrNariaiParams.horizonArea spinSq
  have h1 : (3+Q.s_p^2:ℝ)≠0 := by positivity
  have h2 : (1+Q.s_p^2:ℝ)≠0 := by positivity
  have h3 : (3-Q.s_p^2:ℝ)≠0 := by linarith [spinSq_lt_one Q]
  field_simp [Q.Λ_pos.ne',h1,h2,h3]
  ring

theorem area_left : (realized Q C hEin).horizonAreaLeft=Q.horizonArea :=
  area_at Q C 0

theorem area_right : (realized Q C hEin).horizonAreaRight=Q.horizonArea :=
  area_at Q C π

end Nariai
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
