/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCoordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Reflected Kerr–Nariai metric profiles

The full range includes the static endpoint. The normalized polar
clock is the actual isothermal coordinate for the angular factor;
the signed regular quotients and conical-axis condition hold
globally, including both corners. -/

@[expose] public noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai

variable (Q : KerrNariaiParams)

abbrev spinSq := Q.s_p^2
def polConst : ℝ := (1-spinSq Q)/(3+spinSq Q)
def radiusSq : ℝ := 3*(1-spinSq Q)/(Q.Λ*(3+spinSq Q))
def factorB : ℝ := (3-6*spinSq Q-(spinSq Q)^2)/(3+spinSq Q)
def xi : ℝ := (3+2*spinSq Q-(spinSq Q)^2)/(3+spinSq Q)
def R : ℝ := radiusSq Q*(1+spinSq Q)
abbrev AngleClock := PolarClock (polConst Q) Q.s_p

theorem spinSq_lt_one : spinSq Q<1 := by
  have h : sqrt 3 < 2 := by
    rw [show (2:ℝ)=sqrt 4 by norm_num]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact Q.sub_ultracold.trans (by linarith)

theorem polConst_pos : 0<polConst Q := by
  exact div_pos (sub_pos.mpr (spinSq_lt_one Q)) (by unfold spinSq; positivity)

theorem radiusSq_pos : 0<radiusSq Q := by
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (spinSq_lt_one Q)))
    (mul_pos Q.Λ_pos (by unfold spinSq; positivity))

theorem factorB_pos : 0<factorB Q := by
  have hp : 0≤spinSq Q := sq_nonneg _
  have h : spinSq Q+3 < 2*sqrt 3 := by linarith [Q.sub_ultracold]
  have hs : (spinSq Q+3)^2 < (2*sqrt 3)^2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg (by linarith : 0≤spinSq Q+3),abs_of_nonneg (by positivity)]
    exact h)
  have h3 := sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold factorB
  apply div_pos _ (by linarith)
  nlinarith

theorem xi_eq : xi Q=(3-spinSq Q)*(1+spinSq Q)/(3+spinSq Q) := by
  unfold xi
  congr 1
  ring

theorem xi_pos : 0<xi Q := by
  rw [xi_eq]
  exact div_pos (mul_pos (by linarith [spinSq_lt_one Q]) (by unfold spinSq; positivity))
    (by unfold spinSq; positivity)

theorem R_pos : 0<R Q := mul_pos (radiusSq_pos Q) (by unfold spinSq; positivity)

theorem angleClock_exists : Nonempty (AngleClock Q) :=
  polarClock_exists (polConst_pos Q).le

variable (C : AngleClock Q)

def μ : ℝ := (clockScale C * sqrt (factorB Q))⁻¹
def u (y : ℝ) := Polar.u C y
def sig (y : ℝ) := radiusSq Q * (1+spinSq Q*(u Q C y)^2)
def Δu (y : ℝ) := Polar.δ C y
def uP (y : ℝ) := sqrt (sig Q C y)/(xi Q*R Q)
def vP (y : ℝ) := Polar.quotient C y * R Q * sqrt (Δu Q C y)/(xi Q*sqrt (sig Q C y))
def aP (y : ℝ) := log (clockScale C * sqrt (sig Q C y))
def ωP (x : ℝ) := (2*Q.s_p/(radiusSq Q*(1+spinSq Q)^2*sqrt (factorB Q)))*cos x

def u₀ (p : OrbitPt) := uP Q C p.2
def v₀ (p : OrbitPt) := vP Q C p.2
def a (p : OrbitPt) := aP Q C p.2
def drag (p : OrbitPt) := ωP Q p.1

def modelMetric : Sym2Field4 := conformalCircularMetric4 (μ Q C) (u₀ Q C) (v₀ Q C) (a Q C) (drag Q)

theorem μ_pos : 0<μ Q C := inv_pos.mpr (mul_pos (clockScale_pos C) (sqrt_pos.mpr (factorB_pos Q)))
theorem sig_pos (y : ℝ) : 0<sig Q C y := by
  unfold sig
  exact mul_pos (radiusSq_pos Q) (by unfold spinSq; positivity)
theorem Δu_pos (y : ℝ) : 0<Δu Q C y := Polar.δ_pos C (polConst_pos Q).le y

theorem Δu_formula (y : ℝ) :
    Δu Q C y = (3+spinSq Q+spinSq Q*(1-spinSq Q)*(u Q C y)^2)/(3+spinSq Q) := by
  unfold Δu Polar.δ polConst
  change 1 + (1-Q.s_p^2)/(3+Q.s_p^2)*Q.s_p^2*(u Q C y)^2 = _
  unfold spinSq
  field_simp

theorem sig_smooth : ContDiff ℝ ∞ (sig Q C) := by
  have hu : ContDiff ℝ ∞ (u Q C) := Polar.u_smooth C (polConst_pos Q).le
  unfold sig
  fun_prop

theorem Δu_smooth : ContDiff ℝ ∞ (Δu Q C) := by
  have hu : ContDiff ℝ ∞ (u Q C) := Polar.u_smooth C (polConst_pos Q).le
  change ContDiff ℝ ∞ (fun y=>1+polConst Q*Q.s_p^2*(u Q C y)^2)
  fun_prop

theorem uP_smooth : ContDiff ℝ ∞ (uP Q C) :=
  ((sig_smooth Q C).sqrt (fun y=>(sig_pos Q C y).ne')).div_const _
theorem vP_smooth : ContDiff ℝ ∞ (vP Q C) := by
  unfold vP
  apply ContDiff.div
  · exact ((Polar.quotient_smooth C (polConst_pos Q).le).mul contDiff_const).mul
      ((Δu_smooth Q C).sqrt (fun y=>(Δu_pos Q C y).ne'))
  · exact contDiff_const.mul ((sig_smooth Q C).sqrt (fun y=>(sig_pos Q C y).ne'))
  · intro y
    exact mul_ne_zero (xi_pos Q).ne' (sqrt_pos.mpr (sig_pos Q C y)).ne'
theorem aP_smooth : ContDiff ℝ ∞ (aP Q C) := by
  unfold aP
  exact (contDiff_const.mul ((sig_smooth Q C).sqrt (fun y=>(sig_pos Q C y).ne'))).log
    (fun y=> (mul_pos (clockScale_pos C) (sqrt_pos.mpr (sig_pos Q C y))).ne')

theorem u₀_smooth : ContDiff ℝ ∞ (u₀ Q C) := (uP_smooth Q C).comp contDiff_snd
theorem v₀_smooth : ContDiff ℝ ∞ (v₀ Q C) := (vP_smooth Q C).comp contDiff_snd
theorem a_smooth : ContDiff ℝ ∞ (a Q C) := (aP_smooth Q C).comp contDiff_snd
theorem drag_smooth : ContDiff ℝ ∞ (drag Q) := by unfold drag ωP; fun_prop

theorem u_even (y : ℝ) : u Q C (-y)=u Q C y ∧ u Q C (2*π-y)=u Q C y :=
  ⟨Polar.u_reflect_zero C y,Polar.u_reflect_pi C y⟩
theorem sig_even (y : ℝ) : sig Q C (-y)=sig Q C y ∧ sig Q C (2*π-y)=sig Q C y := by
  simp only [sig,(u_even Q C y).1,(u_even Q C y).2,and_self]
theorem Δu_even (y : ℝ) : Δu Q C (-y)=Δu Q C y ∧ Δu Q C (2*π-y)=Δu Q C y := by
  simp [Δu,Polar.δ,Polar.u_reflect_zero,Polar.u_reflect_pi]
theorem u₀_reflected : IsReflectedEven2D (u₀ Q C) := by
  intro x y
  simp [u₀,uP,(sig_even Q C y).1,(sig_even Q C y).2]
theorem v₀_reflected : IsReflectedEven2D (v₀ Q C) := by
  intro x y
  simp [v₀,vP,(sig_even Q C y).1,(sig_even Q C y).2,
    (Δu_even Q C y).1,(Δu_even Q C y).2,Polar.quotient_reflect_zero,Polar.quotient_reflect_pi]
theorem a_reflected : IsReflectedEven2D (a Q C) := by
  intro x y
  simp [a,aP,(sig_even Q C y).1,(sig_even Q C y).2]
theorem drag_reflected : IsReflectedEven2D (drag Q) := by
  intro x y
  simp [drag,ωP,cos_two_pi_sub]

theorem uP_pos (y : ℝ) : 0<uP Q C y :=
  div_pos (sqrt_pos.mpr (sig_pos Q C y)) (mul_pos (xi_pos Q) (R_pos Q))
theorem vP_pos {y : ℝ} (hy : y∈Icc 0 π) : 0<vP Q C y :=
  div_pos (mul_pos (mul_pos (Polar.quotient_pos C (polConst_pos Q).le hy) (R_pos Q))
    (sqrt_pos.mpr (Δu_pos Q C y))) (mul_pos (xi_pos Q) (sqrt_pos.mpr (sig_pos Q C y)))
theorem exp_aP (y : ℝ) : exp (aP Q C y) = clockScale C * sqrt (sig Q C y) :=
  exp_log (mul_pos (clockScale_pos C) (sqrt_pos.mpr (sig_pos Q C y)))
theorem exp_two_aP (y : ℝ) : exp (2*aP Q C y) = clockScale C^2*sig Q C y := by
  rw [two_mul,exp_add,exp_aP,←sq,mul_pow,sq_sqrt (sig_pos Q C y).le]

theorem axis_sig {y : ℝ} (hy : y=0 ∨ y=π) : sig Q C y = R Q := by
  rcases hy with rfl|rfl <;> simp [sig,R,u,Polar.u_zero,Polar.u_pi]
theorem axis_Δ {y : ℝ} (hy : y=0 ∨ y=π) : Δu Q C y = xi Q := by
  rw [Δu_formula]
  rcases hy with rfl|rfl <;> simp [xi,u,Polar.u_zero,Polar.u_pi] <;> ring_nf
theorem axis_quot {y : ℝ} (hy : y=0 ∨ y=π) :
    Polar.quotient C y=clockScale C*sqrt (xi Q) := by
  have E : 1+polConst Q*Q.s_p^2=xi Q := by
    unfold polConst xi spinSq
    field_simp
    ring
  rcases hy with rfl|rfl
  · rw [Polar.quotient_zero]
    exact congrArg (fun t:ℝ=>clockScale C*sqrt t) E
  · rw [Polar.quotient_pi]
    exact congrArg (fun t:ℝ=>clockScale C*sqrt t) E

theorem axis_vP {y : ℝ} (hy : y=0 ∨ y=π) : vP Q C y = exp (aP Q C y) := by
  rw [vP,exp_aP,axis_sig Q C hy,axis_Δ Q C hy,axis_quot Q C hy]
  have hR := (sqrt_pos.mpr (R_pos Q)).ne'
  have hx := (xi_pos Q).ne'
  rw [show clockScale C * sqrt (xi Q) * R Q * sqrt (xi Q) =
      clockScale C * R Q * xi Q by
    calc _ = clockScale C * R Q * (sqrt (xi Q))^2 := by ring
      _ = _ := by rw [sq_sqrt (xi_pos Q).le]]
  field_simp [hR,hx]
  rw [sq_sqrt (R_pos Q).le]

/-- Regular profiles assemble the full frozen entry structure once the
actual coordinate Ricci equation has been established. -/
def realized (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric Q C) q α β =
      Q.Λ*(modelMetric Q C) q α β) : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4 where
  Λ := Q.Λ
  μ := μ Q C
  u₀ := u₀ Q C
  v₀ := v₀ Q C
  a := a Q C
  drag := drag Q
  Λ_pos := Q.Λ_pos
  μ_pos := μ_pos Q C
  u₀_smooth := u₀_smooth Q C
  v₀_smooth := v₀_smooth Q C
  a_smooth := a_smooth Q C
  drag_smooth := drag_smooth Q
  u₀_reflected := u₀_reflected Q C
  v₀_reflected := v₀_reflected Q C
  a_reflected := a_reflected Q C
  drag_reflected := drag_reflected Q
  quotient_pos := fun p hp=>⟨uP_pos Q C p.2,vP_pos Q C hp.2⟩
  strut_free_axes := fun _ _=>⟨axis_vP Q C (Or.inl rfl),axis_vP Q C (Or.inr rfl)⟩
  einstein_de_sitter := hEin

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
