/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCoordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Signed-spin subextremal Kerr–de Sitter profiles

The horizon quartic and both axes are factored using the true global
clocks. Positivity of the common metric denominator is valid for the
entire closed rectangle and its reflected extensions. No choice of
the sign of the angular momentum is needed. -/

@[expose] public noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr

variable (P : SubextremalKerrDeSitterParams)

abbrev AngleClock := PolarClock (P.Λ/3) P.a
theorem angleClock_exists : Nonempty (AngleClock P) :=
  polarClock_exists (div_nonneg P.Λ_pos.le (by norm_num))
def xi : ℝ := kdsXiScalar P.Λ P.a
theorem xi_pos : 0<xi P := by
  unfold xi kdsXiScalar
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (div_nonneg P.Λ_pos.le (by norm_num)) (sq_nonneg _))

variable (C : RadialClock P) (D : AngleClock P)

def μ : ℝ := clockScale C / clockScale D
def r (p : OrbitPt) := Radial.r P C p.1
def u (p : OrbitPt) := Polar.u D p.2
def R (p : OrbitPt) := (r P C p)^2+P.a^2
def sig (p : OrbitPt) := (r P C p)^2+P.a^2*(u P D p)^2
def Δr (p : OrbitPt) := kdsDeltaRScalar P.Λ P.M P.a (r P C p)
def Δu (p : OrbitPt) := Polar.δ D p.2
def A (p : OrbitPt) := (R P C p)^2*Δu P D p-P.a^2*(1-(u P D p)^2)*Δr P C p
def N (p : OrbitPt) := (P.Λ/3)*R P C p*sig P C D p+2*P.M*r P C p

theorem μ_pos : 0<μ P C D := div_pos (clockScale_pos C) (clockScale_pos D)
theorem R_pos (p : OrbitPt) : 0<R P C p := by
  unfold R r
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Radial.r_pos P C p.1)) (sq_nonneg _)
theorem sig_pos (p : OrbitPt) : 0<sig P C D p := by
  unfold sig r
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Radial.r_pos P C p.1))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
theorem Δu_pos (p : OrbitPt) : 0<Δu P D p := Polar.δ_pos D (div_nonneg P.Λ_pos.le (by norm_num)) p.2

theorem A_identity (p : OrbitPt) : A P C D p =
    R P C p*xi P*sig P C D p+2*P.M*r P C p*P.a^2*(1-(u P D p)^2) := by
  unfold A R xi kdsXiScalar sig Δu Polar.δ Δr kdsDeltaRScalar
  unfold u
  ring

theorem A_pos (p : OrbitPt) : 0<A P C D p := by
  rw [A_identity]
  have hu : -1≤u P D p ∧ u P D p≤1 := Polar.u_bounds D p.2
  have h : 0≤1-(u P D p)^2 := by
    have h := mul_nonneg (show 0≤1-u P D p by linarith [hu.2])
      (show 0≤1+u P D p by linarith [hu.1])
    nlinarith
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (R_pos P C p) (xi_pos P)) (sig_pos P C D p))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.M_pos.le)
      (Radial.r_pos P C p.1).le) (sq_nonneg _)) h)

def u₀ (p : OrbitPt) := Radial.rootQuot P C p.1 * sqrt (Δu P D p) * sqrt (sig P C D p) /
  (xi P*sqrt (A P C D p))
def v₀ (p : OrbitPt) := Polar.quotient D p.2*sqrt (A P C D p)/(xi P*sqrt (sig P C D p))
def a (p : OrbitPt) := log (clockScale D*sqrt (sig P C D p))
def drag (p : OrbitPt) := P.a*N P C D p/A P C D p

def modelMetric : Sym2Field4 := conformalCircularMetric4 (μ P C D) (u₀ P C D) (v₀ P C D) (a P C D) (drag P C D)

theorem r_smooth : ContDiff ℝ ∞ (r P C) := (Radial.r_smooth P C).comp contDiff_fst
theorem u_smooth : ContDiff ℝ ∞ (u P D) := (Polar.u_smooth D (div_nonneg P.Λ_pos.le (by norm_num))).comp contDiff_snd
theorem R_smooth : ContDiff ℝ ∞ (R P C) := ((r_smooth P C).pow 2).add contDiff_const
theorem sig_smooth : ContDiff ℝ ∞ (sig P C D) := ((r_smooth P C).pow 2).add (contDiff_const.mul ((u_smooth P D).pow 2))
theorem Δr_smooth : ContDiff ℝ ∞ (Δr P C) := by
  have hr := r_smooth P C
  unfold Δr kdsDeltaRScalar
  fun_prop
theorem Δu_smooth : ContDiff ℝ ∞ (Δu P D) := by
  change ContDiff ℝ ∞ (fun p=>1+(P.Λ/3)*P.a^2*(u P D p)^2)
  exact contDiff_const.add (contDiff_const.mul ((u_smooth P D).pow 2))
theorem A_smooth : ContDiff ℝ ∞ (A P C D) := by
  unfold A
  exact (((R_smooth P C).pow 2).mul (Δu_smooth P D)).sub
    ((contDiff_const.mul (contDiff_const.sub ((u_smooth P D).pow 2))).mul (Δr_smooth P C))
theorem N_smooth : ContDiff ℝ ∞ (N P C D) :=
  ((contDiff_const.mul (R_smooth P C)).mul (sig_smooth P C D)).add (contDiff_const.mul (r_smooth P C))

theorem u₀_smooth : ContDiff ℝ ∞ (u₀ P C D) := by
  unfold u₀
  apply ContDiff.div
  · exact (((Radial.rootQuot_smooth P C).comp contDiff_fst).mul
      ((Δu_smooth P D).sqrt (fun p=>(Δu_pos P D p).ne'))).mul
      ((sig_smooth P C D).sqrt (fun p=>(sig_pos P C D p).ne'))
  · exact contDiff_const.mul ((A_smooth P C D).sqrt (fun p=>(A_pos P C D p).ne'))
  · intro p; exact mul_ne_zero (xi_pos P).ne' (sqrt_pos.mpr (A_pos P C D p)).ne'
theorem v₀_smooth : ContDiff ℝ ∞ (v₀ P C D) := by
  unfold v₀
  apply ContDiff.div
  · exact ((Polar.quotient_smooth D (div_nonneg P.Λ_pos.le (by norm_num))).comp contDiff_snd).mul
      ((A_smooth P C D).sqrt (fun p=>(A_pos P C D p).ne'))
  · exact contDiff_const.mul ((sig_smooth P C D).sqrt (fun p=>(sig_pos P C D p).ne'))
  · intro p; exact mul_ne_zero (xi_pos P).ne' (sqrt_pos.mpr (sig_pos P C D p)).ne'
theorem a_smooth : ContDiff ℝ ∞ (a P C D) :=
  (contDiff_const.mul ((sig_smooth P C D).sqrt (fun p=>(sig_pos P C D p).ne'))).log
    (fun p=>(mul_pos (clockScale_pos D) (sqrt_pos.mpr (sig_pos P C D p))).ne')
theorem drag_smooth : ContDiff ℝ ∞ (drag P C D) :=
  (contDiff_const.mul (N_smooth P C D)).div (A_smooth P C D) (fun p=>(A_pos P C D p).ne')

theorem u₀_reflected : IsReflectedEven2D (u₀ P C D) := by
  intro x y
  simp [u₀,Δu,Polar.δ,sig,A,R,Δr,r,u,Radial.r_reflect_zero,Radial.r_reflect_pi,
    Radial.rootQuot_reflect_zero,Radial.rootQuot_reflect_pi,Polar.u_reflect_zero,Polar.u_reflect_pi]
theorem v₀_reflected : IsReflectedEven2D (v₀ P C D) := by
  intro x y
  simp [v₀,Δu,Polar.δ,sig,A,R,Δr,r,u,Radial.r_reflect_zero,Radial.r_reflect_pi,
    Polar.u_reflect_zero,Polar.u_reflect_pi,Polar.quotient_reflect_zero,Polar.quotient_reflect_pi]
theorem a_reflected : IsReflectedEven2D (a P C D) := by
  intro x y
  simp [a,sig,r,u,Radial.r_reflect_zero,Radial.r_reflect_pi,Polar.u_reflect_zero,Polar.u_reflect_pi]
theorem drag_reflected : IsReflectedEven2D (drag P C D) := by
  intro x y
  simp [drag,N,Δu,Polar.δ,sig,A,R,Δr,r,u,Radial.r_reflect_zero,Radial.r_reflect_pi,
    Polar.u_reflect_zero,Polar.u_reflect_pi]

theorem u₀_pos {p : OrbitPt} (hp : p∈closedOrbitRect2) : 0<u₀ P C D p :=
  div_pos (mul_pos (mul_pos (Radial.rootQuot_pos P C hp.1) (sqrt_pos.mpr (Δu_pos P D p)))
    (sqrt_pos.mpr (sig_pos P C D p))) (mul_pos (xi_pos P) (sqrt_pos.mpr (A_pos P C D p)))
theorem v₀_pos {p : OrbitPt} (hp : p∈closedOrbitRect2) : 0<v₀ P C D p :=
  div_pos (mul_pos (Polar.quotient_pos D (div_nonneg P.Λ_pos.le (by norm_num)) hp.2)
    (sqrt_pos.mpr (A_pos P C D p))) (mul_pos (xi_pos P) (sqrt_pos.mpr (sig_pos P C D p)))
theorem exp_a (p : OrbitPt) : exp (a P C D p) = clockScale D*sqrt (sig P C D p) :=
  exp_log (mul_pos (clockScale_pos D) (sqrt_pos.mpr (sig_pos P C D p)))
theorem exp_two_a (p : OrbitPt) : exp (2*a P C D p) = clockScale D^2*sig P C D p := by
  rw [two_mul,exp_add,exp_a,←sq,mul_pow,sq_sqrt (sig_pos P C D p).le]

theorem axis_sig {x y : ℝ} (hy : y=0 ∨ y=π) : sig P C D (x,y)=R P C (x,y) := by
  rcases hy with rfl|rfl <;> simp [sig,R,u,Polar.u_zero,Polar.u_pi]
theorem axis_Δ {x y : ℝ} (hy : y=0 ∨ y=π) : Δu P D (x,y)=xi P := by
  rcases hy with rfl|rfl <;> simp [Δu,Polar.δ,xi,kdsXiScalar,Polar.u_zero,Polar.u_pi]
theorem axis_A {x y : ℝ} (hy : y=0 ∨ y=π) : A P C D (x,y)=(R P C (x,y))^2*xi P := by
  rw [A,axis_Δ P D hy]
  rcases hy with rfl|rfl <;> simp [u,Polar.u_zero,Polar.u_pi]
theorem axis_quot {y : ℝ} (hy : y=0 ∨ y=π) :
    Polar.quotient D y=clockScale D*sqrt (xi P) := by
  rcases hy with rfl|rfl
  · rw [Polar.quotient_zero]; rfl
  · rw [Polar.quotient_pi]; rfl

theorem axis_v₀ {x y : ℝ} (hy : y=0 ∨ y=π) : v₀ P C D (x,y)=exp (a P C D (x,y)) := by
  rw [v₀,exp_a,axis_sig P C D hy,axis_A P C D hy,axis_quot P D hy,
    sqrt_mul (sq_nonneg (R P C (x,y))),sqrt_sq (R_pos P C (x,y)).le]
  have hR := (sqrt_pos.mpr (R_pos P C (x,y))).ne'
  have hx := (xi_pos P).ne'
  rw [show clockScale D * sqrt (xi P) * (R P C (x,y) * sqrt (xi P)) =
      clockScale D * R P C (x,y) * xi P by
    calc _ = clockScale D * R P C (x,y) * (sqrt (xi P))^2 := by ring
      _ = _ := by rw [sq_sqrt (xi_pos P).le]]
  field_simp [hR,hx]
  rw [sq_sqrt (R_pos P C (x,y)).le]

/-- Assemble the frozen entry once all actual coordinate Ricci equations
are verified for these explicit reflected Kerr–de Sitter profiles. -/
def realized (hEin : ∀ q∈exteriorRectDomain4,∀ α β, ricci4 (modelMetric P C D) q α β =
      P.Λ*(modelMetric P C D) q α β) : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4 where
  Λ := P.Λ
  μ := μ P C D
  u₀ := u₀ P C D
  v₀ := v₀ P C D
  a := a P C D
  drag := drag P C D
  Λ_pos := P.Λ_pos
  μ_pos := μ_pos P C D
  u₀_smooth := u₀_smooth P C D
  v₀_smooth := v₀_smooth P C D
  a_smooth := a_smooth P C D
  drag_smooth := drag_smooth P C D
  u₀_reflected := u₀_reflected P C D
  v₀_reflected := v₀_reflected P C D
  a_reflected := a_reflected P C D
  drag_reflected := drag_reflected P C D
  quotient_pos := fun _ hp=>⟨u₀_pos P C D hp,v₀_pos P C D hp⟩
  strut_free_axes := fun _ _=>⟨axis_v₀ P C D (Or.inl rfl),axis_v₀ P C D (Or.inr rfl)⟩
  einstein_de_sitter := hEin

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr
